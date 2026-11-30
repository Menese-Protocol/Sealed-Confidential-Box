//! TSR coordinator canister (Ed25519 registers).
//!
//! The canister never trusts the nodes, and binds every register to its owner. It:
//!  * stores sealed registers: the CL ciphertext Enc_W(x) (opaque bytes), X = x·G and the OWNER;
//!    a register becomes active only when t distinct nodes post the same (ct, X) for an owner's seal
//!    request, or approve an owner's import after checking its consistency proof under the label of
//!    the principal that imported it (so a copied ciphertext cannot be adopted by another owner);
//!  * signs only messages the register's owner requested (`request_sign`); nodes never supply them;
//!  * accepts an unseal only if v·G − M == X (Lean `integrity_check_sound`, T4), and derives every node's
//!    verification share X_i = v·G − Σ_k M_k·i^k itself from the mask commitments;
//!  * for a signature: checks the presignature commitments lie on one degree-< t polynomial; refuses a
//!    presignature R0 that has ever started a session; fixes the session transcript (A, session id,
//!    message), THEN draws the subnet's random tape (`raw_rand`) and re-randomizes the presignature:
//!    δ = H(beacon ‖ R0 ‖ transcript), R' = R0 + δ·G, K'_i = K_i + δ·G (Groth–Shoup re-randomized
//!    presignatures). This is what defeats concurrent-session (ROS / BLLOR) forgeries; proof in
//!    docs/SIGNING-AND-UNSEAL-PROOFS.md §A. It computes the RFC 8032 challenge c = H(R' ‖ A ‖ msg)
//!    itself, checks EVERY share s_i·G == K'_i + c·X_i, blames bad nodes, combines t good shares and
//!    verifies the final Ed25519 equation before returning the signature;
//!  * enforces one use per session and per presignature.
use candid::{CandidType, Deserialize, Principal};
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, edwards::CompressedEdwardsY, EdwardsPoint, Scalar};
use sha2::{Digest, Sha512};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

#[derive(CandidType, Deserialize, Clone)]
pub struct Register { pub ct: Vec<u8>, pub x_pub: Vec<u8>, pub owner: Principal }

/// A register being created: an owner's seal request (nodes post the dealt register) or an owner's
/// import (nodes approve after verifying the proof). Votes are per (ct, X) so nodes must agree.
struct Pending { owner: Principal, import: Option<(Vec<u8>, Vec<u8>, Vec<u8>)>, votes: BTreeMap<Vec<u8>, BTreeSet<Principal>> }

/// An owner's request to sign `msg` with register `reg`; used by exactly one session.
struct SignRequest { reg: u64, msg: Vec<u8>, unseal: Option<u64>, session: Option<u64> }

#[derive(CandidType, Deserialize, Clone)]
pub struct SignResult { pub signature: Vec<u8>, pub public_key: Vec<u8>, pub blamed: Vec<u32>, pub shares_checked: u32 }

struct Unsealed { reg: u64, x: EdwardsPoint, vks: Vec<EdwardsPoint> }
/// `r` and `kvks` are the RE-RANDOMIZED nonce R' and K'_i.
struct Session { unseal: u64, r: EdwardsPoint, kvks: Vec<EdwardsPoint>, c: Scalar, msg: Vec<u8>, beacon: Vec<u8>, delta: Scalar, done: bool }

#[derive(CandidType, Deserialize, Clone)]
pub struct SignSession { pub id: u64, pub beacon: Vec<u8>, pub delta: Vec<u8>, pub r: Vec<u8>, pub c: Vec<u8> }

/// δ = H("tsr-rerand-v1" ‖ beacon ‖ R0 ‖ transcript) mod L, length-prefixed parts, SHA-512 wide
/// reduction (identical to `tsr_cl::robust::rerandomizer` for Ed25519).
pub fn rerandomizer(beacon: &[u8], r0: &EdwardsPoint, transcript: &[u8]) -> Scalar {
    let mut h = Sha512::new();
    for p in [&b"tsr-rerand-v1"[..], beacon, r0.compress().as_bytes(), transcript] {
        h.update((p.len() as u64).to_be_bytes());
        h.update(p);
    }
    Scalar::from_bytes_mod_order_wide(&h.finalize().into())
}

/// The session transcript the presignature is bound to: A ‖ session id (LE) ‖ message.
pub fn sign_transcript(a: &EdwardsPoint, session: u64, msg: &[u8]) -> Vec<u8> {
    [a.compress().as_bytes().to_vec(), session.to_le_bytes().to_vec(), msg.to_vec()].concat()
}

#[derive(Default)]
struct State {
    nodes: Vec<Principal>,
    t: u32,
    registers: BTreeMap<u64, Register>,
    pending: BTreeMap<u64, Pending>,
    requests: BTreeMap<u64, SignRequest>,
    unseals: BTreeMap<u64, Unsealed>,
    sessions: BTreeMap<u64, Session>,
    /// every presignature point R0 that has started a session (one use, even if the session failed)
    used_presigs: BTreeSet<[u8; 32]>,
    next: u64,
}
thread_local! { static ST: RefCell<State> = RefCell::new(State::default()); }

fn pt(b: &[u8]) -> Result<EdwardsPoint, String> {
    let a: [u8; 32] = b.try_into().map_err(|_| "point must be 32 bytes".to_string())?;
    CompressedEdwardsY(a).decompress().ok_or_else(|| "invalid point encoding".to_string())
}
fn sc(b: &[u8]) -> Result<Scalar, String> {
    let a: [u8; 32] = b.try_into().map_err(|_| "scalar must be 32 bytes".to_string())?;
    Option::<Scalar>::from(Scalar::from_canonical_bytes(a)).ok_or_else(|| "non-canonical scalar".to_string())
}
fn lagrange0(i: u32, set: &[u32]) -> Scalar {
    let (mut num, mut den) = (Scalar::ONE, Scalar::ONE);
    for &j in set { if j != i { num *= Scalar::from(j as u64); den *= Scalar::from(j as u64) - Scalar::from(i as u64); } }
    num * den.invert()
}
fn eval_commit(coms: &[EdwardsPoint], i: u32) -> EdwardsPoint {
    let (mut acc, mut xp) = (EdwardsPoint::default(), Scalar::ONE);
    for c in coms { acc += c * xp; xp *= Scalar::from(i as u64); }
    acc
}
fn caller_is_node(st: &State) -> Result<(), String> {
    let c = ic_cdk::api::msg_caller();
    if st.nodes.contains(&c) { Ok(()) } else { Err(format!("caller {c} is not a subnet node")) }
}

#[ic_cdk::init]
fn init(nodes: Vec<Principal>, t: u32) {
    ST.with(|s| { let mut s = s.borrow_mut(); s.nodes = nodes; s.t = t; s.next = 1; });
}

fn vote_key(ct: &[u8], x_pub: &[u8]) -> Vec<u8> {
    let mut h = Sha512::new();
    h.update((ct.len() as u64).to_be_bytes()); h.update(ct); h.update(x_pub);
    h.finalize().to_vec()
}

/// Count one node's vote; when t distinct nodes agree on (ct, X), the register becomes active for
/// the request's owner. Returns the register id once active.
fn vote(s: &mut State, req: u64, ct: Vec<u8>, x_pub: Vec<u8>) -> Result<Option<u64>, String> {
    pt(&x_pub)?;
    let t = s.t as usize;
    let voter = ic_cdk::api::msg_caller();
    let p = s.pending.get_mut(&req).ok_or("unknown or completed request")?;
    if let Some((ict, ix, _)) = &p.import { if *ict != ct || *ix != x_pub { return Err("does not match the imported register".into()); } }
    let set = p.votes.entry(vote_key(&ct, &x_pub)).or_default();
    set.insert(voter);
    if set.len() < t { return Ok(None); }
    let owner = p.owner;
    s.pending.remove(&req);
    s.registers.insert(req, Register { ct, x_pub, owner });
    Ok(Some(req))
}

/// Owner: ask the subnet for a fresh register (generated inside the subnet). Returns the request id,
/// which becomes the register id once t nodes post the same dealt register.
#[ic_cdk::update]
fn request_seal() -> u64 {
    ST.with(|s| {
        let mut s = s.borrow_mut();
        let id = s.next; s.next += 1;
        s.pending.insert(id, Pending { owner: ic_cdk::api::msg_caller(), import: None, votes: BTreeMap::new() });
        id
    })
}

/// Node: post the register dealt for seal request `req`.
#[ic_cdk::update]
fn seal(req: u64, ct: Vec<u8>, x_pub: Vec<u8>) -> Result<Option<u64>, String> {
    ST.with(|s| {
        let mut s = s.borrow_mut();
        caller_is_node(&s)?;
        if s.pending.get(&req).map_or(false, |p| p.import.is_some()) { return Err("request is an import".into()); }
        vote(&mut s, req, ct, x_pub)
    })
}

/// Owner: import an existing key, encrypted on the owner's device, with its consistency proof (opaque
/// bytes, verified by the nodes under the label of THIS caller). Returns the request id.
#[ic_cdk::update]
fn import_register(ct: Vec<u8>, x_pub: Vec<u8>, proof: Vec<u8>) -> Result<u64, String> {
    pt(&x_pub)?;
    ST.with(|s| {
        let mut s = s.borrow_mut();
        let id = s.next; s.next += 1;
        s.pending.insert(id, Pending { owner: ic_cdk::api::msg_caller(), import: Some((ct, x_pub, proof)), votes: BTreeMap::new() });
        Ok(id)
    })
}

/// Public record of a pending import: (owner, ct, X, proof). Nodes verify the proof under the
/// owner's label before approving.
#[ic_cdk::query]
fn get_import(req: u64) -> Option<(Principal, Vec<u8>, Vec<u8>, Vec<u8>)> {
    ST.with(|s| s.borrow().pending.get(&req).and_then(|p| p.import.clone().map(|(c, x, pf)| (p.owner, c, x, pf))))
}

/// Node: approve an import whose proof verified under the owner's label.
#[ic_cdk::update]
fn approve_import(req: u64) -> Result<Option<u64>, String> {
    ST.with(|s| {
        let mut s = s.borrow_mut();
        caller_is_node(&s)?;
        let (ct, x) = match s.pending.get(&req).and_then(|p| p.import.clone()) { Some((c, x, _)) => (c, x), None => return Err("not a pending import".into()) };
        vote(&mut s, req, ct, x)
    })
}

/// Owner: ask for a signature on `msg` with register `reg`. Only the register's owner may ask.
#[ic_cdk::update]
fn request_sign(reg: u64, msg: Vec<u8>) -> Result<u64, String> {
    ST.with(|s| {
        let mut s = s.borrow_mut();
        let r = s.registers.get(&reg).ok_or("unknown register")?;
        if r.owner != ic_cdk::api::msg_caller() { return Err("only the register's owner may request a signature".into()); }
        let id = s.next; s.next += 1;
        s.requests.insert(id, SignRequest { reg, msg, unseal: None, session: None });
        Ok(id)
    })
}

/// Public record of a sign request: (register, message).
#[ic_cdk::query]
fn get_request(id: u64) -> Option<(u64, Vec<u8>)> { ST.with(|s| s.borrow().requests.get(&id).map(|r| (r.reg, r.msg.clone()))) }

#[ic_cdk::query]
fn get_register(id: u64) -> Option<Register> { ST.with(|s| s.borrow().registers.get(&id).cloned()) }

/// Accept the unseal for sign request `request`: checks v·G − M == X for the request's register,
/// derives X_i for every node.
#[ic_cdk::update]
fn submit_unseal(request: u64, v: Vec<u8>, mask_coms: Vec<Vec<u8>>) -> Result<u64, String> {
    ST.with(|s| {
        let mut s = s.borrow_mut();
        caller_is_node(&s)?;
        let rq = s.requests.get(&request).ok_or("unknown sign request")?;
        if rq.unseal.is_some() { return Err("request already unsealed".into()); }
        let reg = rq.reg;
        let r = s.registers.get(&reg).ok_or("unknown register")?;
        let x = pt(&r.x_pub)?;
        let v = sc(&v)?;
        let coms: Vec<EdwardsPoint> = mask_coms.iter().map(|c| pt(c)).collect::<Result<_, _>>()?;
        if coms.len() != s.t as usize { return Err("mask polynomial must have exactly t coefficients".into()); }
        if G * v - coms[0] != x { return Err("integrity check failed: v·G − M ≠ X".into()); }
        let n = s.nodes.len() as u32;
        let vks = (1..=n).map(|i| G * v - eval_commit(&coms, i)).collect();
        let id = s.next; s.next += 1;
        s.unseals.insert(id, Unsealed { reg, x, vks });
        s.requests.get_mut(&request).unwrap().unseal = Some(id);
        Ok(id)
    })
}

/// Open the signing session for the owner's sign request on a presignature (R0, K_1..K_n), which must
/// interpolate to R0 with degree < t and must never have started a session before. The message is the
/// one the owner requested. The transcript (A, session id, msg) is fixed
/// first; only then is the random tape drawn, so δ and R' = R0 + δ·G are unknown when the message is
/// chosen. Returns the beacon, δ, R' and the RFC 8032 challenge c = H(R' ‖ A ‖ msg).
#[ic_cdk::update]
async fn start_sign(request: u64, r: Vec<u8>, kvks: Vec<Vec<u8>>) -> Result<SignSession, String> {
    // ---- 1. validate, reserve the presignature, fix the transcript (before any randomness) ----
    let (id, r0, kv, a, unseal, msg) = ST.with(|s| -> Result<_, String> {
        let mut s = s.borrow_mut();
        caller_is_node(&s)?;
        let rq = s.requests.get(&request).ok_or("unknown sign request")?;
        if rq.session.is_some() { return Err("request already has a signing session".into()); }
        let unseal = rq.unseal.ok_or("request not unsealed yet")?;
        let msg = rq.msg.clone();
        let (t, n) = (s.t, s.nodes.len() as u32);
        let a = s.unseals.get(&unseal).ok_or("unknown unseal")?.x;
        let r0 = pt(&r)?;
        let kv: Vec<EdwardsPoint> = kvks.iter().map(|c| pt(c)).collect::<Result<_, _>>()?;
        if kv.len() != n as usize { return Err("need one nonce commitment per node".into()); }
        // degree < t: the first t commitments determine R0 and every other K_j
        let base: Vec<u32> = (1..=t).collect();
        let at = |x: Scalar| -> EdwardsPoint {
            base.iter().fold(EdwardsPoint::default(), |acc, &i| {
                let (mut num, mut den) = (Scalar::ONE, Scalar::ONE);
                for &j in &base { if j != i { num *= x - Scalar::from(j as u64); den *= Scalar::from(i as u64) - Scalar::from(j as u64); } }
                acc + kv[(i - 1) as usize] * (num * den.invert())
            })
        };
        if at(Scalar::ZERO) != r0 { return Err("nonce commitments do not interpolate to R".into()); }
        for j in t + 1..=n { if at(Scalar::from(j as u64)) != kv[(j - 1) as usize] { return Err(format!("nonce commitment K_{j} off the polynomial")); } }
        if !s.used_presigs.insert(r0.compress().to_bytes()) { return Err("presignature already used".into()); }
        let id = s.next; s.next += 1;
        s.requests.get_mut(&request).unwrap().session = Some(id);
        Ok((id, r0, kv, a, unseal, msg))
    })?;
    // ---- 2. public randomness drawn AFTER the transcript is fixed (threshold-BLS random tape) ----
    let beacon: Vec<u8> = ic_cdk::management_canister::raw_rand().await.map_err(|e| format!("raw_rand failed: {e:?}"))?;
    // ---- 3. re-randomize the presignature and compute the challenge ----
    let delta = rerandomizer(&beacon, &r0, &sign_transcript(&a, id, &msg));
    let dg = G * delta;
    let r1 = r0 + dg;
    let kv1: Vec<EdwardsPoint> = kv.iter().map(|k| k + dg).collect();
    let mut h = Sha512::new();
    h.update(r1.compress().as_bytes()); h.update(a.compress().as_bytes()); h.update(&msg);
    let c = Scalar::from_bytes_mod_order_wide(&h.finalize().into());
    ST.with(|s| s.borrow_mut().sessions.insert(id, Session { unseal, r: r1, kvks: kv1, c, msg, beacon: beacon.clone(), delta, done: false }));
    Ok(SignSession { id, beacon, delta: delta.to_bytes().to_vec(), r: r1.compress().to_bytes().to_vec(), c: c.to_bytes().to_vec() })
}

/// Submit node shares s_i = (k_i + δ) + c·x_i; every share is checked on-chain against the
/// re-randomized K'_i; t good shares are combined and the final Ed25519 equation s·G == R' + c·A is
/// verified before the signature (R', s) is returned. One use per session.
#[ic_cdk::update]
fn submit_shares(session: u64, shares: Vec<(u32, Vec<u8>)>) -> Result<SignResult, String> {
    ST.with(|s| {
        let mut s = s.borrow_mut();
        caller_is_node(&s)?;
        let t = s.t;
        let (uid, r, c, done) = { let ss = s.sessions.get(&session).ok_or("unknown session")?; (ss.unseal, ss.r, ss.c, ss.done) };
        if done { return Err("session already used (one-use nonce)".into()); }
        let (good, blamed, checked, a) = {
            let ss = &s.sessions[&session];
            let u = &s.unseals[&uid];
            let (mut good, mut blamed, mut checked) = (Vec::new(), Vec::new(), 0u32);
            for (i, sb) in &shares {
                if *i == 0 || *i as usize > u.vks.len() { blamed.push(*i); continue; }
                let si = match sc(sb) { Ok(v) => v, Err(_) => { blamed.push(*i); continue; } };
                checked += 1;
                if G * si == ss.kvks[(*i - 1) as usize] + u.vks[(*i - 1) as usize] * c { good.push((*i, si)); } else { blamed.push(*i); }
            }
            (good, blamed, checked, u.x)
        };
        if good.len() < t as usize { return Err(format!("only {} valid shares, need {t}; blamed {:?}", good.len(), blamed)); }
        let set: Vec<u32> = good.iter().take(t as usize).map(|(i, _)| *i).collect();
        let sig_s = good.iter().take(t as usize).fold(Scalar::ZERO, |acc, (i, si)| acc + lagrange0(*i, &set) * si);
        if G * sig_s != r + a * c { return Err("combined signature failed verification".into()); }
        s.sessions.get_mut(&session).unwrap().done = true;
        let mut sig = r.compress().to_bytes().to_vec();
        sig.extend_from_slice(&sig_s.to_bytes());
        Ok(SignResult { signature: sig, public_key: a.compress().to_bytes().to_vec(), blamed, shares_checked: checked })
    })
}

/// Public record of an accepted unseal: register id and the derived verification shares X_i.
#[ic_cdk::query]
fn get_unseal(id: u64) -> Option<(u64, Vec<Vec<u8>>)> {
    ST.with(|s| s.borrow().unseals.get(&id).map(|u| (u.reg, u.vks.iter().map(|p| p.compress().to_bytes().to_vec()).collect())))
}

/// Public record of a signing session: message, challenge, beacon, δ, and whether it has been used.
#[ic_cdk::query]
fn get_session(id: u64) -> Option<(Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, bool)> {
    ST.with(|s| s.borrow().sessions.get(&id).map(|ss| (ss.msg.clone(), ss.c.to_bytes().to_vec(), ss.beacon.clone(), ss.delta.to_bytes().to_vec(), ss.done)))
}

#[ic_cdk::query]
fn stats() -> (u32, u32, u64, u64, u64) {
    ST.with(|s| { let s = s.borrow(); (s.nodes.len() as u32, s.t, s.registers.len() as u64, s.unseals.len() as u64, s.sessions.len() as u64) })
}

ic_cdk::export_candid!();
