//! TSR coordinator canister (Ed25519 registers).
//!
//! The canister never trusts the nodes. It:
//!  * stores sealed registers: the CL ciphertext Enc_W(x) (opaque bytes) and X = x·G;
//!  * accepts an unseal only if v·G − M == X (Lean `integrity_check_sound`, T4), and derives every node's
//!    verification share X_i = v·G − Σ_k M_k·i^k itself from the mask commitments;
//!  * for a signature: checks the nonce commitments lie on one degree-< t polynomial, computes the
//!    RFC 8032 challenge itself, checks EVERY share s_i·G == K_i + c·X_i, blames bad nodes, combines t
//!    good shares and verifies the final Ed25519 equation before returning the signature;
//!  * enforces one use per nonce session.
use candid::{CandidType, Deserialize, Principal};
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, edwards::CompressedEdwardsY, EdwardsPoint, Scalar};
use sha2::{Digest, Sha512};
use std::cell::RefCell;
use std::collections::BTreeMap;

#[derive(CandidType, Deserialize, Clone)]
pub struct Register { pub ct: Vec<u8>, pub x_pub: Vec<u8> }

#[derive(CandidType, Deserialize, Clone)]
pub struct SignResult { pub signature: Vec<u8>, pub public_key: Vec<u8>, pub blamed: Vec<u32>, pub shares_checked: u32 }

struct Unsealed { reg: u64, x: EdwardsPoint, vks: Vec<EdwardsPoint> }
struct Session { unseal: u64, r: EdwardsPoint, kvks: Vec<EdwardsPoint>, c: Scalar, msg: Vec<u8>, done: bool }

#[derive(Default)]
struct State {
    nodes: Vec<Principal>,
    t: u32,
    registers: BTreeMap<u64, Register>,
    unseals: BTreeMap<u64, Unsealed>,
    sessions: BTreeMap<u64, Session>,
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

/// Store a sealed register (posted by a node after the seal dealing). Returns its id.
#[ic_cdk::update]
fn seal(ct: Vec<u8>, x_pub: Vec<u8>) -> Result<u64, String> {
    pt(&x_pub)?;
    ST.with(|s| {
        let mut s = s.borrow_mut();
        caller_is_node(&s)?;
        let id = s.next; s.next += 1;
        s.registers.insert(id, Register { ct, x_pub });
        Ok(id)
    })
}

#[ic_cdk::query]
fn get_register(id: u64) -> Option<Register> { ST.with(|s| s.borrow().registers.get(&id).cloned()) }

/// Accept an unseal of register `reg`: checks v·G − M == X, derives X_i for every node.
#[ic_cdk::update]
fn submit_unseal(reg: u64, v: Vec<u8>, mask_coms: Vec<Vec<u8>>) -> Result<u64, String> {
    ST.with(|s| {
        let mut s = s.borrow_mut();
        caller_is_node(&s)?;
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
        Ok(id)
    })
}

/// Open a signing session: nonce commitments K_1..K_n (must interpolate to R with degree < t);
/// the canister computes the RFC 8032 challenge c = H(R ‖ A ‖ msg) with A = X.
#[ic_cdk::update]
fn start_sign(unseal: u64, r: Vec<u8>, kvks: Vec<Vec<u8>>, msg: Vec<u8>) -> Result<(u64, Vec<u8>), String> {
    ST.with(|s| {
        let mut s = s.borrow_mut();
        caller_is_node(&s)?;
        let (t, n) = (s.t, s.nodes.len() as u32);
        let u = s.unseals.get(&unseal).ok_or("unknown unseal")?;
        let r = pt(&r)?;
        let kv: Vec<EdwardsPoint> = kvks.iter().map(|c| pt(c)).collect::<Result<_, _>>()?;
        if kv.len() != n as usize { return Err("need one nonce commitment per node".into()); }
        // degree < t: the first t commitments determine R and every other K_j
        let base: Vec<u32> = (1..=t).collect();
        let at = |x: Scalar| -> EdwardsPoint {
            base.iter().fold(EdwardsPoint::default(), |acc, &i| {
                let (mut num, mut den) = (Scalar::ONE, Scalar::ONE);
                for &j in &base { if j != i { num *= x - Scalar::from(j as u64); den *= Scalar::from(i as u64) - Scalar::from(j as u64); } }
                acc + kv[(i - 1) as usize] * (num * den.invert())
            })
        };
        if at(Scalar::ZERO) != r { return Err("nonce commitments do not interpolate to R".into()); }
        for j in t + 1..=n { if at(Scalar::from(j as u64)) != kv[(j - 1) as usize] { return Err(format!("nonce commitment K_{j} off the polynomial")); } }
        let a = u.x;
        let mut h = Sha512::new();
        h.update(r.compress().as_bytes()); h.update(a.compress().as_bytes()); h.update(&msg);
        let c = Scalar::from_bytes_mod_order_wide(&h.finalize().into());
        let id = s.next; s.next += 1;
        s.sessions.insert(id, Session { unseal, r, kvks: kv, c, msg, done: false });
        Ok((id, c.to_bytes().to_vec()))
    })
}

/// Submit node shares; every share is checked on-chain; t good shares are combined and the final
/// Ed25519 equation s·G == R + c·A is verified before the signature is returned. One use per session.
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

/// Public record of a signing session: message, challenge, and whether it has been used.
#[ic_cdk::query]
fn get_session(id: u64) -> Option<(Vec<u8>, Vec<u8>, bool)> {
    ST.with(|s| s.borrow().sessions.get(&id).map(|ss| (ss.msg.clone(), ss.c.to_bytes().to_vec(), ss.done)))
}

#[ic_cdk::query]
fn stats() -> (u32, u32, u64, u64, u64) {
    ST.with(|s| { let s = s.borrow(); (s.nodes.len() as u32, s.t, s.registers.len() as u64, s.unseals.len() as u64, s.sessions.len() as u64) })
}

ic_cdk::export_candid!();
