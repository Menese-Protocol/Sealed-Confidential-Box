//! TSR end to end on DFINITY's replica code (PocketIC 13): an NNS subnet + a 13-node application subnet.
//! The TSR coordinator canister runs on the application subnet; 13 node principals run the TSR engine
//! (class-group work off-canister) and post to the canister, which checks every result itself.
use candid::{decode_one, encode_args, CandidType, Deserialize, Principal};
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, edwards::CompressedEdwardsY, Scalar};
use num_bigint::{BigUint, RandBigInt};
use pocket_ic::{PocketIc, PocketIcBuilder};
use sha2::{Digest, Sha512};
use std::time::{Duration, Instant};
use tsr_chains::Ed25519;
use tsr_cl::registers::Subnet;
use tsr_cl::robust::Robust;

#[derive(CandidType, Deserialize, Debug)]
struct SignResult { signature: Vec<u8>, public_key: Vec<u8>, blamed: Vec<u32>, shares_checked: u32 }
#[derive(CandidType, Deserialize, Debug)]
struct RegisterRec { ct: Vec<u8>, x_pub: Vec<u8>, owner: Principal }
#[derive(CandidType, Deserialize, Debug)]
struct SignSession { id: u64, beacon: Vec<u8>, delta: Vec<u8>, r: Vec<u8>, c: Vec<u8> }

/// Own the PocketIC server (pocket-ic 13's shared server has a 10-minute hard TTL).
fn server() -> url::Url {
    use std::os::unix::process::CommandExt;
    let bin = std::env::var("POCKET_IC_BIN").expect("set POCKET_IC_BIN to a pocket-ic-server 13.x binary");
    let port_file = std::env::temp_dir().join(format!("tsr_pocket_ic_{}.port", std::process::id()));
    let _ = std::fs::remove_file(&port_file);
    std::process::Command::new(&bin).arg("--ttl").arg("300").arg("--port-file").arg(&port_file)
        .stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null()).process_group(0)
        .spawn().unwrap_or_else(|e| panic!("start {bin}: {e}"));
    for _ in 0..3000 {
        if let Ok(s) = std::fs::read_to_string(&port_file) {
            if s.contains('\n') { return url::Url::parse(&format!("http://127.0.0.1:{}/", s.trim_end())).unwrap(); }
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    panic!("PocketIC server did not write its port")
}

fn node(i: u32) -> Principal { Principal::self_authenticating(format!("tsr-node-{i}").as_bytes()) }
fn enc_ct(ct: &(tsr_cl::Form, tsr_cl::Form)) -> Vec<u8> {
    let mut v = Vec::new();
    for x in [&ct.0.a, &ct.0.b, &ct.0.c, &ct.1.a, &ct.1.b, &ct.1.c] {
        let b = x.to_signed_bytes_be(); v.extend((b.len() as u32).to_be_bytes()); v.extend(b);
    }
    v
}
/// Deterministic byte encoding of a consistency proof (what the owner posts and the nodes read back).
fn enc_proof(pf: &tsr_cl::consistency::ConsistencyProof<Ed25519>) -> Vec<u8> {
    let mut v = enc_ct(&(pf.t1.clone(), pf.t2.clone()));
    v.extend(pf.t3.compress().to_bytes());
    for x in [&pf.zr, &pf.zm] { let b = x.to_bytes_be(); v.extend((b.len() as u32).to_be_bytes()); v.extend(b); }
    v
}
fn le32(x: &BigUint) -> Vec<u8> { let mut b = x.to_bytes_le(); b.resize(32, 0); b }
fn call<T: for<'a> Deserialize<'a> + CandidType>(pic: &PocketIc, cid: Principal, who: Principal, m: &str, arg: Vec<u8>) -> T {
    decode_one(&pic.update_call(cid, who, m, arg).unwrap_or_else(|e| panic!("{m}: {e:?}"))).unwrap()
}

#[test]
fn tsr_seal_unseal_sign_on_replica() {
    let t0 = Instant::now();
    let pic = PocketIcBuilder::new().with_server_url(server()).with_nns_subnet().with_application_subnet().build();
    let topo = pic.topology();
    let app = topo.get_app_subnets()[0];
    println!("[ic] PocketIC topology: NNS subnet {} + application subnet {}", topo.get_nns().unwrap(), app);

    // ---- the TSR subnet: 13 nodes, t = 5; wrapping key W by the ICP-style masked DKG ----
    let n = 13u32;
    let subnet = Subnet::<Ed25519>::new(n, b"tsr-on-replica");
    let robust = Robust::new(&subnet);
    let nodes: Vec<Principal> = (1..=n).map(node).collect();
    println!("[tsr] {n}-node subnet, t = {}, wrapping key by masked Pedersen DKG ({:.1}s)", subnet.t, t0.elapsed().as_secs_f64());

    // ---- the coordinator canister on the application subnet ----
    let ctl = Principal::self_authenticating(b"tsr-controller");
    // pocket-ic 13's creation helpers provision 0 cycles, which a priced application subnet refuses:
    // make the same provisional management call with a real amount, targeted at the application subnet
    #[derive(CandidType)]
    struct CreateArgs { settings: Option<pocket_ic::CanisterSettings>, amount: Option<candid::Nat>, specified_id: Option<Principal>, sender_canister_version: Option<u64> }
    #[derive(CandidType, Deserialize)]
    struct CidRec { canister_id: Principal }
    let (rec,): (CidRec,) = pocket_ic::call_candid_as(&pic, Principal::management_canister(),
        pocket_ic::common::rest::RawEffectivePrincipal::SubnetId(app.as_slice().to_vec()), ctl,
        "provisional_create_canister_with_cycles",
        (CreateArgs { settings: None, amount: Some(candid::Nat::from(1_000_000_000_000_000u128)), specified_id: None, sender_canister_version: None },))
        .expect("provisional create with cycles");
    let cid = rec.canister_id;
    assert_eq!(pic.get_subnet(cid), Some(app), "canister must be on the application subnet");
    println!("[ic] canister created on the application subnet with {} cycles", pic.cycle_balance(cid));
    let wasm = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../tsr-canister/target/wasm32-unknown-unknown/release/tsr_canister.wasm"))
        .expect("build tsr-canister first (cargo build --release --target wasm32-unknown-unknown)");
    pic.install_canister(cid, wasm, encode_args((nodes.clone(), subnet.t)).unwrap(), Some(ctl));
    println!("[ic] TSR canister {cid} installed on the application subnet");

    // ---- owners: two canisters (principals) that will hold registers ----
    let owner_a = Principal::self_authenticating(b"owner-canister-A");
    let owner_b = Principal::self_authenticating(b"owner-canister-B");

    // ---- seal: owner A asks for a fresh register; it becomes active when t nodes post the same one ----
    let reg = subnet.seal();
    let x_pub = reg.x_pub.compress().to_bytes().to_vec();
    let rid: u64 = call(&pic, cid, owner_a, "request_seal", encode_args(()).unwrap());
    let outsider: Result<Option<u64>, String> = call(&pic, cid, Principal::self_authenticating(b"not-a-node"), "seal", encode_args((rid, enc_ct(&reg.ct), x_pub.clone())).unwrap());
    assert!(outsider.is_err(), "a non-node caller must be refused");
    for k in 0..subnet.t as usize {
        let r: Result<Option<u64>, String> = call(&pic, cid, nodes[k], "seal", encode_args((rid, enc_ct(&reg.ct), x_pub.clone())).unwrap());
        assert_eq!(r.unwrap(), if k + 1 < subnet.t as usize { None } else { Some(rid) }, "active exactly at t matching node posts");
    }
    println!("[seal] register {rid} for owner A active after {} matching node posts ({} bytes of CL ciphertext); non-node caller REFUSED", subnet.t, enc_ct(&reg.ct).len());

    // ---- import: owner B brings an EXISTING key, encrypted on its device, bound to B's principal ----
    let x_b = rand::thread_rng().gen_biguint_below(&tsr_chains::ell());
    let (reg_b, pf_b) = subnet.import_request(&x_b, owner_b.as_slice());
    let xb_pub = reg_b.x_pub.compress().to_bytes().to_vec();
    let imp: Result<u64, String> = call(&pic, cid, owner_b, "import_register", encode_args((enc_ct(&reg_b.ct), xb_pub.clone(), enc_proof(&pf_b))).unwrap());
    let imp = imp.unwrap();
    // nodes: read the pending import, check the proof bytes, verify under the label of the principal that imported it
    let node_verifies = |req: u64, pf: &tsr_cl::consistency::ConsistencyProof<Ed25519>, reg: &tsr_cl::registers::Register<Ed25519>| -> bool {
        let rec: Option<(Principal, Vec<u8>, Vec<u8>, Vec<u8>)> = decode_one(&pic.query_call(cid, nodes[0], "get_import", encode_args((req,)).unwrap()).unwrap()).unwrap();
        let (owner, ct, xp, pfb) = rec.unwrap();
        ct == enc_ct(&reg.ct) && xp == reg.x_pub.compress().to_bytes().to_vec() && pfb == enc_proof(pf)
            && subnet.accept_import(reg.clone(), owner.as_slice(), pf).is_some()
    };
    assert!(node_verifies(imp, &pf_b, &reg_b));
    for k in 0..subnet.t as usize { let _: Result<Option<u64>, String> = call(&pic, cid, nodes[k], "approve_import", encode_args((imp,)).unwrap()); }
    let got: Option<RegisterRec> = decode_one(&pic.query_call(cid, ctl, "get_register", encode_args((imp,)).unwrap()).unwrap()).unwrap();
    let got = got.expect("import active");
    assert_eq!((got.owner, got.x_pub), (owner_b, xb_pub.clone()), "imported register owned by B");
    // owner A copies B's ciphertext and proof into its own import: the nodes' check fails under A's label
    let copy: Result<u64, String> = call(&pic, cid, owner_a, "import_register", encode_args((enc_ct(&reg_b.ct), xb_pub.clone(), enc_proof(&pf_b))).unwrap());
    let copy = copy.unwrap();
    assert!(!node_verifies(copy, &pf_b, &reg_b), "a copied import must fail verification under the copier's label");
    let reg_copy: Option<RegisterRec> = decode_one(&pic.query_call(cid, ctl, "get_register", encode_args((copy,)).unwrap()).unwrap()).unwrap();
    assert!(reg_copy.is_none(), "no node approves it, so it never becomes a register");
    println!("[import] B's existing key imported (proof checked under B's principal; active after {} approvals); A's copy of it REFUSED", subnet.t);

    // ---- signing is requested by the OWNER only ----
    let msg = b"TSR on DFINITY replica code: 2026-11-30".to_vec();
    let not_owner: Result<u64, String> = call(&pic, cid, owner_b, "request_sign", encode_args((rid, msg.clone())).unwrap());
    assert!(not_owner.unwrap_err().contains("only the register's owner"));
    let req: Result<u64, String> = call(&pic, cid, owner_a, "request_sign", encode_args((rid, msg.clone())).unwrap());
    let req = req.unwrap();
    println!("[policy] sign request by a non-owner REFUSED; owner A's request {req} accepted");

    // ---- unseal (optimistic; 2 nodes publish wrong partials) ----
    let u = robust.unseal(&reg, &[3, 7]).unwrap();
    let coms: Vec<Vec<u8>> = u.mask_coms.iter().map(|p| p.compress().to_bytes().to_vec()).collect();
    let bad_v = le32(&((&u.v + 1u32) % tsr_chains::ell()));
    let rej: Result<u64, String> = call(&pic, cid, nodes[1], "submit_unseal", encode_args((req, bad_v, coms.clone())).unwrap());
    assert!(rej.unwrap_err().contains("integrity check failed"));
    let uid: Result<u64, String> = call(&pic, cid, nodes[1], "submit_unseal", encode_args((req, le32(&u.v), coms)).unwrap());
    let _uid = uid.unwrap();
    println!("[unseal] canister checked v·G − M == X itself: wrong v REJECTED, correct v accepted (optimistic {}, proofs {} / blamed {:?})",
        u.optimistic, u.proofs_checked, u.blamed);

    // ---- sign: canister computes the challenge, checks every share, verifies the signature ----
    let presig = robust.deal_presig(); // dealt in advance: R0 and K_i are public
    let r_bytes = presig.r.compress().to_bytes().to_vec();
    let kv: Vec<Vec<u8>> = presig.vks.iter().map(|p| p.compress().to_bytes().to_vec()).collect();
    let ss: SignSession = { let r: Result<SignSession, String> = call(&pic, cid, nodes[2], "start_sign", encode_args((req, r_bytes.clone(), kv.clone())).unwrap()); r.unwrap() };
    let (sid, c) = (ss.id, ss.c.clone());
    // the nodes bind the presignature to the same transcript with the canister's random-tape beacon
    let transcript = [x_pub.clone(), sid.to_le_bytes().to_vec(), msg.clone()].concat();
    let nonce = robust.bind(presig, &transcript, &ss.beacon).unwrap();
    assert_eq!(le32(&nonce.delta), ss.delta, "nodes and canister must derive the same δ");
    assert_eq!(nonce.r.compress().to_bytes().to_vec(), ss.r, "nodes and canister must derive the same R' = R0 + δ·G");
    assert_ne!(ss.r, r_bytes, "R' must differ from the presignature R0");
    println!("[sign] transcript fixed, then raw_rand beacon {}…; δ and R' = R0 + δ·G agree between canister and nodes", ss.beacon[..6].iter().map(|b| format!("{b:02x}")).collect::<String>());
    // the same presignature can never start a second session (one use, even for another message)
    let req2: Result<u64, String> = call(&pic, cid, owner_a, "request_sign", encode_args((rid, b"another message".to_vec())).unwrap());
    let req2 = req2.unwrap();
    let u2 = robust.unseal(&reg, &[]).unwrap();
    let _: Result<u64, String> = call(&pic, cid, nodes[1], "submit_unseal", encode_args((req2, le32(&u2.v), u2.mask_coms.iter().map(|p| p.compress().to_bytes().to_vec()).collect::<Vec<_>>())).unwrap());
    let reuse: Result<SignSession, String> = call(&pic, cid, nodes[5], "start_sign", encode_args((req2, r_bytes, kv)).unwrap());
    assert!(reuse.unwrap_err().contains("presignature already used"));
    println!("[sign] the same presignature for the owner's second request REFUSED by the canister");
    let shares = robust.respond_shares(nonce, &BigUint::from_bytes_le(&c), &u, &[4, 9]).unwrap();
    let shares_b: Vec<(u32, Vec<u8>)> = shares.iter().map(|(i, s)| (*i, le32(s))).collect();
    let res: Result<SignResult, String> = call(&pic, cid, nodes[3], "submit_shares", encode_args((sid, shares_b.clone())).unwrap());
    let res = res.unwrap();
    assert_eq!(res.blamed, vec![4, 9], "exactly the faulty nodes must be blamed on-chain");
    println!("[sign] canister checked {} shares on-chain, blamed {:?}, combined and verified the signature", res.shares_checked, res.blamed);

    // independent RFC 8032 check of the returned signature, outside the canister
    let a = CompressedEdwardsY(res.public_key.clone().try_into().unwrap()).decompress().unwrap();
    let r = CompressedEdwardsY(res.signature[..32].try_into().unwrap()).decompress().unwrap();
    let s = Scalar::from_canonical_bytes(res.signature[32..].try_into().unwrap()).unwrap();
    let mut h = Sha512::new(); h.update(&res.signature[..32]); h.update(&res.public_key); h.update(&msg);
    let k = Scalar::from_bytes_mod_order_wide(&h.finalize().into());
    assert_eq!(G * s, r + a * k, "RFC 8032: s·B == R + H(R‖A‖M)·A");
    assert_eq!(res.public_key, x_pub);
    assert_eq!(res.signature[..32].to_vec(), ss.r, "the signature's R is the re-randomized R'");
    let vk = ed25519_consensus::VerificationKey::try_from(<[u8; 32]>::try_from(res.public_key.as_slice()).unwrap()).unwrap();
    vk.verify(&ed25519_consensus::Signature::from(<[u8; 64]>::try_from(res.signature.as_slice()).unwrap()), &msg).expect("ed25519-consensus verify");
    println!("[verify] Ed25519 signature checked outside the canister: RFC 8032 equation and ed25519-consensus  PASSED");

    // one-use nonce enforced by the canister
    let again: Result<SignResult, String> = call(&pic, cid, nodes[3], "submit_shares", encode_args((sid, shares_b)).unwrap());
    assert!(again.unwrap_err().contains("already used"));
    println!("[replay] second use of the signing session REFUSED by the canister");
    let st: (u32, u32, u64, u64, u64) = candid::decode_args(&pic.query_call(cid, ctl, "stats", encode_args(()).unwrap()).unwrap()).unwrap();
    println!("[state] canister: {} nodes, t = {}, {} register(s), {} unseal(s), {} session(s)  | total {:.1}s", st.0, st.1, st.2, st.3, st.4, t0.elapsed().as_secs_f64());
}
