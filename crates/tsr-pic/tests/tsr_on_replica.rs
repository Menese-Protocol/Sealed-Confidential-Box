//! TSR end to end on DFINITY's replica code (PocketIC 13): an NNS subnet + a 13-node application subnet.
//! The TSR coordinator canister runs on the application subnet; 13 node principals run the TSR engine
//! (class-group work off-canister) and post to the canister, which checks every result itself.
use candid::{decode_one, encode_args, CandidType, Deserialize, Principal};
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, edwards::CompressedEdwardsY, Scalar};
use num_bigint::BigUint;
use pocket_ic::{PocketIc, PocketIcBuilder};
use sha2::{Digest, Sha512};
use std::time::{Duration, Instant};
use tsr_chains::Ed25519;
use tsr_cl::registers::Subnet;
use tsr_cl::robust::Robust;

#[derive(CandidType, Deserialize, Debug)]
struct SignResult { signature: Vec<u8>, public_key: Vec<u8>, blamed: Vec<u32>, shares_checked: u32 }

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

    // ---- seal: the register lives in canister state as Enc_W(x) + X ----
    let reg = subnet.seal();
    let x_pub = reg.x_pub.compress().to_bytes().to_vec();
    let rid: Result<u64, String> = call(&pic, cid, nodes[0], "seal", encode_args((enc_ct(&reg.ct), x_pub.clone())).unwrap());
    let rid = rid.unwrap();
    let outsider: Result<u64, String> = call(&pic, cid, Principal::self_authenticating(b"not-a-node"), "seal", encode_args((enc_ct(&reg.ct), x_pub.clone())).unwrap());
    assert!(outsider.is_err(), "a non-node caller must be refused");
    println!("[seal] register {rid} stored in canister state ({} bytes of CL ciphertext); non-node caller REFUSED", enc_ct(&reg.ct).len());

    // ---- unseal (optimistic; 2 nodes publish wrong partials) ----
    let u = robust.unseal(&reg, &[3, 7]).unwrap();
    let coms: Vec<Vec<u8>> = u.mask_coms.iter().map(|p| p.compress().to_bytes().to_vec()).collect();
    let bad_v = le32(&((&u.v + 1u32) % tsr_chains::ell()));
    let rej: Result<u64, String> = call(&pic, cid, nodes[1], "submit_unseal", encode_args((rid, bad_v, coms.clone())).unwrap());
    assert!(rej.unwrap_err().contains("integrity check failed"));
    let uid: Result<u64, String> = call(&pic, cid, nodes[1], "submit_unseal", encode_args((rid, le32(&u.v), coms)).unwrap());
    let uid = uid.unwrap();
    println!("[unseal] canister checked v·G − M == X itself: wrong v REJECTED, correct v accepted (optimistic {}, proofs {} / blamed {:?})",
        u.optimistic, u.proofs_checked, u.blamed);

    // ---- sign: canister computes the challenge, checks every share, verifies the signature ----
    let msg = b"TSR on DFINITY replica code: 2026-11-30".to_vec();
    let nonce = robust.deal_nonce();
    let r_bytes = nonce.r.compress().to_bytes().to_vec();
    let kv: Vec<Vec<u8>> = nonce.vks.iter().map(|p| p.compress().to_bytes().to_vec()).collect();
    let (sid, c): (u64, Vec<u8>) = { let r: Result<(u64, Vec<u8>), String> = call(&pic, cid, nodes[2], "start_sign", encode_args((uid, r_bytes, kv, msg.clone())).unwrap()); r.unwrap() };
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
    println!("[verify] Ed25519 signature checked outside the canister: s·B == R + H(R‖A‖M)·A  PASSED");

    // one-use nonce enforced by the canister
    let again: Result<SignResult, String> = call(&pic, cid, nodes[3], "submit_shares", encode_args((sid, shares_b)).unwrap());
    assert!(again.unwrap_err().contains("already used"));
    println!("[replay] second use of the signing session REFUSED by the canister");
    let st: (u32, u32, u64, u64, u64) = candid::decode_args(&pic.query_call(cid, ctl, "stats", encode_args(()).unwrap()).unwrap()).unwrap();
    println!("[state] canister: {} nodes, t = {}, {} register(s), {} unseal(s), {} session(s)  | total {:.1}s", st.0, st.1, st.2, st.3, st.4, t0.elapsed().as_secs_f64());
}
