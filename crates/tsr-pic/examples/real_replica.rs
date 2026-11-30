//! TSR against a REAL DFINITY replica process (ic-starter + replica + canister sandboxes), through the public
//! HTTP interface with 13 signed node identities. Usage: REPLICA_URL=http://127.0.0.1:<port> cargo run --example real_replica
use candid::{decode_args, decode_one, encode_args, CandidType, Deserialize, Principal};
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, edwards::CompressedEdwardsY, Scalar};
use ic_agent::{identity::BasicIdentity, Agent};
use num_bigint::BigUint;
use sha2::{Digest, Sha256, Sha512};
use std::time::Instant;
use tsr_chains::Ed25519;
use tsr_cl::registers::Subnet;
use tsr_cl::robust::Robust;

#[derive(CandidType, Deserialize, Debug)]
struct SignResult { signature: Vec<u8>, public_key: Vec<u8>, blamed: Vec<u32>, shares_checked: u32 }
#[derive(CandidType, Deserialize, Debug)]
struct SignSession { id: u64, beacon: Vec<u8>, delta: Vec<u8>, r: Vec<u8>, c: Vec<u8> }
#[derive(CandidType)]
struct CreateArgs { settings: Option<()>, amount: Option<candid::Nat>, specified_id: Option<Principal>, sender_canister_version: Option<u64> }
#[derive(CandidType, Deserialize)]
struct CidRec { canister_id: Principal }
#[derive(CandidType)]
#[allow(non_camel_case_types)]
enum Mode { install }
#[derive(CandidType)]
struct InstallArgs { mode: Mode, canister_id: Principal, wasm_module: Vec<u8>, arg: Vec<u8>, sender_canister_version: Option<u64> }

fn enc_ct(ct: &(tsr_cl::Form, tsr_cl::Form)) -> Vec<u8> {
    let mut v = Vec::new();
    for x in [&ct.0.a, &ct.0.b, &ct.0.c, &ct.1.a, &ct.1.b, &ct.1.c] { let b = x.to_signed_bytes_be(); v.extend((b.len() as u32).to_be_bytes()); v.extend(b); }
    v
}
fn le32(x: &BigUint) -> Vec<u8> { let mut b = x.to_bytes_le(); b.resize(32, 0); b }

async fn agent(url: &str, tag: &str) -> Agent {
    let key: [u8; 32] = Sha256::digest(tag.as_bytes()).into();
    let a = Agent::builder().with_url(url).with_identity(BasicIdentity::from_signing_key(ed25519_consensus::SigningKey::from(key))).build().unwrap();
    a.fetch_root_key().await.unwrap(); // local replica: its own root key
    a
}

#[tokio::main]
async fn main() {
    let url = std::env::var("REPLICA_URL").expect("REPLICA_URL=http://127.0.0.1:<port> of a running replica");
    let t0 = Instant::now();
    let n = 13u32;
    let nodes: Vec<Agent> = { let mut v = Vec::new(); for i in 1..=n { v.push(agent(&url, &format!("tsr-node-{i}")).await); } v };
    let ids: Vec<Principal> = nodes.iter().map(|a| a.get_principal().unwrap()).collect();
    let ctl = agent(&url, "tsr-controller").await;
    let st = ctl.status().await.unwrap();
    println!("[replica] {url}: impl_version {:?}, root key {} bytes", st.impl_version, ctl.read_root_key().len());

    // create + install the TSR canister through the management canister
    let mgmt = Principal::management_canister();
    let eff = Principal::from_text("rwlgt-iiaaa-aaaaa-aaaaa-cai").unwrap();
    let out = ctl.update(&mgmt, "provisional_create_canister_with_cycles").with_effective_canister_id(eff)
        .with_arg(encode_args((CreateArgs { settings: None, amount: Some(candid::Nat::from(100_000_000_000_000u128)), specified_id: None, sender_canister_version: None },)).unwrap())
        .call_and_wait().await.unwrap();
    let cid = decode_one::<CidRec>(&out).unwrap().canister_id;
    let wasm = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../tsr-canister/target/wasm32-unknown-unknown/release/tsr_canister.wasm")).unwrap();
    let subnet = Subnet::<Ed25519>::new(n, b"tsr-on-real-replica");
    let robust = Robust::new(&subnet);
    ctl.update(&mgmt, "install_code").with_effective_canister_id(cid)
        .with_arg(encode_args((InstallArgs { mode: Mode::install, canister_id: cid, wasm_module: wasm, arg: encode_args((ids.clone(), subnet.t)).unwrap(), sender_canister_version: None },)).unwrap())
        .call_and_wait().await.unwrap();
    println!("[replica] TSR canister {cid} installed; {n} node identities; t = {}", subnet.t);

    macro_rules! upd { ($a:expr, $m:expr, $arg:expr) => { $a.update(&cid, $m).with_arg($arg).call_and_wait().await.unwrap() } }

    let reg = subnet.seal();
    let x_pub = reg.x_pub.compress().to_bytes().to_vec();
    // the controller identity acts as the register's OWNER
    let rid = decode_one::<u64>(&upd!(ctl, "request_seal", encode_args(()).unwrap())).unwrap();
    let outsider = decode_one::<Result<Option<u64>, String>>(&upd!(ctl, "seal", encode_args((rid, enc_ct(&reg.ct), x_pub.clone())).unwrap())).unwrap();
    assert!(outsider.is_err());
    let mut active = None;
    for k in 0..subnet.t as usize {
        active = decode_one::<Result<Option<u64>, String>>(&upd!(nodes[k], "seal", encode_args((rid, enc_ct(&reg.ct), x_pub.clone())).unwrap())).unwrap().unwrap();
    }
    assert_eq!(active, Some(rid));
    println!("[seal] register {rid} for the owner active after t matching node posts; non-node caller REFUSED");

    let msg = b"TSR on a real DFINITY replica process".to_vec();
    let req = decode_one::<Result<u64, String>>(&upd!(ctl, "request_sign", encode_args((rid, msg.clone())).unwrap())).unwrap().unwrap();
    let not_owner = decode_one::<Result<u64, String>>(&upd!(nodes[0], "request_sign", encode_args((rid, msg.clone())).unwrap())).unwrap();
    assert!(not_owner.is_err(), "only the owner may request a signature");
    let u = robust.unseal(&reg, &[3, 7]).unwrap();
    let coms: Vec<Vec<u8>> = u.mask_coms.iter().map(|p| p.compress().to_bytes().to_vec()).collect();
    let bad = decode_one::<Result<u64, String>>(&upd!(nodes[1], "submit_unseal", encode_args((req, le32(&((&u.v + 1u32) % tsr_chains::ell())), coms.clone())).unwrap())).unwrap();
    assert!(bad.unwrap_err().contains("integrity check failed"));
    let _uid = decode_one::<Result<u64, String>>(&upd!(nodes[1], "submit_unseal", encode_args((req, le32(&u.v), coms)).unwrap())).unwrap().unwrap();
    println!("[unseal] canister: wrong v REJECTED by v·G − M == X; correct v accepted (blamed off-chain {:?})", u.blamed);

    let presig = robust.deal_presig();
    let kv: Vec<Vec<u8>> = presig.vks.iter().map(|p| p.compress().to_bytes().to_vec()).collect();
    let ss = decode_one::<Result<SignSession, String>>(&upd!(nodes[2], "start_sign", encode_args((req, presig.r.compress().to_bytes().to_vec(), kv)).unwrap())).unwrap().unwrap();
    let (sid, c) = (ss.id, ss.c.clone());
    let a_bytes = reg.x_pub.compress().to_bytes().to_vec();
    let nonce = robust.bind(presig, &[a_bytes, sid.to_le_bytes().to_vec(), msg.clone()].concat(), &ss.beacon).unwrap();
    assert_eq!(le32(&nonce.delta), ss.delta, "nodes and canister must derive the same δ");
    assert_eq!(nonce.r.compress().to_bytes().to_vec(), ss.r);
    println!("[sign] raw_rand beacon drawn after the transcript; δ and R' = R0 + δ·G agree between canister and nodes");
    let shares: Vec<(u32, Vec<u8>)> = robust.respond_shares(nonce, &BigUint::from_bytes_le(&c), &u, &[4, 9]).unwrap().into_iter().map(|(i, s)| (i, le32(&s))).collect();
    let res = decode_one::<Result<SignResult, String>>(&upd!(nodes[3], "submit_shares", encode_args((sid, shares.clone())).unwrap())).unwrap().unwrap();
    assert_eq!(res.blamed, vec![4, 9]);
    let a = CompressedEdwardsY(res.public_key.clone().try_into().unwrap()).decompress().unwrap();
    let r = CompressedEdwardsY(res.signature[..32].try_into().unwrap()).decompress().unwrap();
    let s = Scalar::from_canonical_bytes(res.signature[32..].try_into().unwrap()).unwrap();
    let mut h = Sha512::new(); h.update(&res.signature[..32]); h.update(&res.public_key); h.update(&msg);
    assert_eq!(G * s, r + a * Scalar::from_bytes_mod_order_wide(&h.finalize().into()));
    println!("[sign] canister checked {} shares, blamed {:?}; Ed25519 signature verified outside: s·B == R + H(R‖A‖M)·A  PASSED", res.shares_checked, res.blamed);
    let again = decode_one::<Result<SignResult, String>>(&upd!(nodes[3], "submit_shares", encode_args((sid, shares)).unwrap())).unwrap();
    assert!(again.unwrap_err().contains("already used"));
    let stats: (u32, u32, u64, u64, u64) = decode_args(&ctl.query(&cid, "stats").with_arg(encode_args(()).unwrap()).call().await.unwrap()).unwrap();
    println!("[replay] REFUSED | canister state: {} nodes, t = {}, {} register, {} unseal, {} session | total {:.1}s", stats.0, stats.1, stats.2, stats.3, stats.4, t0.elapsed().as_secs_f64());
}
