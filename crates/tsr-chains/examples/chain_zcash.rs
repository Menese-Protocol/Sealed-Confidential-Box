//! Chain demo 3: Zcash Orchard spend authorization (RedPallas, re-randomized), 2-of-2 =
//! user device share + sealed register. Oracle: the Zcash Foundation's `reddsa` crate
//! (`VerificationKey::<orchard::SpendAuth>::randomize` + `verify`), unmodified.
//! (The Halo2 proof needs only the full viewing key and is built by the user's device;
//!  only the spend-auth key `ask` is split.)
use num_bigint::{BigUint, RandBigInt};
use pasta_curves::group::ff::{FromUniformBytes, PrimeField};
use pasta_curves::group::GroupEncoding;
use pasta_curves::pallas;
use rand::Rng;
use reddsa::{orchard::SpendAuth, Signature, SigningKey, VerificationKey};
use tsr_cl::registers::*;

fn r_order() -> BigUint { BigUint::parse_bytes(b"40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001", 16).unwrap() }
fn ps(k: &BigUint) -> pallas::Scalar {
    let mut b = [0u8; 32];
    let v = (k % r_order()).to_bytes_le();
    b[..v.len()].copy_from_slice(&v);
    pallas::Scalar::from_repr(b).unwrap()
}
fn pb(s: &pallas::Scalar) -> BigUint { BigUint::from_bytes_le(&s.to_repr()) }
/// Orchard spend-auth basepoint, taken from reddsa itself (vk of the scalar 1).
fn basepoint() -> pallas::Point {
    let mut one = [0u8; 32]; one[0] = 1;
    let sk = SigningKey::<SpendAuth>::try_from(one).unwrap();
    let vk_bytes: [u8; 32] = VerificationKey::from(&sk).into();
    pallas::Point::from_bytes(&vk_bytes).unwrap()
}
struct Pallas;
impl Curve for Pallas {
    type P = pallas::Point;
    fn q() -> BigUint { r_order() }
    fn g_mul(k: &BigUint) -> pallas::Point { basepoint() * ps(k) }
    fn mul(p: &pallas::Point, k: &BigUint) -> pallas::Point { *p * ps(k) }
    fn add(a: &pallas::Point, b: &pallas::Point) -> pallas::Point { *a + *b }
    fn neg(a: &pallas::Point) -> pallas::Point { -*a }
    fn identity() -> pallas::Point { pallas::Point::identity() }
    fn enc(p: &pallas::Point) -> Vec<u8> { p.to_bytes().to_vec() }
}
use pasta_curves::group::Group;
fn hstar(parts: &[&[u8]]) -> pallas::Scalar {
    let mut st = blake2b_simd::Params::new().hash_length(64).personal(b"Zcash_RedPallasH").to_state();
    for p in parts { st.update(p); }
    pallas::Scalar::from_uniform_bytes(st.finalize().as_array())
}

fn main() {
    let q = r_order();
    let subnet = Subnet::<Pallas>::new(13, b"tsr-chain-demo-pallas");
    println!("[zcash] subnet n=13 t=5 up (CL over the Pallas scalar order, ICP-style masked DKG)");
    let b = basepoint();
    // spend authorizing key ask = x_u + x_reg ; ak = ask·B  (the address's spend-auth key)
    let x_u = rand::thread_rng().gen_biguint_below(&q);
    let reg = subnet.seal();
    let ak = b * ps(&x_u) + reg.x_pub;
    let ak_bytes: [u8; 32] = ak.to_bytes();
    let vk_ak = VerificationKey::<SpendAuth>::try_from(ak_bytes).expect("ak is a valid reddsa vk");
    let x_sh = subnet.unseal(&reg);
    let mut ok = 0;
    for _ in 0..5 {
        // per-spend public randomizer α: rk = ak + α·B, rsk = ask + α (user adds α to its part)
        let alpha = pallas::Scalar::from_uniform_bytes(&{ let mut w = [0u8; 64]; rand::thread_rng().fill(&mut w[..]); w });
        let rk = ak + b * alpha;
        let presig = subnet.deal_presig(); // dealt in advance; R0 public
        // the user fixes its nonce point, rk and the sighash BEFORE the beacon is drawn
        let r_u = rand::thread_rng().gen_biguint_below(&q);
        let ru_pt = b * ps(&r_u);
        let msg: [u8; 32] = rand::thread_rng().gen(); // the transaction's sighash
        let transcript = [ru_pt.to_bytes().to_vec(), rk.to_bytes().to_vec(), msg.to_vec()].concat();
        let bound = subnet.bind(presig, &transcript, &draw_beacon());
        let (k_sh, k_pub) = (bound.shares, bound.r);
        let r_pt = ru_pt + k_pub;
        let c = hstar(&[&r_pt.to_bytes(), &rk.to_bytes(), &msg]);
        let cb = pb(&c);
        // S = (r_u + c·(x_u + α)) + Σ λ_i (k_i + c·x_i)
        let s_user = ps(&r_u) + c * (ps(&x_u) + alpha);
        let per_node: Vec<BigUint> = (0..subnet.n as usize).map(|i| (&k_sh[i] + &cb * &x_sh[i]) % &q).collect();
        let s = s_user + ps(&subnet.combine(&per_node));
        let mut sig = [0u8; 64];
        sig[..32].copy_from_slice(&r_pt.to_bytes());
        sig[32..].copy_from_slice(&s.to_repr());
        let sig = Signature::<SpendAuth>::from(sig);
        // ---- ORACLE: reddsa randomize + verify ----
        let vk_rk = vk_ak.randomize(&alpha);
        let rk_bytes: [u8; 32] = vk_rk.clone().into();
        assert_eq!(rk_bytes, rk.to_bytes(), "our rk must equal reddsa's randomize(ak, α)");
        vk_rk.verify(&msg, &sig).expect("reddsa RedPallas verify");
        assert!(vk_ak.verify(&msg, &sig).is_err(), "must NOT verify under the un-randomized key");
        ok += 1;
    }
    println!("[zcash] {ok}/5 Orchard spend-auth signatures (re-randomized RedPallas; ask = user share + sealed register) VERIFIED by reddsa; un-randomized key REJECTED");
    println!("ALL CHECKS PASSED");
}
