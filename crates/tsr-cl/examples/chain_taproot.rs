//! Chain demo 1: Bitcoin Taproot (BIP340/BIP341 key-path spend), 2-of-2 = user share + sealed register.
//! Oracle: k256's independent BIP340 verifier (`schnorr::VerifyingKey::verify_raw`).
use k256::elliptic_curve::group::GroupEncoding;
use k256::elliptic_curve::point::AffineCoordinates;
use k256::elliptic_curve::PrimeField;
use k256::{ProjectivePoint, Scalar};
use num_bigint::{BigUint, RandBigInt};
use sha2::{Digest, Sha256};
use tsr_cl::registers::*;

struct Secp;
fn sc(k: &BigUint) -> Scalar {
    let mut b = [0u8; 32];
    let v = (k % Secp::q()).to_bytes_be();
    b[32 - v.len()..].copy_from_slice(&v);
    Scalar::from_repr(b.into()).unwrap()
}
impl Curve for Secp {
    type P = ProjectivePoint;
    fn q() -> BigUint { BigUint::parse_bytes(b"FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap() }
    fn g_mul(k: &BigUint) -> Self::P { ProjectivePoint::GENERATOR * sc(k) }
    fn mul(p: &Self::P, k: &BigUint) -> Self::P { *p * sc(k) }
    fn add(a: &Self::P, b: &Self::P) -> Self::P { *a + *b }
    fn neg(a: &Self::P) -> Self::P { -*a }
    fn identity() -> Self::P { ProjectivePoint::IDENTITY }
    fn enc(p: &Self::P) -> Vec<u8> { p.to_bytes().to_vec() }
}
fn xonly(p: &ProjectivePoint) -> [u8; 32] { p.to_affine().x().into() }
fn odd_y(p: &ProjectivePoint) -> bool { p.to_affine().y_is_odd().into() }
fn tagged(tag: &str, parts: &[&[u8]]) -> BigUint {
    let th = Sha256::digest(tag.as_bytes());
    let mut h = Sha256::new();
    h.update(th); h.update(th);
    for p in parts { h.update(p); }
    BigUint::from_bytes_be(&h.finalize()) % Secp::q()
}
fn negq(x: &BigUint) -> BigUint { let q = Secp::q(); (&q - (x % &q)) % &q }

fn main() {
    let q = Secp::q();
    let subnet = Subnet::<Secp>::new(13, b"tsr-chain-demo-secp256k1");
    println!("[taproot] subnet n=13 t=5 up (CL over secp256k1 order, ICP-style masked DKG)");
    let mut ok = 0;
    for round in 0..5 {
        // keys: user device share + subnet sealed register
        let x_u = rand::thread_rng().gen_biguint_below(&q);
        let reg = subnet.seal();
        let p = Secp::add(&Secp::g_mul(&x_u), &reg.x_pub);            // internal key P
        let s_p = odd_y(&p);                                         // BIP340: use even-y P
        let p_even = if s_p { Secp::neg(&p) } else { p };
        let tweak = tagged("TapTweak", &[&xonly(&p_even)]);           // BIP341 key-path tweak
        let qk = Secp::add(&p_even, &Secp::g_mul(&tweak));            // output key Q
        let s_q = odd_y(&qk);
        let qk_even = if s_q { Secp::neg(&qk) } else { qk };
        // d = s_Q·(s_P·(x_u + x) + t): user part s_Q(s_P x_u + t), subnet part s_Q s_P x
        let sp = |v: &BigUint| if s_p { negq(v) } else { v.clone() };
        let sq = |v: &BigUint| if s_q { negq(v) } else { v.clone() };
        let user_part = sq(&((sp(&x_u) + &tweak) % &q));
        // unseal the register and sign
        let x_sh = subnet.unseal(&reg);
        let presig = subnet.deal_presig(); // dealt in advance; R0 public
        // the user fixes its nonce point and the message BEFORE the beacon is drawn
        let k_u = rand::thread_rng().gen_biguint_below(&q);
        let r_u = Secp::g_mul(&k_u);
        let msg = Sha256::digest(format!("tsr taproot spend #{round}").as_bytes());
        let transcript = [Secp::enc(&r_u), xonly(&qk_even).to_vec(), msg.to_vec()].concat();
        let bound = subnet.bind(presig, &transcript, &draw_beacon());
        let (k_sh, k_pub) = (bound.shares, bound.r);
        let r = Secp::add(&r_u, &k_pub);
        let s_r = odd_y(&r);
        let sr = |v: &BigUint| if s_r { negq(v) } else { v.clone() };
        let e = tagged("BIP0340/challenge", &[&xonly(&r), &xonly(&qk_even), &msg]);
        let s_user = (sr(&k_u) + &e * &user_part) % &q;
        let per_node: Vec<BigUint> = (0..subnet.n as usize)
            .map(|i| (sr(&k_sh[i]) + &e * sq(&sp(&x_sh[i]))) % &q)
            .collect();
        let s = (s_user + subnet.combine(&per_node)) % &q;
        // ---- ORACLE: k256 BIP340 verify ----
        let mut sig = [0u8; 64];
        sig[..32].copy_from_slice(&xonly(&r));
        let sb = s.to_bytes_be();
        sig[64 - sb.len()..].copy_from_slice(&sb);
        let vk = k256::schnorr::VerifyingKey::from_bytes(&xonly(&qk_even)).unwrap();
        let sigo = k256::schnorr::Signature::try_from(&sig[..]).unwrap();
        vk.verify_raw(&msg, &sigo).expect("BIP340 verify (k256 oracle)");
        ok += 1;
        let _ = qk_even.to_bytes();
    }
    println!("[taproot] {ok}/5 BIP341 key-path spends (user share + sealed register, tweaked, even-y handled) VERIFIED by k256 BIP340");
    println!("ALL CHECKS PASSED");
}
