//! Chain demo 5: ECDSA (secp256k1: Bitcoin legacy/SegWit v0, Ethereum/EVM, XRP, Litecoin),
//! 2-of-2 = user device share + sealed register.
//!   subnet presignature R0 = k·G (public in advance), re-randomized after the message is fixed:
//!     k' = k + δ, R = R0 + δ·G (Groth–Shoup 2022 §8); shares of k'^{-1} via v = k'·a opened (Bar-Ilan–Beaver)
//!   cross term k^{-1}·x_user: MtA with the USER's own CL key (user sends Enc_u(x_u); nodes raise
//!     it to λ_i·ρ_i and add Enc_u(λ_i β_i); user decrypts δ = x_u k^{-1} + β)
//!   s = r·δ + Σ λ_i (ρ_i m − r β_i + r ρ_i x_i)   (reconstructed from 2t−1 nodes: degree 2t−2)
//! Oracle: k256's ECDSA verifier (low-s normalized, as Bitcoin/Ethereum require).
use k256::ecdsa::{signature::hazmat::PrehashVerifier, Signature, VerifyingKey};
use k256::elliptic_curve::point::AffineCoordinates;
use k256::elliptic_curve::PrimeField;
use k256::{ProjectivePoint, Scalar};
use num_bigint::{BigUint, RandBigInt};
use sha2::{Digest, Sha256};
use tsr_cl::cl::{decrypt, ClPublic};
use tsr_cl::registers::*;
use tsr_cl::{nucomp, pow};

struct Secp;
fn n() -> BigUint { BigUint::parse_bytes(b"FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap() }
fn sc(k: &BigUint) -> Scalar { let mut b = [0u8; 32]; let v = (k % n()).to_bytes_be(); b[32 - v.len()..].copy_from_slice(&v); Scalar::from_repr(b.into()).unwrap() }
impl Curve for Secp {
    type P = ProjectivePoint;
    fn q() -> BigUint { n() }
    fn g_mul(k: &BigUint) -> Self::P { ProjectivePoint::GENERATOR * sc(k) }
    fn mul(p: &Self::P, k: &BigUint) -> Self::P { *p * sc(k) }
    fn add(a: &Self::P, b: &Self::P) -> Self::P { *a + *b }
    fn neg(a: &Self::P) -> Self::P { -*a }
    fn identity() -> Self::P { ProjectivePoint::IDENTITY }
    fn enc(p: &Self::P) -> Vec<u8> { use k256::elliptic_curve::group::GroupEncoding; p.to_bytes().to_vec() }
}
fn inv(x: &BigUint, q: &BigUint) -> BigUint { x.modpow(&(q - 2u32), q) }

fn main() {
    let q = n();
    let subnet = Subnet::<Secp>::new(13, b"tsr-chain-demo-ecdsa");
    let (t, nn) = (subnet.t, subnet.n);
    println!("[ecdsa] subnet n={nn} t={t} up; products reconstructed from 2t-1 = {} nodes", 2 * t - 1);
    let mut rng = rand::thread_rng();
    // keys: x_user on the device, x_reg sealed; address key X = X_u + X_reg
    let x_u = rng.gen_biguint_below(&q);
    let reg = subnet.seal();
    let x_pub = Secp::g_mul(&x_u) + reg.x_pub;
    let vk = VerifyingKey::from_affine(x_pub.to_affine()).unwrap();
    // the user's own CL key (on the device), same class group as the subnet
    let sk_u = rng.gen_biguint(subnet.setup.r_bits);
    let pk_u = ClPublic::new(subnet.setup.delta_k.clone(), subnet.setup.delta_q.clone(), q.clone(), subnet.setup.g.clone(),
                             pow(&subnet.ctx, &subnet.setup.g, &sk_u), subnet.setup.r_bits, 6);
    let x_sh = subnet.unseal(&reg);
    let mut ok = 0;
    for round in 0..5 {
        // ---- presignature (subnet only, in advance): R0 = k·G public; k·a NOT opened yet ----
        let presig = subnet.deal_presig();
        let (a_sh, _) = subnet.deal_random();
        // ---- the message is fixed, THEN the beacon is drawn (Groth–Shoup re-randomized presignature) ----
        let digest: [u8; 32] = Sha256::digest(format!("tsr ecdsa tx #{round}").as_bytes()).into();
        let transcript = [Secp::enc(&x_pub), digest.to_vec()].concat();
        let bound = subnet.bind(presig, &transcript, &draw_beacon());
        let (k_sh, r_pt) = (bound.shares, bound.r);                // k' = k + δ, R = R0 + δ·G
        let v_sh: Vec<BigUint> = (0..nn as usize).map(|i| &k_sh[i] * &a_sh[i] % &q).collect();
        let v = subnet.combine_k(&v_sh, 2 * t - 1);            // v = k'·a (opened; a masks k'; Bar-Ilan–Beaver)
        let vinv = inv(&v, &q);
        let rho: Vec<BigUint> = a_sh.iter().map(|a| a * &vinv % &q).collect(); // shares of k'^{-1}
        let (beta_sh, _) = subnet.deal_random();                // MtA mask β
        // ---- MtA: k^{-1}·x_user without either side learning the other's value ----
        let ct_u = pk_u.encrypt(&x_u, &rng.gen_biguint(subnet.setup.r_bits)); // user -> subnet
        let set = random_set(nn, t);
        let mut acc: Option<(tsr_cl::Form, tsr_cl::Form)> = None;
        for &i in &set {
            let lam = lagrange_q(i, &set, &q);
            let e = &lam * &rho[(i - 1) as usize] % &q;
            let part = (pow(&subnet.ctx, &ct_u.0, &e), pow(&subnet.ctx, &ct_u.1, &e));
            let mask = pk_u.encrypt(&(&lam * &beta_sh[(i - 1) as usize] % &q), &rng.gen_biguint(subnet.setup.r_bits));
            let part = pk_u.add(&part, &mask);
            acc = Some(match acc { None => part, Some(a) => (nucomp(&subnet.ctx, &a.0, &part.0), nucomp(&subnet.ctx, &a.1, &part.1)) });
        }
        let delta = decrypt(&subnet.ctx, &q, &acc.unwrap(), &sk_u);   // user: δ = x_u k^{-1} + β
        // ---- sign ----
        let m = BigUint::from_bytes_be(&digest) % &q;
        let r = BigUint::from_bytes_be(&r_pt.to_affine().x()) % &q;
        let per_node: Vec<BigUint> = (0..nn as usize).map(|i| {
            let lin = (&rho[i] * &m + &q - (&r * &beta_sh[i]) % &q) % &q;
            (lin + &r * &rho[i] % &q * &x_sh[i]) % &q
        }).collect();
        let mut s = (&r * &delta + subnet.combine_k(&per_node, 2 * t - 1)) % &q;
        if s > &q >> 1 { s = &q - &s; } // low-s
        let sig = Signature::from_scalars(sc(&r).to_bytes(), sc(&s).to_bytes()).unwrap();
        vk.verify_prehash(&digest, &sig).expect("k256 ECDSA verify");
        let other: [u8; 32] = Sha256::digest(b"different message").into();
        assert!(vk.verify_prehash(&other, &sig).is_err());
        ok += 1;
    }
    println!("[ecdsa] {ok}/5 ECDSA signatures (user share + sealed register; presig k^-1 via v = k·a; MtA with user's CL key) VERIFIED by k256; wrong message REJECTED");
    println!("ALL CHECKS PASSED");
}
