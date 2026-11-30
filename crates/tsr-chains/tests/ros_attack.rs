//! ROS / BLLOR concurrent-session forgery against presignature signing.
//!
//! Benhamouda, Lepoint, Loss, Orrù, Raykova (Eurocrypt 2021) solve ROS in polynomial time once
//! ℓ > log2 q sessions are open at once. If presignatures R_i are public before the messages are
//! chosen, and the challenge is c_i = H(R_i ‖ A ‖ m_i), an adversary that only CHOOSES MESSAGES
//! (no node corruption) gets ℓ honest Ed25519 signatures and outputs a valid signature on a message
//! the signer never approved.
//!
//! The same adversary runs against (1) presignatures used unbound (the pre-binding flow: R public,
//! coordinator computes c = H(R ‖ A ‖ m), nodes respond k + c·x), where the forgery VERIFIES, and
//! (2) the shipped API, where a presignature must be bound to the message before a beacon is drawn
//! and R' = R + δ·G is used, where the forgery FAILS. Proof that (2) holds against every adversary,
//! not just this one: docs/SIGNING-AND-UNSEAL-PROOFS.md §A.
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, EdwardsPoint, Scalar};
use num_bigint::BigUint;
use sha2::{Digest, Sha512};
use tsr_chains::*;
use tsr_cl::registers::*;
use tsr_cl::robust::*;

/// RFC 8032 challenge H(R ‖ A ‖ M) mod L.
fn chal(r: &EdwardsPoint, a: &EdwardsPoint, m: &[u8]) -> Scalar {
    let mut h = Sha512::new();
    h.update(r.compress().as_bytes()); h.update(a.compress().as_bytes()); h.update(m);
    Scalar::from_bytes_mod_order_wide(&h.finalize().into())
}

/// RFC 8032 verification equation (all points here are in the prime-order subgroup).
fn ed_verify(a: &EdwardsPoint, m: &[u8], r: &EdwardsPoint, s: &Scalar) -> bool { s * G == r + chal(r, a, m) * a }

/// ℓ = 253 > log2 L: Σ b_i 2^i over 253 bits covers every scalar mod L.
const ELL: usize = 253;

/// The BLLOR adversary. `rs` are the presignature points it sees before choosing messages; `sign`
/// signs session i on the chosen message and returns (R used, s). Returns (target, R*, s*).
fn bllor(a: &EdwardsPoint, rs: &[EdwardsPoint], mut sign: impl FnMut(usize, &[u8]) -> (EdwardsPoint, Scalar)) -> (Vec<u8>, EdwardsPoint, Scalar) {
    let msg = |i: usize, b: u8| format!("pay invoice #{i} variant {b}").into_bytes();
    let (c0, c1): (Vec<Scalar>, Vec<Scalar>) = (0..ELL).map(|i| (chal(&rs[i], a, &msg(i, 0)), chal(&rs[i], a, &msg(i, 1)))).unzip();
    let mut pow2 = Scalar::ONE;
    let rho: Vec<Scalar> = (0..ELL).map(|i| { let r = pow2 * (c1[i] - c0[i]).invert(); pow2 += pow2; r }).collect();
    let target = b"FORGED: transfer the whole balance to the attacker".to_vec();
    let r_star = rs.iter().zip(&rho).fold(EdwardsPoint::default(), |acc, (r, p)| acc + r * p);
    let c_star = chal(&r_star, a, &target);
    let d = c_star - rho.iter().zip(&c0).fold(Scalar::ZERO, |acc, (p, c)| acc + p * c);
    let d_bits = d.to_bytes(); // little-endian; d < L < 2^253
    let mut s_star = Scalar::ZERO;
    for i in 0..ELL {
        let m = msg(i, (d_bits[i / 8] >> (i % 8)) & 1);
        let (r_used, s) = sign(i, &m);
        assert!(ed_verify(a, &m, &r_used, &s), "honest session signature must verify");
        s_star += rho[i] * s;
    }
    (target, r_star, s_star)
}

/// Before binding: presignature R_i used as is, coordinator computes c = H(R_i ‖ A ‖ m), nodes
/// answer k_i + c·x_i (this is exactly the pre-binding engine and canister flow; the shares are the
/// subnet's own Shamir shares, combined by Lagrange).
#[test]
fn bllor_forgery_succeeds_against_unbound_presignatures() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-ros-attack");
    let reg = subnet.seal();
    let x_sh = subnet.unseal(&reg);
    let a = reg.x_pub;
    let q = ell();
    let pres: Vec<(Vec<BigUint>, EdwardsPoint)> = (0..ELL).map(|_| subnet.deal_random()).collect();
    let rs: Vec<EdwardsPoint> = pres.iter().map(|p| p.1).collect();
    let (target, r_star, s_star) = bllor(&a, &rs, |i, m| {
        let c = big(&chal(&rs[i], &a, m));
        let per_node: Vec<BigUint> = (0..subnet.n as usize).map(|j| (&pres[i].0[j] + &c * &x_sh[j]) % &q).collect();
        (rs[i], sc(&subnet.combine(&per_node)))
    });
    let forged = ed_verify(&a, &target, &r_star, &s_star);
    println!("[ros] UNBOUND: {ELL} concurrent sessions, adversary only chose messages; forgery verifies: {forged}");
    assert!(forged, "BLLOR forgery must reproduce against unbound presignatures");
}

/// The shipped API: a presignature can only be used after `bind` to a transcript that already holds
/// the message, with a beacon drawn afterwards; the coordinator computes c from R' = R + δ·G.
/// The same adversary, with the same freedom (it sees every R_i first and picks each message), fails.
#[test]
fn bllor_forgery_fails_against_bound_presignatures() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-ros-attack");
    let robust = Robust::new(&subnet);
    let reg = subnet.seal();
    let u = robust.unseal(&reg, &[]).unwrap();
    let a = reg.x_pub;
    let presigs: Vec<Option<Presig<Ed25519>>> = (0..ELL).map(|_| Some(robust.deal_presig())).collect();
    let rs: Vec<EdwardsPoint> = presigs.iter().map(|p| p.as_ref().unwrap().r).collect();
    let mut presigs = presigs;
    let mut moved = 0;
    let (target, r_star, s_star) = bllor(&a, &rs, |i, m| {
        let transcript = [a.compress().to_bytes().to_vec(), m.to_vec()].concat();
        let nonce = robust.bind(presigs[i].take().unwrap(), &transcript, &draw_beacon()).unwrap();
        if nonce.r != rs[i] { moved += 1; }
        let r1 = nonce.r;
        let c = chal(&r1, &a, m);
        let (s, blamed) = robust.respond(nonce, &big(&c), &u, &[]).unwrap();
        assert!(blamed.is_empty());
        (r1, sc(&s))
    });
    let forged = ed_verify(&a, &target, &r_star, &s_star);
    println!("[ros] BOUND: {ELL} sessions, {moved} nonces moved by the beacon after the message was fixed; forgery verifies: {forged}");
    assert_eq!(moved, ELL);
    assert!(!forged, "binding must defeat the BLLOR forgery");
}

/// A presignature is bound once and a nonce answers once; reusing one presignature for two
/// challenges would reveal x (x = (s − s' − δ + δ') / (c − c')), so the id is refused at run time.
#[test]
fn bound_nonce_is_one_use() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-ros-attack");
    let robust = Robust::new(&subnet);
    let reg = subnet.seal();
    let u = robust.unseal(&reg, &[]).unwrap();
    let nonce = robust.bind(robust.deal_presig(), b"m", &draw_beacon()).unwrap();
    let id = nonce.id;
    robust.respond(nonce, &BigUint::from(7u8), &u, &[]).unwrap();
    assert_eq!(robust.replay_id(id), Err(RobustError::NonceReused(id)));
}
