//! End-to-end SEALED REGISTER prototype on a simulated 13-node subnet (threshold 5).
//!
//!   setup   CL_HSM over the Ed25519 group order ℓ; wrapping key W shared over the
//!           integers among 13 nodes (trusted dealer in this example; the DKG is
//!           in `dkg.rs` and exercised by the dkg_prototype and pedersen_dkg examples).
//!   seal    5 dealers each deal x_d (Shamir over Z_ℓ) and publish X_d = x_d·B and
//!           Enc_W(x_d). Register = (Σ Enc_W(x_d), X = Σ X_d). Node shares are DROPPED.
//!   unseal  5 dealers deal a mask m_d the same way; Enc(x)+Σ Enc(m_d) is threshold-
//!           decrypted by 5 nodes to v = x + m; check v·B − M == X (Lean T4/T5);
//!           node i's share of x is v − m_i (Lean T2).
//!   use     2-of-2 Ed25519 signature: user share x_u + subnet register x, key
//!           A = x_u·B + X; nodes sign with their unsealed shares; verified by
//!           the RFC 8032 equation s·B == R + SHA512(R‖A‖msg)·A.
//!   attacks a corrupted partial decryption, only 4 nodes (below threshold), and a
//!           dishonest dealer's mismatched Enc(m_d) must all be CAUGHT by the check.

use curve25519_dalek::constants::ED25519_BASEPOINT_POINT as B;
use curve25519_dalek::edwards::EdwardsPoint;
use curve25519_dalek::scalar::Scalar;
use num_bigint::{BigUint, RandBigInt};
use rand::seq::SliceRandom;
use sha2::{Digest, Sha512};
use std::time::Instant;
use tsr_cl::cl::ClPublic;
use tsr_cl::setup::ClSetup;
use tsr_cl::threshold::*;
use tsr_cl::*;

const N: u32 = 13;
const T: u32 = 5; // degree T-1 = 4, tolerates f = 4 faulty of 13

fn ell() -> BigUint {
    BigUint::parse_bytes(b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed", 16).unwrap()
}
fn sc(x: &BigUint) -> Scalar {
    let mut b = [0u8; 32];
    let v = (x % ell()).to_bytes_le();
    b[..v.len()].copy_from_slice(&v);
    Scalar::from_bytes_mod_order(b)
}
fn big(s: &Scalar) -> BigUint { BigUint::from_bytes_le(s.as_bytes()) }
fn rand_scalar() -> Scalar { let mut w = [0u8; 64]; rand::Rng::fill(&mut rand::thread_rng(), &mut w[..]); Scalar::from_bytes_mod_order_wide(&w) }

/// Shamir over Z_ℓ: returns shares s(1..=N) of `secret`, degree T-1.
fn shamir(secret: &Scalar) -> Vec<Scalar> {
    let coefs: Vec<Scalar> = (1..T).map(|_| rand_scalar()).collect();
    (1..=N).map(|i| {
        let x = Scalar::from(i as u64);
        let mut acc = Scalar::ZERO;
        for c in coefs.iter().rev() { acc = (acc + c) * x; }
        acc + secret
    }).collect()
}
/// Lagrange at 0 over Z_ℓ for node i in set s.
fn lag(i: u32, s: &[u32]) -> Scalar {
    let (mut num, mut den) = (Scalar::ONE, Scalar::ONE);
    for &j in s { if j != i { num *= Scalar::from(j as u64); den *= Scalar::from(j as u64) - Scalar::from(i as u64); } }
    num * den.invert()
}

struct Dealt { shares: Vec<Scalar>, public: EdwardsPoint, ct: (Form, Form) }
/// One dealer: secret value, its Shamir shares, public point, and Enc_W of it.
fn deal(pk: &ClPublic, r_bits: u64) -> Dealt {
    let v = rand_scalar();
    let ct = pk.encrypt(&big(&v), &rand::thread_rng().gen_biguint(r_bits));
    Dealt { shares: shamir(&v), public: v * B, ct }
}

fn main() {
    let t0 = Instant::now();
    // ---------- setup ----------
    let s = ClSetup::generate(&ell(), 128, b"tsr-prototype-v1");
    println!("[setup] CL_HSM over Ed25519 ℓ: Δ_K {} bits, Δ_q {} bits, g.a = {}, r_bits {}  ({:.1}s)", s.delta_k.bits(), s.delta_q.bits(), s.g.a, s.r_bits, t0.elapsed().as_secs_f64());
    let ctx = Ctx::new(s.delta_q.clone());
    let sk_w = rand::thread_rng().gen_biguint(s.r_bits);
    let h = pow(&ctx, &s.g, &sk_w);
    let scale = tsr_cl::dkg::share_scale(N); // share S·sk, not sk (integer Shamir of sk itself leaks)
    let sk_shares = deal_integer_shares(&(&scale * &sk_w), N, T, s.r_bits + scale.bits() + 40 + 64);
    let t1 = Instant::now();
    let pk = ClPublic::new(s.delta_k.clone(), s.delta_q.clone(), s.q.clone(), s.g.clone(), h, s.r_bits, 6);
    println!("[setup] wrapping key W shared over Z among {N} nodes (t={T}); fixed-base tables {:.1}s", t1.elapsed().as_secs_f64());

    // ---------- seal ----------
    let t2 = Instant::now();
    let dealers: Vec<Dealt> = (0..T).map(|_| deal(&pk, s.r_bits)).collect();
    let mut reg_ct = dealers[0].ct.clone();
    for d in &dealers[1..] { reg_ct = pk.add(&reg_ct, &d.ct); }
    let big_x: EdwardsPoint = dealers.iter().map(|d| d.public).sum();
    drop(dealers); // node shares of x are DROPPED: only the sealed register remains
    println!("[seal]   register = (Enc_W(x), X); {} dealers; node shares dropped  ({:.2}s)", T, t2.elapsed().as_secs_f64());

    // ---------- unseal ----------
    let unseal = |reg_ct: &(Form, Form), corrupt_partial: bool, use_nodes: usize, bad_dealer: bool| -> (bool, Option<Vec<Scalar>>, f64) {
        let t = Instant::now();
        let masks: Vec<Dealt> = (0..T).map(|_| deal(&pk, s.r_bits)).collect();
        let big_m: EdwardsPoint = masks.iter().map(|d| d.public).sum();
        let mut ct = reg_ct.clone();
        for (k, d) in masks.iter().enumerate() {
            // a dishonest dealer posts an encryption of a DIFFERENT value than it dealt
            let c = if bad_dealer && k == 0 { pk.encrypt(&big(&rand_scalar()), &rand::thread_rng().gen_biguint(s.r_bits)) } else { d.ct.clone() };
            ct = pk.add(&ct, &c);
        }
        let mut ids: Vec<u32> = (1..=N).collect();
        ids.shuffle(&mut rand::thread_rng());
        let set: Vec<u32> = { let mut v = ids[..use_nodes].to_vec(); v.sort(); v };
        let mut partials: Vec<Form> = set.iter().map(|&i| partial_decrypt(&ctx, &ct.0, &sk_shares[(i - 1) as usize])).collect();
        if corrupt_partial { partials[0] = nucomp(&ctx, &partials[0], &s.g); }
        let v = match combine_decrypt(&ctx, &s.q, &s.delta_k, &ct.1, &set, &partials, N, &scale) { Some(v) => v, None => return (false, None, t.elapsed().as_secs_f64()) };
        let v_s = sc(&v);
        // the ONE-EQUATION CHECK (Lean T4): v·B − M == X
        if v_s * B - big_m != big_x { return (false, None, t.elapsed().as_secs_f64()); }
        // node shares of x: v − m_i, m_i = Σ_d m_d(i)   (Lean T2)
        let shares: Vec<Scalar> = (0..N as usize).map(|i| v_s - masks.iter().map(|d| d.shares[i]).sum::<Scalar>()).collect();
        (true, Some(shares), t.elapsed().as_secs_f64())
    };

    let (ok, shares, tu) = unseal(&reg_ct, false, T as usize, false);
    assert!(ok, "honest unseal must pass the check");
    let shares = shares.unwrap();
    println!("[unseal] honest: check v·B − M == X PASSED  ({:.2}s total, incl. {} encryptions + {} partial decryptions)", tu, T, T);
    // any T nodes' shares reconstruct x "in the exponent" (Lean T2/T5)
    for _ in 0..5 {
        let mut ids: Vec<u32> = (1..=N).collect(); ids.shuffle(&mut rand::thread_rng());
        let set: Vec<u32> = ids[..T as usize].to_vec();
        let xg: EdwardsPoint = set.iter().map(|&i| lag(i, &set) * shares[(i - 1) as usize] * B).sum();
        assert_eq!(xg, big_x, "shares must reconstruct X");
    }
    println!("[unseal] 5 random {T}-node subsets: Σ λ_i·x_i·B == X  PASSED");

    // ---------- use: 2-of-2 Ed25519 signature ----------
    let x_u = rand_scalar(); // the user's device share (never on the subnet)
    let big_a = x_u * B + big_x; // the 2-of-2 public key
    let msg = b"menese 2-of-2 via sealed register";
    let k_u = rand_scalar();
    let k_shares = shamir(&rand_scalar()); // subnet nonce (dealt like a presignature)
    let mut ids: Vec<u32> = (1..=N).collect(); ids.shuffle(&mut rand::thread_rng());
    let set: Vec<u32> = { let mut v = ids[..T as usize].to_vec(); v.sort(); v };
    let r_subnet: EdwardsPoint = set.iter().map(|&i| lag(i, &set) * k_shares[(i - 1) as usize] * B).sum();
    let big_r = k_u * B + r_subnet;
    let mut hsh = Sha512::new();
    hsh.update(big_r.compress().as_bytes()); hsh.update(big_a.compress().as_bytes()); hsh.update(msg);
    let c = Scalar::from_bytes_mod_order_wide(&hsh.finalize().into());
    let s_subnet: Scalar = set.iter().map(|&i| lag(i, &set) * (k_shares[(i - 1) as usize] + c * shares[(i - 1) as usize])).sum();
    let s_sig = k_u + c * x_u + s_subnet;
    assert_eq!(s_sig * B, big_r + c * big_a, "RFC 8032 verification equation");
    println!("[sign]   2-of-2 Ed25519 signature (user share + {T} subnet nodes) VERIFIES: s·B == R + H(R‖A‖M)·A");

    // ---------- attacks: all must be caught ----------
    let (ok1, _, _) = unseal(&reg_ct, true, T as usize, false);
    let (ok2, _, _) = unseal(&reg_ct, false, (T - 1) as usize, false);
    let (ok3, _, _) = unseal(&reg_ct, false, T as usize, true);
    assert!(!ok1 && !ok2 && !ok3);
    println!("[attack] corrupted partial decryption: CAUGHT | only {} nodes (below threshold): CAUGHT | dishonest dealer Enc(m_d): CAUGHT", T - 1);
    println!("ALL CHECKS PASSED  (total {:.1}s)", t0.elapsed().as_secs_f64());
}
