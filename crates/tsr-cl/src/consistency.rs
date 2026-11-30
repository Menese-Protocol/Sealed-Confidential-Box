//! Labelled proof that a CL ciphertext encrypts the discrete logarithm of a curve point.
//!
//! Statement: ct = (c1, c2), a curve point M, a label L. Witness: m ∈ Z/q and r ∈ ℤ with
//!   c1 = g^r,  c2 = h^r · f^m,  M = m·G.
//! Σ-protocol made non-interactive by Fiat–Shamir, with the label and the full statement in the hash
//! ("strong" Fiat–Shamir):
//!   commit  T1 = g^ρr, T2 = h^ρr · f^ρm, T3 = ρm·G     (ρr ← [0, 2^{|r|+λ+κ}), ρm ← Z/q)
//!   e = H("tsr-cl-ec-v1" ‖ L ‖ c1 ‖ c2 ‖ M ‖ T1 ‖ T2 ‖ T3) ∈ [0, 2^λ)
//!   zr = ρr + e·r over ℤ,  zm = ρm + e·m mod q
//!   verify  g^zr = T1·c1^e,  h^zr·f^zm = T2·c2^e,  zm·G = T3 + e·M,  zr < 2^{|r|+λ+κ+1}
//! Soundness rests on the low-order and strong-root assumptions in the class group (as for the
//! class-group DLEQ and the CL proofs of Castagnos et al.); zero-knowledge is statistical, 2^{-κ}.
//! Because L is hashed, a proof made for one label does not verify for another (relabelling a copied
//! ciphertext fails), and a party that can make a proof for its own label knows the plaintext.
//!
//! Uses: (1) each mask dealer can prove its contribution (asked only when an unseal fails with
//! verified partials); (2) importing an existing key into a register owned by `L`.
//! Proof of soundness / extraction: docs/SIGNING-AND-UNSEAL-PROOFS.md §C; Lean: TSR/Consistency.lean.
use crate::cl::{f_pow, ClPublic};
use crate::registers::Curve;
use crate::{nucomp, pow, Form};
use num_bigint::{BigUint, RandBigInt};
use sha2::{Digest, Sha256};

pub const LAMBDA: u64 = 128;
pub const KAPPA: u64 = 40;

pub struct ConsistencyProof<C: Curve> { pub t1: Form, pub t2: Form, pub t3: C::P, pub zr: BigUint, pub zm: BigUint }
impl<C: Curve> Clone for ConsistencyProof<C> {
    fn clone(&self) -> Self { ConsistencyProof { t1: self.t1.clone(), t2: self.t2.clone(), t3: self.t3.clone(), zr: self.zr.clone(), zm: self.zm.clone() } }
}

fn fenc(f: &Form) -> Vec<u8> {
    let mut v = f.a.to_signed_bytes_be();
    v.push(0xff);
    v.extend(f.b.to_signed_bytes_be());
    v
}

fn challenge<C: Curve>(label: &[u8], ct: &(Form, Form), m_pub: &C::P, t1: &Form, t2: &Form, t3: &C::P) -> BigUint {
    let mut h = Sha256::new();
    for p in [b"tsr-cl-ec-v1".to_vec(), label.to_vec(), fenc(&ct.0), fenc(&ct.1), C::enc(m_pub), fenc(t1), fenc(t2), C::enc(t3)] {
        h.update((p.len() as u64).to_be_bytes());
        h.update(&p);
    }
    BigUint::from_bytes_be(&h.finalize()) % (BigUint::from(1u8) << LAMBDA)
}

/// Prove that `ct = pk.encrypt(m, r)` and `m_pub = m·G`, bound to `label`.
pub fn prove<C: Curve>(pk: &ClPublic, r_bits: u64, label: &[u8], ct: &(Form, Form), m_pub: &C::P, m: &BigUint, r: &BigUint) -> ConsistencyProof<C> {
    let q = &pk.q;
    let mut rng = rand::thread_rng();
    let rho_r = rng.gen_biguint(r_bits + LAMBDA + KAPPA);
    let rho_m = rng.gen_biguint_below(q);
    let t1 = pow(&pk.ctx, &pk.g, &rho_r);
    let t2 = mul_f(pk, &pow(&pk.ctx, &pk.h, &rho_r), &rho_m);
    let t3 = C::g_mul(&rho_m);
    let e = challenge::<C>(label, ct, m_pub, &t1, &t2, &t3);
    ConsistencyProof { zr: rho_r + &e * r, zm: (rho_m + &e * m) % q, t1, t2, t3 }
}

fn mul_f(pk: &ClPublic, x: &Form, m: &BigUint) -> Form {
    let fm = f_pow(&pk.ctx, &pk.q, &pk.delta_k, m);
    if fm == pk.ctx.identity() { x.clone() } else { nucomp(&pk.ctx, x, &fm) }
}

/// Verify a consistency proof for (`ct`, `m_pub`) under `label`.
pub fn verify<C: Curve>(pk: &ClPublic, r_bits: u64, label: &[u8], ct: &(Form, Form), m_pub: &C::P, pf: &ConsistencyProof<C>) -> bool {
    if pf.zr.bits() > r_bits + LAMBDA + KAPPA + 1 || pf.zm >= pk.q { return false; }
    let e = challenge::<C>(label, ct, m_pub, &pf.t1, &pf.t2, &pf.t3);
    let ctx = &pk.ctx;
    pow(ctx, &pk.g, &pf.zr) == nucomp(ctx, &pf.t1, &pow(ctx, &ct.0, &e))
        && mul_f(pk, &pow(ctx, &pk.h, &pf.zr), &pf.zm) == nucomp(ctx, &pf.t2, &pow(ctx, &ct.1, &e))
        && C::g_mul(&pf.zm) == C::add(&pf.t3, &C::mul(m_pub, &e))
}
