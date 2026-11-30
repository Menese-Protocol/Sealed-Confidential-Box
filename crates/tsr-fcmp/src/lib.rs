//! Threshold FCMP++ Spend-Authorization-and-Linkability (SA+L) proofs with the spend key's `y` held by a
//! TSR subnet as a sealed register.
//!
//! FCMP++ output keys are O = x·G + y·T (the FCMP++ multisig design shares `y`; `x` is held by the
//! wallet). In `SpendAuthAndLinkability::prove`, `y` enters exactly two responses, both linearly:
//!   s_y   = r_y   + e·ỹ                 (ỹ = y + r_o after re-randomization)
//!   s_r_p = r_r_p + e·(r_p − ỹ − r_r_i)
//! so the subnet supplies threshold nonces r_y, r_r_p (their points r_y·T, r_r_p·T) and the responses
//! k + e·y and k − e·y; the wallet computes every other term. The result is serialized and loaded and
//! verified with Monero's own `SpendAuthAndLinkability::read` / `verify`.
//!
//! Concurrent-session safety: the subnet's nonces are presignatures bound (re-randomized with a
//! beacon drawn afterwards) to a transcript that already contains the tx hash and every wallet
//! commitment, and the challenge is computed from that transcript, never taken from the wallet.

use blake2::{Blake2b512, Digest};
use ciphersuite::group::{ff::{Field, PrimeField}, Group, GroupEncoding};
use curve25519_dalek::Scalar as DalekScalar;
use dalek_ff_group::{EdwardsPoint, Scalar};
use monero_fcmp_plus_plus::{sal::*, Input, Output};
use monero_generators::{FCMP_U, FCMP_V, T};
use num_bigint::BigUint;
use rand_core::OsRng;
use tsr_chains::{big, sc, Ed25519 as TsrEd};
use tsr_cl::registers::{draw_beacon, Register, Subnet};
use tsr_cl::robust::{Robust, RobustError, Unsealed};

fn to_s(k: &BigUint) -> Scalar { Scalar(sc(k)) }
fn to_big(s: &Scalar) -> BigUint { big(&s.0) }

/// Faulty nodes per sub-protocol (to exercise blame).
#[derive(Default, Clone)]
pub struct Faults { pub unseal: Vec<u32>, pub points: Vec<u32>, pub responses: Vec<u32> }

/// The spendable output held jointly by the wallet (x) and the subnet (y, sealed).
pub struct JointOutput { pub x: Scalar, pub reg: Register<TsrEd>, pub o: EdwardsPoint, pub i: EdwardsPoint, pub c: EdwardsPoint }

/// The challenge of `SpendAuthAndLinkability` (same transcript as the FCMP++ crate's private `challenge`).
#[allow(clippy::too_many_arguments)]
fn challenge(tx: [u8; 32], input: &Input, l: EdwardsPoint, pts: [EdwardsPoint; 6]) -> Scalar {
    let mut h = Blake2b512::new();
    h.update(tx);
    for p in [input.O_tilde(), input.I_tilde(), input.C_tilde(), input.R(), l] { h.update(p.to_bytes()); }
    for p in pts { h.update(p.to_bytes()); }
    Scalar(DalekScalar::from_hash(h))
}

/// Create the joint output: the subnet seals a fresh y and opens only y·T (DLEQ-proved per node).
pub fn joint_output(subnet: &Subnet<TsrEd>, robust: &Robust<TsrEd>) -> Result<JointOutput, RobustError> {
    let reg = subnet.seal();
    let u = robust.unseal(&reg, &[])?;
    let (y_t, _) = robust.open_point(&u, &T(), &[])?;
    let x = Scalar::random(&mut OsRng);
    let o = EdwardsPoint::generator() * x + EdwardsPoint(y_t);
    // I and C as in the FCMP++ crate's own SA+L test (I = Hp(O) in Monero; any point for this proof)
    Ok(JointOutput { x, reg, o, i: EdwardsPoint::random(&mut OsRng), c: EdwardsPoint::random(&mut OsRng) })
}

/// Produce (Input, key image L, serialized SA+L proof, blamed nodes) with y never reconstructed.
pub fn threshold_sal(robust: &Robust<TsrEd>, out: &JointOutput, tx: [u8; 32], f: &Faults)
    -> Result<(Input, EdwardsPoint, Vec<u8>, Vec<u32>), RobustError> {
    let (g, t, uu, v) = (EdwardsPoint::generator(), EdwardsPoint(T()), EdwardsPoint(FCMP_U()), EdwardsPoint(FCMP_V()));
    let mut blamed = Vec::new();
    // subnet: unseal y (fresh mask) for this signing session
    let u: Unsealed<TsrEd> = robust.unseal(&out.reg, &f.unseal)?;
    blamed.extend(u.blamed.iter().copied());
    // wallet: re-randomize
    let rr = RerandomizedOutput::new(&mut OsRng, Output::new(out.o, out.i, out.c).expect("valid output"));
    let input = rr.input();
    let (r_o, r_i, r_r_i) = (-rr.o_blind(), -rr.i_blind(), rr.i_blind_blind());
    let x = out.x;
    let l = input.I_tilde() * x - uu * (r_i * x);
    let (alpha, beta, delta, mu, r_z, r_p) = (Scalar::random(&mut OsRng), Scalar::random(&mut OsRng), Scalar::random(&mut OsRng),
        Scalar::random(&mut OsRng), Scalar::random(&mut OsRng), Scalar::random(&mut OsRng));
    // subnet: two presignatures, dealt in advance (public R0; not yet usable)
    let (p_y, p_rp) = (robust.deal_presig(), robust.deal_presig());
    // wallet: every challenge input that does not involve the subnet's nonces is fixed FIRST
    let x_r_i = x * r_i;
    let p = g * x + v * r_i + uu * x_r_i + t * r_p;
    let alpha_g = g * alpha;
    let a = alpha_g + v * beta + uu * (alpha * r_i + beta * x) + t * delta;
    let b = uu * (alpha * beta) + t * mu;
    let uu_rz = uu * r_z;
    let r_l = input.I_tilde() * alpha - uu * r_z;
    let mut transcript = tx.to_vec();
    for pt in [input.O_tilde(), input.I_tilde(), input.C_tilde(), input.R(), l, p, a, b, alpha_g, uu_rz, r_l] {
        transcript.extend_from_slice(&pt.to_bytes());
    }
    // then the beacon is drawn and both presignatures are bound to that transcript
    let beacon = draw_beacon();
    let n_y = robust.bind(p_y, &transcript, &beacon)?;
    let n_rp = robust.bind(p_rp, &transcript, &beacon)?;
    let (k_y_t, b1) = robust.nonce_point(&n_y, &T(), &f.points)?;
    let (k_rp_t, b2) = robust.nonce_point(&n_rp, &T(), &f.points)?;
    blamed.extend(b1); blamed.extend(b2);
    let r_o_pt = alpha_g + EdwardsPoint(k_y_t);
    let r_p_pt = uu_rz + EdwardsPoint(k_rp_t);
    // the coordinator computes e itself from the fixed transcript and the subnet's bound nonce points
    let e = challenge(tx, &input, l, [p, a, b, r_o_pt, r_p_pt, r_l]);
    // subnet: s1 = k_y + e·y, s2 = k_rp − e·y (shares checked: s_i·G == K_i + c·Y_i)
    let (s1, b3) = robust.respond(n_y, &to_big(&e), &u, &f.responses)?;
    let (s2, b4) = robust.respond(n_rp, &to_big(&(-e)), &u, &f.responses)?;
    blamed.extend(b3); blamed.extend(b4);
    // wallet: responses
    let s_alpha = alpha + e * x;
    let s_beta = beta + e * r_i;
    let s_delta = mu + e * delta + r_p * e.square();
    let s_y = to_s(&s1) + e * r_o;                    // r_y + e·(y + r_o)
    let s_z = r_z + e * x_r_i;
    let s_r_p = to_s(&s2) + e * (r_p - r_o - r_r_i);  // r_r_p + e·(r_p − ỹ − r_r_i)
    let mut bytes = Vec::with_capacity(12 * 32);
    for pt in [p, a, b, r_o_pt, r_p_pt, r_l] { bytes.extend_from_slice(&pt.to_bytes()); }
    for s in [s_alpha, s_beta, s_delta, s_y, s_z, s_r_p] { bytes.extend_from_slice(&s.to_repr()); }
    blamed.sort(); blamed.dedup();
    Ok((input, l, bytes, blamed))
}
