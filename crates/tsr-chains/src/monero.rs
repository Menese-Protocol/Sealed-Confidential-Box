//! Monero CLSAG helpers (ring loop re-implemented to monero-clsag's exact transcript).
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, EdwardsPoint, Scalar};
use monero_ed25519::{Point as MPoint, Scalar as MScalar};
use rand::Rng;

pub const RING: usize = 16;
pub fn rs() -> Scalar { let mut w = [0u8; 64]; rand::thread_rng().fill(&mut w[..]); Scalar::from_bytes_mod_order_wide(&w) }
pub fn hp(p: &EdwardsPoint) -> EdwardsPoint { MPoint::biased_hash(p.compress().to_bytes()).into() }
pub fn hs(b: &[u8]) -> Scalar { MScalar::hash(b).into() }

/// CLSAG ring loop in sign mode, following monero-clsag's `core` transcript exactly.
/// Returns (D·(1/8), c_p, c_c at the signer, c1, s with the signer slot unset).
pub fn clsag_ring(ring: &[[EdwardsPoint; 2]], ki: &EdwardsPoint, pseudo_out: &EdwardsPoint, msg: &[u8; 32],
              d: &EdwardsPoint, pi: usize, a: &EdwardsPoint, ah: &EdwardsPoint) -> (EdwardsPoint, Scalar, Scalar, Scalar, Vec<Scalar>) {
    let n = ring.len();
    let s: Vec<Scalar> = (0..n).map(|_| rs()).collect();
    let d_inv8 = d * Scalar::from(8u8).invert();
    let mut th: Vec<u8> = Vec::new();
    th.extend(b"CLSAG_agg_0"); th.extend([0u8; 32 - 11]);
    for m in ring { th.extend(m[0].compress().to_bytes()); }
    for m in ring { th.extend(m[1].compress().to_bytes()); }
    th.extend(ki.compress().to_bytes()); th.extend(d_inv8.compress().to_bytes()); th.extend(pseudo_out.compress().to_bytes());
    let mu_p = hs(&th);
    th[10] = b'1';
    let mu_c = hs(&th);
    th.truncate((2 * n + 1) * 32);
    th[6..11].copy_from_slice(b"round");
    th.extend(pseudo_out.compress().to_bytes()); th.extend(msg);
    let p: Vec<EdwardsPoint> = ring.iter().map(|m| m[0]).collect();
    let c: Vec<EdwardsPoint> = ring.iter().map(|m| m[1] - pseudo_out).collect();
    let mut t2 = th.clone(); t2.extend(a.compress().to_bytes()); t2.extend(ah.compress().to_bytes());
    let mut ch = hs(&t2); // challenge for index pi+1
    let mut c1 = Scalar::ZERO;
    for step in 1..n {
        let i = (pi + step) % n;
        if i == 0 { c1 = ch; }
        let (cp, cc) = (mu_p * ch, mu_c * ch);
        let l = s[i] * G + cp * p[i] + cc * c[i];
        let r = cp * ki + cc * d + s[i] * hp(&p[i]);
        let mut t3 = th.clone(); t3.extend(l.compress().to_bytes()); t3.extend(r.compress().to_bytes());
        ch = hs(&t3);
    }
    if pi == 0 { c1 = ch; }
    (d_inv8, mu_p * ch, mu_c * ch, c1, s)
}

