//! Carry/borrow interplay in `lin_sub_n`: 2·2^63 − 1·1 = 2^64 − 1 fits in one limb,
//! yet the high-word carry (c1 = 1) is cancelled by the low-word borrow (borrow = 1), not by c1 == c2.
use tsr_core::{lin_sub_n, Limbs, N};

#[test]
fn carry_cancelled_by_borrow() {
    let mut x: Limbs = [0; N];
    let mut y: Limbs = [0; N];
    x[0] = 1u64 << 63;
    y[0] = 1;
    let out = lin_sub_n(2, &x, 1, &y, 1);
    assert_eq!(out[0], u64::MAX);
}

/// Randomised single-limb check against exact u128 arithmetic, both signs of carry/borrow interplay.
#[test]
fn random_single_limb_matches_u128() {
    let mut s = 0x9E3779B97F4A7C15u64;
    let mut next = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
    let mut hits = 0;
    for _ in 0..2_000_000 {
        let (p, q, a) = (next(), next() | 1, next());
        // b = floor(p*a/q) - k makes p*a - q*b small: the regime where carries and borrows interact
        let k = (next() % 3) as u128;
        let b128 = (p as u128 * a as u128) / q as u128;
        if b128 > u64::MAX as u128 || b128 < k { continue; }
        let b = (b128 - k) as u64;
        let (px, qy) = (p as u128 * a as u128, q as u128 * b as u128);
        if px < qy || px - qy > u64::MAX as u128 { continue; }
        let (mut x, mut y): (Limbs, Limbs) = ([0; N], [0; N]);
        x[0] = a; y[0] = b;
        assert_eq!(lin_sub_n(p, &x, q, &y, 1)[0] as u128, px - qy);
        hits += 1;
    }
    assert!(hits > 500_000, "only {hits} valid cases");
}

/// The inexact stop test is total: stop_hi = u128::MAX means "stop immediately", without wrapping.
#[test]
fn lehmer_stop_hi_max_is_total() {
    let r = tsr_core::lehmer_matrix2(1u128 << 120, (1u128 << 119) + 12345, false, Some(u128::MAX));
    assert_eq!((r.0, r.1, r.2, r.3, r.6), (1, 0, 0, 1, 0));
}
