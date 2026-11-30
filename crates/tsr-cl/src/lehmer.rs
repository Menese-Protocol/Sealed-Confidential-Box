//! Lehmer's extended Euclid (Knuth TAOCP 4.5.2, Algorithm L) with cofactor
//! tracking and an optional stop bound (for NUCOMP/NUDUPL partial reduction).
//!
//! State: remainders (r0, r1) with r0 > r1 >= 0, and cofactors (s0, s1) such that
//! s0 * X ≡ r0 and s1 * X ≡ r1 (mod M) for the caller's (M, X) = initial (r0, r1)
//! with initial (s0, s1) = (0, 1). Each quotient step q maps
//!   (r0, r1) -> (r1, r0 - q r1),   (s0, s1) -> (s1, s0 - q s1).
//! Lehmer batches many such steps using only the leading 63 bits of r0, r1.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

/// Single-precision Lehmer simulation on leading digits. Returns the 2x2 matrix
/// (A, B, C, D) and the number of quotient steps it represents.
#[inline]
fn lehmer_matrix(xh: u64, yh: u64) -> (i128, i128, i128, i128, u32) {
    let (mut x, mut y) = (xh as i128, yh as i128);
    let (mut a, mut b, mut c, mut d) = (1i128, 0i128, 0i128, 1i128);
    let mut k = 0u32;
    loop {
        let den1 = y + c;
        let den2 = y + d;
        if den1 <= 0 || den2 <= 0 {
            break;
        }
        let q1 = (x + a).div_euclid(den1);
        let q2 = (x + b).div_euclid(den2);
        if q1 != q2 {
            break;
        }
        let q = q1;
        let t = a - q * c;
        a = c;
        c = t;
        let t = b - q * d;
        b = d;
        d = t;
        let t = x - q * y;
        x = y;
        y = t;
        k += 1;
    }
    (a, b, c, d, k)
}

#[inline]
fn lin(p: i128, u: &BigInt, q: i128, v: &BigInt) -> BigInt {
    // p*u + q*v with |p|,|q| < 2^64
    u * BigInt::from(p) + v * BigInt::from(q)
}

/// Run Euclid on (r0, r1) with cofactors (s0, s1) until r1 <= stop
/// (stop = 0 means run to completion: r0 = gcd). Returns (r0, r1, s0, s1, steps).
pub fn euclid(
    mut r0: BigInt,
    mut r1: BigInt,
    mut s0: BigInt,
    mut s1: BigInt,
    stop: &BigInt,
) -> (BigInt, BigInt, BigInt, BigInt, u32) {
    debug_assert!(!r0.is_negative() && !r1.is_negative());
    let mut steps = 0u32;
    // Batch while r1 is comfortably above the stop bound (so a batch, which
    // removes at most ~63 bits, cannot overshoot it) and large enough to matter.
    let stop_bits = stop.bits();
    while r1.bits() > stop_bits + 64 && r1.bits() > 64 {
        let shift = r0.bits() - 63;
        let xh: u64 = (&r0 >> shift).try_into().unwrap();
        let yh: u64 = (&r1 >> shift).try_into().unwrap();
        let (a, b, c, d, k) = lehmer_matrix(xh, yh);
        if b == 0 {
            // No safe batch: one full-precision quotient step.
            let (q, r) = r0.div_rem(&r1);
            let s2 = &s0 - &q * &s1;
            r0 = std::mem::replace(&mut r1, r);
            s0 = std::mem::replace(&mut s1, s2);
            steps += 1;
        } else {
            let nr0 = lin(a, &r0, b, &r1);
            let nr1 = lin(c, &r0, d, &r1);
            let ns0 = lin(a, &s0, b, &s1);
            let ns1 = lin(c, &s0, d, &s1);
            debug_assert!(!(nr1.is_negative() || nr0.is_negative() || nr1 >= nr0),
                "LEHMER-BAD xh={xh} yh={yh} m=({a},{b},{c},{d}) k={k} r0bits={} r1bits={} nr0_neg={} nr1_neg={}", r0.bits(), r1.bits(), nr0.is_negative(), nr1.is_negative());
            r0 = nr0;
            r1 = nr1;
            s0 = ns0;
            s1 = ns1;
            steps += k;
        }
    }
    // Finish with plain steps.
    while r1 > *stop && !r1.is_zero() {
        let (q, r) = r0.div_rem(&r1);
        let s2 = &s0 - &q * &s1;
        r0 = std::mem::replace(&mut r1, r);
        s0 = std::mem::replace(&mut s1, s2);
        steps += 1;
    }
    (r0, r1, s0, s1, steps)
}

/// Returns (g, u) with u * b ≡ g (mod a), g = gcd(a, b), for a > 0.
pub fn xgcd_mod(a: &BigInt, b: &BigInt) -> (BigInt, BigInt) {
    let bm = b.mod_floor(a);
    if bm.is_zero() {
        return (a.clone(), BigInt::zero());
    }
    let (g, _, u, _, _) = euclid01(a, &bm, &BigInt::zero());
    (g, u)
}

/// Euclid from cofactors (0, 1): allocation-free fixed-width path when the
/// inputs fit, BigInt Lehmer otherwise. Identical outputs (differentially tested).
pub fn euclid01(r0: &BigInt, r1: &BigInt, stop: &BigInt) -> (BigInt, BigInt, BigInt, BigInt, u32) {
    if r0.bits() <= crate::fixed::MAX_IN_BITS {
        crate::fixed::euclid01(r0, r1, stop)
    } else {
        euclid(r0.clone(), r1.clone(), BigInt::zero(), BigInt::one(), stop)
    }
}
