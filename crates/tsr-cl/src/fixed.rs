//! Fixed-width, allocation-free unsigned integers and a Lehmer extended Euclid
//! built on them (step B.1 of the raw-primitives plan).
//!
//! Sign handling: in Euclid's algorithm the cofactor sequence s_0 = 0, s_1 = 1,
//! s_{i+1} = s_{i-1} - q_i s_i strictly alternates in sign, so
//! |s_{i+1}| = |s_{i-1}| + q_i |s_i|. We therefore track MAGNITUDES only and
//! restore signs from the step-count parity at the end: s_t > 0 iff t is odd.
//! A Lehmer matrix [[A, B], [C, D]] is a product of such steps, so
//! |A s0 + B s1| = |A||s0| + |B||s1| for cofactors, while for remainders
//! (which stay non-negative) A r0 + B r1 is a difference of two magnitudes.

use num_bigint::{BigInt, BigUint, Sign};
use std::cmp::Ordering;
use std::sync::atomic::{AtomicU64, Ordering as AO};
/// Research counters: batches, quotient steps taken in batches, fallback single steps.
pub static STAT_BATCH: AtomicU64 = AtomicU64::new(0);
pub static STAT_STEPS: AtomicU64 = AtomicU64::new(0);
pub static STAT_SINGLE: AtomicU64 = AtomicU64::new(0);

/// Limbs: 20 x 64 = 1280 bits. Inputs are limited to `MAX_IN_BITS` so that
/// products by a 64-bit Lehmer coefficient never overflow.
pub const N: usize = tsr_core::N;
pub const MAX_IN_BITS: u64 = (N as u64) * 64 - 66;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct U {
    pub l: [u64; N], // little-endian
}

impl U {
    pub const ZERO: U = U { l: [0; N] };

    pub fn from_u64(x: u64) -> U {
        let mut u = U::ZERO;
        u.l[0] = x;
        u
    }

    pub fn from_big(x: &BigUint) -> U {
        assert!(x.bits() <= MAX_IN_BITS, "fixed::U input too large: {} bits", x.bits());
        let mut u = U::ZERO;
        for (i, d) in x.iter_u64_digits().enumerate() {
            u.l[i] = d;
        }
        u
    }

    pub fn to_big(&self) -> BigUint {
        let n = ((self.bits() + 63) / 64) as usize;
        let mut v: Vec<u32> = Vec::with_capacity(2 * n);
        for d in &self.l[..n] {
            v.push(*d as u32);
            v.push((*d >> 32) as u32);
        }
        BigUint::new(v)
    }

    #[inline]
    pub fn bits(&self) -> u64 {
        for i in (0..N).rev() {
            if self.l[i] != 0 {
                return (i as u64) * 64 + (64 - self.l[i].leading_zeros() as u64);
            }
        }
        0
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.l.iter().all(|&d| d == 0)
    }

    #[inline]
    pub fn cmp(&self, o: &U) -> Ordering {
        for i in (0..N).rev() {
            match self.l[i].cmp(&o.l[i]) {
                Ordering::Equal => continue,
                x => return x,
            }
        }
        Ordering::Equal
    }

    /// floor(self / 2^shift) truncated to 64 bits (caller guarantees it fits).
    #[inline]
    pub fn shr_u64(&self, shift: u64) -> u64 {
        let w = (shift / 64) as usize;
        let b = (shift % 64) as u32;
        let lo = if w < N { self.l[w] } else { 0 };
        let hi = if w + 1 < N { self.l[w + 1] } else { 0 };
        if b == 0 {
            lo
        } else {
            (lo >> b) | (hi << (64 - b))
        }
    }

    /// floor(self / 2^shift) truncated to 128 bits.
    #[inline]
    pub fn shr_u128(&self, shift: u64) -> u128 {
        (self.shr_u64(shift) as u128) | ((self.shr_u64(shift + 64) as u128) << 64)
    }

    /// Number of limbs in use.
    #[inline]
    pub fn len(&self) -> usize {
        ((self.bits() + 63) / 64) as usize
    }

    /// p*x + q*y (magnitudes; must fit).
    #[inline]
    pub fn lin_add(p: u64, x: &U, q: u64, y: &U) -> U {
        let n = (x.len().max(y.len()) + 1).min(N);
        U::lin_add_n(p, x, q, y, n)
    }

    /// p*x + q*y over the low `n` limbs (inputs must be zero above n-1).
    #[inline]
    pub fn lin_add_n(p: u64, x: &U, q: u64, y: &U, n: usize) -> U {
        U { l: tsr_core::lin_add_n(p, &x.l, q, &y.l, n) }
    }

    /// p*x - q*y (magnitudes; caller guarantees p*x >= q*y).
    #[inline]
    pub fn lin_sub(p: u64, x: &U, q: u64, y: &U) -> U {
        let n = (x.len().max(y.len()) + 1).min(N);
        U::lin_sub_n(p, x, q, y, n)
    }

    /// p*x - q*y over the low `n` limbs.
    #[inline]
    pub fn lin_sub_n(p: u64, x: &U, q: u64, y: &U, n: usize) -> U {
        U { l: tsr_core::lin_sub_n(p, &x.l, q, &y.l, n) }
    }
}

/// Double-word Lehmer matrix with the derived acceptance rule: the extracted, Lean-verified core.
pub use tsr_core::lehmer_matrix2;

/// One exact Euclid step via BigUint (rare: huge quotient).
fn slow_step(r0: &mut U, r1: &mut U, s0: &mut U, s1: &mut U) {
    let (b0, b1) = (r0.to_big(), r1.to_big());
    let q = &b0 / &b1;
    let r = &b0 - &q * &b1;
    let ns = &s0.to_big() + &q * &s1.to_big(); // magnitude rule
    *r0 = *r1;
    *r1 = U::from_big(&r);
    *s0 = *s1;
    *s1 = U::from_big(&ns);
}

/// Exact single step when the quotient fits in 64 bits.
#[inline]
fn small_step(r0: &mut U, r1: &mut U, s0: &mut U, s1: &mut U) -> bool {
    let b0 = r0.bits();
    let b1 = r1.bits();
    if b0 > b1 + 62 {
        return false;
    }
    let shift = b0.saturating_sub(127);
    let xh = r0.shr_u128(shift);
    let yh = r1.shr_u128(shift);
    if yh == 0 {
        return false;
    }
    // estimate, then correct downward/upward
    let qe = xh / yh;
    if qe > u64::MAX as u128 {
        return false;
    }
    let mut q = qe as u64;
    loop {
        // need q*r1 <= r0
        let prod = U::lin_add(q, r1, 0, &U::ZERO);
        if prod.cmp(r0) == Ordering::Greater {
            q -= 1;
            continue;
        }
        let r = U::lin_sub(1, r0, q, r1);
        if r.cmp(r1) != Ordering::Less {
            q += 1;
            continue;
        }
        let ns = U::lin_add(1, s0, q, s1);
        *r0 = *r1;
        *r1 = r;
        *s0 = *s1;
        *s1 = ns;
        return true;
    }
}

/// Extended Euclid on (r0, r1), r0 > r1 >= 0, starting cofactors (0, 1),
/// stopping once r1 <= stop. Same contract as `lehmer::euclid` with s0 = 0, s1 = 1.
pub fn euclid01(r0: &BigInt, r1: &BigInt, stop: &BigInt) -> (BigInt, BigInt, BigInt, BigInt, u32) {
    let mut r0 = U::from_big(r0.magnitude());
    let mut r1 = U::from_big(r1.magnitude());
    let stop_u = U::from_big(stop.magnitude());
    let mut s0 = U::ZERO;
    let mut s1 = U::from_u64(1);
    let mut steps = 0u32;
    while r1.cmp(&stop_u) == Ordering::Greater && !r1.is_zero() {
        let rb = r0.bits();
        let mut progressed = false;
        let (x, y, exact, shift) = if rb > 126 {
            let sh = rb - 126;
            (r0.shr_u128(sh), r1.shr_u128(sh), false, sh)
        } else {
            (r0.shr_u128(0), r1.shr_u128(0), true, 0)
        };
        let stop_hi = if stop_u.is_zero() { None } else { Some(stop_u.shr_u128(shift)) };
        let (a, b, c, d, b_pos, d_pos, k) = lehmer_matrix2(x, y, exact, stop_hi);
        if k > 0 {
            // remainders stay >= 0: A r0 + B r1 and C r0 + D r1, each a difference
            let nr0 = if b_pos { U::lin_sub(b, &r1, a, &r0) } else { U::lin_sub(a, &r0, b, &r1) };
            let nr1 = if d_pos { U::lin_sub(d, &r1, c, &r0) } else { U::lin_sub(c, &r0, d, &r1) };
            let ns0 = U::lin_add(a, &s0, b, &s1);
            let ns1 = U::lin_add(c, &s0, d, &s1);
            r0 = nr0;
            r1 = nr1;
            s0 = ns0;
            s1 = ns1;
            steps += k;
            progressed = true;
            STAT_BATCH.fetch_add(1, AO::Relaxed);
            STAT_STEPS.fetch_add(k as u64, AO::Relaxed);
        }
        if !progressed {
            STAT_SINGLE.fetch_add(1, AO::Relaxed);
            if !small_step(&mut r0, &mut r1, &mut s0, &mut s1) {
                slow_step(&mut r0, &mut r1, &mut s0, &mut s1);
            }
            steps += 1;
        }
    }
    // restore cofactor signs from parity: after t steps s0 = s_t, s1 = s_{t+1};
    // s_i > 0 iff i is odd (s_0 = 0).
    let sign_of = |i: u32| if i % 2 == 1 { Sign::Plus } else { Sign::Minus };
    let to_int = |u: &U, sg: Sign| {
        let m = u.to_big();
        if m.bits() == 0 { BigInt::from(0) } else { BigInt::from_biguint(sg, m) }
    };
    (
        BigInt::from_biguint(Sign::Plus, r0.to_big()),
        BigInt::from_biguint(Sign::Plus, r1.to_big()),
        to_int(&s0, sign_of(steps)),
        to_int(&s1, sign_of(steps + 1)),
        steps,
    )
}
