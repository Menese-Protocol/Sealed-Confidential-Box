//! tsr-cl — fast class-group arithmetic for Threshold Secret Registers.
//!
//! Phase A (this file): faster *algorithms* (NUDUPL squaring, sliding-window
//! exponentiation) on `num-bigint`, oracle-checked against `menese-classgroup`
//! and PARI/GP. Phase B replaces the big-integer layer with fixed-width limbs.
//!
//! Forms are positive definite binary quadratic forms (a, b, c) with negative
//! discriminant D = b^2 - 4ac. Reduced forms are unique per class:
//! |b| <= a <= c, and b >= 0 if |b| == a or a == c.

pub mod cert;
pub mod cl;
pub mod dkg;
pub mod fixed;
pub mod lehmer;
pub mod registers;
pub mod robust;
pub mod consistency;
pub mod setup;
pub mod threshold;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Form {
    pub a: BigInt,
    pub b: BigInt,
    pub c: BigInt,
}

/// Per-discriminant constants, computed once.
#[derive(Clone, Debug)]
pub struct Ctx {
    pub disc: BigInt,
    /// NUCOMP/NUDUPL partial-reduction bound L = floor((|D|/4)^(1/4)).
    pub l: BigInt,
    /// Where the partial Euclid actually stops (|r| <= l_stop). Any value gives the correct class
    /// (SameClass.lean assumes nothing about the stop) and the final `reduce` is proved; a stop above L
    /// trades partial-Euclid steps for reduction steps. Default: l_stop = L.
    pub l_stop: BigInt,
}

impl Ctx {
    pub fn new(disc: BigInt) -> Self {
        assert!(disc.is_negative(), "discriminant must be negative");
        let quarter: BigInt = (-&disc) >> 2usize;
        let l = quarter.nth_root(4);
        Ctx { disc, l_stop: l.clone(), l }
    }

    /// Same discriminant, partial Euclid stopping at |r| < 2^(bits(L) + slack).
    pub fn with_stop_slack(disc: BigInt, slack: u64) -> Self {
        let mut c = Ctx::new(disc);
        c.l_stop = (BigInt::one() << (c.l.bits() + slack)) - 1;
        c
    }

    pub fn identity(&self) -> Form {
        // (1, b, c) with b = D mod 2, c = (b^2 - D)/4
        let b: BigInt = if self.disc.is_odd() { BigInt::one() } else { BigInt::zero() };
        let c = (&b * &b - &self.disc) >> 2usize;
        Form { a: BigInt::one(), b, c }
    }
}

impl Form {
    pub fn new(a: BigInt, b: BigInt, c: BigInt) -> Self {
        Form { a, b, c }
    }
    pub fn discriminant(&self) -> BigInt {
        &self.b * &self.b - ((&self.a * &self.c) << 2usize)
    }
    pub fn inverse(&self) -> Form {
        reduce(Form { a: self.a.clone(), b: -&self.b, c: self.c.clone() })
    }
}

/// Normalize b into (-a, a], adjusting c to keep the discriminant.
#[inline]
fn normalize(f: &mut Form) {
    let a = &f.a;
    if -a < f.b && f.b <= *a {
        return;
    }
    // r = floor((a - b) / 2a); b' = b + 2ra; c' = a r^2 + b r + c
    let two_a: BigInt = a << 1usize;
    let r = (a - &f.b).div_floor(&two_a);
    let c_new = (a * &r + &f.b) * &r + &f.c;
    f.b += &two_a * &r;
    f.c = c_new;
}

/// Full reduction to the unique reduced representative.
pub fn reduce(f: Form) -> Form {
    reduce_counted(f).0
}

/// Reduction, also returning the number of (swap + normalize) steps taken.
pub fn reduce_counted(mut f: Form) -> (Form, u32) {
    let mut steps = 0u32;
    normalize(&mut f);
    while f.a > f.c || (f.a == f.c && f.b.is_negative()) {
        std::mem::swap(&mut f.a, &mut f.c);
        f.b = -&f.b;
        normalize(&mut f);
        steps += 1;
    }
    (f, steps)
}

/// Plain Dirichlet composition followed by reduction (reference path, used for
/// non-squaring multiplies until NUCOMP lands).
pub fn compose(ctx: &Ctx, f1: &Form, f2: &Form) -> Form {
    // s = (b1 + b2)/2 ; (n, x, y, z) with n = gcd(a1, a2, s) = x a1 + y a2 + z s
    let s: BigInt = (&f1.b + &f2.b) >> 1usize;
    // g1 = x1 a1 + y1 a2 via Lehmer
    let (g1, y1) = lehmer::xgcd_mod(&f1.a, &f2.a);
    let x1 = (&g1 - &y1 * &f2.a) / &f1.a;
    let g2 = g1.extended_gcd(&s); // g1 is tiny in practice
    let n = g2.gcd;
    let x = &g2.x * &x1;
    let y = &g2.x * &y1;
    let z = g2.y;
    let a = (&f1.a * &f2.a) / (&n * &n);
    let half = (&f1.b * &f2.b + &ctx.disc) >> 1usize;
    let b_num = &f1.a * &f2.b * &x + &f2.a * &f1.b * &y + &z * half;
    let mut b = b_num / &n;
    let two_a: BigInt = &a << 1usize;
    b = b.mod_floor(&two_a);
    let c = (&b * &b - &ctx.disc) / (&a << 2usize);
    reduce(Form { a, b, c })
}

/// Partial extended Euclid (Cohen, Sub-algorithm PARTEUCL). Runs the
/// continued-fraction expansion of (d, v3) until |v3| <= L.
/// Returns (v, d, v2, v3, z) with z the number of steps.
fn parteucl(l: &BigInt, a: BigInt, b: BigInt) -> (BigInt, BigInt, BigInt, BigInt, u32) {
    let (d, mut v3, v, mut v2, z) = lehmer::euclid01(&a, &b, l);
    if z % 2 == 1 {
        v2 = -v2;
        v3 = -v3;
    }
    (v, d, v2, v3, z)
}

/// NUDUPL: square a reduced form (Shanks; Cohen Algorithm 5.4.8), keeping
/// intermediate numbers about half the size of plain composition.
pub fn nudupl(ctx: &Ctx, f: &Form) -> Form {
    reduce(nudupl_unreduced(ctx, f))
}

/// NUDUPL before the final reduction (same class as f²; exposed for cost accounting).
pub fn nudupl_unreduced(ctx: &Ctx, f: &Form) -> Form {
    let (a, b, c) = (&f.a, &f.b, &f.c);
    // u b + v a = d1 = gcd(b, a)
    let (d1, u) = lehmer::xgcd_mod(a, b);
    let big_a = a / &d1;
    let big_b = b / &d1;
    let cc = (-(c * &u)).mod_floor(&big_a);
    let (v, d, v2, v3, z) = parteucl(&ctx.l_stop, big_a.clone(), cc);
    let (a2, b2, c2);
    if z == 0 {
        let g = (&big_b * &v3 + c) / &d;
        let sq_a = &d * &d;
        let sq_c = &v3 * &v3;
        let dv: BigInt = &d + &v3;
        b2 = b + &dv * &dv - &sq_a - &sq_c;
        a2 = sq_a;
        c2 = sq_c + &g * &d1;
    } else {
        let e = (c * &v + &big_b * &d) / &big_a;
        let g = (&e * &v2 - &big_b) / &v;
        let mut bb = &e * &v2 + &v * &g;
        let (mut vv, mut vv2) = (v, v2);
        if !d1.is_one() {
            bb *= &d1;
            vv *= &d1;
            vv2 *= &d1;
        }
        let sq_a = &d * &d;
        let sq_c = &v3 * &v3;
        let dv: BigInt = &d + &v3;
        b2 = bb + &dv * &dv - &sq_a - &sq_c;
        a2 = sq_a + &e * &vv;
        c2 = sq_c + &g * &vv2;
    }
    Form { a: a2, b: b2, c: c2 }
}

/// NUCOMP: multiply two reduced forms of the same discriminant (Shanks–Atkin;
/// structure of Cohen Algorithm 5.4.9). Derived so that with f1 == f2 it reduces
/// exactly to `nudupl`; correctness of the general case is established by the
/// oracle tests (tests/oracle_menese.rs, PARI cross-check).
pub fn nucomp(ctx: &Ctx, f1: &Form, f2: &Form) -> Form {
    let (f1, f2) = if f1.a < f2.a { (f2, f1) } else { (f1, f2) };
    let (a1, b1) = (&f1.a, &f1.b);
    let (a2, b2, c2) = (&f2.a, &f2.b, &f2.c);
    let s: BigInt = (b1 + b2) >> 1usize;
    let n: BigInt = b2 - &s;

    // First Euclidean step: y1 a2 ≡ d (mod a1), d = gcd(a1, a2).
    // (If a2 | a1 with a2 < a1 this gives y1 = 1; if a1 == a2 it gives y1 = 0.)
    let (d, y1) = lehmer::xgcd_mod(a1, a2);
    // Second Euclidean step: x2 s + y2 d = d1 = gcd(s, d), then y2 <- -y2.
    let (d1, x2, y2) = if (&s % &d).is_zero() {
        (d.clone(), BigInt::zero(), -BigInt::one())
    } else {
        let eg = s.extended_gcd(&d); // d is tiny in practice
        (eg.gcd, eg.x, -eg.y)
    };

    let v1 = a1 / &d1;
    let v2 = a2 / &d1;
    let r = (&y1 * &y2 * &n - &x2 * c2).mod_floor(&v1);
    let (pv, pd, pv2, pv3, z) = parteucl(&ctx.l_stop, v1.clone(), r);

    let (a3, b3, c3);
    if z == 0 {
        // No partial-reduction steps: this is plain Dirichlet composition.
        // a3 = v1 v2 (= pd v2), b3 from the cofactor r; c3 follows exactly from the
        // discriminant. (Only hit when a1/d1 <= L, i.e. a small input form.)
        let q1 = &v2 * &pv3;
        a3 = &pd * &v2;
        b3 = (&q1 << 1usize) + b2;
        let num = &b3 * &b3 - &ctx.disc;
        let den: BigInt = &a3 << 2usize;
        let (cq, cr) = num.div_rem(&den);
        assert!(cr.is_zero(), "NUCOMP z=0: b3 inconsistent with discriminant");
        c3 = cq;
    } else {
        // With d1 > 1 the roles of s and B in NUDUPL map to s/d1 (exact: d1 | s).
        let sd = if d1.is_one() { s.clone() } else { &s / &d1 };
        let bq = (&v2 * &pd + &n * &pv) / &v1;
        let e = (&sd * &pd + c2 * &pv) / &v1;
        let q3 = &e * &pv2;
        let q4 = &q3 - &sd;
        let q1 = &bq * &pv3;
        let q2 = &q1 + &n;
        let f = &q2 / &pd;
        let g = &q4 / &pv;
        let (mut sv, mut sv2) = (pv, pv2);
        if !d1.is_one() {
            sv *= &d1;
            sv2 *= &d1;
        }
        a3 = &pd * &bq + &e * &sv;
        c3 = &pv3 * &f + &g * &sv2;
        b3 = &q1 + &q2 + &d1 * (&q3 + &q4);
    }
    reduce(Form { a: a3, b: b3, c: c3 })
}

/// f^e, left-to-right sliding window (width w) with NUDUPL squarings and
/// NUCOMP multiplies. Precomputes the odd powers f, f^3, ..., f^(2^w - 1).
pub fn pow(ctx: &Ctx, f: &Form, e: &num_bigint::BigUint) -> Form {
    const W: u64 = 5;
    let bits = e.bits();
    if bits == 0 {
        return ctx.identity();
    }
    // A base with a tiny `a` (e.g. the CL generator, a = 3) makes each multiply
    // almost free, so plain square-and-multiply beats windowing (measured).
    if f.a.bits() <= 64 {
        let mut r = ctx.identity();
        for i in (0..bits).rev() {
            r = nudupl(ctx, &r);
            if e.bit(i) {
                r = compose(ctx, &r, f);
            }
        }
        return r;
    }
    let f2 = nudupl(ctx, f);
    let mut odd = Vec::with_capacity(1 << (W - 1));
    odd.push(f.clone());
    for i in 1..(1usize << (W - 1)) {
        let next = nucomp(ctx, &odd[i - 1], &f2);
        odd.push(next);
    }
    let mut r = ctx.identity();
    let mut started = false;
    let mut i = bits as i64 - 1;
    while i >= 0 {
        if !e.bit(i as u64) {
            if started {
                r = nudupl(ctx, &r);
            }
            i -= 1;
            continue;
        }
        // window [j, i] ending in a 1 bit, at most W bits long
        let mut j = (i - W as i64 + 1).max(0);
        while !e.bit(j as u64) {
            j += 1;
        }
        let mut val = 0usize;
        for k in (j..=i).rev() {
            val = (val << 1) | e.bit(k as u64) as usize;
            if started {
                r = nudupl(ctx, &r);
            }
        }
        r = if started { nucomp(ctx, &r, &odd[val >> 1]) } else { odd[val >> 1].clone() };
        started = true;
        i = j - 1;
    }
    r
}
