//! Per-operation certificates for translation validation in Lean (`lean/TSR/CertCheck.lean`).
//!
//! `nudupl_cert` / `nucomp_cert` run EXACTLY the same arithmetic as `nudupl` / `nucomp` and also
//! emit every intermediate value the Lean theorems quantify over. The Lean checker verifies those
//! values satisfy the theorems' hypotheses and that Lean's proven reduction of the fast output equals
//! the result Rust returned. Its soundness theorem then gives, for that very call:
//!     Rust's result = reduceFull(textbook Dirichlet product).
//! Values the code does not keep (y, k, t, Y, dd) are recovered from their defining identities; if
//! anything is inconsistent the Lean check fails, so the emitter cannot make a wrong run pass.

use crate::{lehmer, nucomp, nudupl, Ctx, Form};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};

fn line(tag: &str, xs: &[&BigInt]) -> String {
    let mut s = String::from(tag);
    for x in xs {
        s.push(' ');
        s.push_str(&x.to_string());
    }
    s
}

fn parteucl(l: &BigInt, a: BigInt, b: BigInt) -> (BigInt, BigInt, BigInt, BigInt, u32) {
    let (d, mut v3, v, mut v2, z) = lehmer::euclid01(&a, &b, l);
    if z % 2 == 1 {
        v2 = -v2;
        v3 = -v3;
    }
    (v, d, v2, v3, z)
}

/// DUP a b c  d1 A B u y C k z v d v2 v3 e g g0  ra rb rc
pub fn nudupl_cert(ctx: &Ctx, f: &Form) -> (Form, String) {
    let (a, b, c) = (&f.a, &f.b, &f.c);
    let (d1, u) = lehmer::xgcd_mod(a, b);
    let big_a = a / &d1;
    let big_b = b / &d1;
    let y = (&u * &big_b - 1) / &big_a; // u·B = 1 + y·A
    let cc = (-(c * &u)).mod_floor(&big_a);
    let k = (&cc + c * &u) / &big_a; // C = −c·u + k·A
    let g0 = (&big_b * &cc + c) / &big_a; // g0·A = B·C + c
    let (v, d, v2, v3, z) = parteucl(&ctx.l, big_a.clone(), cc.clone());
    let (e, g) = if z == 0 {
        (BigInt::zero(), BigInt::zero())
    } else {
        let e = (c * &v + &big_b * &d) / &big_a;
        let g = (&e * &v2 - &big_b) / &v;
        (e, g)
    };
    let out = nudupl(ctx, f); // the production routine's actual result
    let zb = BigInt::from(z);
    let l = line("DUP", &[a, b, c, &d1, &big_a, &big_b, &u, &y, &cc, &k, &zb, &v, &d, &v2, &v3, &e, &g, &g0, &out.a, &out.b, &out.c]);
    (out, l)
}

/// COM a1 b1 c1 a2 b2 c2  d1 v1 v2 sd dd n y1 t x2 Y k r z pv pd pv2 pv3 bq e f g cF  ra rb rc
/// (inputs already ordered so that a1 >= a2, as the production routine does)
pub fn nucomp_cert(ctx: &Ctx, f1: &Form, f2: &Form) -> (Form, String) {
    let out = nucomp(ctx, f1, f2);
    let (f1, f2) = if f1.a < f2.a { (f2, f1) } else { (f1, f2) };
    let (a1, b1, c1) = (&f1.a, &f1.b, &f1.c);
    let (a2, b2, c2) = (&f2.a, &f2.b, &f2.c);
    let s: BigInt = (b1 + b2) >> 1usize;
    let n: BigInt = b2 - &s;
    let (d, y1) = lehmer::xgcd_mod(a1, a2);
    let (d1, x2, y2) = if (&s % &d).is_zero() {
        (d.clone(), BigInt::zero(), -BigInt::one())
    } else {
        let eg = s.extended_gcd(&d);
        (eg.gcd, eg.x, -eg.y)
    };
    let big_y = -&y2;
    let v1 = a1 / &d1;
    let v2 = a2 / &d1;
    let sd = &s / &d1;
    let dd = &d / &d1;
    let t = (&y1 * &v2 - &dd) / &v1; // y1·v2 = dd + t·v1
    let r = (&y1 * &y2 * &n - &x2 * c2).mod_floor(&v1);
    let k = (&r - (-(&y1 * &big_y * &n) - &x2 * c2)) / &v1; // r = −y1·Y·n − x2·c2 + k·v1
    let (pv, pd, pv2, pv3, z) = parteucl(&ctx.l, v1.clone(), r.clone());
    let bf = &d1 * &sd + &n + BigInt::from(2) * &v2 * &r;
    let disc = (&d1 * &sd + &n).pow(2) - BigInt::from(4) * (&d1 * &v2) * c2;
    let c_f = (&bf * &bf - &disc) / (BigInt::from(4) * &v1 * &v2);
    let (bq, e, f, g) = if z == 0 {
        (BigInt::zero(), BigInt::zero(), BigInt::zero(), BigInt::zero())
    } else {
        let bq = (&v2 * &pd + &n * &pv) / &v1;
        let e = (&sd * &pd + c2 * &pv) / &v1;
        let f = (&bq * &pv3 + &n) / &pd;
        let g = (&e * &pv2 - &sd) / &pv;
        (bq, e, f, g)
    };
    let zb = BigInt::from(z);
    let l = line("COM", &[a1, b1, c1, a2, b2, c2, &d1, &v1, &v2, &sd, &dd, &n, &y1, &t, &x2, &big_y, &k, &r, &zb,
                  &pv, &pd, &pv2, &pv3, &bq, &e, &f, &g, &c_f, &out.a, &out.b, &out.c]);
    (out, l)
}
