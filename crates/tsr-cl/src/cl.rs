//! CL (Castagnos–Laguillaumie) encryption on the fast core.
//!
//! Plaintexts live in Z/q; the message is encoded in the kernel subgroup generated
//! by f = (q^2, q, (1 - Δ_K)/4), where f^m has a closed form (no exponentiation):
//!   f^m = (q^2, L·q, (L^2 - Δ_K)/4),  L = the odd representative in (-q, q] of
//!   m^{-1} mod q   (f^0 = identity).
//! Encryption: (c1, c2) = (g^r, h^r · f^m). Fixed bases g and h use precomputed
//! window tables so an exponentiation needs only ~bits/w multiplications.

use crate::{nucomp, nudupl, pow, reduce, Ctx, Form};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Zero};

/// f^m by the closed form. `q` odd prime, `delta_k` the fundamental discriminant.
pub fn f_pow(ctx: &Ctx, q: &BigUint, delta_k: &BigInt, m: &BigUint) -> Form {
    let m = m % q;
    if m.is_zero() {
        return ctx.identity();
    }
    let qi = BigInt::from(q.clone());
    // m^{-1} mod q (q prime): Fermat would be slow; use extended gcd.
    let eg = BigInt::from(m).extended_gcd(&qi);
    let mut l = eg.x.mod_floor(&qi); // in [0, q)
    if l.is_even() {
        l -= &qi; // odd representative in (-q, 0)
    }
    let a = &qi * &qi;
    let b = &l * &qi;
    let c = (&l * &l - delta_k) >> 2usize;
    reduce(Form { a, b, c })
}

/// Fixed-base exponentiation table: T[j][v] = base^(v · 2^(w·j)), v in 1..2^w.
pub struct FixedBase {
    w: usize,
    t: Vec<Vec<Form>>,
}

impl FixedBase {
    pub fn new(ctx: &Ctx, base: &Form, max_bits: u64, w: usize) -> Self {
        let windows = ((max_bits as usize) + w - 1) / w;
        let mut t = Vec::with_capacity(windows);
        let mut b = base.clone(); // base^(2^(w·j))
        for _ in 0..windows {
            let mut row = Vec::with_capacity((1 << w) - 1);
            row.push(b.clone());
            for v in 1..((1usize << w) - 1) {
                let next = nucomp(ctx, &row[v - 1], &b);
                row.push(next);
            }
            // advance b to b^(2^w)
            for _ in 0..w {
                b = nudupl(ctx, &b);
            }
            t.push(row);
        }
        FixedBase { w, t }
    }

    pub fn max_bits(&self) -> u64 {
        (self.t.len() * self.w) as u64
    }

    /// base^e with one multiplication per nonzero w-bit window.
    pub fn pow(&self, ctx: &Ctx, e: &BigUint) -> Form {
        assert!(e.bits() <= self.max_bits(), "exponent exceeds fixed-base table");
        let mut acc: Option<Form> = None;
        for (j, row) in self.t.iter().enumerate() {
            let mut v = 0usize;
            for k in 0..self.w {
                if e.bit((j * self.w + k) as u64) {
                    v |= 1 << k;
                }
            }
            if v != 0 {
                let x = &row[v - 1];
                acc = Some(match acc {
                    None => x.clone(),
                    Some(a) => nucomp(ctx, &a, x),
                });
            }
        }
        acc.unwrap_or_else(|| ctx.identity())
    }
}

/// Public CL parameters + a public key h, with fixed-base tables for g and h.
pub struct ClPublic {
    pub ctx: Ctx,
    pub q: BigUint,
    pub delta_k: BigInt,
    pub g: Form,
    pub h: Form,
    g_tab: FixedBase,
    h_tab: FixedBase,
}

impl ClPublic {
    pub fn new(delta_k: BigInt, delta_q: BigInt, q: BigUint, g: Form, h: Form, r_bits: u64, w: usize) -> Self {
        let ctx = Ctx::new(delta_q);
        let g_tab = FixedBase::new(&ctx, &g, r_bits, w);
        let h_tab = FixedBase::new(&ctx, &h, r_bits, w);
        ClPublic { ctx, q, delta_k, g, h, g_tab, h_tab }
    }

    pub fn encrypt(&self, m: &BigUint, r: &BigUint) -> (Form, Form) {
        let c1 = self.g_tab.pow(&self.ctx, r);
        let hr = self.h_tab.pow(&self.ctx, r);
        let fm = f_pow(&self.ctx, &self.q, &self.delta_k, m);
        let c2 = if fm == self.ctx.identity() { hr } else { nucomp(&self.ctx, &hr, &fm) };
        (c1, c2)
    }

    /// Homomorphic addition of ciphertexts.
    pub fn add(&self, x: &(Form, Form), y: &(Form, Form)) -> (Form, Form) {
        (nucomp(&self.ctx, &x.0, &y.0), nucomp(&self.ctx, &x.1, &y.1))
    }
}

/// Partial-decryption core: c1^sk (variable base, sliding window).
pub fn c1_pow(ctx: &Ctx, c1: &Form, sk: &BigUint) -> Form {
    pow(ctx, c1, sk)
}

/// Decrypt with the full secret key: m from c2 · (c1^sk)^{-1} = f^m.
pub fn decrypt(ctx: &Ctx, q: &BigUint, c: &(Form, Form), sk: &BigUint) -> BigUint {
    let s = c1_pow(ctx, &c.0, sk);
    let fm = nucomp(ctx, &c.1, &s.inverse());
    if fm == ctx.identity() {
        return BigUint::zero();
    }
    // f^m = (q^2, L q, .) with L ≡ m^{-1} (mod q): m = (b/q)^{-1} mod q
    let qi = BigInt::from(q.clone());
    let l = (&fm.b / &qi).mod_floor(&qi);
    let eg = l.extended_gcd(&qi);
    let m = eg.x.mod_floor(&qi);
    debug_assert!(!m.is_zero() || fm == ctx.identity());
    let _ = BigInt::one();
    m.to_biguint().unwrap()
}
