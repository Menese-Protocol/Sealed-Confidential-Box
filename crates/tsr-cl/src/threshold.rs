//! Threshold CL decryption over a class group of unknown order.
//!
//! The wrapping key sk is shared over the INTEGERS (the group order is unknown,
//! so shares cannot be reduced): P(z) = sk + a_1 z + ... + a_{t-1} z^{t-1}, node i
//! holds sk_i = P(i). With Δ = n!, the integer Lagrange coefficients at 0,
//!   λ_i = Δ · Π_{j∈S, j≠i} j / (j - i),
//! satisfy Σ λ_i sk_i = Δ·sk. Partial decryption d_i = c1^{sk_i}; combining
//! gives c1^{Δ sk}, and c2^Δ · (c1^{Δ sk})^{-1} = f^{Δ m}, from which m follows
//! (Δ is invertible mod q since q > n).
//!
//! `deal_integer_shares` is a trusted dealer, used only by the single-process prototype
//! example. The wrapping key itself comes from the class-group DKG in `dkg.rs`
//! (`run_dkg_pedersen`) and is moved between committees by `dkg::reshare`.

use crate::cl::f_pow;
use crate::{nucomp, pow, Ctx, Form};
use num_bigint::{BigInt, BigUint, RandBigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

pub fn factorial(n: u32) -> BigUint {
    (1..=n).fold(BigUint::one(), |acc, k| acc * k)
}

/// Trusted-dealer integer Shamir sharing (prototype only, see module note).
/// Coefficients carry `stat_bits` extra bits for statistical hiding.
pub fn deal_integer_shares(sk: &BigUint, n: u32, t: u32, coef_bits: u64) -> Vec<BigUint> {
    let mut rng = rand::thread_rng();
    let coefs: Vec<BigUint> = (1..t).map(|_| rng.gen_biguint(coef_bits)).collect();
    (1..=n)
        .map(|i| {
            let x = BigUint::from(i);
            let mut acc = BigUint::zero();
            for c in coefs.iter().rev() {
                acc = (acc + c) * &x;
            }
            acc + sk
        })
        .collect()
}

/// Integer Lagrange coefficient at 0 for node i (1-based) within set `s`, times Δ.
pub fn lagrange_int(i: u32, s: &[u32], delta: &BigUint) -> BigInt {
    let mut num = BigInt::from(delta.clone());
    let mut den = BigInt::one();
    for &j in s {
        if j != i {
            num *= BigInt::from(j);
            den *= BigInt::from(j as i64 - i as i64);
        }
    }
    let (qt, r) = num.div_rem(&den);
    assert!(r.is_zero(), "Δ·Lagrange not integral");
    qt
}

/// Node i's partial decryption of ciphertext (c1, c2): c1^{sk_i}.
pub fn partial_decrypt(ctx: &Ctx, c1: &Form, sk_i: &BigUint) -> Form {
    pow(ctx, c1, sk_i)
}

fn pow_signed(ctx: &Ctx, f: &Form, e: &BigInt) -> Form {
    let p = pow(ctx, f, e.magnitude());
    if e.sign() == Sign::Minus { p.inverse() } else { p }
}

/// Combine partials from set `s` and recover m (mod q). Returns None if the
/// combined value is not an element of <f> (wrong/insufficient partials).
pub fn combine_decrypt(
    ctx: &Ctx,
    q: &BigUint,
    delta_k: &BigInt,
    c2: &Form,
    s: &[u32],
    partials: &[Form],
    n: u32,
    scale: &BigUint,
) -> Option<BigUint> {
    // shares encode S·sk (S = `scale`), Lagrange gives Δ·S·sk: undo Δ·S at the end (invertible mod q)
    let delta = factorial(n) * scale;
    let mut acc = ctx.identity();
    for (k, &i) in s.iter().enumerate() {
        let li = lagrange_int(i, s, &factorial(n));
        acc = nucomp(ctx, &acc, &pow_signed(ctx, &partials[k], &li));
    }
    let c2d = pow(ctx, c2, &delta);
    let fm = nucomp(ctx, &c2d, &acc.inverse()); // f^{Δ m}
    if fm == ctx.identity() {
        return Some(BigUint::zero());
    }
    // decode via closed form: f^x = (q^2, L q, .), L ≡ x^{-1} (mod q)
    let qi = BigInt::from(q.clone());
    if fm.a != &qi * &qi || !(&fm.b % &qi).is_zero() {
        return None;
    }
    let l = (&fm.b / &qi).mod_floor(&qi);
    let x = l.extended_gcd(&qi).x.mod_floor(&qi); // = Δ m mod q
    // sanity: re-encode must reproduce fm exactly
    if f_pow(ctx, q, delta_k, &x.to_biguint().unwrap()) != fm {
        return None;
    }
    let dinv = BigInt::from(delta).extended_gcd(&qi).x.mod_floor(&qi);
    let m = (x * dinv).mod_floor(&qi);
    debug_assert!(!m.is_negative());
    Some(m.to_biguint().unwrap())
}
