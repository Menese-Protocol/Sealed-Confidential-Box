//! CL_HSM public setup for an arbitrary odd prime q (e.g. the Ed25519 group order).
//!
//! Construction (Castagnos–Laguillaumie, CT-RSA 2015), as in menese-classgroup:
//!   Δ_K = -q·q̃,  q̃ prime,  q·q̃ ≡ 3 (mod 4),  Jacobi(q / q̃) = -1,
//!   Δ_q = q^2 Δ_K,  f = (q^2, q, (1 - Δ_K)/4).
//! q̃ is derived deterministically from a domain-separated SHA-256 stream
//! (transparent setup: anyone can recompute it).
//!
//! Generator (textbook CL_HSM, same construction as BICYCL CL_HSMqk, non-compact):
//!   l = smallest prime with Kronecker(Δ_q / l) = 1, P_l its prime form in Cl(Δ_q),
//!   g = (P_l^2)^q   -- squaring and the q-th power put g in the subgroup G^q.
//! Exponent bound (randomness, secret keys): an upper bound on h(Δ_K) times 2^stat:
//!   h(Δ) < sqrt|Δ| · ln|Δ| / π   ⇒   bits ≈ bits(Δ_K)/2 + log2(ln|Δ_K|) + 40.
//! (`legacy_generator` keeps the earlier menese-classgroup-style choice for comparison.)

use crate::{nudupl, reduce, Ctx, Form};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Zero};
use sha2::{Digest, Sha256};

pub struct ClSetup {
    pub q: BigUint,
    pub delta_k: BigInt,
    pub delta_q: BigInt,
    pub g: Form,
    pub f: Form,
    /// Bit length for encryption randomness and secret keys: a bound on the class
    /// number of Δ_K times 2^40 (statistical distance), see module docs.
    pub r_bits: u64,
}

fn hash_stream(domain: &[u8], label: &[u8], attempt: u32, nbytes: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(nbytes);
    let mut ctr = 0u32;
    while out.len() < nbytes {
        let mut h = Sha256::new();
        h.update(domain);
        h.update(label);
        h.update(attempt.to_be_bytes());
        h.update(ctr.to_be_bytes());
        out.extend_from_slice(&h.finalize());
        ctr += 1;
    }
    out.truncate(nbytes);
    out
}

/// Jacobi symbol (a/n), n odd positive.
pub fn jacobi(a: &BigUint, n: &BigUint) -> i32 {
    let mut a = a % n;
    let mut n = n.clone();
    let mut t = 1i32;
    let three = BigUint::from(3u8);
    let five = BigUint::from(5u8);
    let eight = BigUint::from(8u8);
    let four = BigUint::from(4u8);
    while !a.is_zero() {
        while a.is_even() {
            a >>= 1;
            let r = &n % &eight;
            if r == three || r == five {
                t = -t;
            }
        }
        std::mem::swap(&mut a, &mut n);
        if (&a % &four) == three && (&n % &four) == three {
            t = -t;
        }
        a = &a % &n;
    }
    if n.is_one() { t } else { 0 }
}

/// Miller–Rabin with `rounds` bases derived from a hash of n (deterministic).
pub fn is_probable_prime(n: &BigUint, rounds: u32) -> bool {
    let two = BigUint::from(2u8);
    if n < &two {
        return false;
    }
    for p in [2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let p = BigUint::from(p);
        if n == &p {
            return true;
        }
        if (n % &p).is_zero() {
            return false;
        }
    }
    let n1 = n - 1u32;
    let s = n1.trailing_zeros().unwrap();
    let d = &n1 >> s;
    let nb = n.to_bytes_be();
    for i in 0..rounds {
        let mut a = BigUint::from_bytes_be(&hash_stream(&nb, b"mr-base", i, nb.len() + 8)) % (n - 3u32);
        a += 2u32;
        let mut x = a.modpow(&d, n);
        if x.is_one() || x == n1 {
            continue;
        }
        let mut comp = true;
        for _ in 1..s {
            x = x.modpow(&two, n);
            if x == n1 {
                comp = false;
                break;
            }
        }
        if comp {
            return false;
        }
    }
    true
}

impl ClSetup {
    pub fn generate(q: &BigUint, security_bits: u32, domain: &[u8]) -> ClSetup {
        let disc_bits: u64 = match security_bits {
            128 => 1827,
            192 => 2727,
            256 => 3597,
            _ => panic!("unsupported security level"),
        };
        // +1: a product of a q_bits and a qt_bits number can have q_bits+qt_bits-1 bits
        let qt_bits = (disc_bits - q.bits() + 1) as usize;
        let nbytes = (qt_bits + 7) / 8;
        let mut attempt = 0u32;
        let qtilde = loop {
            let mut buf = hash_stream(domain, b"tsr-cl-hsm-qtilde", attempt, nbytes);
            let excess = nbytes * 8 - qt_bits;
            buf[0] &= 0xff >> excess;
            buf[0] |= 1 << (7 - excess); // exact bit length
            let mut c = BigUint::from_bytes_be(&buf);
            // force q·q̃ ≡ 3 (mod 4)
            let want = if (q % 4u32) == BigUint::from(1u8) { 3u32 } else { 1u32 };
            let r = (&c % 4u32).to_u32_digits().first().copied().unwrap_or(0);
            c += (want + 4 - r) % 4;
            attempt += 1;
            if jacobi(q, &c) != -1 {
                continue;
            }
            if !is_probable_prime(&c, 40) {
                continue;
            }
            break c;
        };
        let delta_k = -BigInt::from(q * &qtilde);
        let qi = BigInt::from(q.clone());
        let delta_q = &delta_k * &qi * &qi;
        let ctx = Ctx::new(delta_q.clone());
        let f = reduce(Form::new(&qi * &qi, qi.clone(), (BigInt::one() - &delta_k) >> 2usize));
        let g = textbook_generator(&ctx, q);
        let r_bits = exponent_bound_bits(&delta_k, 40);
        ClSetup { q: q.clone(), delta_k, delta_q, g, f, r_bits }
    }
}

/// Legacy (menese-classgroup-style) generator, kept for comparison only.
pub fn legacy_generator(ctx: &Ctx) -> Form {
    let d = &ctx.disc;
    let id = ctx.identity();
    let mut p = 3u64;
    loop {
        if is_probable_prime(&BigUint::from(p), 8) {
            let four_p = BigInt::from(4 * p);
            let pi = p as i64;
            let mut b = -pi; // Δ odd ⇒ b odd (p odd)
            while b <= pi {
                let bb = BigInt::from(b);
                if (&bb * &bb - d).mod_floor(&four_p).is_zero() {
                    let c = (&bb * &bb - d) / &four_p;
                    let form = reduce(Form::new(BigInt::from(p), bb, c));
                    let mut x = form.clone();
                    let mut ok = form != id;
                    for _ in 0..64 {
                        x = nudupl(ctx, &x);
                        if x == id {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        return form;
                    }
                }
                b += 2;
            }
        }
        p += 2;
    }
}

/// bits of (sqrt|Δ_K| · ln|Δ_K| / π) · 2^stat, rounded up (safe upper bound).
pub fn exponent_bound_bits(delta_k: &BigInt, stat: u64) -> u64 {
    let b = delta_k.bits();
    let ln_d = (b as f64) * std::f64::consts::LN_2; // ln|Δ| <= bits·ln2
    let extra = (ln_d / std::f64::consts::PI).log2().ceil() as u64;
    (b + 1) / 2 + extra + stat
}

/// Prime form of norm l for discriminant Δ (requires Kronecker(Δ/l) = 1, l odd prime).
fn prime_form(ctx: &Ctx, l: u64) -> Option<Form> {
    let d = &ctx.disc;
    let four_l = BigInt::from(4 * l);
    let li = l as i64;
    // smallest POSITIVE odd b (Δ odd ⇒ b odd), matching PARI qfbprimeform / BICYCL
    let mut b = 1i64;
    while b <= li {
        let bb = BigInt::from(b);
        if (&bb * &bb - d).mod_floor(&four_l).is_zero() {
            let c = (&bb * &bb - d) / &four_l;
            return Some(reduce(Form::new(BigInt::from(l), bb, c)));
        }
        b += 2;
    }
    None
}

/// Textbook CL_HSM generator: g = (P_l^2)^q with l the smallest odd prime, l != q,
/// with Kronecker(Δ_q / l) = 1.
pub fn textbook_generator(ctx: &Ctx, q: &BigUint) -> Form {
    let mut l = 3u64;
    loop {
        let lb = BigUint::from(l);
        if is_probable_prime(&lb, 8) && &lb != q {
            let dm = ctx.disc.mod_floor(&BigInt::from(l)).to_biguint().unwrap();
            if jacobi(&dm, &lb) == 1 {
                let p = prime_form(ctx, l).expect("Kronecker = 1 must give a prime form");
                let sq = nudupl(ctx, &p);
                let g = crate::pow(ctx, &sq, q);
                assert!(g != ctx.identity(), "degenerate generator");
                return g;
            }
        }
        l += 2;
    }
}

/// Square root of a modulo an odd prime p (Tonelli–Shanks). None if a is a non-residue.
pub fn sqrt_mod_prime(a: &BigUint, p: &BigUint) -> Option<BigUint> {
    let a = a % p;
    if a.is_zero() {
        return Some(BigUint::zero());
    }
    let one = BigUint::one();
    let pm1 = p - 1u32;
    if a.modpow(&(&pm1 >> 1), p) != one {
        return None;
    }
    let s = pm1.trailing_zeros().unwrap();
    let qd = &pm1 >> s;
    // find a non-residue z
    let mut z = BigUint::from(2u32);
    while z.modpow(&(&pm1 >> 1), p) == one {
        z += 1u32;
    }
    let mut m = s;
    let mut c = z.modpow(&qd, p);
    let mut t = a.modpow(&qd, p);
    let mut r = a.modpow(&((&qd + 1u32) >> 1), p);
    while t != one {
        let mut i = 0u64;
        let mut tt = t.clone();
        while tt != one {
            tt = (&tt * &tt) % p;
            i += 1;
        }
        let b = c.modpow(&(BigUint::one() << (m - i - 1)), p);
        m = i;
        c = (&b * &b) % p;
        t = (&t * &c) % p;
        r = (&r * &b) % p;
    }
    Some(r)
}

/// Hash into G^q: an element with no known discrete-log relation to g (the class-group
/// analogue of ICP's hash2curve "generator_h"). p = first prime >= SHA-256 stream value
/// with Kronecker(Δ_q / p) = 1; prime form (p, b, c) with the odd b in (0, 2p) reduced;
/// output (P^2)^q. Returns (element, p) so the derivation can be reproduced (PARI).
pub fn hash_to_gq(ctx: &Ctx, q: &BigUint, domain: &[u8], label: &[u8]) -> (Form, BigUint) {
    let seed = BigUint::from_bytes_be(&hash_stream(domain, label, 0, 32));
    let mut p = seed | BigUint::one();
    loop {
        if is_probable_prime(&p, 40) && &p != q {
            let dm = ctx.disc.mod_floor(&BigInt::from(p.clone())).to_biguint().unwrap();
            if jacobi(&dm, &p) == 1 {
                let r = sqrt_mod_prime(&dm, &p).expect("residue");
                // b ≡ Δ (mod 2) and b^2 ≡ Δ (mod 4p): Δ odd ⇒ b odd
                let b = if (&r % 2u32).is_one() { r } else { &p - &r };
                let bi = BigInt::from(b);
                let pi = BigInt::from(p.clone());
                let num = &bi * &bi - &ctx.disc;
                let four_p: BigInt = &pi << 2usize;
                assert!(num.mod_floor(&four_p).is_zero(), "prime form b invalid");
                let c = num / four_p;
                let pf = reduce(Form::new(pi, bi, c));
                let g2 = crate::pow(ctx, &nudupl(ctx, &pf), q);
                assert!(g2 != ctx.identity());
                return (g2, p);
            }
        }
        p += 2u32;
    }
}
