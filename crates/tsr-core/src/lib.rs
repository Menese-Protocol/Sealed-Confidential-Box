//! The dependency-free fixed-width core of `tsr-cl/src/fixed.rs`: multi-limb linear combinations and the
//! double-word Lehmer matrix with the project's derived acceptance rule. No allocation, no external crates:
//! this is the unit translated to Lean by hax (Aeneas backend; `proofs/lean/`), and the production code
//! calls these exact functions.

pub const N: usize = 20;
pub type Limbs = [u64; N];

/// p*x + q*y over the low `n` limbs (inputs zero above n-1; must not overflow).
pub fn lin_add_n(p: u64, x: &Limbs, q: u64, y: &Limbs, n: usize) -> Limbs {
    let mut out = [0u64; N];
    let (mut c1, mut c2, mut c3) = (0u64, 0u64, 0u64);
    for i in 0..n {
        let t1 = (p as u128) * (x[i] as u128) + c1 as u128;
        let t2 = (q as u128) * (y[i] as u128) + c2 as u128;
        c1 = (t1 >> 64) as u64;
        c2 = (t2 >> 64) as u64;
        let s = (t1 as u64 as u128) + (t2 as u64 as u128) + c3 as u128;
        out[i] = s as u64;
        c3 = (s >> 64) as u64;
    }
    if n < N {
        out[n] = 0;
    }
    debug_assert!(c1 == 0 && c2 == 0 && c3 == 0, "lin_add overflow");
    out
}


/// p*x - q*y over the low `n` limbs (caller guarantees p*x >= q*y).
pub fn lin_sub_n(p: u64, x: &Limbs, q: u64, y: &Limbs, n: usize) -> Limbs {
    let mut out = [0u64; N];
    let (mut c1, mut c2) = (0u64, 0u64);
    let mut borrow = 0u64;
    for i in 0..n {
        let t1 = (p as u128) * (x[i] as u128) + c1 as u128;
        let t2 = (q as u128) * (y[i] as u128) + c2 as u128;
        c1 = (t1 >> 64) as u64;
        c2 = (t2 >> 64) as u64;
        let (d, b1) = (t1 as u64).overflowing_sub(t2 as u64);
        let (d, b2) = d.overflowing_sub(borrow);
        out[i] = d;
        borrow = (b1 as u64) + (b2 as u64);
    }
    // p*X - q*Y = OUT + 2^(64n)*(c1 - c2 - borrow); the result fits in n limbs iff c1 = c2 + borrow.
    // (A high-word carry can be cancelled by a low-word borrow, e.g. 2*2^63 - 1*1.)
    debug_assert!(c1 as u128 == c2 as u128 + borrow as u128, "lin_sub negative/overflow");
    out
}

/// Exact quotient floor(x / y), y > 0. Small quotients (the common case, Gauss–Kuzmin) by subtraction.
pub fn quot(x: u128, y: u128) -> u128 {
    if (x >> 3) < y {
        let mut r = x;
        let mut q = 0u128;
        while r >= y {
            r -= y;
            q += 1;
        }
        q
    } else {
        x / y
    }
}

pub fn lehmer_matrix2(mut x: u128, mut y: u128, exact: bool, stop_hi: Option<u128>) -> (u64, u64, u64, u64, bool, bool, u32) {
    // Cofactor MAGNITUDES. The signed matrix after k steps is (+A, −B; −C, +D) for even k and
    // (−A, +B; +C, −D) for odd k (signs alternate: proved in Lean, LInv.sac/sbd), so the signed update
    // a − q·c has magnitude A + q·C and no i128 arithmetic is needed.
    const LIM: u64 = 1u64 << 62;
    let (mut a, mut b, mut c, mut d) = (1u64, 0u64, 0u64, 1u64);
    let mut k = 0u32;
    while y != 0 {
        let m_cur = (if c > d { c } else { d }) as u128;
        if let Some(sh) = stop_hi {
            if exact {
                if y <= sh {
                    break;
                }
            } else if y <= m_cur || y - m_cur - 1 <= sh {
                // == `y < m_cur || y - m_cur <= sh + 1` wherever that does not overflow, and the intended
                // comparison when sh = u128::MAX (where `sh + 1` would wrap): total on all inputs.
                break;
            }
        }
        let q = quot(x, y);
        if q >= LIM as u128 {
            break;
        }
        let nc = a as u128 + q * c as u128;
        let nd = b as u128 + q * d as u128;
        let m_new = if nc > nd { nc } else { nd };
        if m_new >= LIM as u128 {
            break;
        }
        let ny = x - q * y;
        if !exact && (ny < m_new || y - ny < m_cur + m_new) {
            break;
        }
        a = c;
        b = d;
        c = nc as u64;
        d = nd as u64;
        x = y;
        y = ny;
        k += 1;
    }
    // b > 0 iff B ≠ 0 and k is odd; d > 0 iff D ≠ 0 and k is even
    (a, b, c, d, b != 0 && k % 2 == 1, d != 0 && k % 2 == 0, k)
}

