//! The u64-magnitude lehmer_matrix2 must equal a direct signed-i128 reference implementation on every
//! output, including the sign flags, across exact/inexact modes and stop bounds.
use tsr_core::{lehmer_matrix2, quot};

fn reference_i128(mut x: u128, mut y: u128, exact: bool, stop_hi: Option<u128>) -> (u64, u64, u64, u64, bool, bool, u32) {
    const LIM: u128 = 1u128 << 62;
    let (mut a, mut b, mut c, mut d) = (1i128, 0i128, 0i128, 1i128);
    let mut k = 0u32;
    while y != 0 {
        let (ca, da) = (c.unsigned_abs(), d.unsigned_abs());
        let m_cur = if ca > da { ca } else { da };
        if let Some(sh) = stop_hi {
            if exact { if y <= sh { break; } } else if y <= m_cur || y - m_cur - 1 <= sh { break; }
        }
        let q = quot(x, y);
        if q >= LIM { break; }
        let qi = q as i128;
        let (nc, nd) = (a - qi * c, b - qi * d);
        let (nca, nda) = (nc.unsigned_abs(), nd.unsigned_abs());
        let m_new = if nca > nda { nca } else { nda };
        if m_new >= LIM { break; }
        let ny = x - q * y;
        if !exact && (ny < m_new || y - ny < m_cur + m_new) { break; }
        a = c; b = d; c = nc; d = nd; x = y; y = ny; k += 1;
    }
    (a.unsigned_abs() as u64, b.unsigned_abs() as u64, c.unsigned_abs() as u64, d.unsigned_abs() as u64, b > 0, d > 0, k)
}

#[test]
fn magnitude_version_equals_signed_reference() {
    let mut s = 0x243F6A8885A308D3u64;
    let mut next = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
    let (mut steps, mut flags) = (0u64, [0u32; 4]);
    for i in 0..1_000_000u32 {
        let w = |n: &mut dyn FnMut() -> u64| ((n() as u128) << 64) | n() as u128;
        let x = w(&mut next) >> (2 + next() % 60);
        let y = w(&mut next) >> (2 + next() % 90);
        let (x, y) = if x >= y { (x, y) } else { (y, x) };
        let exact = i % 2 == 0;
        let sh = match i % 4 { 0 | 1 => None, 2 => Some(w(&mut next) >> (40 + next() % 80)), _ => Some(u128::MAX >> (next() % 128)) };
        let (m, r) = (lehmer_matrix2(x, y, exact, sh), reference_i128(x, y, exact, sh));
        assert_eq!(m, r, "mismatch at x={x} y={y} exact={exact} stop={sh:?}");
        steps += r.6 as u64;
        flags[(r.4 as usize) * 2 + r.5 as usize] += 1;
    }
    // b·d ≤ 0 with d ≠ 0 (Lean LInv.sbd): only (b>0, d≤0) and (b≤0, d>0) can occur, and both must
    assert!(flags[0] == 0 && flags[3] == 0 && flags[1] > 0 && flags[2] > 0, "sign flags: {flags:?}");
    println!("1,000,000 inputs identical; {steps} Euclid steps; (b>0,d>0) combinations {flags:?}");
}
