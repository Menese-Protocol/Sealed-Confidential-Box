//! Emit random form pairs on the production discriminant with the fast core's outputs,
//! for the Rust <-> Lean differential test.
use num_bigint::{BigUint, RandBigInt};
use num_integer::Integer;
use tsr_cl::setup::ClSetup;
use tsr_cl::*;
fn main() {
    let ell = BigUint::parse_bytes(b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed", 16).unwrap();
    let s = ClSetup::generate(&ell, 128, b"tsr-prototype-v1");
    let ctx = Ctx::new(s.delta_q.clone());
    let mut rng = rand::thread_rng();
    let n: usize = std::env::args().nth(1).and_then(|v| v.parse().ok()).unwrap_or(2000);
    let small = tsr_cl::setup::legacy_generator(&ctx); // small-a form (a few bits)
    let (mut inp, mut out) = (String::new(), String::new());
    let mut d1_gt1 = 0;
    for i in 0..n {
        let x = if i % 10 == 0 { pow(&ctx, &small, &rng.gen_biguint(8)) } else { pow(&ctx, &s.g, &rng.gen_biguint(64)) };
        let y = if i % 7 == 0 { pow(&ctx, &small, &rng.gen_biguint(6)) } else { pow(&ctx, &s.g, &rng.gen_biguint(64)) };
        let sh: num_bigint::BigInt = (&x.b + &y.b) >> 1usize;
        if x.a.gcd(&y.a).gcd(&sh) > num_bigint::BigInt::from(1) { d1_gt1 += 1; }
        let p = nucomp(&ctx, &x, &y);
        let q = nudupl(&ctx, &x);
        inp.push_str(&format!("{} {} {} {} {} {}\n", x.a, x.b, x.c, y.a, y.b, y.c));
        out.push_str(&format!("{} {} {} {} {} {}\n", p.a, p.b, p.c, q.a, q.b, q.c));
    }
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../runs");
    std::fs::write(format!("{dir}/vec_in.txt"), inp).unwrap();
    std::fs::write(format!("{dir}/vec_rust.txt"), out).unwrap();
    eprintln!("wrote {n} vectors ({d1_gt1} with d1 > 1), Δ_q {} bits", s.delta_q.bits());
}
