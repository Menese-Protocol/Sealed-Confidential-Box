//! Emit per-operation certificates: (1) random NUDUPL/NUCOMP calls incl. edge cases, (2) EVERY
//! squaring/multiplication inside a real exponentiation, (3) tampered copies (must be rejected).
use num_bigint::RandBigInt;
use tsr_cl::cert::*;
use tsr_cl::setup::{legacy_generator, ClSetup};
use tsr_cl::*;
fn main() {
    let ell = num_bigint::BigUint::parse_bytes(b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed", 16).unwrap();
    let s = ClSetup::generate(&ell, 128, b"tsr-prototype-v1");
    let ctx = Ctx::new(s.delta_q.clone());
    let mut rng = rand::thread_rng();
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../runs");
    let small = legacy_generator(&ctx);
    let mut good = String::new();
    for i in 0..1000 {
        let x = if i % 10 == 0 { pow(&ctx, &small, &rng.gen_biguint(8)) } else { pow(&ctx, &s.g, &rng.gen_biguint(64)) };
        let y = if i % 7 == 0 { pow(&ctx, &small, &rng.gen_biguint(6)) } else { pow(&ctx, &s.g, &rng.gen_biguint(64)) };
        good += &nudupl_cert(&ctx, &x).1; good.push('\n');
        good += &nucomp_cert(&ctx, &x, &y).1; good.push('\n');
    }
    // (2) one real 963-bit exponentiation (square-and-multiply), every operation certified
    let base = pow(&ctx, &s.g, &rng.gen_biguint(300));
    let e = rng.gen_biguint(s.r_bits);
    let mut r = ctx.identity();
    let mut ops = 0;
    let mut chain = String::new();
    for i in (0..e.bits()).rev() {
        let (r2, l) = nudupl_cert(&ctx, &r); chain += &l; chain.push('\n'); r = r2; ops += 1;
        if e.bit(i) { let (r3, l) = nucomp_cert(&ctx, &r, &base); chain += &l; chain.push('\n'); r = r3; ops += 1; }
    }
    assert_eq!(r, pow(&ctx, &base, &e), "certified chain must equal the production pow");
    std::fs::write(format!("{dir}/certs_random.txt"), &good).unwrap();
    std::fs::write(format!("{dir}/certs_pow.txt"), &chain).unwrap();
    // (3) tampered: change the returned result's b by 2a (an EQUIVALENT but non-canonical form),
    //     and separately perturb one intermediate value
    let mut bad = String::new();
    for l in good.lines().take(200) {
        let mut w: Vec<String> = l.split(' ').map(|x| x.to_string()).collect();
        let n = w.len();
        let a: num_bigint::BigInt = w[n - 3].parse().unwrap();
        let b: num_bigint::BigInt = w[n - 2].parse().unwrap();
        w[n - 2] = (b + num_bigint::BigInt::from(2) * a).to_string();
        bad += &w.join(" "); bad.push('\n');
    }
    for l in good.lines().skip(200).take(200) {
        let mut w: Vec<String> = l.split(' ').map(|x| x.to_string()).collect();
        let v: num_bigint::BigInt = w[8].parse().unwrap();
        w[8] = (v + num_bigint::BigInt::from(1)).to_string();
        bad += &w.join(" "); bad.push('\n');
    }
    std::fs::write(format!("{dir}/certs_tampered.txt"), &bad).unwrap();
    eprintln!("random: 2000 certs | pow: {ops} certs for one {}-bit exponentiation | tampered: 400", e.bits());
}
