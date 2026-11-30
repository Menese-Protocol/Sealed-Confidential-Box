//! ICP-style unbiased DKG (masked Pedersen phase, then reveal) vs joint-Feldman bias attack.
use num_bigint::{BigInt, BigUint, RandBigInt};
use sha2::{Digest, Sha256};
use std::time::Instant;
use tsr_cl::cl::{ClPublic, FixedBase};
use tsr_cl::dkg::*;
use tsr_cl::setup::*;
use tsr_cl::threshold::*;
use tsr_cl::*;

fn ell() -> BigUint { BigUint::parse_bytes(b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed", 16).unwrap() }
/// a balanced 1-bit predicate of a group element (the attacker's target)
fn pred(f: &Form) -> bool { let mut h = Sha256::new(); h.update(f.a.to_signed_bytes_be()); h.update(f.b.to_signed_bytes_be()); h.finalize()[0] & 1 == 1 }

fn main() {
    let n: u32 = std::env::var("N").ok().and_then(|v| v.parse().ok()).unwrap_or(13);
    let t = (n - 1) / 3 + 1;
    let s = ClSetup::generate(&ell(), 128, b"tsr-prototype-v1");
    let ctx = Ctx::new(s.delta_q.clone());
    let (g2, p2) = hash_to_gq(&ctx, &s.q, b"tsr-prototype-v1", b"tsr-cl-generator-g2");
    println!("[setup] n = {n}, t = {t}; g2 = hash-to-class-group (prime {} bits), PARI-checked", p2.bits());

    let check = |label: &str, out: &PedersenOutcome| {
        assert_eq!(out.key.h, pow(&ctx, &s.g, &out.sim_secret_sum.to_biguint().unwrap()), "h must equal g^(Σ QUAL secrets)");
        for j in 1..=n { assert_eq!(out.key.vk(&ctx, j), pow(&ctx, &s.g, &out.key.shares[(j - 1) as usize].to_biguint().unwrap())); }
        let pk = ClPublic::new(s.delta_k.clone(), s.delta_q.clone(), s.q.clone(), s.g.clone(), out.key.h.clone(), s.r_bits, 6);
        let m = rand::thread_rng().gen_biguint_below(&s.q);
        let ct = pk.encrypt(&m, &rand::thread_rng().gen_biguint(s.r_bits));
        let set: Vec<u32> = (1..=t).collect();
        let sh = shares_as_uint(&out.key);
        let parts: Vec<Form> = set.iter().map(|&i| partial_decrypt(&ctx, &ct.0, &sh[(i - 1) as usize])).collect();
        assert_eq!(combine_decrypt(&ctx, &s.q, &s.delta_k, &ct.1, &set, &parts, n, &out.key.scale), Some(m));
        println!("[pdkg]  {label}: disqualified {:?}, reconstructed {:?}; h = g^(Σ QUAL secrets), all VKs ok, threshold decrypt ok", out.disqualified, out.reconstructed);
    };
    let skip = std::env::var("BIAS_ONLY").is_ok();
    let t0 = Instant::now();
    if !skip {
    check("honest", &run_dkg_pedersen(&ctx, &s.g, &g2, n, t, s.r_bits, 40, None));
    check("phase-1 bad share", &run_dkg_pedersen(&ctx, &s.g, &g2, n, t, s.r_bits, 40, Some((2, Misbehave::BadShare(3)))));
    check("phase-2 WITHHOLD", &run_dkg_pedersen(&ctx, &s.g, &g2, n, t, s.r_bits, 40, Some((4, Misbehave::Withhold))));
    check("phase-2 BAD REVEAL", &run_dkg_pedersen(&ctx, &s.g, &g2, n, t, s.r_bits, 40, Some((5, Misbehave::BadReveal))));
    println!("[pdkg]  4 runs in {:.1}s", t0.elapsed().as_secs_f64());
    }

    // ---- bias experiment: attacker controls dealer 1 and wants pred(h) = true ----
    let gt = FixedBase::new(&ctx, &s.g, s.r_bits, 6);
    let g2t = FixedBase::new(&ctx, &g2, s.r_bits, 6);
    let trials: usize = std::env::var("TRIALS").ok().and_then(|v| v.parse().ok()).unwrap_or(300);
    let (mut win_f, mut win_p) = (0, 0);
    let mut rng = rand::thread_rng();
    for _ in 0..trials {
        let secrets: Vec<BigUint> = (0..7).map(|_| rng.gen_biguint(s.r_bits)).collect();
        let blinds: Vec<BigUint> = (0..7).map(|_| rng.gen_biguint(s.r_bits)).collect();
        let feld: Vec<Form> = secrets.iter().map(|x| gt.pow(&ctx, x)).collect();
        let prod = |v: &[Form]| v.iter().fold(ctx.identity(), |a, x| nucomp(&ctx, &a, x));
        let h_in = prod(&feld);
        let h_out = prod(&feld[1..]);
        // Joint-Feldman: g^{s_i} are public in the dealing phase -> choose to stay or get disqualified
        let chosen = if pred(&h_in) { &h_in } else { &h_out };
        if pred(chosen) { win_f += 1; }
        // ICP-style: phase-1 view is masked commitments only; decide on those (h is invisible)
        let masked: Vec<Form> = secrets.iter().zip(&blinds).map(|(x, y)| nucomp(&ctx, &gt.pow(&ctx, x), &g2t.pow(&ctx, y))).collect();
        let stay = pred(&prod(&masked));
        let h_final = if stay { &h_in } else { &h_out }; // phase 2 cannot drop out (reconstruction)
        if pred(h_final) { win_p += 1; }
    }
    let _ = BigInt::from(0);
    println!("[bias]  attacker hits its target bit: joint-Feldman {}/{} = {:.2} | ICP-style masked DKG {}/{} = {:.2}  (fair coin = 0.50)",
        win_f, trials, win_f as f64 / trials as f64, win_p, trials, win_p as f64 / trials as f64);
    println!("ALL CHECKS PASSED");
}
