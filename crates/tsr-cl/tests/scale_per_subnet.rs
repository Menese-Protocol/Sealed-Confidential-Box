//! Per-subnet share scale S = n!: a key dealt on 7 nodes is reshared to 13, then 34
//! (scale grows: ρ = S_new/S_old), then back to 13 (scale kept). The original ciphertext decrypts after
//! every step with any t nodes, never with t−1, and the scale recorded is the factorial of the largest
//! subnet so far.
use num_bigint::{BigUint, RandBigInt};
use rand::seq::SliceRandom;
use tsr_cl::cl::ClPublic;
use tsr_cl::dkg::*;
use tsr_cl::setup::ClSetup;
use tsr_cl::threshold::*;
use tsr_cl::*;

fn ell() -> BigUint { BigUint::parse_bytes(b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed", 16).unwrap() }
fn subset(n: u32, k: usize) -> Vec<u32> { let mut v: Vec<u32> = (1..=n).collect(); v.shuffle(&mut rand::thread_rng()); let mut s = v[..k].to_vec(); s.sort(); s }
fn decrypt_with(ctx: &Ctx, s: &ClSetup, key: &KeyState, ct: &(Form, Form), set: &[u32]) -> Option<BigUint> {
    let sh = shares_as_uint(key);
    let partials: Vec<Form> = set.iter().map(|&i| partial_decrypt(ctx, &ct.0, &sh[(i - 1) as usize])).collect();
    combine_decrypt(ctx, &s.q, &s.delta_k, &ct.1, set, &partials, key.n, &key.scale)
}
fn t_of(n: u32) -> u32 { (n - 1) / 3 + 1 }

#[test]
fn scale_grows_with_subnet_and_key_survives() {
    let s = ClSetup::generate(&ell(), 128, b"tsr-scale-test");
    let ctx = Ctx::new(s.delta_q.clone());
    let (key, disq) = run_dkg(&ctx, &s.g, 7, t_of(7), s.r_bits, 40, None);
    assert!(disq.is_empty());
    assert_eq!(key.scale, factorial(7));
    let pk = ClPublic::new(s.delta_k.clone(), s.delta_q.clone(), s.q.clone(), s.g.clone(), key.h.clone(), s.r_bits, 6);
    let m = rand::thread_rng().gen_biguint_below(&s.q);
    let ct = pk.encrypt(&m, &rand::thread_rng().gen_biguint(s.r_bits));
    assert_eq!(decrypt_with(&ctx, &s, &key, &ct, &subset(7, t_of(7) as usize)), Some(m.clone()));
    let mut cur = key;
    for (n_new, expect_scale, masks) in [(13u32, 13u32, false), (34, 34, true), (13, 34, true)] {
        let olds = subset(cur.n, t_of(cur.n) as usize + 1);
        let next = reshare(&ctx, &s.g, &cur, &olds, n_new, t_of(n_new), 40, None, s.r_bits, masks).expect("honest reshare");
        assert_eq!(next.h, cur.h, "public key must not change");
        assert_eq!(next.scale, factorial(expect_scale), "scale after {} -> {}", cur.n, n_new);
        for j in 1..=n_new { assert_eq!(next.vk(&ctx, j), pow(&ctx, &s.g, &shares_as_uint(&next)[(j - 1) as usize]), "VK_{j}"); }
        assert_eq!(decrypt_with(&ctx, &s, &next, &ct, &subset(n_new, t_of(n_new) as usize)), Some(m.clone()), "decrypt after reshare to {n_new}");
        assert_ne!(decrypt_with(&ctx, &s, &next, &ct, &subset(n_new, t_of(n_new) as usize - 1)), Some(m.clone()), "t-1 must not decrypt");
        println!("{} -> {n_new}: scale {}! ({} bits), max share {} bits", cur.n, expect_scale, next.scale.bits(),
            shares_as_uint(&next).iter().map(|x| x.bits()).max().unwrap());
        cur = next;
    }
}
