//! Wrapping-key DKG + resharing prototype (plan item C), simulated 13-node subnet, t = 5.
use num_bigint::{BigUint, RandBigInt};
use rand::seq::SliceRandom;
use std::time::Instant;
use tsr_cl::cl::ClPublic;
use tsr_cl::dkg::*;
use tsr_cl::setup::ClSetup;
use tsr_cl::threshold::*;
use tsr_cl::*;

const STAT: u64 = 40;

fn ell() -> BigUint { BigUint::parse_bytes(b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed", 16).unwrap() }
fn subset(n: u32, k: usize) -> Vec<u32> { let mut v: Vec<u32> = (1..=n).collect(); v.shuffle(&mut rand::thread_rng()); let mut s = v[..k].to_vec(); s.sort(); s }
fn decrypt_with(ctx: &Ctx, s: &ClSetup, key: &KeyState, ct: &(Form, Form), set: &[u32]) -> Option<BigUint> {
    let sh = shares_as_uint(key);
    let partials: Vec<Form> = set.iter().map(|&i| partial_decrypt(ctx, &ct.0, &sh[(i - 1) as usize])).collect();
    combine_decrypt(ctx, &s.q, &s.delta_k, &ct.1, set, &partials, key.n, &key.scale)
}

fn main() {
    // IC subnet sizes: n = 7, 13, 28, 34; f = floor((n-1)/3); t = f + 1
    let n_env: u32 = std::env::var("N").ok().and_then(|v| v.parse().ok()).unwrap_or(13);
    let masks: bool = std::env::var("MASKS").map(|v| v == "1").unwrap_or(false);
    let epochs: usize = std::env::var("EPOCHS").ok().and_then(|v| v.parse().ok()).unwrap_or(10);
    #[allow(non_snake_case)] let N = n_env;
    #[allow(non_snake_case)] let T = (N - 1) / 3 + 1;
    println!("[params] n = {N}, f = {}, t = {T}, Δ = n! ({} bits), zero-sum masks = {masks}", T - 1, factorial(N).bits());
    let t0 = Instant::now();
    let s = ClSetup::generate(&ell(), 128, b"tsr-prototype-v1");
    let ctx = Ctx::new(s.delta_q.clone());
    println!("[setup] CL_HSM over Ed25519 ℓ, Δ_K {} bits", s.delta_k.bits());

    // ---- DKG with one cheating dealer (dealer 7 sends node 3 a wrong share) ----
    let t1 = Instant::now();
    let (key, disq) = run_dkg(&ctx, &s.g, N, T, s.r_bits, STAT, Some((N / 2 + 1, 3)));
    assert_eq!(disq, vec![N / 2 + 1], "cheating dealer must be disqualified");
    println!("[dkg]   {N} dealers, one dealer cheated → disqualified {:?}; h = Π C_i0 over QUAL; share bits {}  ({:.1}s)", disq, max_share_bits(&key), t1.elapsed().as_secs_f64());
    for j in 1..=N { assert_eq!(key.vk(&ctx, j), pow(&ctx, &s.g, &shares_as_uint(&key)[(j - 1) as usize]), "VK_j"); }
    println!("[dkg]   all {N} verification keys VK_j == g^(sk_j)  PASSED");

    // ---- encrypt under the jointly generated key; threshold decrypt ----
    let pk = ClPublic::new(s.delta_k.clone(), s.delta_q.clone(), s.q.clone(), s.g.clone(), key.h.clone(), s.r_bits, 6);
    let m = rand::thread_rng().gen_biguint_below(&s.q);
    let ct = pk.encrypt(&m, &rand::thread_rng().gen_biguint(s.r_bits));
    for _ in 0..3 { assert_eq!(decrypt_with(&ctx, &s, &key, &ct, &subset(N, T as usize)), Some(m.clone())); }
    for _ in 0..3 { assert_ne!(decrypt_with(&ctx, &s, &key, &ct, &subset(N, (T - 1) as usize)), Some(m.clone()), "4 nodes must not decrypt"); }
    println!("[dkg]   Enc under DKG key decrypts with any t of n; t-1 nodes cannot  PASSED");

    // ---- 10 resharing epochs to fresh committees; decrypt the ORIGINAL ciphertext each time ----
    let mut cur = key;
    let mut bits = vec![max_share_bits(&cur)];
    for epoch in 1..=epochs {
        let te = Instant::now();
        let mut s_old = subset(cur.n, if masks { T as usize + 1 } else { T as usize });
        let bad = if epoch == 1 { Some((s_old[0], 2u32)) } else { None };
        let next = match reshare(&ctx, &s.g, &cur, &s_old, N, T, STAT, bad, s.r_bits, masks) {
            Ok(k) => k,
            Err(j) => {
                println!("[reshare] epoch {epoch}: old node {j} cheated → CAUGHT, retrying without it");
                let others: Vec<u32> = (1..=cur.n).filter(|x| *x != j && !s_old.contains(x)).collect();
                s_old.retain(|x| *x != j); s_old.push(others[0]); s_old.sort();
                reshare(&ctx, &s.g, &cur, &s_old, N, T, STAT, None, s.r_bits, masks).expect("honest retry")
            }
        };
        assert_eq!(next.h, cur.h, "public key must not change");
        assert_eq!(decrypt_with(&ctx, &s, &next, &ct, &subset(N, T as usize)), Some(m.clone()), "old ciphertext after reshare");
        // mixing 3 new + 2 previous-epoch shares must not decrypt
        let mixed = KeyState { n: N, t: T, h: next.h.clone(), scale: next.scale.clone(), shares: (0..N as usize).map(|i| if (i as u32) < T / 2 + 1 { next.shares[i].clone() } else { cur.shares[i].clone() }).collect(), commits: vec![] };
        assert_ne!(decrypt_with(&ctx, &s, &mixed, &ct, &(1..=T).collect::<Vec<u32>>()), Some(m.clone()), "old+new mix must fail");
        bits.push(max_share_bits(&next));
        println!("[reshare] epoch {epoch:2}: same h, original ciphertext decrypts, old/new mix fails; share bits {}  ({:.1}s)", bits[epoch], te.elapsed().as_secs_f64());
        cur = next;
    }
    let growth: Vec<i64> = bits.windows(2).map(|w| w[1] as i64 - w[0] as i64).collect();
    println!("[growth] share bits per epoch: {:?}  (deltas {:?})", bits, growth);
    println!("ALL CHECKS PASSED  ({:.1}s)", t0.elapsed().as_secs_f64());
}
