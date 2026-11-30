use num_bigint::{BigInt, RandBigInt};
use rand::Rng;
use tsr_cl::{fixed, lehmer};

fn check(r0: &BigInt, r1: &BigInt, stop: &BigInt) {
    let want = lehmer::euclid(r0.clone(), r1.clone(), BigInt::from(0), BigInt::from(1), stop);
    let got = fixed::euclid01(r0, r1, stop);
    assert_eq!(got, want, "mismatch r0bits={} r1bits={} stopbits={}", r0.bits(), r1.bits(), stop.bits());
    // independent invariant: s0 * r1_initial ≡ r0_final (mod r0_initial)
    use num_integer::Integer;
    assert_eq!((&got.2 * r1).mod_floor(r0), got.0.mod_floor(r0));
}

#[test]
fn fixed_euclid_matches_bigint_lehmer() {
    let mut rng = rand::thread_rng();
    let iters = if cfg!(debug_assertions) { 3000 } else { 20000 };
    for i in 0..iters {
        let nb: u64 = rng.gen_range(1..1170);
        let a: BigInt = rng.gen_biguint(nb).into();
        if a <= BigInt::from(1) { continue; }
        let mb: u64 = if i % 7 == 0 { rng.gen_range(1..(nb + 1).min(40)) } else { rng.gen_range(1..=nb) }; // huge quotients sometimes
        let mut b: BigInt = rng.gen_biguint(mb).into();
        use num_integer::Integer; b = b.mod_floor(&a);
        check(&a, &b, &BigInt::from(0));
        let sb: u64 = rng.gen_range(0..nb);
        let stop: BigInt = rng.gen_biguint(sb).into();
        if b > stop { check(&a, &b, &stop); }
    }
}
