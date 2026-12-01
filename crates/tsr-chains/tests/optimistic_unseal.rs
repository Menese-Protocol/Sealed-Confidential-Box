//! Optimistic unseal: proofs only after a failed result check; faulty nodes blamed, never honest ones.
use num_bigint::BigUint;
use tsr_chains::*;
use tsr_cl::registers::*;
use tsr_cl::robust::*;

/// The unsealed shares must reconstruct x with x·G == X (the register's public point), and each share
/// must match its public verification share.
fn assert_correct(subnet: &Subnet<Ed25519>, reg: &Register<Ed25519>, u: &Unsealed<Ed25519>) {
    let q = ell();
    for (i, (sh, vk)) in u.shares.iter().zip(&u.vks).enumerate() {
        assert_eq!(Ed25519::g_mul(sh), *vk, "share {} inconsistent with its verification share", i + 1);
    }
    let set: Vec<u32> = (1..=subnet.t).collect();
    let x = set.iter().fold(BigUint::from(0u8), |acc, &i| (acc + lagrange_q(i, &set, &q) * &u.shares[(i - 1) as usize]) % &q);
    assert_eq!(Ed25519::g_mul(&x), reg.x_pub, "unsealed shares do not reconstruct the register");
}

#[test]
fn optimistic_unseal_all_behaviours() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-optimistic-test");
    let robust = Robust::new(&subnet);
    let reg = subnet.seal();
    assert_eq!(subnet.t, 5);

    // 1. all honest: happy path, zero proofs
    let u = robust.unseal_with(&reg, &Behaviour::default()).unwrap();
    assert!(u.optimistic && u.proofs_made == 0 && u.proofs_checked == 0 && u.blamed.is_empty());
    assert_correct(&subnet, &reg, &u);

    // 2. four silent nodes (f = 4): still happy path, nobody blamed
    let u = robust.unseal_with(&reg, &Behaviour { silent: vec![2, 5, 8, 11], ..Default::default() }).unwrap();
    assert!(u.optimistic && u.proofs_made == 0 && u.blamed.is_empty());
    assert_correct(&subnet, &reg, &u);

    // 3. four nodes publish wrong partials: whenever one reaches round 1 the check fails, proofs are
    //    requested, and ONLY corrupt nodes are blamed; the result is still correct
    let corrupt = vec![1u32, 4, 7, 10];
    let (mut fell_back, mut blamed_all) = (0, Vec::new());
    for _ in 0..6 {
        let u = robust.unseal_with(&reg, &Behaviour { corrupt: corrupt.clone(), ..Default::default() }).unwrap();
        assert!(u.blamed.iter().all(|b| corrupt.contains(b)), "honest node blamed: {:?}", u.blamed);
        assert_eq!(u.optimistic, !u.round1.iter().any(|i| corrupt.contains(i)), "round 1 {:?}", u.round1);
        if !u.optimistic { fell_back += 1; assert!(!u.blamed.is_empty() && u.proofs_checked >= 5); }
        blamed_all.extend(u.blamed.clone());
        assert_correct(&subnet, &reg, &u);
    }
    assert!(fell_back > 0, "the fallback path must actually be exercised");

    // 4. a node that answers correctly in round 1 but refuses to prove in round 2 is excluded;
    //    corrupt nodes are blamed; silent honest nodes are never blamed
    let bh = Behaviour { corrupt: vec![1, 4], no_proof: vec![2, 3], silent: vec![13], ..Default::default() };
    let mut saw_refusal = false;
    for _ in 0..6 {
        let u = robust.unseal_with(&reg, &bh).unwrap();
        assert!(u.blamed.iter().all(|b| [1, 2, 3, 4].contains(b)) && !u.blamed.contains(&13));
        saw_refusal |= u.blamed.iter().any(|b| *b == 2 || *b == 3);
        assert_correct(&subnet, &reg, &u);
    }
    assert!(saw_refusal, "a proof refusal in round 2 must be exercised");

    // 5. too many faults: 9 silent leaves 4 < t responders; 9 corrupt leaves 4 < t honest
    assert_eq!(robust.unseal_with(&reg, &Behaviour { silent: (1..=9).collect(), ..Default::default() }).err(), Some(RobustError::TooManyFaults));
    assert_eq!(robust.unseal_with(&reg, &Behaviour { corrupt: (1..=9).collect(), ..Default::default() }).err(), Some(RobustError::TooManyFaults));
    println!("fallback exercised {fell_back}/6 times, blamed {:?}", blamed_all);
}
