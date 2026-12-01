//! Corrupt partials never pass round 1 by cancelling each other out: over many unseals, round 1
//! succeeds exactly when no corrupt node is in it, and only corrupt nodes are ever blamed.
use tsr_chains::*;
use tsr_cl::registers::*;
use tsr_cl::robust::*;

#[test]
fn corrupt_partials_never_cancel_in_round1() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-corrupt-cancel");
    let robust = Robust::new(&subnet);
    let reg = subnet.seal();
    let corrupt = vec![1u32, 4, 7, 10];
    let runs = 300;
    let (mut with_corrupt, mut clean) = (0, 0);
    for _ in 0..runs {
        let u = robust.unseal_with(&reg, &Behaviour { corrupt: corrupt.clone(), ..Default::default() }).unwrap();
        let hit = u.round1.iter().any(|i| corrupt.contains(i));
        assert_eq!(u.optimistic, !hit, "round 1 {:?} passed with a corrupt node in it", u.round1);
        assert!(u.blamed.iter().all(|b| corrupt.contains(b)), "honest node blamed: {:?}", u.blamed);
        if hit { with_corrupt += 1 } else { clean += 1 }
    }
    // both cases must actually occur for the check to mean anything
    assert!(with_corrupt > 0 && clean > 0, "with corrupt {with_corrupt}, clean {clean}");
    println!("{runs} unseals: {with_corrupt} with a corrupt node in round 1 (all fell back), {clean} clean (all optimistic)");
}
