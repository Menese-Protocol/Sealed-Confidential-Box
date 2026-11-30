//! Threshold SA+L proofs from a 13-node TSR subnet, verified by Monero's own FCMP++ verifier.
use multiexp::BatchVerifier;
use monero_fcmp_plus_plus::sal::SpendAuthAndLinkability;
use rand_core::OsRng;
use tsr_chains::Ed25519 as TsrEd;
use tsr_cl::registers::Subnet;
use tsr_cl::robust::Robust;
use tsr_fcmp::*;

fn monero_verify(bytes: &[u8], tx: [u8; 32], input: &monero_fcmp_plus_plus::Input, l: dalek_ff_group::EdwardsPoint) -> bool {
    let proof = SpendAuthAndLinkability::read(&mut &bytes[..]).expect("proof parses as Monero's type");
    let mut v = BatchVerifier::new(4);
    proof.verify(&mut OsRng, &mut v, tx, input, l);
    v.verify_vartime()
}

#[test]
fn threshold_sal_verifies_with_monero_verifier() {
    let subnet = Subnet::<TsrEd>::new(13, b"tsr-fcmp-sal");
    let robust = Robust::new(&subnet);
    let out = joint_output(&subnet, &robust).unwrap();
    let key_image = out.i * out.x; // FCMP++ linking tag L = x·I
    let tx = [7u8; 32];

    // honest subnet
    let (input, l, bytes, blamed) = threshold_sal(&robust, &out, tx, &Faults::default()).unwrap();
    assert_eq!(l, key_image, "linking tag must be x·I (same output ⇒ same tag ⇒ double spends detected)");
    assert!(blamed.is_empty());
    assert!(monero_verify(&bytes, tx, &input, l), "honest threshold SA+L must verify");

    // a second spend attempt of the same output gives the SAME linking tag (Monero rejects double spends)
    let (_, l2, bytes2, _) = threshold_sal(&robust, &out, tx, &Faults::default()).unwrap();
    assert_eq!(l2, l);
    assert_ne!(bytes2, bytes, "fresh nonces and re-randomization each time");

    // 4 of 13 faulty nodes in every sub-protocol: blamed, proof still valid
    let bad = vec![2u32, 5, 9, 13];
    let f = Faults { unseal: bad.clone(), points: bad.clone(), responses: bad.clone() };
    let (input, l, bytes, blamed) = threshold_sal(&robust, &out, tx, &f).unwrap();
    assert!(blamed.iter().all(|b| bad.contains(b)), "honest node blamed: {blamed:?}");
    assert!(!blamed.is_empty(), "faults must be exercised");
    assert!(monero_verify(&bytes, tx, &input, l), "SA+L with blamed nodes excluded must verify");

    // negative controls: Monero's verifier rejects tampering
    let mut t1 = bytes.clone(); t1[9 * 32] ^= 1;                       // s_y
    assert!(!monero_verify(&t1, tx, &input, l));
    assert!(!monero_verify(&bytes, [8u8; 32], &input, l));             // different transaction
    let wrong_l = l + dalek_ff_group::EdwardsPoint(monero_generators::T());
    assert!(!monero_verify(&bytes, tx, &input, wrong_l));              // wrong linking tag
    println!("threshold SA+L: verified by monero-fcmp-plus-plus (honest, and with blamed {blamed:?}); tampered s_y / other tx / wrong L rejected");
}
