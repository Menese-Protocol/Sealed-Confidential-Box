//! Labelled CL↔EC consistency proofs: inconsistent mask dealings are caught and dropped in the
//! optimistic unseal (round 3), and imported registers are bound to their owner.
use num_bigint::{BigUint, RandBigInt};
use tsr_chains::*;
use tsr_cl::consistency;
use tsr_cl::registers::*;
use tsr_cl::robust::*;

fn reconstruct(subnet: &Subnet<Ed25519>, u: &Unsealed<Ed25519>) -> BigUint {
    let q = ell();
    let set = random_set(subnet.n, subnet.t);
    set.iter().fold(BigUint::from(0u8), |acc, &i| (acc + lagrange_q(i, &set, &q) * &u.shares[(i - 1) as usize]) % &q)
}

fn assert_correct(subnet: &Subnet<Ed25519>, reg: &Register<Ed25519>, u: &Unsealed<Ed25519>) {
    for (i, (sh, vk)) in u.shares.iter().zip(&u.vks).enumerate() {
        assert_eq!(Ed25519::g_mul(sh), *vk, "share {} inconsistent with its verification share", i + 1);
    }
    assert_eq!(Ed25519::g_mul(&reconstruct(subnet, u)), reg.x_pub, "unsealed shares do not reconstruct the register");
}

#[test]
fn consistency_proof_complete_and_sound() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-dealing-import");
    let (pk, rb, q) = (&subnet.pk, subnet.setup.r_bits, ell());
    let mut rng = rand::thread_rng();
    let m = rng.gen_biguint_below(&q);
    let r = rng.gen_biguint(rb);
    let ct = pk.encrypt(&m, &r);
    let mp = Ed25519::g_mul(&m);
    let pf = consistency::prove::<Ed25519>(pk, rb, b"label-A", &ct, &mp, &m, &r);
    assert!(consistency::verify::<Ed25519>(pk, rb, b"label-A", &ct, &mp, &pf), "honest proof must verify");
    // another label: refused (a proof cannot be moved to another owner / session)
    assert!(!consistency::verify::<Ed25519>(pk, rb, b"label-B", &ct, &mp, &pf));
    // ciphertext encrypts m+1 while the point is m·G: the honest prover's best attempt is refused
    let ct_bad = pk.encrypt(&((&m + 1u32) % &q), &r);
    let pf_bad = consistency::prove::<Ed25519>(pk, rb, b"label-A", &ct_bad, &mp, &m, &r);
    assert!(!consistency::verify::<Ed25519>(pk, rb, b"label-A", &ct_bad, &mp, &pf_bad));
    // mauled statement (ct ⊕ Enc(1), M + G) with the original proof: refused
    let ct_maul = pk.add(&ct, &pk.encrypt(&BigUint::from(1u8), &BigUint::from(0u8)));
    let mp_maul = Ed25519::add(&mp, &Ed25519::g_mul(&BigUint::from(1u8)));
    assert!(!consistency::verify::<Ed25519>(pk, rb, b"label-A", &ct_maul, &mp_maul, &pf));
    // tampered responses: refused
    let mut t1 = pf.clone(); t1.zr += 1u32;
    let mut t2 = pf.clone(); t2.zm = (&t2.zm + 1u32) % &q;
    let mut t3 = pf.clone(); t3.zr += BigUint::from(1u8) << (rb + consistency::LAMBDA + consistency::KAPPA + 2); // out of range
    for t in [t1, t2, t3] { assert!(!consistency::verify::<Ed25519>(pk, rb, b"label-A", &ct, &mp, &t)); }
}

#[test]
fn bad_mask_dealers_are_dropped_and_unseal_stays_correct() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-dealing-import");
    let robust = Robust::new(&subnet);
    let reg = subnet.seal();
    let t = subnet.t as usize;

    // honest dealing: happy path, no dealer proofs at all
    let u = robust.unseal_with(&reg, &Behaviour::default()).unwrap();
    assert!(u.optimistic && u.dealer_proofs_checked == 0 && u.dealers_blamed.is_empty() && u.proofs_made == 0);
    assert_correct(&subnet, &reg, &u);

    // one inconsistent dealer: rounds 1–2 cannot succeed; round 3 identifies and drops it; no node blamed
    let u = robust.unseal_with(&reg, &Behaviour { bad_dealers: vec![2], ..Default::default() }).unwrap();
    assert_eq!(u.dealers_blamed, vec![2]);
    assert!(u.blamed.is_empty(), "honest nodes must not be blamed for a dealer's fault");
    assert_eq!(u.dealer_proofs_checked as usize, t);
    assert_correct(&subnet, &reg, &u);

    // t−1 inconsistent dealers (the most a corrupted minority can be): one honest dealer remains
    let bad: Vec<usize> = (0..t - 1).collect();
    let u = robust.unseal_with(&reg, &Behaviour { bad_dealers: bad.clone(), ..Default::default() }).unwrap();
    assert_eq!(u.dealers_blamed, bad);
    assert_correct(&subnet, &reg, &u);

    // bad dealers AND corrupt / silent nodes in the same unseal
    let bh = Behaviour { corrupt: vec![1, 5, 9], silent: vec![12], bad_dealers: vec![0, 3], ..Default::default() };
    for _ in 0..3 {
        let u = robust.unseal_with(&reg, &bh).unwrap();
        assert_eq!(u.dealers_blamed, vec![0, 3]);
        assert!(u.blamed.iter().all(|b| bh.corrupt.contains(b)), "only corrupt nodes may be blamed: {:?}", u.blamed);
        assert_correct(&subnet, &reg, &u);
    }
    println!("[dealing] inconsistent dealers dropped by labelled consistency proofs; honest nodes never blamed; unseal correct");
}

#[test]
fn imported_register_is_bound_to_its_owner() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-dealing-import");
    let robust = Robust::new(&subnet);
    let q = ell();
    // an existing key, encrypted on the owner's device
    let x = rand::thread_rng().gen_biguint_below(&q);
    let (reg, pf) = subnet.import_request(&x, b"canister-A");
    let reg = subnet.accept_import(reg, b"canister-A", &pf).expect("owner's own import must be accepted");
    let u = robust.unseal(&reg, &[]).unwrap();
    assert_correct(&subnet, &reg, &u);
    assert_eq!(reconstruct(&subnet, &u), x, "the imported secret itself is what the subnet unseals");

    // canister B copies A's ciphertext and A's proof: refused
    let copy = Register { ct: reg.ct.clone(), x_pub: reg.x_pub };
    assert!(subnet.accept_import(copy.clone(), b"canister-B", &pf).is_none());
    // B makes its own proof without knowing x (a random witness): refused
    let fake_m = rand::thread_rng().gen_biguint_below(&q);
    let fake_r = rand::thread_rng().gen_biguint(subnet.setup.r_bits);
    let fake = consistency::prove::<Ed25519>(&subnet.pk, subnet.setup.r_bits, &Subnet::<Ed25519>::import_label(b"canister-B"), &copy.ct, &copy.x_pub, &fake_m, &fake_r);
    assert!(subnet.accept_import(copy.clone(), b"canister-B", &fake).is_none());
    // B mauls the ciphertext (adds a known offset) and the point accordingly: still needs x
    let d = BigUint::from(12345u32);
    let maul = Register { ct: subnet.pk.add(&copy.ct, &subnet.pk.encrypt(&d, &BigUint::from(0u8))), x_pub: Ed25519::add(&copy.x_pub, &Ed25519::g_mul(&d)) };
    assert!(subnet.accept_import(maul, b"canister-B", &pf).is_none());
    println!("[import] owner's import accepted and unseals to x; copied, re-proved and mauled imports by another owner REFUSED");
}
