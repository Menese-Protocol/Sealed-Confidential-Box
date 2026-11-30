//! Robust engine demo (Ed25519): up to f = 4 of 13 nodes misbehave in every operation.
//! Bad contributions are IDENTIFIED by their proofs and the operation completes with honest nodes.
//! One-use nonces are enforced. Final 2-of-2 signature checked by the RFC 8032 equation.
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, EdwardsPoint, Scalar};
use num_bigint::RandBigInt;
use sha2::{Digest, Sha512};
use tsr_chains::*;
use tsr_cl::registers::*;
use tsr_cl::robust::*;

fn main() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-robust-demo");
    let robust = Robust::new(&subnet);
    let q = ell();
    let faulty = [3u32, 6, 9, 12]; // f = 4 for n = 13
    let (mut blamed_unseal, mut blamed_open, mut blamed_sign) = (vec![], vec![], vec![]);
    for round in 0..4 {
        let x_u = rand::thread_rng().gen_biguint_below(&q);
        let reg = subnet.seal();
        // ---- unseal: corrupted partial decryptions are caught by the class-group DLEQ ----
        let u = robust.unseal(&reg, &faulty).expect("unseal with f faulty nodes");
        assert!(u.blamed.iter().all(|b| faulty.contains(b)), "only faulty nodes may be blamed");
        blamed_unseal.extend(u.blamed.clone());
        // ---- open_point (e.g. a Monero key image on Hp(P)): DLEQ per node ----
        let p = sc(&rand::thread_rng().gen_biguint_below(&q)) * G;
        let (xp, bl) = robust.open_point(&u, &p, &faulty).unwrap();
        let set = random_set(subnet.n, subnet.t);
        let expect = set.iter().fold(EdwardsPoint::default(), |a, &i| a + p * sc(&(&u.shares[(i - 1) as usize] * lagrange_q(i, &set, &q) % &q)));
        assert_eq!(xp, expect, "robust open_point result");
        assert!(bl.iter().all(|b| faulty.contains(b)));
        blamed_open.extend(bl);
        // ---- 2-of-2 Ed25519 signature: every subnet share verified, nonce used once ----
        let presig = robust.deal_presig(); // public R0, dealt in advance
        let a_pub = sc(&x_u) * G + reg.x_pub;
        // user fixes its nonce point and the message, THEN the beacon is drawn and the presig bound
        let k_u = rand::thread_rng().gen_biguint_below(&q);
        let msg = format!("robust #{round}");
        let transcript = [(sc(&k_u) * G).compress().to_bytes().to_vec(), a_pub.compress().to_bytes().to_vec(), msg.clone().into_bytes()].concat();
        let nonce = robust.bind(presig, &transcript, &draw_beacon()).unwrap(); // `presig` is MOVED here
        let nonce_id = nonce.id;
        let r = sc(&k_u) * G + nonce.r;
        let mut h = Sha512::new();
        h.update(r.compress().as_bytes()); h.update(a_pub.compress().as_bytes()); h.update(msg.as_bytes());
        let c = Scalar::from_bytes_mod_order_wide(&h.finalize().into());
        let (s_sub, bl) = robust.respond(nonce, &big(&c), &u, &faulty).unwrap(); // `nonce` is MOVED here
        assert!(bl.iter().all(|b| faulty.contains(b)));
        blamed_sign.extend(bl);
        let s = sc(&k_u) + c * sc(&x_u) + sc(&s_sub);
        assert_eq!(s * G, r + c * a_pub, "RFC 8032 verification equation");
        // ---- NONCE_ONCE: the consumed nonce id cannot be used again ----
        assert_eq!(robust.replay_id(nonce_id), Err(RobustError::NonceReused(nonce_id)));
        // (and `robust.respond(nonce, …)` a second time does not compile: the nonce was moved)
    }
    let uniq = |v: &Vec<u32>| { let mut w = v.clone(); w.sort(); w.dedup(); w };
    println!("[robust] 4 rounds, faulty nodes {:?} (f = 4 of 13)", faulty);
    println!("[robust] unseal: corrupted partial decryptions caught by class-group DLEQ, blamed {:?}", uniq(&blamed_unseal));
    println!("[robust] open_point: wrong x_i·P caught by Chaum-Pedersen DLEQ, blamed {:?}", uniq(&blamed_open));
    println!("[robust] signing: wrong s_i caught by s_i·G == K_i + c·X_i, blamed {:?}", uniq(&blamed_sign));
    println!("[robust] every operation still completed with honest nodes; every blamed node was faulty; signatures verify; nonce replay REFUSED");
    assert!(!blamed_unseal.is_empty() && !blamed_open.is_empty() && !blamed_sign.is_empty(), "faults must actually be exercised");
    println!("ALL CHECKS PASSED");
}
