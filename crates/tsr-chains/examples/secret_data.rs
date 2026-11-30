//! Demo 4: general secret data held on-chain under a sealed register.
//!   store:   anyone encrypts data to the register's public key X (ECIES-style: E = e·G,
//!            key = SHA-256(e·X), ChaCha20-Poly1305). Only (E, ciphertext) is stored.
//!   release: an AUTHORIZED recipient (canister policy decides who) sends E' = r·E with its own
//!            secret r. Nodes return Σλ x_i·E' = r·x·E; only the recipient can unblind it
//!            (multiply by r^{-1}). Neither the nodes nor anyone watching learns x·E or the data.
use chacha20poly1305::{aead::{Aead, KeyInit}, ChaCha20Poly1305, Nonce};
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, EdwardsPoint, Scalar};
use rand::Rng;
use sha2::{Digest, Sha256};
use tsr_chains::*;
use tsr_cl::registers::*;

fn rs() -> Scalar { let mut w = [0u8; 64]; rand::thread_rng().fill(&mut w[..]); Scalar::from_bytes_mod_order_wide(&w) }
fn kdf(p: &EdwardsPoint) -> [u8; 32] { Sha256::digest(p.compress().as_bytes()).into() }

fn main() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-demo-secret-data");
    let reg = subnet.seal();
    let x_pub = reg.x_pub;
    let secrets = ["sk_live_api_key_51H...", "sealed bid: 4,200 USDC", "doc key 7f3a..."];
    let x_sh = subnet.unseal(&reg);
    let mut ok = 0;
    for data in secrets {
        // ---- store (by anyone, needs only X) ----
        let e = rs();
        let big_e = e * G;
        let ct = ChaCha20Poly1305::new(&kdf(&(e * x_pub)).into()).encrypt(Nonce::from_slice(&[0u8; 12]), data.as_bytes()).unwrap();
        // ---- release to an authorized recipient ----
        let r = rs();
        let blinded = r * big_e;                          // recipient -> subnet
        let resp = subnet.open_point(&x_sh, &blinded);    // nodes: Σλ x_i·(r·E) = r·x·E
        assert_ne!(resp, e * x_pub, "nodes' output must not be the decryption value");
        let shared = r.invert() * resp;                   // recipient unblinds
        let pt = ChaCha20Poly1305::new(&kdf(&shared).into()).decrypt(Nonce::from_slice(&[0u8; 12]), ct.as_ref()).expect("AEAD decrypt");
        assert_eq!(pt, data.as_bytes());
        // an observer holding only the nodes' response (no r) cannot decrypt
        assert!(ChaCha20Poly1305::new(&kdf(&resp).into()).decrypt(Nonce::from_slice(&[0u8; 12]), ct.as_ref()).is_err());
        ok += 1;
    }
    println!("[secret-data] {ok}/3 secrets stored encrypted to a sealed register and released to the blinded recipient only; nodes' output alone does NOT decrypt (AEAD rejects)");
    println!("ALL CHECKS PASSED");
}
