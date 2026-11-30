//! Chain demo 2: Monero CLSAG spend, 2-of-2 = user device share + sealed register (ring size 16).
//! Oracle: monero-clsag's own `Clsag::verify` (monero-oxide), unmodified.
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, EdwardsPoint};
use monero_clsag::Clsag;
use monero_ed25519::{Commitment, CompressedPoint, Scalar as MScalar};
use num_bigint::RandBigInt;
use rand::Rng;
use tsr_chains::*;
use tsr_cl::registers::*;

use tsr_chains::monero::*;

fn main() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-chain-demo-ed25519");
    println!("[monero] subnet n=13 t=5 up (CL over Ed25519 order, ICP-style masked DKG)");
    let q = ell();
    let mut ok = 0;
    for round in 0..5 {
        // ---- the coin being spent: one-time key P = (x_u + x_reg)·G, Pedersen commitment C ----
        let x_u = rand::thread_rng().gen_biguint_below(&q);
        let reg = subnet.seal();
        let p_one = sc(&x_u) * G + reg.x_pub;
        let amount: u64 = 1_000_000_000 + round;
        let mask_in = rs();
        let c_in: EdwardsPoint = Commitment::new(MScalar::from(mask_in), amount).commit().into();
        let pi = rand::thread_rng().gen_range(0..RING);
        let mut ring: Vec<[EdwardsPoint; 2]> = (0..RING).map(|_| [rs() * G, rs() * G]).collect();
        ring[pi] = [p_one, c_in];
        // ---- key image I = x·Hp(P): user part + register open_point (computable at receive time) ----
        let h = hp(&p_one);
        let x_sh = subnet.unseal(&reg);
        let ki = sc(&x_u) * h + subnet.open_point(&x_sh, &h);
        // ---- pseudo-out with a fresh mask; z = mask difference (known to the tx builder = user) ----
        let pseudo_mask = rs();
        let pseudo_out: EdwardsPoint = Commitment::new(MScalar::from(pseudo_mask), amount).commit().into();
        let z = mask_in - pseudo_mask;
        let d = z * h;
        // ---- nonces: α = α_u + k_sub; A = α·G, AH = α·Hp(P) (second register op: k·Hp(P)) ----
        let presig = subnet.deal_presig(); // dealt in advance; R0 public
        // everything the CLSAG challenge hashes except the subnet's nonce is fixed BEFORE the beacon
        let a_u = rs();
        let msg: [u8; 32] = rand::thread_rng().gen();
        let mut transcript: Vec<u8> = ring.iter().flat_map(|m| m.iter().flat_map(|p| p.compress().to_bytes())).collect();
        for p in [ki, pseudo_out, d, a_u * G, a_u * h] { transcript.extend_from_slice(p.compress().as_bytes()); }
        transcript.extend_from_slice(&msg);
        let bound = subnet.bind(presig, &transcript, &draw_beacon());
        let (k_sh, k_pub) = (bound.shares, bound.r);
        let a = a_u * G + k_pub;
        let ah = a_u * h + subnet.open_point(&k_sh, &h);
        let (d_inv8, cp, cc, c1, mut s) = clsag_ring(&ring, &ki, &pseudo_out, &msg, &d, pi, &a, &ah);
        // ---- s_pi = α - c_p·x - c_c·z  =  (α_u - c_p x_u - c_c z) + Σλ(k_i - c_p x_i) ----
        let cp_b = big(&cp);
        let per_node: Vec<num_bigint::BigUint> = (0..subnet.n as usize)
            .map(|i| (&k_sh[i] + &q - (&cp_b * &x_sh[i]) % &q) % &q).collect();
        s[pi] = a_u - cp * sc(&x_u) - cc * z + sc(&subnet.combine(&per_node));
        // ---- ORACLE: monero-clsag verify ----
        let clsag = Clsag { D: CompressedPoint::from(d_inv8.compress().to_bytes()), s: s.iter().map(|x| MScalar::from(*x)).collect(), c1: MScalar::from(c1) };
        let ring_c: Vec<[CompressedPoint; 2]> = ring.iter().map(|m| [CompressedPoint::from(m[0].compress().to_bytes()), CompressedPoint::from(m[1].compress().to_bytes())]).collect();
        clsag.verify(ring_c.clone(), &CompressedPoint::from(ki.compress().to_bytes()), &CompressedPoint::from(pseudo_out.compress().to_bytes()), &msg)
            .expect("monero-clsag verify");
        // negative control: a key image off by the subnet part must be rejected
        let bad_ki = sc(&x_u) * h;
        assert!(clsag.verify(ring_c, &CompressedPoint::from(bad_ki.compress().to_bytes()), &CompressedPoint::from(pseudo_out.compress().to_bytes()), &msg).is_err());
        ok += 1;
    }
    println!("[monero] {ok}/5 CLSAG ring-16 spends (user share + sealed register; key image via open_point(Hp(P)); nonce on G and Hp(P)) VERIFIED by monero-clsag; wrong key image REJECTED");
    println!("ALL CHECKS PASSED");
}
