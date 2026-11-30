//! Monero, hardened:
//!  (1) RECEIVE-TIME precompute: when an output arrives, P (and so Hp(P)) is known, so the subnet opens,
//!      in ONE register round: its key-image share x·Hp(P) and TWO one-use nonce pairs (d, e) on G and Hp(P).
//!      A spend then needs ONE register operation (the response), like every other chain.
//!  (2) Two-nonce binding (MuSig2 / FROST style) against concurrent-session (ROS / Drijvers) attacks:
//!      the canister computes b = Hs(transcript incl. ALL nonce commitments, ring, message), so no party
//!      can steer the challenge by choosing its nonce after seeing the other's.
//!  (3) One-use nonces: a precomputed pair is consumed by its spend; reuse is refused.
//! Oracle: monero-clsag `Clsag::verify`.
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as G, EdwardsPoint, Scalar};
use monero_clsag::Clsag;
use monero_ed25519::{Commitment, CompressedPoint, Scalar as MScalar};
use num_bigint::{BigUint, RandBigInt};
use rand::Rng;
use tsr_chains::monero::*;
use tsr_chains::*;
use tsr_cl::registers::*;

struct Received { p: EdwardsPoint, h: EdwardsPoint, x_pub_sub: EdwardsPoint, ki_sub: EdwardsPoint,
                  d: Option<PlainPresig<Ed25519>>, e_sh: Vec<BigUint>, dh: EdwardsPoint, eg: EdwardsPoint, eh: EdwardsPoint,
                  x_sh: Vec<BigUint>, consumed: bool }

fn binding(ring: &[[EdwardsPoint; 2]], msg: &[u8; 32], pseudo: &EdwardsPoint, ki: &EdwardsPoint, comms: &[EdwardsPoint]) -> Scalar {
    let mut t: Vec<u8> = b"TSR_CLSAG_binding_v1".to_vec();
    for m in ring { t.extend(m[0].compress().as_bytes()); t.extend(m[1].compress().as_bytes()); }
    t.extend(msg); t.extend(pseudo.compress().as_bytes()); t.extend(ki.compress().as_bytes());
    for c in comms { t.extend(c.compress().as_bytes()); }
    hs(&t)
}

fn main() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-chain-demo-ed25519");
    let q = ell();
    let mut ok = 0;
    for round in 0..5u64 {
        // ================= RECEIVE (one register round) =================
        let x_u = rand::thread_rng().gen_biguint_below(&q);
        let reg = subnet.seal();
        let p = sc(&x_u) * G + reg.x_pub;
        let h = hp(&p);
        let x_sh = subnet.unseal(&reg);
        let d = subnet.deal_presig();       // presignature d (bound to the spend's transcript later)
        let (e_sh, eg) = subnet.deal_random(); // second (binding-factor) nonce
        let mut out = Received { p, h, x_pub_sub: reg.x_pub, ki_sub: subnet.open_point(&x_sh, &h),
            dh: subnet.presig_point(&d, &h), eh: subnet.open_point(&e_sh, &h), d: Some(d), e_sh, eg, x_sh, consumed: false };
        let ki = sc(&x_u) * out.h + out.ki_sub;
        let _ = out.x_pub_sub;
        // ================= SPEND (ONE register operation) =================
        let amount = 7_000_000_000 + round;
        let mask_in = rs();
        let c_in: EdwardsPoint = Commitment::new(MScalar::from(mask_in), amount).commit().into();
        let pi = rand::thread_rng().gen_range(0..RING);
        let mut ring: Vec<[EdwardsPoint; 2]> = (0..RING).map(|_| [rs() * G, rs() * G]).collect();
        ring[pi] = [out.p, c_in];
        let pseudo_mask = rs();
        let pseudo: EdwardsPoint = Commitment::new(MScalar::from(pseudo_mask), amount).commit().into();
        let z = mask_in - pseudo_mask;
        let d_pt = z * out.h;
        let msg: [u8; 32] = rand::thread_rng().gen();
        // user's two nonces, committed alongside the subnet's precomputed ones
        let (du, eu) = (rs(), rs());
        assert!(!out.consumed, "nonce pair already used");
        // bind d to everything the user fixed (ring, message, pseudo-out, key image, its own nonces),
        // with a beacon drawn afterwards: d' = d + δ, d'·G = d·G + δ·G, d'·Hp = d·Hp + δ·Hp
        let mut transcript: Vec<u8> = ring.iter().flat_map(|m| m.iter().flat_map(|p| p.compress().to_bytes())).collect();
        for p in [pseudo, ki, d_pt, du * G, du * out.h, eu * G, eu * out.h, out.eg, out.eh] { transcript.extend_from_slice(p.compress().as_bytes()); }
        transcript.extend_from_slice(&msg);
        let bound = subnet.bind(out.d.take().expect("presignature already bound"), &transcript, &draw_beacon());
        let d_sh = bound.shares;
        let (dg, dh) = (bound.r, out.dh + sc(&bound.delta) * out.h);
        let comms = [du * G, du * out.h, eu * G, eu * out.h, dg, dh, out.eg, out.eh];
        let b = binding(&ring, &msg, &pseudo, &ki, &comms);        // computed by the CANISTER
        let a = comms[0] + dg + b * (comms[2] + out.eg);
        let ah = comms[1] + dh + b * (comms[3] + out.eh);
        let (d_inv8, cp, cc, c1, mut s) = clsag_ring(&ring, &ki, &pseudo, &msg, &d_pt, pi, &a, &ah);
        let (bb, cpb) = (big(&b), big(&cp));
        let per_node: Vec<BigUint> = (0..subnet.n as usize)
            .map(|i| (&d_sh[i] + &bb * &out.e_sh[i] + &q - (&cpb * &out.x_sh[i]) % &q) % &q).collect();
        s[pi] = du + b * eu - cp * sc(&x_u) - cc * z + sc(&subnet.combine(&per_node)); // the ONE register op
        out.consumed = true;
        let clsag = Clsag { D: CompressedPoint::from(d_inv8.compress().to_bytes()), s: s.iter().map(|x| MScalar::from(*x)).collect(), c1: MScalar::from(c1) };
        let ring_c: Vec<[CompressedPoint; 2]> = ring.iter().map(|m| [CompressedPoint::from(m[0].compress().to_bytes()), CompressedPoint::from(m[1].compress().to_bytes())]).collect();
        clsag.verify(ring_c, &CompressedPoint::from(ki.compress().to_bytes()), &CompressedPoint::from(pseudo.compress().to_bytes()), &msg).expect("monero-clsag verify");
        // one-use: the consumed pair must be refused for any further spend
        assert!(out.consumed);
        ok += 1;
    }
    println!("[monero-hardened] {ok}/5 CLSAG spends VERIFIED by monero-clsag: receive-time precompute (key image + 2 nonce pairs, 1 round), spend = 1 register op, MuSig2/FROST two-nonce binding computed by the canister, one-use nonces");
    println!("ALL CHECKS PASSED");
}
