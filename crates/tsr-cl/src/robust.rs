//! Robust (blame-capable) sealed-register operations and one-use nonces.
//!
//! A bad node is IDENTIFIED and EXCLUDED and the operation completes with honest nodes (instead of
//! only detecting failure). Unseal is optimistic (proofs only after a failed result check); the other
//! operations check every contribution:
//!   • partial decryption  D_i = c1^{sk_i}   — class-group DLEQ vs VK_i = g^{sk_i} (from the DKG)
//!   • point open          Y_i = x_i·P        — Chaum–Pedersen DLEQ vs X_i = x_i·G
//!   • signature share     s_i = k_i + c·x_i  — checked as s_i·G == K_i + c·X_i
//! X_i and K_i are public: Feldman commitments of the dealings (and v·G − M_i for unsealed shares).
//!
//! One-use nonces (`NONCE_ONCE`): a `Nonce` is consumed by value (Rust ownership forbids reuse at
//! compile time) AND its id is recorded in the subnet's used-nonce set (what replicated state would
//! persist), so a replayed id is refused at run time.
//!
//! Class-group DLEQ (unknown group order): integer Schnorr with statistically hiding responses
//! z = w + c·sk over ℤ, w ← [0, 2^{|sk| + λ + κ}), challenge c ∈ [0, 2^λ). Soundness in class groups
//! rests on the low-order / strong-root assumptions, as for the CL proofs in BICYCL.

use crate::registers::{lagrange_q, shamir_q_coefs, Curve, Register, Subnet};
use rand::seq::SliceRandom;

/// Node ids in a uniformly random order (the order in which contributions are tried).
fn shuffled(n: u32) -> Vec<u32> {
    let mut v: Vec<u32> = (1..=n).collect();
    v.shuffle(&mut rand::thread_rng());
    v
}
use crate::threshold::combine_decrypt;
use crate::{nucomp, pow, Ctx, Form};
use num_bigint::{BigUint, RandBigInt};
use num_traits::Zero;
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::HashSet;

const LAMBDA: u64 = 128; // challenge bits
const KAPPA: u64 = 40; // statistical hiding bits

fn h_to_int(parts: &[&[u8]], bits: u64) -> BigUint {
    let mut h = Sha256::new();
    for p in parts {
        h.update((p.len() as u64).to_be_bytes());
        h.update(p);
    }
    BigUint::from_bytes_be(&h.finalize()) % (BigUint::from(1u8) << bits)
}
fn fenc(f: &Form) -> Vec<u8> {
    let mut v = f.a.to_signed_bytes_be();
    v.push(0xff);
    v.extend(f.b.to_signed_bytes_be());
    v
}

// ---------------------------------------------------------------- Chaum–Pedersen (curve) -------
pub struct Dleq<C: Curve> { pub t1: C::P, pub t2: C::P, pub z: BigUint }

pub fn dleq_prove<C: Curve>(x: &BigUint, p: &C::P, xg: &C::P, xp: &C::P) -> Dleq<C> {
    let q = C::q();
    let w = rand::thread_rng().gen_biguint_below(&q);
    let (t1, t2) = (C::g_mul(&w), C::mul(p, &w));
    let c = h_to_int(&[b"tsr-dleq-ec", &C::enc(p), &C::enc(xg), &C::enc(xp), &C::enc(&t1), &C::enc(&t2)], 250) % &q;
    Dleq { t1, t2, z: (w + c * x) % &q }
}
pub fn dleq_verify<C: Curve>(p: &C::P, xg: &C::P, xp: &C::P, pf: &Dleq<C>) -> bool {
    let q = C::q();
    let c = h_to_int(&[b"tsr-dleq-ec", &C::enc(p), &C::enc(xg), &C::enc(xp), &C::enc(&pf.t1), &C::enc(&pf.t2)], 250) % &q;
    C::g_mul(&pf.z) == C::add(&pf.t1, &C::mul(xg, &c)) && C::mul(p, &pf.z) == C::add(&pf.t2, &C::mul(xp, &c))
}

// ------------------------------------------------------- class-group DLEQ (partial decryption) --
pub struct CgDleq { pub t1: Form, pub t2: Form, pub z: BigUint }

pub fn cg_dleq_prove(ctx: &Ctx, g: &Form, base: &Form, sk: &BigUint, vk: &Form, d: &Form) -> CgDleq {
    let w = rand::thread_rng().gen_biguint(sk.bits() + LAMBDA + KAPPA);
    let (t1, t2) = (pow(ctx, g, &w), pow(ctx, base, &w));
    let c = h_to_int(&[b"tsr-dleq-cg", &fenc(base), &fenc(vk), &fenc(d), &fenc(&t1), &fenc(&t2)], LAMBDA);
    CgDleq { t1, t2, z: w + c * sk }
}
pub fn cg_dleq_verify(ctx: &Ctx, g: &Form, base: &Form, vk: &Form, d: &Form, pf: &CgDleq) -> bool {
    let c = h_to_int(&[b"tsr-dleq-cg", &fenc(base), &fenc(vk), &fenc(d), &fenc(&pf.t1), &fenc(&pf.t2)], LAMBDA);
    pow(ctx, g, &pf.z) == nucomp(ctx, &pf.t1, &pow(ctx, vk, &c))
        && pow(ctx, base, &pf.z) == nucomp(ctx, &pf.t2, &pow(ctx, d, &c))
}

// ------------------------------------------------------------------------- verified engine ------
/// Unsealed register: node shares of x plus PUBLIC verification shares X_i = x_i·G.
pub struct Unsealed<C: Curve> {
    pub shares: Vec<BigUint>,
    pub vks: Vec<C::P>,
    pub blamed: Vec<u32>,
    /// true when round 1 (bare partials, no proofs) succeeded
    pub optimistic: bool,
    /// class-group DLEQ proofs generated / verified for this unseal (0 / 0 on the happy path)
    pub proofs_made: u32,
    pub proofs_checked: u32,
    /// the decrypted masked value v = x + m (public by design: uniformly distributed, Lean T6)
    pub v: BigUint,
    /// Feldman commitments of the mask polynomial (M = mask_coms[0] = m·G); with v these let anyone
    /// recompute X_i = v·G − Σ_k mask_coms[k]·i^k and check v·G − M == X (Lean T4)
    pub mask_coms: Vec<C::P>,
}

/// Simulated node misbehaviour for one unseal.
#[derive(Default, Clone)]
pub struct Behaviour {
    /// publish a wrong partial decryption
    pub corrupt: Vec<u32>,
    /// never respond
    pub silent: Vec<u32>,
    /// refuse to produce a proof when asked in round 2
    pub no_proof: Vec<u32>,
}

/// A one-use nonce: shares of k, R = k·G, and public K_i = k_i·G.
pub struct Nonce<C: Curve> { pub id: u64, shares: Vec<BigUint>, pub r: C::P, pub vks: Vec<C::P> }

#[derive(Debug, PartialEq)]
pub enum RobustError { NonceReused(u64), TooManyFaults }

pub struct Robust<'a, C: Curve> { pub subnet: &'a Subnet<C>, used: RefCell<HashSet<u64>>, next_id: RefCell<u64> }

fn eval_commit<C: Curve>(coms: &[C::P], i: u32) -> C::P {
    let mut acc = C::identity();
    let mut xp = BigUint::from(1u8);
    for c in coms {
        acc = C::add(&acc, &C::mul(c, &xp));
        xp *= i;
    }
    acc
}

impl<'a, C: Curve> Robust<'a, C> {
    pub fn new(subnet: &'a Subnet<C>) -> Self {
        Robust { subnet, used: RefCell::new(HashSet::new()), next_id: RefCell::new(1) }
    }

    /// t dealers, each with Feldman commitments; returns (shares, Σ commitments, public value, Enc_W).
    fn deal_feldman(&self) -> (Vec<BigUint>, Vec<C::P>, C::P, (Form, Form)) {
        let s = self.subnet;
        let q = C::q();
        let mut rng = rand::thread_rng();
        let mut shares = vec![BigUint::zero(); s.n as usize];
        let mut coms = vec![C::identity(); s.t as usize];
        let mut ct: Option<(Form, Form)> = None;
        for _ in 0..s.t {
            let v = rng.gen_biguint_below(&q);
            let (sh, cf) = shamir_q_coefs(&v, s.n, s.t, &q);
            for (i, x) in sh.into_iter().enumerate() { shares[i] = (&shares[i] + x) % &q; }
            for (k, a) in cf.iter().enumerate() { coms[k] = C::add(&coms[k], &C::g_mul(a)); }
            let c = s.pk.encrypt(&v, &rng.gen_biguint(s.setup.r_bits));
            ct = Some(match ct { None => c, Some(a) => s.pk.add(&a, &c) });
        }
        let pubv = coms[0].clone();
        (shares, coms, pubv, ct.unwrap())
    }

    /// Unseal; `faulty` nodes publish corrupted partial decryptions (see `unseal_with`).
    pub fn unseal(&self, reg: &Register<C>, faulty: &[u32]) -> Result<Unsealed<C>, RobustError> {
        self.unseal_with(reg, &Behaviour { corrupt: faulty.to_vec(), ..Default::default() })
    }

    /// Optimistic unseal (the pattern of ICP's vetKD `combine_all` → `combine_valid_shares` fallback,
    /// `rs/crypto/src/vetkd/mod.rs`):
    ///
    /// Round 1 (happy path, no proofs): the first t responders publish bare partials D_i = c1^{sk_i}.
    /// They are combined and the result is checked against the register's public point:
    /// v·G − M == X. That check is exact: any partial that changes the decrypted value makes it fail
    /// (a wrong D_i shifts v by λ_i·δ ≠ 0 mod q, or leaves the kernel ⟨f⟩ so decoding fails), and a
    /// wrong D_i that does NOT change v is harmless (v and every derived share are then correct).
    ///
    /// Round 2 (only if round 1 fails): the round-1 contributors must prove their partials
    /// (class-group DLEQ against VK_i). A failing or missing proof gets the node blamed and excluded;
    /// further nodes join with proved partials until t are verified; the result is checked again.
    /// Silent nodes are skipped (not blamed: silence is indistinguishable from network delay).
    pub fn unseal_with(&self, reg: &Register<C>, bh: &Behaviour) -> Result<Unsealed<C>, RobustError> {
        let s = self.subnet;
        let q = C::q();
        let (m_sh, m_coms, m_pub, m_ct) = self.deal_feldman();
        let ct = s.pk.add(&reg.ct, &m_ct);
        let sk = crate::dkg::shares_as_uint(&s.key);
        let (mut proofs_made, mut proofs_checked) = (0u32, 0u32);
        // what node i publishes as its partial (honest: c1^{sk_i}; corrupt: shifted by g)
        let publish = |i: u32| -> Form {
            let d = pow(&s.ctx, &ct.0, &sk[(i - 1) as usize]);
            if bh.corrupt.contains(&i) { nucomp(&s.ctx, &d, &s.setup.g) } else { d }
        };
        // node i's proof for its published partial (an honest node proves c1^{sk_i}; a corrupt node
        // cannot prove a wrong partial; a `no_proof` node refuses)
        let prove = |i: u32, published: &Form| -> Option<CgDleq> {
            if bh.no_proof.contains(&i) { return None; }
            let ski = &sk[(i - 1) as usize];
            Some(cg_dleq_prove(&s.ctx, &s.setup.g, &ct.0, ski, &s.key.vk(&s.ctx, i), published))
        };
        let check = |set: &[(u32, Form)]| -> Option<BigUint> {
            let mut v: Vec<(u32, Form)> = set.to_vec();
            v.sort_by_key(|(i, _)| *i);
            let ids: Vec<u32> = v.iter().map(|(i, _)| *i).collect();
            let ps: Vec<Form> = v.into_iter().map(|(_, d)| d).collect();
            let val = combine_decrypt(&s.ctx, &q, &s.setup.delta_k, &ct.1, &ids, &ps, s.n, &s.key.scale)?;
            (C::add(&C::g_mul(&val), &C::neg(&m_pub)) == reg.x_pub).then_some(val)
        };

        let mut order: Vec<u32> = shuffled(s.n);
        order.retain(|i| !bh.silent.contains(i));
        // ---- round 1: bare partials from the first t responders ----
        let mut round1: Vec<(u32, Form)> = Vec::new();
        while round1.len() < s.t as usize {
            let i = order.pop().ok_or(RobustError::TooManyFaults)?;
            round1.push((i, publish(i)));
        }
        let mut blamed: Vec<u32> = Vec::new();
        let (v, optimistic) = match check(&round1) {
            Some(v) => (v, true),
            None => {
                // ---- round 2: proofs from the round-1 contributors, then proved partials from others ----
                let mut verified: Vec<(u32, Form)> = Vec::new();
                for (i, d) in round1 {
                    let pf = prove(i, &d);
                    if pf.is_some() { proofs_made += 1; }
                    let ok = pf.map_or(false, |pf| {
                        proofs_checked += 1;
                        cg_dleq_verify(&s.ctx, &s.setup.g, &ct.0, &s.key.vk(&s.ctx, i), &d, &pf)
                    });
                    if ok { verified.push((i, d)); } else { blamed.push(i); }
                }
                while verified.len() < s.t as usize {
                    let i = order.pop().ok_or(RobustError::TooManyFaults)?;
                    let d = publish(i);
                    let pf = prove(i, &d);
                    if pf.is_some() { proofs_made += 1; }
                    let ok = pf.map_or(false, |pf| {
                        proofs_checked += 1;
                        cg_dleq_verify(&s.ctx, &s.setup.g, &ct.0, &s.key.vk(&s.ctx, i), &d, &pf)
                    });
                    if ok { verified.push((i, d)); } else { blamed.push(i); }
                }
                // t verified partials: by DLEQ soundness each equals c1^{sk_i}, so this cannot fail
                let v = check(&verified).expect("t DLEQ-verified partials must decrypt correctly");
                (v, false)
            }
        };
        let shares: Vec<BigUint> = m_sh.iter().map(|mi| (&v + &q - mi) % &q).collect();
        let vg = C::g_mul(&v);
        let vks: Vec<C::P> = (1..=s.n).map(|i| C::add(&vg, &C::neg(&eval_commit::<C>(&m_coms, i)))).collect();
        blamed.sort();
        Ok(Unsealed { shares, vks, blamed, optimistic, proofs_made, proofs_checked, v, mask_coms: m_coms })
    }

    /// x·P with every node's x_i·P DLEQ-proved; `faulty` nodes send wrong points and are blamed.
    pub fn open_point(&self, u: &Unsealed<C>, p: &C::P, faulty: &[u32]) -> Result<(C::P, Vec<u32>), RobustError> {
        let s = self.subnet;
        let mut order: Vec<u32> = shuffled(s.n);
        let (mut good, mut blamed, mut vals) = (Vec::new(), Vec::new(), Vec::new());
        while good.len() < s.t as usize {
            let i = order.pop().ok_or(RobustError::TooManyFaults)?;
            let xi = &u.shares[(i - 1) as usize];
            let mut yi = C::mul(p, xi);
            let pf = dleq_prove::<C>(xi, p, &u.vks[(i - 1) as usize], &yi);
            if faulty.contains(&i) { yi = C::add(&yi, &C::g_mul(&BigUint::from(1u8))); }
            if dleq_verify::<C>(p, &u.vks[(i - 1) as usize], &yi, &pf) { good.push(i); vals.push(yi); } else { blamed.push(i); }
        }
        let q = C::q();
        let res = good.iter().zip(&vals).fold(C::identity(), |acc, (&i, y)| C::add(&acc, &C::mul(y, &lagrange_q(i, &good, &q))));
        blamed.sort();
        Ok((res, blamed))
    }

    /// k·P for a dealt nonce k, on any base P (e.g. Monero's T), every node's k_i·P DLEQ-proved
    /// against its public K_i = k_i·G; `faulty` nodes send wrong points and are blamed. Does not consume
    /// the nonce: the same k is later used, once, by `respond`.
    pub fn nonce_point(&self, nonce: &Nonce<C>, p: &C::P, faulty: &[u32]) -> Result<(C::P, Vec<u32>), RobustError> {
        let s = self.subnet;
        let q = C::q();
        let mut order: Vec<u32> = shuffled(s.n);
        let (mut good, mut blamed, mut vals) = (Vec::new(), Vec::new(), Vec::new());
        while good.len() < s.t as usize {
            let i = order.pop().ok_or(RobustError::TooManyFaults)?;
            let idx = (i - 1) as usize;
            let ki = &nonce.shares[idx];
            let mut yi = C::mul(p, ki);
            let pf = dleq_prove::<C>(ki, p, &nonce.vks[idx], &yi);
            if faulty.contains(&i) { yi = C::add(&yi, &C::g_mul(&BigUint::from(1u8))); }
            if dleq_verify::<C>(p, &nonce.vks[idx], &yi, &pf) { good.push(i); vals.push(yi); } else { blamed.push(i); }
        }
        let res = good.iter().zip(&vals).fold(C::identity(), |acc, (&i, y)| C::add(&acc, &C::mul(y, &lagrange_q(i, &good, &q))));
        blamed.sort();
        Ok((res, blamed))
    }

    pub fn deal_nonce(&self) -> Nonce<C> {
        let s = self.subnet;
        let q = C::q();
        let k = rand::thread_rng().gen_biguint_below(&q);
        let (shares, coefs) = shamir_q_coefs(&k, s.n, s.t, &q);
        let coms: Vec<C::P> = coefs.iter().map(|a| C::g_mul(a)).collect();
        let vks = (1..=s.n).map(|i| eval_commit::<C>(&coms, i)).collect();
        let id = { let mut n = self.next_id.borrow_mut(); *n += 1; *n };
        Nonce { id, shares, r: coms[0].clone(), vks }
    }

    /// Signature response Σλ_i (k_i + c·x_i) with every share checked (s_i·G == K_i + c·X_i).
    /// Consumes the nonce (compile-time one-use) and records its id (run-time one-use).
    pub fn respond(&self, nonce: Nonce<C>, c: &BigUint, u: &Unsealed<C>, faulty: &[u32]) -> Result<(BigUint, Vec<u32>), RobustError> {
        if !self.used.borrow_mut().insert(nonce.id) { return Err(RobustError::NonceReused(nonce.id)); }
        let s = self.subnet;
        let q = C::q();
        let mut order: Vec<u32> = shuffled(s.n);
        let (mut good, mut blamed, mut vals) = (Vec::new(), Vec::new(), Vec::new());
        while good.len() < s.t as usize {
            let i = order.pop().ok_or(RobustError::TooManyFaults)?;
            let idx = (i - 1) as usize;
            let mut si = (&nonce.shares[idx] + c * &u.shares[idx]) % &q;
            if faulty.contains(&i) { si = (si + 1u32) % &q; }
            if C::g_mul(&si) == C::add(&nonce.vks[idx], &C::mul(&u.vks[idx], c)) { good.push(i); vals.push(si); } else { blamed.push(i); }
        }
        let res = good.iter().zip(&vals).fold(BigUint::zero(), |acc, (&i, v)| (acc + lagrange_q(i, &good, &q) * v) % &q);
        blamed.sort();
        Ok((res, blamed))
    }

    /// Per-node signature shares s_i = k_i + c·x_i for an EXTERNAL verifier (e.g. a canister that checks
    /// s_i·G == K_i + c·X_i itself). Consumes the nonce and records its id, exactly like `respond`.
    /// `faulty` nodes return a wrong share.
    pub fn respond_shares(&self, nonce: Nonce<C>, c: &BigUint, u: &Unsealed<C>, faulty: &[u32]) -> Result<Vec<(u32, BigUint)>, RobustError> {
        if !self.used.borrow_mut().insert(nonce.id) { return Err(RobustError::NonceReused(nonce.id)); }
        let q = C::q();
        Ok((1..=self.subnet.n).map(|i| {
            let idx = (i - 1) as usize;
            let mut si = (&nonce.shares[idx] + c * &u.shares[idx]) % &q;
            if faulty.contains(&i) { si = (si + 1u32) % &q; }
            (i, si)
        }).collect())
    }

    /// Test hook: try to replay a nonce id (as a malicious caller would with a copied id).
    pub fn replay_id(&self, id: u64) -> Result<(), RobustError> {
        if self.used.borrow().contains(&id) { Err(RobustError::NonceReused(id)) } else { Ok(()) }
    }
}
