//! Chain-agnostic sealed-register engine (simulated subnet).
//!
//! One engine for every chain: the chain supplies only its prime-order group (`Curve`).
//! The wrapping key W comes from the ICP-style masked DKG (`dkg::run_dkg_pedersen`).
//! Operations, mirroring the TSR API:
//!   seal()                 -> Register (Enc_W(x), X = x·G); no node keeps a share
//!   unseal(&reg)           -> per-node Shamir shares of x mod q (checked: v·G − M == X)
//!   deal_nonce()           -> per-node shares of a fresh k, and R = k·G  (presignature)
//!   open_point(shares, P)  -> x·P for any point P, from any t nodes' x_i·P  (key images,
//!                             DH values); in production each x_i·P carries a DLEQ proof
//!   combine(values)        -> Σ λ_i v_i mod q  (signature responses)
//! Nodes are simulated in one process; network/consensus are not modelled here.

use crate::cl::ClPublic;
use crate::dkg::{run_dkg_pedersen, shares_as_uint, KeyState};
use crate::setup::{hash_to_gq, ClSetup};
use crate::threshold::{combine_decrypt, partial_decrypt};
use crate::{Ctx, Form};
use num_bigint::{BigInt, BigUint, RandBigInt};
use num_integer::Integer;
use num_traits::{One, Zero};
use rand::seq::SliceRandom;

/// A chain's prime-order group. Scalars are passed as BigUint mod q.
pub trait Curve {
    type P: Clone + PartialEq + std::fmt::Debug;
    fn q() -> BigUint;
    fn g_mul(k: &BigUint) -> Self::P;
    fn mul(p: &Self::P, k: &BigUint) -> Self::P;
    fn add(a: &Self::P, b: &Self::P) -> Self::P;
    fn neg(a: &Self::P) -> Self::P;
    fn identity() -> Self::P;
    /// Canonical encoding (hashed into Fiat–Shamir challenges; must be unique per point).
    fn enc(p: &Self::P) -> Vec<u8>;
}

#[derive(Clone)]
pub struct Register<C: Curve> {
    pub ct: (Form, Form),
    pub x_pub: C::P,
}

pub struct Subnet<C: Curve> {
    pub n: u32,
    pub t: u32,
    pub setup: ClSetup,
    pub ctx: Ctx,
    pub key: KeyState,
    pub pk: ClPublic,
    _c: std::marker::PhantomData<C>,
}

fn modq(x: &BigInt, q: &BigUint) -> BigUint {
    x.mod_floor(&BigInt::from(q.clone())).to_biguint().unwrap()
}

/// Lagrange coefficient at 0 mod q for node i in set s.
pub fn lagrange_q(i: u32, s: &[u32], q: &BigUint) -> BigUint {
    let qi = BigInt::from(q.clone());
    let (mut num, mut den) = (BigInt::one(), BigInt::one());
    for &j in s {
        if j != i {
            num = (num * BigInt::from(j)).mod_floor(&qi);
            den = (den * BigInt::from(j as i64 - i as i64)).mod_floor(&qi);
        }
    }
    let inv = den.extended_gcd(&qi).x.mod_floor(&qi);
    modq(&(num * inv), q)
}

/// Shamir over Z_q: shares (1..=n) of `secret` with threshold t.
pub fn shamir_q(secret: &BigUint, n: u32, t: u32, q: &BigUint) -> Vec<BigUint> {
    shamir_q_coefs(secret, n, t, q).0
}

/// Shamir over Z_q returning (shares, coefficients [secret, a_1, …, a_{t-1}]) for Feldman commitments.
pub fn shamir_q_coefs(secret: &BigUint, n: u32, t: u32, q: &BigUint) -> (Vec<BigUint>, Vec<BigUint>) {
    let mut rng = rand::thread_rng();
    let coefs: Vec<BigUint> = (1..t).map(|_| rng.gen_biguint_below(q)).collect();
    let shares = shamir_eval(secret, &coefs, n, q);
    let mut all = vec![secret.clone()];
    all.extend(coefs);
    (shares, all)
}

fn shamir_eval(secret: &BigUint, coefs: &[BigUint], n: u32, q: &BigUint) -> Vec<BigUint> {
    (1..=n)
        .map(|i| {
            let x = BigUint::from(i);
            let mut acc = BigUint::zero();
            for c in coefs.iter().rev() {
                acc = ((acc + c) * &x) % q;
            }
            (acc + secret) % q
        })
        .collect()
}

pub fn random_set(n: u32, t: u32) -> Vec<u32> {
    let mut v: Vec<u32> = (1..=n).collect();
    v.shuffle(&mut rand::thread_rng());
    let mut s = v[..t as usize].to_vec();
    s.sort();
    s
}

impl<C: Curve> Subnet<C> {
    /// Subnet bootstrap: CL setup over the chain's group order + ICP-style masked DKG for W.
    pub fn new(n: u32, domain: &[u8]) -> Self {
        let t = (n - 1) / 3 + 1;
        let setup = ClSetup::generate(&C::q(), 128, domain);
        let ctx = Ctx::new(setup.delta_q.clone());
        let (g2, _) = hash_to_gq(&ctx, &setup.q, domain, b"tsr-cl-generator-g2");
        let out = run_dkg_pedersen(&ctx, &setup.g, &g2, n, t, setup.r_bits, 40, None);
        let pk = ClPublic::new(setup.delta_k.clone(), setup.delta_q.clone(), setup.q.clone(), setup.g.clone(), out.key.h.clone(), setup.r_bits, 6);
        Subnet { n, t, setup, ctx, key: out.key, pk, _c: std::marker::PhantomData }
    }

    fn q(&self) -> &BigUint {
        &self.setup.q
    }

    /// t dealers each deal a random value: (per-node shares, public point, Enc_W of it).
    fn deal_sum(&self) -> (Vec<BigUint>, C::P, (Form, Form)) {
        let q = self.q().clone();
        let mut rng = rand::thread_rng();
        let mut shares = vec![BigUint::zero(); self.n as usize];
        let mut pubp = C::identity();
        let mut ct: Option<(Form, Form)> = None;
        for _ in 0..self.t {
            let v = rng.gen_biguint_below(&q);
            for (i, s) in shamir_q(&v, self.n, self.t, &q).into_iter().enumerate() {
                shares[i] = (&shares[i] + s) % &q;
            }
            pubp = C::add(&pubp, &C::g_mul(&v));
            let c = self.pk.encrypt(&v, &rng.gen_biguint(self.setup.r_bits));
            ct = Some(match ct { None => c, Some(a) => self.pk.add(&a, &c) });
        }
        (shares, pubp, ct.unwrap())
    }

    /// Seal: a fresh register; node shares are discarded.
    pub fn seal(&self) -> Register<C> {
        let (_shares, x_pub, ct) = self.deal_sum();
        Register { ct, x_pub }
    }

    /// Unseal with a random t-node set. Returns all nodes' shares of x (mod q),
    /// after the one-equation check v·G − M == X.
    pub fn unseal(&self, reg: &Register<C>) -> Vec<BigUint> {
        let q = self.q().clone();
        let (m_shares, m_pub, m_ct) = self.deal_sum();
        let ct = self.pk.add(&reg.ct, &m_ct);
        let set = random_set(self.n, self.t);
        let sk = shares_as_uint(&self.key);
        let parts: Vec<Form> = set.iter().map(|&i| partial_decrypt(&self.ctx, &ct.0, &sk[(i - 1) as usize])).collect();
        let v = combine_decrypt(&self.ctx, &q, &self.setup.delta_k, &ct.1, &set, &parts, self.n, &self.key.scale).expect("unseal decrypt");
        assert_eq!(C::add(&C::g_mul(&v), &C::neg(&m_pub)), reg.x_pub, "unseal check v·G − M == X failed");
        m_shares.iter().map(|mi| (&v + &q - mi) % &q).collect()
    }

    /// Presignature-style nonce: per-node shares of k and R = k·G.
    pub fn deal_nonce(&self) -> (Vec<BigUint>, C::P) {
        let q = self.q().clone();
        let k = rand::thread_rng().gen_biguint_below(&q);
        (shamir_q(&k, self.n, self.t, &q), C::g_mul(&k))
    }

    /// x·P from a t-node set's x_i·P (DLEQ-proved per node in production).
    pub fn open_point(&self, shares: &[BigUint], p: &C::P) -> C::P {
        let set = random_set(self.n, self.t);
        set.iter().fold(C::identity(), |acc, &i| {
            let part = C::mul(p, &shares[(i - 1) as usize]);
            C::add(&acc, &C::mul(&part, &lagrange_q(i, &set, self.q())))
        })
    }

    /// Σ λ_i v_i mod q over a t-node set (e.g. signature responses s_i).
    pub fn combine(&self, per_node: &[BigUint]) -> BigUint {
        let q = self.q();
        let set = random_set(self.n, self.t);
        set.iter().fold(BigUint::zero(), |acc, &i| (acc + lagrange_q(i, &set, q) * &per_node[(i - 1) as usize]) % q)
    }
}

impl<C: Curve> Subnet<C> {
    /// Σ λ_i v_i mod q over a random set of `k` nodes. Use k = 2t-1 for values that are
    /// products of two degree-(t-1) sharings (degree 2t-2), e.g. k^{-1}·x for ECDSA.
    pub fn combine_k(&self, per_node: &[BigUint], k: u32) -> BigUint {
        assert!(k <= self.n, "not enough nodes for this degree");
        let q = self.q();
        let set = random_set(self.n, k);
        set.iter().fold(BigUint::zero(), |acc, &i| (acc + lagrange_q(i, &set, q) * &per_node[(i - 1) as usize]) % q)
    }

    /// Fresh random shared value (degree t-1) with its public point.
    pub fn deal_random(&self) -> (Vec<BigUint>, C::P) {
        self.deal_nonce()
    }
}
