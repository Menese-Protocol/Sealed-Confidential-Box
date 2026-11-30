//! Distributed key generation and resharing for the class-group wrapping key W
//! (plan item C). Group order unknown ⇒ all sharing is over the INTEGERS, with
//! Feldman commitments in the class group (g^x is well defined for x ∈ Z).
//!
//! DKG (joint-Feldman, integer Shamir): dealer i picks P_i(z) = s_i + Σ_k a_ik z^k,
//! publishes C_ik = g^{a_ik} (C_i0 = g^{s_i}), sends P_i(j) to node j. Node j checks
//!   g^{P_i(j)} == Π_k C_ik^{j^k};
//! a failing dealer is disqualified. sk = Σ_{QUAL} s_i, sk_j = Σ_{QUAL} P_i(j),
//! h = Π C_i0, and verification keys VK_j = g^{sk_j} = Π_k A_k^{j^k}, A_k = Π_i C_ik.
//!
//! RESHARING to a new committee (same secret, same h): any t old nodes S re-deal.
//! With integer Lagrange λ_j (Σ_{j∈S} λ_j sk_j = Δ·sk, Δ = n_old!), old node j uses
//!   Q_j(z) = λ_j sk_j + Σ_k Δ·c_jk z^k,
//! commits D_j0 = g^{λ_j sk_j} (checked == VK_j^{λ_j}) and D_jk = g^{c_jk}; receivers
//! verify against D_j0 · Π_k D_jk^{Δ j^k} (they apply Δ themselves, so every random
//! coefficient is forced to be a multiple of Δ). Then Σ_j Q_j(i) = Δ·(sk + Σ_k C_k i^k)
//! is divisible by Δ and the new share sk'_i = Σ_j Q_j(i) / Δ is a fresh integer
//! Shamir sharing of EXACTLY sk. New commitments: B_0 = h, B_k = Π_j D_jk.
//!
//! Transport: in production each P_i(j) / Q_j(i) is encrypted to node j (ICP MEGa);
//! this module simulates the network in-process. Joint-Feldman can bias the public
//! key's distribution (Gennaro–Jarecki–Krawczyk–Rabin); `run_dkg_pedersen` is the
//! unbiased variant used for the wrapping key.

use crate::threshold::{factorial, lagrange_int};
use crate::{nucomp, pow, Ctx, Form};
use num_bigint::{BigInt, BigUint, RandBigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Zero};

fn pow_i(ctx: &Ctx, f: &Form, e: &BigInt) -> Form {
    let p = pow(ctx, f, e.magnitude());
    if e.sign() == Sign::Minus { p.inverse() } else { p }
}

fn eval(coefs: &[BigInt], x: u32) -> BigInt {
    let xb = BigInt::from(x);
    coefs.iter().rev().fold(BigInt::zero(), |acc, c| acc * &xb + c)
}

/// Π_k C_k^{scale · x^k}
fn commit_eval(ctx: &Ctx, commits: &[Form], x: u32, scale: &BigInt) -> Form {
    let mut acc = ctx.identity();
    let mut xp = BigInt::one();
    for (k, c) in commits.iter().enumerate() {
        let e = if k == 0 { xp.clone() } else { &xp * scale };
        acc = nucomp(ctx, &acc, &pow_i(ctx, c, &e));
        xp *= BigInt::from(x);
    }
    acc
}

pub struct Dealing {
    pub h_i: Form,           // g^{s_i}: this dealer's contribution to the public key h
    pub commits: Vec<Form>,  // C_0..C_{t-1} (C_0 = g^{S·s_i})
    pub shares: Vec<BigInt>, // shares[j-1] for receiver j (encrypted to j in production)
}

/// What each node keeps after DKG/resharing.
pub struct KeyState {
    pub n: u32,
    pub t: u32,
    pub h: Form,
    pub shares: Vec<BigInt>,  // simulation: all nodes' shares (each node holds only its own)
    pub commits: Vec<Form>,   // aggregated polynomial commitments A_0 = g^{S·sk}, A_k
    /// The shared value is S·sk, not sk: integer Shamir of the bare secret leaks sk mod (products of
    /// corrupted indices) — Lean TSR.Hiding.unscaled_share_leaks. TSR.Hiding.scaled_shift_exists needs
    /// only that the product of the corrupted indices divides S; any ≤ t−1 distinct indices ≤ n have a
    /// product dividing n!, so S = n! of the largest subnet this key has been shared over.
    pub scale: BigUint,
}

/// Largest committee size supported (IC subnets: 7, 13, 28, 34, NNS ≈ 40).
/// S = n!: every product of distinct indices ≤ n divides S (13! is 33 bits).
pub fn share_scale(n: u32) -> BigUint {
    factorial(n)
}

impl KeyState {
    pub fn vk(&self, ctx: &Ctx, j: u32) -> Form {
        commit_eval(ctx, &self.commits, j, &BigInt::one())
    }
}

/// Coefficient size for integer Shamir: secret bits + Δ bits + statistical slack.
pub fn coef_bits(secret_bits: u64, n: u32, stat: u64) -> u64 {
    secret_bits + factorial(n).bits() + stat
}

/// Dealer for the DKG. `cheat_to`: send a wrong share to that receiver (test).
pub fn dkg_deal(ctx: &Ctx, g: &Form, n: u32, t: u32, secret_bits: u64, stat: u64, cheat_to: Option<u32>) -> Dealing {
    let mut rng = rand::thread_rng();
    let scale = BigInt::from(share_scale(n));
    let cb = coef_bits(secret_bits + scale.bits(), n, stat);
    let s_i = BigInt::from(rng.gen_biguint(secret_bits));
    let mut coefs = vec![&scale * &s_i];
    coefs.extend((1..t).map(|_| BigInt::from(rng.gen_biguint(cb))));
    let commits = coefs.iter().map(|a| pow_i(ctx, g, a)).collect();
    let mut shares: Vec<BigInt> = (1..=n).map(|j| eval(&coefs, j)).collect();
    if let Some(j) = cheat_to {
        shares[(j - 1) as usize] += 1;
    }
    Dealing { h_i: pow_i(ctx, g, &s_i), commits, shares }
}

/// Receiver j's check of one dealing.
pub fn verify_share(ctx: &Ctx, g: &Form, d: &Dealing, j: u32, scale: &BigInt) -> bool {
    pow_i(ctx, g, &d.shares[(j - 1) as usize]) == commit_eval(ctx, &d.commits, j, scale)
}

/// Run the DKG among n nodes. Returns the key state and the disqualified dealers.
pub fn run_dkg(ctx: &Ctx, g: &Form, n: u32, t: u32, secret_bits: u64, stat: u64, bad_dealer: Option<(u32, u32)>) -> (KeyState, Vec<u32>) {
    let dealings: Vec<Dealing> = (1..=n)
        .map(|i| {
            let cheat = bad_dealer.and_then(|(d, to)| if d == i { Some(to) } else { None });
            dkg_deal(ctx, g, n, t, secret_bits, stat, cheat)
        })
        .collect();
    // every receiver checks every dealing; any valid complaint disqualifies the dealer
    let one = BigInt::one();
    let mut disq = Vec::new();
    let scale_i = BigInt::from(share_scale(n));
    for (k, d) in dealings.iter().enumerate() {
        let consistent_h = pow_i(ctx, &d.h_i, &scale_i) == d.commits[0];
        if !consistent_h || (1..=n).any(|j| !verify_share(ctx, g, d, j, &one)) {
            disq.push(k as u32 + 1);
        }
    }
    let qual: Vec<usize> = (0..n as usize).filter(|k| !disq.contains(&(*k as u32 + 1))).collect();
    assert!(qual.len() >= t as usize, "not enough qualified dealers");
    let shares: Vec<BigInt> = (0..n as usize).map(|j| qual.iter().map(|&i| &dealings[i].shares[j]).sum()).collect();
    let commits: Vec<Form> = (0..t as usize)
        .map(|k| qual.iter().fold(ctx.identity(), |acc, &i| nucomp(ctx, &acc, &dealings[i].commits[k])))
        .collect();
    let h = qual.iter().fold(ctx.identity(), |acc, &i| nucomp(ctx, &acc, &dealings[i].h_i));
    (KeyState { n, t, h, shares, commits, scale: share_scale(n) }, disq)
}

/// Reshare from `old` (using old-node set `s`) to a new committee of size n_new,
/// threshold t_new. Same secret, same h. `bad`: (old dealer, new receiver) cheat.
/// Returns Err(dealer) if a dealer is caught (caller retries without it).
pub fn reshare(
    ctx: &Ctx,
    g: &Form,
    old: &KeyState,
    s: &[u32],
    n_new: u32,
    t_new: u32,
    stat: u64,
    bad: Option<(u32, u32)>,
    secret_bits: u64,
    zero_sum_masks: bool,
) -> Result<KeyState, u32> {
    let mut rng = rand::thread_rng();
    let delta = BigInt::from(factorial(old.n));
    let delta_u = factorial(old.n);
    // Zero-sum masks (proposed constant-size resharing; security argument pending):
    // dealer j picks R[j][k] for every other dealer k (sent privately to k), publishes
    // E[j][k] = g^{R[j][k]}, and uses Z_j = Σ_k (R[j][k] - R[k][j]); Σ_j Z_j = 0.
    // With masks, |S| >= t+1 is REQUIRED: with at most t-1 corrupt old nodes, every honest
    // dealer then has an honest partner, so its Z_j contains a value the adversary does not
    // know. With |S| = t the adversary can hold all of an honest dealer's partners, its mask
    // is then fully known, and the (smaller) padding no longer hides λ_j·sk_j. See doc 03.
    if zero_sum_masks {
        assert!(s.len() as u32 >= old.t + 1, "zero-sum masks need |S| >= t+1 old dealers");
    }
    // Scale for the new subnet: S_new = lcm(S_old, n_new!) (factorials, so the larger one); every old
    // contribution is multiplied by ρ = S_new / S_old so the new shares encode S_new·sk.
    let new_scale = num_integer::Integer::lcm(&old.scale, &share_scale(n_new));
    let rho = BigInt::from(&new_scale / &old.scale);
    let lams: Vec<BigInt> = s.iter().map(|&j| lagrange_int(j, s, &delta_u) * &rho).collect();
    let frees: Vec<BigInt> = s.iter().zip(&lams).map(|(&j, l)| l * &old.shares[(j - 1) as usize]).collect();
    let tz = s.len();
    let mut zs = vec![BigInt::zero(); tz];
    let mut gz = vec![ctx.identity(); tz]; // g^{Z_j} from the public E's
    if zero_sum_masks {
        let mb = frees.iter().map(|f| f.bits()).max().unwrap() + stat + 8;
        let r: Vec<Vec<BigInt>> = (0..tz).map(|_| (0..tz).map(|_| BigInt::from(rng.gen_biguint(mb))).collect()).collect();
        let e: Vec<Vec<Form>> = (0..tz).map(|a| (0..tz).map(|b| if a == b { ctx.identity() } else { pow_i(ctx, g, &r[a][b]) }).collect()).collect();
        for a in 0..tz {
            for b in 0..tz {
                if a != b {
                    zs[a] += &r[a][b] - &r[b][a];
                    gz[a] = nucomp(ctx, &gz[a], &nucomp(ctx, &e[a][b], &e[b][a].inverse()));
                }
            }
        }
        let total = gz.iter().fold(ctx.identity(), |acc, x| nucomp(ctx, &acc, x));
        assert!(total == ctx.identity(), "masks must sum to zero");
    }
    let mut dealings = Vec::new();
    for (idx, &j) in s.iter().enumerate() {
        let lam = lams[idx].clone();
        let free = &frees[idx] + &zs[idx];
        // c_jk must hide free/Δ at t_new - 1 points: bits(free) - bits(Δ) + log terms + stat
        // Δ·c_jk must mask free/Δ like a fresh integer-Shamir dealing of a secret of that
        // size: bits(free) - bits(Δ_old) + bits(n_new!) + stat (+8 margin).
        let cb = if zero_sum_masks {
            // Masks hide each contribution individually, but the honest masks sum to a value
            // the adversary knows, so the padding must statistically hide the SUM of honest
            // contributions, i.e. Δ_old·sk: bits(sk) + bits(Δ_old) + bits(n_new!) + stat (+8).
            // Constant in the epoch number (doc 04).
            secret_bits + new_scale.bits() + delta.bits() + factorial(n_new).bits() + stat + 8
        } else {
            (free.bits() + factorial(n_new).bits() + stat + 8).saturating_sub(delta.bits())
        };
        let mut coefs = vec![free.clone()];
        let cs: Vec<BigInt> = (1..t_new).map(|_| BigInt::from(rng.gen_biguint(cb))).collect();
        let mut commits = vec![pow_i(ctx, g, &free)];
        commits.extend(cs.iter().map(|c| pow_i(ctx, g, c)));
        coefs.extend(cs.iter().map(|c| c * &delta));
        let mut shares: Vec<BigInt> = (1..=n_new).map(|i| eval(&coefs, i)).collect();
        if let Some((bj, to)) = bad {
            if bj == j {
                shares[(to - 1) as usize] += 1;
            }
        }
        // public check: D_j0 == VK_j^{λ_j} · g^{Z_j}
        if commits[0] != nucomp(ctx, &pow_i(ctx, &old.vk(ctx, j), &lam), &gz[idx]) {
            return Err(j);
        }
        dealings.push((j, Dealing { h_i: ctx.identity(), commits, shares }));
    }
    for (j, d) in &dealings {
        if (1..=n_new).any(|i| !verify_share(ctx, g, d, i, &delta)) {
            return Err(*j);
        }
    }
    // consistency: Π D_j0 == A_0^{Δ·ρ}  (Σ ρ·λ_j share_j = Δ·S_new·sk; A_0 = g^{S_old·sk})
    let prod0 = dealings.iter().fold(ctx.identity(), |acc, (_, d)| nucomp(ctx, &acc, &d.commits[0]));
    let a0_new = pow_i(ctx, &old.commits[0], &rho);
    assert!(prod0 == pow_i(ctx, &a0_new, &delta), "resharing does not preserve the secret");
    let shares: Vec<BigInt> = (0..n_new as usize)
        .map(|i| {
            let sum: BigInt = dealings.iter().map(|(_, d)| &d.shares[i]).sum();
            let (q, r) = sum.div_rem(&delta);
            assert!(r.is_zero(), "new share not divisible by Δ");
            q
        })
        .collect();
    let mut commits = vec![a0_new];
    for k in 1..t_new as usize {
        commits.push(dealings.iter().fold(ctx.identity(), |acc, (_, d)| nucomp(ctx, &acc, &d.commits[k])));
    }
    Ok(KeyState { n: n_new, t: t_new, h: old.h.clone(), shares, commits, scale: new_scale })
}

pub fn max_share_bits(k: &KeyState) -> u64 {
    k.shares.iter().map(|s| s.bits()).max().unwrap_or(0)
}

pub fn shares_as_uint(k: &KeyState) -> Vec<BigUint> {
    k.shares.iter().map(|s| s.to_biguint().expect("negative share")).collect()
}

// ======================================================================================
// ICP-style unbiased DKG (doc 05): MASKED phase (Pedersen commitments g^a·g2^b, like ICP's
// `Random` transcript) fixes the qualified set before anything about the key is visible;
// then a REVEAL phase (Feldman g^a, like ICP's `ReshareOfMasked` making the key public).
// A dealer that withholds or lies in the reveal phase is NOT dropped: honest receivers'
// shares reconstruct its polynomial (GJKR'99 New-DKG), so it cannot steer h.
// ======================================================================================

/// Exact rational arithmetic for reconstructing a cheater's integer polynomial.
#[derive(Clone, Debug)]
struct Frac {
    n: BigInt,
    d: BigInt,
}
impl Frac {
    fn new(n: BigInt, d: BigInt) -> Frac {
        let g = n.gcd(&d);
        let (mut n, mut d) = if g.is_zero() { (n, d) } else { (n / &g, d / &g) };
        if d.sign() == Sign::Minus {
            n = -n;
            d = -d;
        }
        Frac { n, d }
    }
    fn int(x: BigInt) -> Frac { Frac { n: x, d: BigInt::one() } }
    fn add(&self, o: &Frac) -> Frac { Frac::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d) }
    fn sub(&self, o: &Frac) -> Frac { Frac::new(&self.n * &o.d - &o.n * &self.d, &self.d * &o.d) }
    fn mul(&self, o: &Frac) -> Frac { Frac::new(&self.n * &o.n, &self.d * &o.d) }
    fn div(&self, o: &Frac) -> Frac { Frac::new(&self.n * &o.d, &self.d * &o.n) }
}

/// Coefficients of the unique degree < pts.len() polynomial through (x_j, y_j), over ℚ.
/// Returns None unless all coefficients are integers.
pub fn interpolate_int(pts: &[(u32, BigInt)]) -> Option<Vec<BigInt>> {
    let k = pts.len();
    let mut coef = vec![Frac::int(BigInt::zero()); k];
    for (j, (xj, yj)) in pts.iter().enumerate() {
        // basis polynomial L_j(z) = Π_{m≠j} (z - x_m)/(x_j - x_m)
        let mut basis = vec![Frac::int(BigInt::one())];
        let mut den = Frac::int(BigInt::one());
        for (m, (xm, _)) in pts.iter().enumerate() {
            if m == j { continue; }
            let mut nb = vec![Frac::int(BigInt::zero()); basis.len() + 1];
            for (e, c) in basis.iter().enumerate() {
                nb[e + 1] = nb[e + 1].add(c);
                nb[e] = nb[e].sub(&c.mul(&Frac::int(BigInt::from(*xm))));
            }
            basis = nb;
            den = den.mul(&Frac::int(BigInt::from(*xj as i64 - *xm as i64)));
        }
        let scale = Frac::int(yj.clone()).div(&den);
        for e in 0..k {
            coef[e] = coef[e].add(&basis[e].mul(&scale));
        }
    }
    coef.into_iter().map(|f| if f.d.is_one() { Some(f.n) } else { None }).collect()
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Misbehave {
    /// phase 1: wrong share to receiver j (caught, dealer disqualified)
    BadShare(u32),
    /// phase 2: refuse to reveal g^{a_k}
    Withhold,
    /// phase 2: reveal inconsistent values
    BadReveal,
}

pub struct PedersenOutcome {
    pub key: KeyState,
    pub disqualified: Vec<u32>,
    pub reconstructed: Vec<u32>,
    /// simulation-only: Σ of every QUAL dealer's secret, to check h == g^{that}
    pub sim_secret_sum: BigInt,
}

pub fn run_dkg_pedersen(
    ctx: &Ctx, g: &Form, g2: &Form, n: u32, t: u32, secret_bits: u64, stat: u64,
    bad: Option<(u32, Misbehave)>,
) -> PedersenOutcome {
    let mut rng = rand::thread_rng();
    let scale = BigInt::from(share_scale(n));
    let cb = coef_bits(secret_bits + scale.bits(), n, stat);
    // ---- phase 1: masked dealings of S·s_i ----
    struct D { s: BigInt, a: Vec<BigInt>, sh: Vec<BigInt>, bl: Vec<BigInt>, com: Vec<Form> }
    let dealers: Vec<D> = (1..=n).map(|i| {
        let s_i = BigInt::from(rng.gen_biguint(secret_bits));
        let mut a = vec![&scale * &s_i];
        a.extend((1..t).map(|_| BigInt::from(rng.gen_biguint(cb))));
        let b: Vec<BigInt> = (0..t).map(|_| BigInt::from(rng.gen_biguint(cb))).collect();
        let com = a.iter().zip(&b).map(|(x, y)| nucomp(ctx, &pow_i(ctx, g, x), &pow_i(ctx, g2, y))).collect();
        let mut sh: Vec<BigInt> = (1..=n).map(|j| eval(&a, j)).collect();
        let bl: Vec<BigInt> = (1..=n).map(|j| eval(&b, j)).collect();
        if let Some((d, Misbehave::BadShare(to))) = bad { if d == i { sh[(to - 1) as usize] += 1; } }
        D { s: s_i, a, sh, bl, com }
    }).collect();
    let one = BigInt::one();
    let mut disq = Vec::new();
    for (k, d) in dealers.iter().enumerate() {
        let ok = (1..=n).all(|j| {
            let lhs = nucomp(ctx, &pow_i(ctx, g, &d.sh[(j - 1) as usize]), &pow_i(ctx, g2, &d.bl[(j - 1) as usize]));
            lhs == commit_eval(ctx, &d.com, j, &one)
        });
        if !ok { disq.push(k as u32 + 1); }
    }
    let qual: Vec<usize> = (0..n as usize).filter(|k| !disq.contains(&(*k as u32 + 1))).collect();
    assert!(qual.len() >= t as usize);
    // QUAL is now FIXED. Nothing about g^{s_i} has been revealed yet.
    // ---- phase 2: reveal Feldman commitments ----
    let mut reconstructed = Vec::new();
    let mut reveals: Vec<Vec<Form>> = Vec::new();
    let mut h_parts: Vec<Form> = Vec::new(); // g^{s_i}, checked against the reveal: (g^{s_i})^S == A_i0
    for &k in &qual {
        let i = k as u32 + 1;
        let d = &dealers[k];
        let mut rev: Option<Vec<Form>> = Some(d.a.iter().map(|x| pow_i(ctx, g, x)).collect());
        let hi = pow_i(ctx, g, &d.s);
        if let Some((bd, m)) = bad {
            if bd == i {
                match m {
                    Misbehave::Withhold => rev = None,
                    Misbehave::BadReveal => { if let Some(r) = rev.as_mut() { r[0] = nucomp(ctx, &r[0], g); } }
                    _ => {}
                }
            }
        }
        let consistent = rev.as_ref().map_or(false, |r| {
            pow_i(ctx, &hi, &scale) == r[0]
                && (1..=n).all(|j| pow_i(ctx, g, &d.sh[(j - 1) as usize]) == commit_eval(ctx, r, j, &one))
        });
        if consistent {
            reveals.push(rev.unwrap());
            h_parts.push(hi);
        } else {
            // honest receivers open their shares of this dealer; interpolate exactly over ℚ
            let pts: Vec<(u32, BigInt)> = (1..=t).map(|j| (j, d.sh[(j - 1) as usize].clone())).collect();
            let coefs = interpolate_int(&pts).expect("dealer polynomial must be integral");
            let (s_rec, rem) = coefs[0].div_rem(&scale);
            assert!(rem.is_zero(), "reconstructed constant must be a multiple of S");
            reveals.push(coefs.iter().map(|x| pow_i(ctx, g, x)).collect());
            h_parts.push(pow_i(ctx, g, &s_rec));
            reconstructed.push(i);
        }
    }
    let shares: Vec<BigInt> = (0..n as usize).map(|j| qual.iter().map(|&k| &dealers[k].sh[j]).sum()).collect();
    let commits: Vec<Form> = (0..t as usize)
        .map(|m| reveals.iter().fold(ctx.identity(), |acc, r| nucomp(ctx, &acc, &r[m])))
        .collect();
    let sim_secret_sum: BigInt = qual.iter().map(|&k| dealers[k].s.clone()).sum();
    let h = h_parts.iter().fold(ctx.identity(), |acc, x| nucomp(ctx, &acc, x));
    PedersenOutcome { key: KeyState { n, t, h, shares, commits, scale: share_scale(n) }, disqualified: disq, reconstructed, sim_secret_sum }
}
