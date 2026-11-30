# Sealed Confidential Box: specification

## 1. Summary

A sealed confidential box lets an Internet Computer canister hold a secret that no node and no canister can read.
- **Storage.** Each secret `x` is a *sealed register*: a Castagnos–Laguillaumie (CL_HSM) ciphertext `Enc_W(x)` stored in the canister's state, with the public point `X = x·G`.
- **The key.** The subnet holds one long-lived wrapping key `W`, threshold-shared over ℤ across its nodes.
- **Use.** To use a register, the subnet *unseals* it into fresh Shamir shares of `x` modulo the target group order. It does this by threshold-decrypting `x + m` for a jointly random mask `m`. It then runs ordinary threshold protocols on those shares: point openings, and Schnorr, EdDSA and ECDSA responses.

**Design constraints:**
- no trusted hardware;
- no per-register work on nodes while a register is idle;
- key generation, dealing and resharing modelled on the IC's existing threshold machinery.

## 2. Protocol

Notation:
- `q`: the target chain's prime group order.
- `CL_HSM` over `q`: discriminants `Δ_K = −q·q̃` and `Δ_q = q²·Δ_K`, generator `g`, kernel generator `f`.
- `n` nodes, threshold `t = ⌊(n−1)/3⌋ + 1`, and `Δ = n!`.
- Shares encode `S·sk_W`, with `S = n_max!` for the largest subnet the key has been shared over.

| Phase | Description | Code |
|---|---|---|
| Setup | Deterministic generator, and exponent bound `\|Δ_K\|^{1/2}·ln\|Δ_K\|/π·2^40` (963 bits for the Ed25519 group order). Generators are cross-checked against PARI/GP. | `crates/tsr-cl/src/setup.rs` |
| Key generation | Masked (Pedersen-style) DKG over the class group, with a hash-to-class-group second generator `g₂`. Withholding dealers are reconstructed. Integer Shamir sharing of `S·sk`. | `dkg.rs::run_dkg_pedersen` |
| Seal | `t` dealers each encrypt a random contribution under `h = g^{sk_W}`. The register is the homomorphic sum, and `X` is the sum of the Feldman points. | `registers.rs::seal` |
| Unseal | A fresh mask `m` is dealt (Feldman-committed Shamir sharing mod `q`, plus `Enc_W(m)`). Partial decryptions `D_i = c₁^{sk_i}` give `v = x + m`, and the node shares are `v − m_i`. **Optimistic:** `t` bare partials are combined and the result is accepted iff `v·G − M = X`. Only on failure are class-group DLEQ proofs collected, the faulty nodes blamed, and the partials recombined. | `robust.rs::unseal_with` |
| Use | `open_point` gives `x·P` (Chaum–Pedersen per node). `deal_nonce` / `nonce_point` give `k·P` on any base. `respond` gives `s_i = k_i + c·x_i`, checked by `s_i·G = K_i + c·X_i`. Nonces are one-use (ownership plus an id set). | `robust.rs` |
| Reshare | Zero-sum-mask resharing to a new committee, with constant share size across epochs. Requires `\|S_old\| ≥ t+1`; the padding covers `Δ_old·sk`; the scale grows to `lcm(S_old, n_new!)` when the subnet grows. | `dkg.rs::reshare` |

In a two-of-two deployment the user's share is held outside the subnet, so the subnet alone cannot produce a signature.

**Coordinator canister** (`crates/tsr-canister`):
- stores registers;
- accepts an unseal only if `v·G − M = X`, and derives every node's verification share `X_i` itself from the mask commitments;
- checks that nonce commitments lie on one polynomial of degree `< t`;
- computes the Ed25519 challenge;
- checks every signature share on-chain, blames failing nodes, combines `t` valid shares, and verifies the final signature;
- enforces one use per signing session.

## 3. Security properties and their basis

Labels:
- **[L]** machine-checked in Lean 4 + Mathlib (standard axioms only; see `lean/VERIFICATION.md`).
- **[P]** argued in this document.
- **[T]** covered by tests.
- **[A]** assumption.

**Correctness**
- **[L]** Unseal reconstructs `x`. An honest unseal passes the integrity check, and passing the check is sufficient for the derived shares to be shares of `x` (`integrity_check_sound`). This is the property optimistic combining relies on.
- **[L]** Resharing: masks sum to zero; new shares are exact quotients; the secret and the threshold are preserved.
- **[L]** Class-group arithmetic: NUDUPL/NUCOMP preserve the discriminant and compute the same class as textbook composition (`fast_eq_textbook`). Reduction is correct.
- **[L]** The fixed-width GCD core (`crates/tsr-core`) is proved on its own Rust source: it never panics, and computes exactly its specification.
- **[T]** The Rust NUCOMP/NUDUPL equal the Lean reference on fresh production-size inputs. Per-operation certificates from the production code are checked by a proven checker, and tampered certificates are rejected.

**Privacy**
- **[L]** The published `v = x + m` is uniformly distributed for every `x` and every adversarial offset (`mask_fiber_card`).
- **[L]** Lemmas for masked resharing:
  - integer Shamir of a bare secret reveals it modulo each corrupted index, which is why the shared value is scaled;
  - scaled sharing admits integral shifts between any two secrets;
  - Lemma C (`lemmaC_complete`) bounds the statistical distance between the corrupted views of two secrets.
- **[P]** The simulation argument for resharing is built from these lemmas.
- **[A]** Hard subgroup membership for CL_HSM; the low-order and strong-root assumptions for the class-group DLEQ; the random oracle for Fiat–Shamir; erasure of old shares at epoch change.

**Robustness**
- **[T]** With `f = 4` of 13 nodes misbehaving in every operation, only faulty nodes are blamed and every operation completes.
- **[T]** Optimistic unseal:
  - no proofs on the happy path;
  - wrong partials trigger the fallback, which blames only corrupt nodes;
  - a node that does not prove is excluded;
  - silent nodes are not blamed;
  - too many faults gives `TooManyFaults`.
- **[P]** Optimistic unseal soundness: a wrong partial `D_i·e` multiplies the combination by `e^{λ'_i}`, with `λ'_i = Δ·S·λ_i` invertible mod `q`. Either decoding fails, or `v` shifts by a non-zero amount mod `q` and the point check fails. The only undetected case, `e^{λ'_i} = 1`, leaves `v` correct.
- **[T]** DKG bias: the attacker's hit rate on a target bit of `h` is 0.51 with the masked DKG (0.50 for a fair coin) over 300 trials.

**Chain programs**, each checked by that chain's reference code:

| Chain | Checked by |
|---|---|
| Bitcoin Taproot | `k256` BIP340 verification |
| Monero CLSAG | `monero-clsag` |
| Monero FCMP++ SA+L | `SpendAuthAndLinkability::verify` from the FCMP++ reference implementation |
| Zcash Orchard | `reddsa` |
| ECDSA | `k256` |
| Encrypted data | ChaCha20-Poly1305 |

## 4. Measured costs

Measured on a shared 24-core x86-64 server; the minimum CPU time over many runs.

| Operation | Cost |
|---|---|
| CL encryption | about 6 to 8 ms |
| CL decryption (963-bit key) | about 20 ms |
| Per-node work per unseal (13-node subnet, 1,127-bit share), happy path | about 25 ms (one partial decryption) |
| Simulated 13-node unseal, total work for the whole subnet | 0.21 s on the happy path; 1.99 s with 8 corrupt nodes, including the proof fallback |

## 5. Scope and limitations

- **Simulation.** The node-side protocol runs in one process. Nonces and masks come from in-process dealers; in a replica integration they would come from the subnet's transcript machinery.
- **Not inside the replica.** The coordinator canister runs on PocketIC (an NNS subnet plus a 13-node application subnet) and on a single local replica process. Node-side cryptography runs beside the replica, not inside it.
- **FCMP++.** `I` is a random point, as in the FCMP++ crate's own SA+L test (Monero uses `I = Hp(O)`). The membership proof does not involve the spend key.
- **Not formalized.** The full simulation-based security proofs (the lemmas they rest on are formalized), and the outer big-integer composition code (covered instead by the certificate checker and the differential test).
- **Review status.** Not independently reviewed.

## 6. Open questions

1. Soundness of optimistic unseal against an adversary that chooses its partials after seeing the honest ones, and whether a failed combination can leak anything.
2. The padding size for zero-sum-mask resharing, and the choice `S = n_max!` when a key moves between subnet sizes.
3. Whether the hash-to-class-group construction for `g₂` (`setup.rs::hash_to_gq`) leaves its discrete log relative to `g` unknown.
4. Class-group DLEQ parameters: 128-bit challenge, 40-bit statistical hiding, responses over ℤ.
5. Nonce handling under concurrent signing sessions (ROS-style attacks).
6. The decomposition used for threshold FCMP++ SA+L (only `y` shared; `x` held by the wallet, as in the FCMP++ crate's multisig design).
