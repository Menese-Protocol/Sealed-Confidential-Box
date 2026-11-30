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
| Import | An existing secret `x` is encrypted on the owner's device under `h`, with a consistency proof (the ciphertext encrypts the discrete log of `X = x·G`) bound to the label `tsr-import-v1/‖owner`. The subnet accepts it only if the proof verifies under the label of the principal that imported it. Only the ciphertext, `X` and the proof leave the device. | `registers.rs::{import_request, accept_import}`, `consistency.rs` |
| Unseal | A fresh mask `m` is dealt (Feldman-committed Shamir sharing mod `q`, plus `Enc_W(m)`). Partial decryptions `D_i = c₁^{sk_i}` give `v = x + m`, and the node shares are `v − m_i`. **Optimistic:** `t` bare partials are combined and the result is accepted iff `v·G − M = X`. Only on failure are class-group DLEQ proofs collected, the faulty nodes blamed, and the partials recombined. If `t` verified partials still fail, each mask dealer proves under the unseal's label that its ciphertext encrypts the discrete log of its committed point; dealers that fail are dropped and the unseal runs again on the remaining contributions. | `robust.rs::unseal_with`, `consistency.rs` |
| Use | `open_point` gives `x·P` (Chaum–Pedersen per node). `deal_presig` deals a presignature (`R₀ = k·G`, `K_i` public); it can be used only after `bind` fixes the session transcript (message, co-signer nonces, every other challenge input) and public randomness `β` drawn afterwards gives `δ = H(β ‖ R₀ ‖ τ)`, `k' = k + δ`, `R' = R₀ + δ·G`. `nonce_point` gives `k'·P` on any base. `respond` gives `s_i = k'_i + c·x_i`, checked by `s_i·G = K'_i + c·X_i`. A presignature is bound once and a nonce answers once (ownership plus id sets). | `robust.rs`, `registers.rs` |
| Reshare | Zero-sum-mask resharing to a new committee, with constant share size across epochs. Requires `\|S_old\| ≥ t+1`; the padding covers `Δ_old·sk`; the scale grows to `lcm(S_old, n_new!)` when the subnet grows. | `dkg.rs::reshare` |

In a two-of-two deployment the user's share is held outside the subnet, so the subnet alone cannot produce a signature.

**Coordinator canister** (`crates/tsr-canister`):
- stores registers, each with an owner principal. A generated register becomes active when `t` distinct nodes post the same `(ct, X)` for the owner's `request_seal`. An imported register (`import_register`) becomes active when `t` nodes approve it (`approve_import`) after verifying its proof under the label of the principal that imported it;
- accepts unseal and signing work only for an owner's request (`request_sign(reg, msg)`), so the message always comes from the owner; each request yields one session;
- accepts an unseal only if `v·G − M = X`, and derives every node's verification share `X_i` itself from the mask commitments;
- checks that presignature commitments lie on one polynomial of degree `< t`, and refuses a presignature that has ever started a session;
- fixes the session transcript, then draws the subnet's random tape (`raw_rand`) and re-randomizes the presignature (`R' = R₀ + δ·G`);
- computes the Ed25519 challenge from `R'` itself;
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
- **[L]/[P]** Optimistic unseal soundness (`docs/SIGNING-AND-UNSEAL-PROOFS.md` §B, Theorem B1): any accepted value gives shares of `x`, however the partials were produced, including partials chosen after seeing the honest ones by a computationally unbounded adversary (`optimistic_accept_sound`). If verified partials still fail the check, the fault lies in the mask dealing and is handled as below; no node is blamed for it.
- **[P]** Optimistic unseal privacy (Theorem B2): the adversary's view, including a failed first combination, is an efficient function of its view in the protocol that proves every partial, so the optimistic path reveals nothing that protocol does not.
- **[T]** DKG bias: the attacker's hit rate on a target bit of `h` is 0.51 with the masked DKG (0.50 for a fair coin) over 300 trials.

**Mask dealings and register ownership** (`docs/SIGNING-AND-UNSEAL-PROOFS.md` §C, §D)
- **[L]/[A]** The labelled consistency proof is complete and special-sound (`consistency_complete`, `extract_c1`, `extract_c2`, `extract_ec`, `extract_exact` in `lean/TSR/Consistency.lean`), under the same low-order and strong-root assumptions as the class-group DLEQ.
- **[P]** Theorem C: with at most `t − 1` corrupt mask dealers, round 3 never drops an honest dealer, drops every inconsistent one, completes with a correct result, blames no node, and reveals nothing about `x`.
- **[P]** Theorem D: a party other than the owner, together with up to `t − 1` nodes, can neither obtain a register whose secret is related to the owner's by a known offset (a copied or mauled ciphertext fails the proof under its own label) nor obtain a signature or decryption on an input the owner did not request.
- **[T]** `crates/tsr-chains/tests/dealing_and_import.rs` (inconsistent dealers alone and mixed with corrupt and silent nodes; refused relabelled, mauled and tampered proofs; an import that unseals to the imported `x`) and `crates/tsr-pic/tests/tsr_on_replica.rs` (activation at `t` matching node posts; a copied import never activates; a non-owner's sign request is refused).

**Signing under concurrent sessions** (`docs/SIGNING-AND-UNSEAL-PROOFS.md` §A)
- **[P]** Theorem A: with bound, re-randomized presignatures, Schnorr-family signing (Ed25519, BIP340, RedPallas) is unforgeable against an adversary that sees every presignature in advance, runs any number of sessions concurrently, chooses each message adaptively, corrupts up to `t − 1` nodes and, in a two-of-two deployment, holds the user's key; random oracle model, reduction to the discrete logarithm. ECDSA uses the same construction as Groth–Shoup (EUROCRYPT 2022, Theorem 5). FCMP++ and CLSAG are covered by the same simulation.
- **[L]** The algebra the proof uses: the share check is exact (`bound_share_check`); the final nonce is uniform whatever the adversary fixed before the beacon (`rerand_fiber_card`); the simulator's presignatures and challenges have the real joint distribution (`presig_sim_bijective`) and its responses are the real ones (`presig_sim_response`, `presig_sim_verifies`); reusing a presignature reveals the key (`presig_reuse_reveals_key`); the identity behind the ROS attack (`ros_combination`).
- **[T]** The polynomial-time ROS attack (Benhamouda et al., EUROCRYPT 2021) forges against unbound presignatures over 253 concurrent sessions, and fails against bound ones; the canister draws `raw_rand` after fixing the transcript and refuses a reused presignature (`tests/ros_attack.rs`, `tsr-pic/tests/tsr_on_replica.rs`).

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

1. The padding size for zero-sum-mask resharing, and the choice `S = n_max!` when a key moves between subnet sizes.
2. Whether the hash-to-class-group construction for `g₂` (`setup.rs::hash_to_gq`) leaves its discrete log relative to `g` unknown.
3. Class-group DLEQ parameters: 128-bit challenge, 40-bit statistical hiding, responses over ℤ.
4. The decomposition used for threshold FCMP++ SA+L (only `y` shared; `x` held by the wallet, as in the FCMP++ crate's multisig design).
