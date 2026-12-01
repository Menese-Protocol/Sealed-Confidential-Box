# Concurrent signing sessions and optimistic unseal: constructions and proofs

This document covers four properties:
- **Signing (§A).** Signing stays unforgeable when any number of sessions run at once and the caller chooses each message after seeing the presignature points (the ROS setting).
- **Unseal (§B).** The optimistic unseal never accepts a wrong value, and leaks nothing beyond the always-prove protocol, even against an adversary that picks its partial decryptions after seeing the honest ones.
- **Inconsistent mask dealings (§C).** A dealer whose ciphertext does not match its commitment is identified and dropped, without blaming any node and without proofs on the happy path.
- **Owner binding (§D).** A register is bound to its owner, so another canister cannot adopt a copied ciphertext or have a register used for messages it chose.

Labels follow `docs/SPEC.md`:
- **[L]** checked in Lean (`lean/TSR/Signing.lean`, `lean/TSR/Consistency.lean`, `lean/TSR/Unseal.lean`).
- **[P]** proved here.
- **[T]** tested.
- **[A]** assumption.

Notation:
- `G` is the base point of a prime-order group of order `q`.
- `X = x·G` is a register's public point.
- `n` nodes, threshold `t`; the adversary corrupts at most `t − 1` nodes.

---

## A. Concurrent signing sessions

### A.1 The attack on unbound presignatures

A presignature `(R₀ = k·G, K_i = k_i·G)` is dealt before any message exists, so the caller sees `R₀` first. Suppose the challenge is `c = H(R₀ ‖ A ‖ m)` for a message `m` the caller picks afterwards. Then the adversary can do the following:
1. Open `ℓ > log₂ q` sessions.
2. In each session `i`, compute the two challenges `c_i⁰, c_i¹` for two candidate messages.
3. Set `ρ_i = 2^i / (c_i¹ − c_i⁰)` and `R* = Σ ρ_i R_{0,i}`.
4. Choose the bits `b_i` so that `Σ ρ_i c_i^{b_i} = H(R* ‖ A ‖ m*)` (**[L]** `ros_combination`: the per-session choice becomes a free subset sum).

The `ℓ` honest responses then combine into a valid signature on a message `m*` that was never submitted. This is the polynomial-time ROS solution of Benhamouda, Lepoint, Loss, Orrù and Raykova [1].

The attack needs no corrupted node. Checking every share and computing the challenge in the coordinator do not stop it.

**[T]** `crates/tsr-chains/tests/ros_attack.rs::bllor_forgery_succeeds_against_unbound_presignatures` runs it: 253 Ed25519 sessions on a 13-node subnet, and the forgery verifies.

### A.2 Construction: bound, re-randomized presignatures

1. **Presignature.** The subnet deals `k` with Feldman commitments; `R₀` and every `K_i` are public. A presignature cannot be used to respond.
2. **Transcript.** The coordinator fixes the session transcript `τ`. It contains the message and every input of the challenge except the subnet's nonce: the public key, any co-signer's nonce point, and the wallet commitments in FCMP++. The coordinator records `R₀` as used.
3. **Beacon.** Only after that, public randomness `β` is drawn. On the IC this is the subnet's random tape (`raw_rand`, threshold-BLS based).
4. **Rerandomize.** `δ = H_δ(β ‖ R₀ ‖ τ) mod q`, from 512 hash bits. Then:
   - `k' = k + δ`, `R' = R₀ + δ·G`, `K'_i = K_i + δ·G`;
   - for another base `P` (Monero `Hp`, FCMP++ `T`), `k'·P = k·P + δ·P`.
5. **Challenge.** The coordinator computes the chain's challenge itself, from `τ` and `R'`. It never takes it from the caller.
6. **Response.** Node `i` answers `s_i = k'_i + c·x_i`. The coordinator accepts a share iff `s_i·G = K'_i + c·X_i`.
   - **[L]** `bound_share_check`: this check holds exactly for the correct share.
7. **One use.**
   - A presignature is bound at most once (the engine records the id; the canister records `R₀`, even if the session later fails).
   - A bound nonce answers at most once.
   - **[L]** `presig_reuse_reveals_key`: one presignature answering two different challenges reveals `x`, so this rule is necessary.

This is the re-randomized presignature of Groth and Shoup [2, §8], with the randomness source they name for the IC (the random tape).

Code:
- engine: `crates/tsr-cl/src/robust.rs` (`Presig`, `bind`, `rerandomizer`);
- plain engine: `registers.rs` (`deal_presig`, `bind`);
- coordinator: `crates/tsr-canister/src/lib.rs` (`start_sign` awaits `raw_rand` after storing the transcript).

### A.3 Theorem A (Schnorr family)

**Setting.**
- The verification equation is `s·G = R + c·A`, with `c = H(R, A, m)` (Ed25519, BIP340, RedPallas).
- The adversary:
  - corrupts up to `t − 1` nodes;
  - in a two-party deployment, also holds the user's key `x_u` (so `A = x_u·G + X`);
  - sees every presignature when it is dealt;
  - opens any number of sessions concurrently and chooses each transcript adaptively;
  - makes `Q_H` hash queries and `Q_S` signing queries.
- `H` is a random oracle.
- **[A]** `β` is unpredictable to the adversary when `τ` is fixed. (The random tape is a unique threshold-BLS signature with the subnet's threshold, so fewer than `t` nodes can neither predict it nor bias it.)

**Claim.** If the adversary outputs a valid signature on a message that was never the message of a completed session, a key-only attacker with the same running time forges Schnorr signatures under `X`. The two success probabilities differ by at most `Q_S·(Q_H + Q_S)/q`. By the forking lemma [3], this reduces to the discrete logarithm of `X`.

**Proof.**

*Game 0* is the real system.

*Game 1* answers signing queries without `x`:
- **Presignature `j`:** sample `a_j, b_j` uniformly and publish `R_{0,j} = a_j·G + b_j·X`.
- **Signing query on `j`, transcript `τ`** (the message `m`, any co-signer nonce `R_u`, and the key `A`, all fixed):
  1. draw `δ` and set `R' = R_u + R_{0,j} + δ·G`;
  2. program `H(R', A, m) := −b_j`;
  3. return the subnet response `a_j + δ`.

Game 1 and Game 0 are identical unless the point being programmed was already defined. The argument:

1. **The programmed point is fresh.**
   - `R'` contains `δ·G`, with `δ` uniform and drawn after `R_u`, `m` and `A` were fixed.
   - So for every adversarial choice, `R'` is uniform (**[L]** `rerand_fiber_card`).
   - The point was queried before with probability at most `(Q_H + Q_S)/q`.
   - This is the step that fails without binding. In A.1, the adversary chooses `m` after seeing the point it will be signed with, and queries `H` at both candidates beforehand.
2. **Presignatures and challenges have the real distribution.**
   - `(a, b) ↦ (a + b·x, −b)` is a bijection (**[L]** `presig_sim_bijective`).
   - So the discrete log of `R₀` and the challenge are uniform and independent, as in Game 0, where `k` is uniform and `c` is a fresh oracle value.
   - Different presignatures use independent coins, so the joint view over any interleaving of sessions is identical.
3. **The response is the real one, and it verifies.**
   - `a + δ = k + δ + c·x` with `k = a + b·x` and `c = −b` (**[L]** `presig_sim_response`).
   - It satisfies the verification equation (**[L]** `presig_sim_verifies`).
   - With a co-signer, the co-signer's own part is computed by the adversary as before.
4. **Corrupted nodes.** The simulator samples the corrupted parties' shares of `k_j` and of the unsealed `x` itself. It then obtains the honest `K_{j,i}` and `X_i` by Lagrange interpolation in the exponent from `R_{0,j}` (respectively the unseal's public data, §B) and the corrupted shares. It obtains the honest signature shares the same way, from the response and the corrupted shares. This is the standard simulation of a degree-`(t−1)` sharing from `t − 1` points plus the secret [4].
   - Every share the coordinator accepts satisfies `bound_share_check`, so the combined response is the single-signer response.
5. **Union bound.** Over the `Q_S` programmed points, Games 0 and 1 differ with probability at most `Q_S·(Q_H + Q_S)/q`.

**The forgery in Game 1.**
- A forgery `(R*, s*)` on an unsigned message `m*` uses `H(R*, A, m*)`, which is never programmed. Game 1 never uses `x`, so this is a key-only forgery.
- With a co-signer, `s* − c*·x_u` is a key-only forgery under `X` for the oracle `c = H(R, x_u·G + X, m)`.
- The forking lemma [3] extracts `x`.

**Strong unforgeability.** Suppose `(R*, m*)` equals a programmed `(R', m)`. Then `s*·G = R' + c·A = s·G`, so `s* = s`, and the output is not new. ∎

### A.4 Other signature programs

**ECDSA.**
- The construction is exactly the one of Groth–Shoup Theorem 5 [2, §8.3]: `k' = k + δ`, `R = R₀ + δ·G`, `δ` unpredictable and revealed, drawn at the signing request.
- Their bound in the elliptic-curve generic group model is essentially that of plain ECDSA, including against raw-digest signing.
- The threshold inversion follows their pointer to Bar-Ilan–Beaver [5]. The product `k'·a` (a uniform mask) is opened only after `δ`, and the nodes hold shares of `k'^{-1} = a / (k'·a)`.
- Code: `crates/tsr-chains/examples/chain_ecdsa.rs`.

**FCMP++ SA+L.**
- The subnet answers `k₁' + e·y` and `k₂' − e·y` on two bound presignatures.
- The challenge `e` is computed by the coordinator from a transcript that holds the transaction hash and every wallet commitment before the beacon.
- The simulation of A.3 applies with `R_{0,1} = a₁·G + b·Y` and `R_{0,2} = a₂·G − b·Y`, programming `e := −b`. The pair is jointly uniform, because `a₁` and `a₂` are independent.
- Code: `crates/tsr-fcmp/src/lib.rs`.

**Monero CLSAG.**
- The subnet's nonce enters the ring at the signer's position through `k'·G` and `k'·Hp(P)`. The ring transcript (ring, key image, pseudo-output, message, the user's nonce points) is fixed before the beacon.
- The simulation programs the ring hash at the signer's link. That input contains `R'`, which is fresh for the same reason as in A.3, step 1. `k'·Hp(P) = a·Hp(P) + b·(x·Hp(P))` is computable from the public key-image part.
- The hardened variant keeps its MuSig2/FROST two-nonce binding factor as well [6, 7].

Each chain's own verifier is unchanged and checks every signature these programs produce:

| Program | Verifier |
|---|---|
| Taproot | `k256` BIP340 |
| Zcash | `reddsa` |
| Monero CLSAG | `monero-clsag` |
| FCMP++ SA+L | `SpendAuthAndLinkability::verify` |
| ECDSA | `k256` |
| Canister Ed25519 | `ed25519-consensus` |

### A.5 Evidence

- **[T]** `ros_attack.rs`, with the same adversary in both runs:
  - against unbound presignatures, the forgery verifies;
  - against `bind`, all 253 nonces are moved by the beacon after the messages were fixed, and the forgery fails;
  - a used nonce id is refused.
- **[T]** `crates/tsr-pic/tests/tsr_on_replica.rs` on PocketIC (13-node application subnet):
  - the canister draws `raw_rand` after storing the transcript;
  - canister and nodes derive the same `δ` and `R'`;
  - a second session on the same presignature is refused;
  - faulty shares are blamed;
  - the returned signature verifies under `ed25519-consensus`.

---

## B. Optimistic unseal

### B.1 Protocol

1. **Round 1.** The first `t` responders publish bare partial decryptions `D_i` of `ct = reg.ct ⊕ Enc_W(m)`. They are combined into a candidate `v`, which is accepted iff `v·G − M = X`. Here `M = m·G` is the constant term of the mask's Feldman commitments, and every honest node has checked its own mask share `m_i` against those commitments.
2. **Round 2** (only if the check fails):
   - the round-1 contributors prove their partials (class-group DLEQ against `VK_i`);
   - failures are blamed;
   - further proved partials are collected until `t` are verified;
   - the check is repeated.
3. **Round 3** (only if `t` verified partials still fail): the fault lies in the mask dealing.
   - Every mask dealer proves, under this unseal's label, that its ciphertext encrypts the discrete log of its committed point (§C).
   - Dealers that fail are dropped; no node is blamed.
   - Rounds 1–2 run again on the ciphertext re-formed from the remaining contributions.
   - `DealingInconsistent` is returned only if no dealer fails its proof or none remains. Neither can happen while at most `t − 1` dealers are corrupt (§C).

Code: `crates/tsr-cl/src/robust.rs::unseal_with`.

### B.2 Theorem B1 (soundness; no computational assumption)

**Claim.** Let `X` be the register's point, and `M_0, …, M_{t−1}` mask commitments against which the honest nodes' shares are consistent. Then for **every** way of producing the published partials, including partials chosen after seeing all honest ones by an adversary with unbounded computing power:
- an accepted value satisfies `v = x + m`;
- the derived shares `v − m_i` are a degree-`(t−1)` Shamir sharing of `x`.

**Proof.**
- The acceptance predicate depends only on `(v, M, X)`.
- `v·G − m·G = x·G` with `G ≠ 0` forces `v = x + m` in the field (**[L]** `integrity_check_sound`).
- The interpolation of `v − m_i` at 0 is `x` (**[L]** `unseal_check_then_shares`).
- **[L]** `optimistic_accept_sound` states the combination step for an arbitrary `combine : P → F` applied to arbitrary partials.
- No property of the partials, the class group or the decoding enters the proof. Adaptivity therefore cannot help. ∎

A wrong partial that leaves `v` unchanged is accepted, which is harmless: `v` and every derived share are then exactly correct. A wrong partial that changes `v` is rejected.

### B.3 Theorem B2 (nothing leaks beyond the always-prove protocol)

**Claim.** Consider any adversary and network schedule. The adversary's view in the optimistic protocol is an efficiently computable function of its view in the always-prove protocol run with the same coins and schedule (the protocol in which every responder publishes its partial together with its DLEQ proof). Hence any distinguisher for the optimistic protocol is a distinguisher for the always-prove protocol, with the same advantage.

**Proof.**
1. The honest messages of the optimistic protocol are:
   - the partials of the nodes that respond;
   - DLEQ proofs, only from the nodes asked in round 2.

   Every one of these is also published, with the same value, in the always-prove run.
2. Everything else is a deterministic function of public data: the ciphertext, the published partials, `M` and `X`. This covers:
   - whether the round-1 check passes;
   - the failed candidate `v'`;
   - which nodes are asked to prove;
   - the order of the fallback.

   The adversary already holds all of these inputs: the honest partials, its own partials, and the public values.
3. So the optimistic view is a projection of the always-prove view: delete the proofs that were never requested and append values computable from the rest.
4. Round 2 reuses the same ciphertext and the same mask. No second mask value is ever decrypted, so no second `x + m'` is revealed. ∎

**What the theorem rests on.** The always-prove protocol is ordinary threshold CL decryption with DLEQ-proved partials, which this design already relied on:
- **[A]** Its view is simulatable from the plaintext `v` alone (threshold CL decryption [8, 9]; class-group DLEQ zero-knowledge with `κ = 40`-bit statistical hiding).
- **[L]** `mask_fiber_card`: with at least one honest mask dealer, `v` is uniform for every `x`.

So the optimistic path reveals nothing about `x`. This holds whether round 1 succeeds or fails, and whether a corrupted node's partial shifts the result or not.

### B.4 Liveness

- With at most `t − 1` faulty nodes, `t` honest responders exist. Round 2 then terminates with `t` verified partials, using DLEQ soundness under the low-order and strong-root assumptions [8].
- If the mask dealing is consistent, the check then passes. If it is not, round 3 removes every inconsistent contribution, and the next pass succeeds (§C, Theorem C).
- **[T]** `crates/tsr-chains/tests/optimistic_unseal.rs`:
  - all honest;
  - silent nodes;
  - corrupt partials (fallback; only corrupt nodes blamed);
  - refusal to prove;
  - too many faults.
- **[T]** `crates/tsr-chains/tests/corrupt_partials_detected.rs`: over 300 unseals with four corrupt nodes, round 1
  succeeds exactly when no corrupt node is in it, and only corrupt nodes are blamed. Each simulated corrupt node
  shifts its partial by its own `g^{e_i}`, so the shifts of several corrupt nodes do not cancel in the combination.

---

## C. Inconsistent mask dealings

### C.1 The consistency proof

Statement: a CL ciphertext `(c₁, c₂)`, a curve point `M`, and a label `L`. Witness: `m ∈ Z/q` and `r ∈ ℤ` with
- `c₁ = g^r`,
- `c₂ = h^r·f^m`,
- `M = m·G`.

The prover:
1. commits `T₁ = g^{ρ_r}`, `T₂ = h^{ρ_r}·f^{ρ_m}`, `T₃ = ρ_m·G`;
2. computes the challenge `e = H(L ‖ c₁ ‖ c₂ ‖ M ‖ T₁ ‖ T₂ ‖ T₃) ∈ [0, 2^λ)`;
3. answers `z_r = ρ_r + e·r` over ℤ and `z_m = ρ_m + e·m mod q`.

The verifier checks:
- `g^{z_r} = T₁·c₁^e`;
- `h^{z_r}·f^{z_m} = T₂·c₂^e`;
- `z_m·G = T₃ + e·M`;
- the range of `z_r`.

Code: `crates/tsr-cl/src/consistency.rs`.

**Properties:**
- **[L]** Completeness: `consistency_complete`.
- **[L]** Special soundness. Two accepting transcripts with `e ≠ e'` give:
  - an exact `m̂` with `M = m̂·G` (`extract_ec`);
  - `(e − e')·(c₁ − r̂·g) = 0` and `(e − e')·(c₂ − r̂·h − m̂·f) = 0` (`extract_c1`, `extract_c2`).

  Under the low-order assumption, these give an exact witness (`extract_exact`).
- **[A]** The integrality of `r̂` (strong-root assumption), together with the low-order assumption. These are the same class-group assumptions as for the partial-decryption DLEQ [8].
- **[P]** With Fiat–Shamir in the random oracle model and the statement and label inside the hash, the proof is an argument of knowledge and simulation-sound [11, 12]:
  - an accepting proof under `L` yields `(m, r)`;
  - seeing proofs under other labels does not help produce one under `L`.
- **Zero-knowledge** is statistical, with distance `2^{−κ}` (`κ = 40`).

### C.2 Theorem C (round 3)

**Claim.** Assume at most `t − 1` of the `t` mask dealers are corrupt. Then:
1. an honest dealer is never dropped;
2. every inconsistent dealer is dropped;
3. the unseal then completes with a correct result;
4. no node is blamed for a dealer's fault;
5. nothing about `x` leaks.

**Proof.**
1. **Honest dealers.** An honest dealer's proof verifies (completeness).
2. **Inconsistent dealers.** A dealer whose ciphertext does not encrypt the discrete log of its committed point has no witness, so its proof fails (soundness).
3. **Round 3 has work to do.** If every remaining contribution is consistent, `t` verified partials decrypt `x + m` with `M = m·G`, and the check passes (**[L]** `integrity_check_complete`). So whenever round 3 runs, at least one inconsistent dealer is present.
4. **Termination and correctness.** Each pass of round 3 removes at least one dealer and never an honest one. At least one honest dealer always remains, so the loop ends with a consistent set. The result is correct by Theorem B1.
5. **No node blamed.** A node is blamed only for a failed DLEQ proof of its own partial (round 2). Round 3 blames dealers only.
6. **Privacy.**
   - The final mask contains at least one honest contribution, so the published `v` is uniform (**[L]** `mask_fiber_card`).
   - The value of the failed pass is computable from published partials. Its difference from the final `v` is the sum of the dropped contributions, which only corrupt dealers made, and which the adversary therefore already knows.
   - The honest dealers' proofs are zero-knowledge.

   So the adversary's view is simulatable from the final `v`, as in Theorem B2. ∎

**[T]** `crates/tsr-chains/tests/dealing_and_import.rs`:
- an honest dealing makes no dealer proofs;
- one inconsistent dealer is dropped and nobody is blamed;
- `t − 1` inconsistent dealers are all dropped;
- inconsistent dealers combined with corrupt and silent nodes: only corrupt nodes are blamed, and the result is correct each time;
- the proof refuses another label, a wrong plaintext, a mauled statement, tampered responses and out-of-range responses.

## D. Owner binding

### D.1 Construction (coordinator canister)

- **Owner.** Every register carries an `owner` principal.
- **Generated register.** The owner calls `request_seal`. The register becomes active only when `t` distinct nodes post the same `(ct, X)` for that request. At least one honest node is then among them, so the register is the one the subnet dealt, and no single corrupt node can plant a key it knows.
- **Imported register.**
  1. The owner's device encrypts the existing key `x` to the subnet's key.
  2. It attaches a consistency proof (§C.1) under the label `tsr-import-v1/‖owner`.
  3. The owner calls `import_register(ct, X, proof)`.
  4. The canister records the caller as the owner.
  5. Each node verifies the proof under the label of that recorded caller (not a label the caller states) and approves.
  6. The register becomes active with `t` approvals.
- **Use.** Only the owner can call `request_sign(reg, msg)`. Unseal and signing sessions are tied to such a request, so the message always comes from the owner. Each request yields one session.

Code: `crates/tsr-canister/src/lib.rs`, and `registers.rs::{import_request, accept_import}`.

### D.2 Theorem D

**Claim.** An adversary controlling any principals other than the owner `P`, and up to `t − 1` nodes, can neither:
- (i) obtain a register owned by one of its principals whose secret is related to `P`'s register by a known offset; nor
- (ii) obtain a signature or decryption from `P`'s register on an input `P` did not request.

**Proof.**
- **Generated registers.** A register owned by an adversarial principal is either generated or imported. A generated register's dealing comes from the subnet and is independent of `P`'s secret.
- **Imported registers.**
  - An import under the adversary's label verifies only if the adversary can produce an accepting proof for `(ct', X')` under that label.
  - Copying `P`'s proof fails, because the label is hashed (**[T]**).
  - Producing a new proof yields, by knowledge soundness and simulation soundness (§C.1), the plaintext `x'` of `ct'`.
  - If `X' = X + Δ·G` for a known `Δ`, then `x = x' − Δ`. The adversary would have computed `P`'s secret, contradicting the privacy of unseal (§B) and of the import proof (zero-knowledge).
  - This proves (i).
- **Requests.** For (ii), `request_sign` checks the caller against the register's owner. A session can only be opened for an owner's request, using that request's message. **[T]**: a non-owner request is refused.
- **Sessions.** One session per request and one per presignature are enforced as in §A. ∎

**[T]**
- `dealing_and_import.rs`: an owner's import unseals to the imported `x`. Under another owner, the copied proof, a fresh proof without the witness, and a mauled ciphertext with its matching point are each refused.
- `tsr-pic/tests/tsr_on_replica.rs` (PocketIC):
  - a register goes active exactly at `t` matching node posts;
  - B's import is approved under B's principal;
  - A's copy of B's import fails the nodes' check and never becomes a register;
  - B's request to sign with A's register is refused;
  - the signature is made on the owner's message.

## E. Reproduce

```
cd crates/tsr-chains && cargo test --release --test ros_attack -- --nocapture
cd crates/tsr-chains && cargo test --release --test optimistic_unseal
cd crates/tsr-chains && cargo test --release --test corrupt_partials_detected -- --nocapture
cd crates/tsr-chains && cargo test --release --test dealing_and_import -- --nocapture
cd crates/tsr-canister && cargo build --release --target wasm32-unknown-unknown
cd crates/tsr-pic && cargo test --release --test tsr_on_replica -- --nocapture
cd lean && ./verify.sh          # includes TSR/Signing.lean (S1–S8) and TSR/Consistency.lean (C1–C5)
```

## References

1. F. Benhamouda, T. Lepoint, J. Loss, M. Orrù, M. Raykova. *On the (in)security of ROS.* EUROCRYPT 2021.
2. J. Groth, V. Shoup. *On the security of ECDSA with additive key derivation and presignatures.* EUROCRYPT 2022 (ePrint 2021/1330), §1.1.3 and §8, Theorem 5.
3. D. Pointcheval, J. Stern. *Security arguments for digital signatures and blind signatures.* J. Cryptology 13(3), 2000. M. Bellare, G. Neven. *Multi-signatures in the plain public-key model and a general forking lemma.* CCS 2006.
4. R. Gennaro, S. Jarecki, H. Krawczyk, T. Rabin. *Secure distributed key generation for discrete-log based cryptosystems.* J. Cryptology 20, 2007.
5. J. Bar-Ilan, D. Beaver. *Non-cryptographic fault-tolerant computing in constant number of rounds of interaction.* PODC 1989.
6. J. Nick, T. Ruffing, Y. Seurin. *MuSig2: simple two-round Schnorr multi-signatures.* CRYPTO 2021.
7. C. Komlo, I. Goldberg. *FROST: flexible round-optimized Schnorr threshold signatures.* SAC 2020.
8. G. Castagnos, D. Catalano, F. Laguillaumie, F. Savasta, I. Tucker. *Bandwidth-efficient threshold EC-DSA.* PKC 2020.
9. L. Braun, I. Damgård, C. Orlandi. *Secure multiparty computation from threshold encryption based on class groups.* CRYPTO 2023.
10. V. Shoup. *The many faces of Schnorr: a toolkit for the modular design of threshold Schnorr signatures.* CiC 2025 (ePrint 2023/1019).
11. S. Faust, M. Kohlweiss, G. A. Marson, D. Venturi. *On the non-malleability of the Fiat–Shamir transform.* INDOCRYPT 2012.
12. D. Bernhard, O. Pereira, B. Warinschi. *How not to prove yourself: pitfalls of the Fiat–Shamir heuristic and applications to Helios.* ASIACRYPT 2012.
13. V. Shoup, R. Gennaro. *Securing threshold cryptosystems against chosen ciphertext attack.* J. Cryptology 15, 2002.
