# Threshold Secret Registers: formal verification

**One command:** `./verify.sh` (from this directory). It:
1. rebuilds the development;
2. confirms there is no `sorry`, `admit` or `axiom` declaration;
3. prints `#print axioms` for **every** theorem and fails on anything beyond Lean's three standard axioms;
4. reruns the Rust↔Lean differential test on freshly generated vectors;
5. checks **per-operation certificates** from the production Rust code with the proven checker (`tsr_check`), and confirms tampered certificates are rejected;
6. **re-extracts the production fixed-width core from its Rust source** (`crates/tsr-core`, via `cargo hax into lean`, Aeneas backend), fails if the committed Lean model differs from what the current source produces, rebuilds the 32 theorems about that extracted code, and checks that hax assumed nothing (`Assumptions/` declares nothing).

Steps 3 and 6 also require the number of axiom reports to equal the number of declared theorems, so a name that fails to resolve cannot drop out silently.

Last run (2026-11-30): **105 theorems + 36 theorems about extracted production code, all on `propext` / `Classical.choice` / `Quot.sound` only (one uses none); Rust identical to Lean on 2,000 fresh pairs (composition + squaring) on the production 2,331-bit discriminant.**

Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lake-manifest.json`).

## What is proved

### 1. Protocol logic: sealed-register unseal (`TSR/Unseal.lean`)

| Theorem | Statement |
|---|---|
| `shift_degree_lt`, `unseal_reconstructs` | Node shares `v − m_i` derived from a masked decryption form a Shamir sharing of the secret `x`. Any threshold set interpolates to exactly `x`. |
| `seal_sum_correct`, `unseal_value_correct` | For any linearly homomorphic encryption, summed dealer ciphertexts decrypt to the summed values. |
| `integrity_check_sound` / `_complete` | The one-equation check `v·G − M = X` passes **iff** `v = x + m`. |
| `unseal_check_then_shares` | If the check passes, the derived shares reconstruct `x`. |
| `mask_fiber_card` | For any secret and any adversarial offset, each public value comes from exactly one honest mask, so a uniform mask makes `v` uniform. |

### 2. Wrapping-key resharing with zero-sum masks (`TSR/Reshare.lean`, over ℤ)

| Theorem | Statement |
|---|---|
| `masks_sum_zero` | Pairwise antisymmetric masks sum to 0. |
| `dealt_sum_eq`, `new_share_exact` | The summed dealings equal `Δ·N(i)`, so the division by `Δ` is exact. |
| `new_poly_at_zero`, `new_poly_degree` | The new shares share **exactly** the old secret, with the same threshold. |

### 3. Class-group arithmetic (`TSR/Forms.lean`, `TSR/Nudupl.lean`, `TSR/Nucomp.lean`)

| Theorem | Statement |
|---|---|
| `disc_act` | Acting by **any** integer 2×2 matrix multiplies the discriminant by `det²`. Every reduction step is an instance. |
| `posdef_eval_pos`, `act_posdef` | Positive-definite forms stay positive definite under SL₂(ℤ). |
| `reduce_disc`, `reduce_posdef` | Gauss reduction (any fuel) preserves discriminant and positive definiteness. |
| `reduce_reduced` | **Termination with an explicit bound:** with fuel `a + 1`, the result is reduced (`|b| ≤ a ≤ c`). |
| `reduceFull_correct` | Reduction plus the canonical boundary step gives a reduced form of the same discriminant. |
| `kernel_disc` | The closed form of `f^m` used for CL encryption has discriminant `q²·Δ_K`. |
| `peucl_step_inv`, `peucl_run_inv`, `peucl_finish_inv` | The partial extended Euclid (any quotient sequence, any stopping rule) maintains `A ∣ d − v·C`, `A ∣ v3 − v2·C`, and, after Cohen's sign fix, `d·v2 − v3·v = A`. |
| `nudupl_disc`, `nudupl_disc_z0` | **NUDUPL** (squaring) outputs have the input's discriminant, for every `d1 = gcd(a, b)`. |
| `nucomp_disc` | **NUCOMP** (general composition) outputs have the inputs' discriminant, for every `d1 = gcd(a1, a2, s)`. These are exactly the cases where two real bugs in the derivation were found during development. |

Hypotheses in the NUDUPL/NUCOMP theorems mirror the Rust code variable for variable: the extended-gcd relations it computes, the partial-Euclid invariants (proved above), and exactness of each division it performs (asserted at runtime in Rust). Certificates for the polynomial identities were produced by a computer-algebra system (sympy, remainder 0) and **re-checked by Lean's `ring`**. The CAS is not part of the trusted base.


### 4. The fast code computes EXACTLY the textbook product (`TSR/Gauss.lean`, `TSR/SameClass.lean`)

| Theorem | Statement |
|---|---|
| `act_act`, `Equiv.refl/symm/trans` | SL₂(ℤ) actions compose; equivalence of forms is an equivalence relation. |
| `reduceFull_equiv`, `reduceFull_canon` | Full reduction is an SL₂(ℤ) action, and its output is canonical (`|b| ≤ a ≤ c`, `b ≥ 0` on the boundary). |
| `value_lb_xy`, `value_ge_a`, `value_ge_c` | Lower bounds on the values of a reduced form. |
| `canon_unique` | **Gauss:** two equivalent canonical positive-definite forms are equal. |
| `nudupl_same_class` | NUDUPL output = (textbook Dirichlet square)·M, with `M = [[w1, w2], [v, v2]]` from the Euclid cofactors, det 1. |
| `nucomp_same_class` | NUCOMP output = (textbook Dirichlet composite)·M, with `M = [[w1, w2], [pv, pv2]]`, det 1. |
| `fast_eq_textbook` | Therefore `reduceFull(fast output) = reduceFull(textbook form)` for **every** input satisfying the code's invariants. The Rust↔Lean differential test is a consequence. |

### 5. Correctness reasoning inside the fixed-width GCD (`TSR/Lehmer.lean`)

| Theorem | Statement |
|---|---|
| `err_bound` | Truncation error of a Lehmer row with opposite-sign cofactors is `< max(|A|,|B|)·2^s`. |
| `lehmer_accept`, `lehmer_accept_exact` | The project's derived double-word acceptance rule (`ny ≥ M_new ∧ y − ny ≥ M_cur + M_new`) guarantees `0 ≤ R_new < R_cur`, so the digit quotient **is** the true quotient. |
| `stop_safe` | The stop rule never overshoots the partial-reduction bound. |
| `cofactor_signs`, `cofactor_magnitude` | Euclid cofactors alternate in sign by parity, and magnitudes add. This justifies the code's magnitude-only tracking with parity sign recovery. |

### 6. Hiding core of masked resharing (`TSR/Hiding.lean`)

| Theorem | Statement |
|---|---|
| `shift_diff_card`, `shift_tv_le` | A uniform μ-bit mask shifted by `x` moves `x` points, so the statistical distance is `≤ 2^−κ` when `x·2^κ ≤ 2^μ` (doc 04, Lemma B). |
| `honest_partner` | Lemma A: with `|S| ≥ t + 1`, every honest dealer has an honest partner. |
| `honest_partner_fails_at_t` | With `|S| = t` that guarantee is **false**. This formalizes the security hole found and fixed during development. |


### 7. Translation validation: every production operation can be certified (`TSR/CertCheck.lean`)

| Theorem | Statement |
|---|---|
| `DupCert.sound` | A valid squaring certificate proves: Rust's returned form = `reduceFull` of the textbook Dirichlet square (`a = A²`, `b = b_in + 2AC`, same discriminant). |
| `ComCert.sound` | A valid composition certificate proves: Rust's returned form = `reduceFull` of a Dirichlet composite of the inputs (`F.a·d1² = a1·a2`, `F.b ≡ b_i (mod 2a_i/d1)`, same discriminant). |

`crates/tsr-cl/src/cert.rs` runs the production `nudupl` / `nucomp` and emits every intermediate value. `tsr_check` decides `Valid` with the exact definitions the soundness theorems are about. Last run:
- **2,000 / 2,000** random-call certificates valid;
- **1,444 / 1,444** certificates covering *every* operation of one real 963-bit exponentiation valid;
- **400 / 400** tampered certificates rejected (wrong canonical representative, or one perturbed intermediate).

### 8. Integer secret sharing must be scaled (`TSR/Hiding.lean`, continued)

| Theorem | Statement |
|---|---|
| `unscaled_share_leaks`, `node2_learns_parity` | Integer Shamir of a bare secret reveals it modulo each corrupted index. This is why the shared value is scaled. |
| `scaled_shift_exists` | Sharing `S·secret`, with every product of corrupted indices dividing `S`, admits an exact integer shift between the views of any two secrets. This is the scaling used in `dkg.rs` (`S = n!` of the largest subnet the key has been shared over). |
| `lemmaC_complete` | **Lemma C, complete.** For any corrupted set `K` (`|K| ≤ m`) and EVERY event `E` on its view, the counts for secrets `σ`, `σ'` differ by at most `Σ_k |δ_k|·B^(m−1)`, with `δ` the explicit integer shift polynomial (degree ≤ `|K|`, built from `∏_K idx ∣ S`). This is the statistical-distance bound `Σ|δ_k|/B`, with no paper step. |
| `box_shift_escape` | Union bound: shifting the padding-coefficient box `[0,B)^m` by `δ` moves at most `Σ_k δ_k·B^(m−1)` vectors out of the box. With `scaled_shift_exists`, the corrupted views for two secrets are at statistical distance `≤ Σ_k δ_k / B`. |

### 9. The production fixed-width core, proved on its own source (`crates/tsr-core/proofs/lean/TsrCore/Verification/`)

`crates/tsr-core` is the dependency-free inner core of the fixed-width GCD. Production (`tsr-cl/src/fixed.rs`) calls these exact functions. hax translates the Rust source to Lean over Aeneas's `RustM` model, in which every arithmetic operation is **checked**: overflow, underflow, out-of-bounds indexing, division by zero and a failed `debug_assert!` are all a panic. So each theorem below includes **no panic** as part of its statement.

| Theorem | Function | Statement |
|---|---|---|
| `quot_spec` | `quot(x, y)` | For every 128-bit `x` and `y > 0`, returns exactly `⌊x/y⌋` (subtraction loop and hardware-division branch both covered). |
| `lin_add_n_spec` | `lin_add_n` | For `n ≤ 20` with `p·X + q·Y < 2^(64n)`, returns exactly `p·X + q·Y` over the low `n` limbs; the carry assertions are provably true. The loop invariant (`lin_add_n_loop_spec`) is `p·Xᵢ + q·Yᵢ = OUTᵢ + 2^(64i)(c1+c2+c3)`. |
| `lin_sub_n_spec` | `lin_sub_n` | For `0 ≤ p·X − q·Y < 2^(64n)`, returns exactly `p·X − q·Y`; the assertion `c1 = c2 + borrow` is provably true. The invariant over ℤ is `p·Xᵢ − q·Yᵢ = OUTᵢ + 2^(64i)(c1 − c2 − borrow)`. |
| `lehmer_matrix2_spec` | `lehmer_matrix2` (u64-magnitude implementation) | On **every** input, never panics. It returns the magnitudes and signs of a matrix `M = (a b; c d)` with `det M = (−1)^k`, alternating signs (`a·c ≤ 0`, `b·d ≤ 0`), entries `< 2^62` and `k ≤ 127`, such that `M·(x, y)` is a pair of non-negative remainders. These are exactly the facts `fixed.rs` relies on when it applies the matrix to the full-precision numbers. |
| `MInv.step` | (pure) | The production loop keeps only cofactor **magnitudes** `A, B, C, D` (no `i128`). Read through the parity signs `(+A, −B; −C, +D)` (even k) / all signs flipped (odd k), each magnitude step `C' = A + q·C` *is* the signed step `a − q·c`, so `MInv.step` is derived from `LInv.step`. The final theorem is stated in terms of the signed matrix. |
| `LInv.step`, `LInv.k_le` | (pure) | One accepted Euclid step preserves the invariant. The growth bound `2^k ≤ 2(|a|+|b|)(|c|+|d|)` caps the step counter at 127, so the `u32` counter cannot overflow. |
| `repeat20_spec` | `[v; 20]` | The array initialiser never panics, proved from hax's own model of `core::array::repeat`. |

### 10. Signing with bound, re-randomized presignatures (`TSR/Signing.lean`; proof in `docs/SIGNING-AND-UNSEAL-PROOFS.md` §A, §B)

| Theorem | Statement |
|---|---|
| `bound_share_check` | The coordinator's per-share check `s_i·G = K'_i + c·X_i` against the re-randomized commitment is exact. |
| `rerand_fiber_card` | Whatever presignature and offset the adversary fixed before the public randomness is drawn, the final nonce is uniform. |
| `presig_sim_bijective`, `presig_sim_response`, `presig_sim_verifies` | The simulator's presignatures and challenges have the real joint distribution, its responses equal the real ones, and they verify. |
| `presig_reuse_reveals_key` | One presignature used in two sessions with different challenges reveals the key (why reuse is refused). |
| `ros_combination` | The linear identity behind the ROS attack on unbound nonces. |
| `optimistic_accept_sound` | Optimistic unseal: for any combination function applied to any partials, an accepted value yields shares of `x`. |

### 11. Labelled CL ↔ EC consistency proof (`TSR/Consistency.lean`; proof in `docs/SIGNING-AND-UNSEAL-PROOFS.md` §C, §D)

| Theorem | Statement |
|---|---|
| `consistency_complete` | Honest responses satisfy the class-group verification equations. |
| `extract_c1`, `extract_c2` | Two accepting transcripts with `e ≠ e'` give `(e − e')·(c₁ − r̂·g) = 0` and `(e − e')·(c₂ − r̂·h − m̂·f) = 0`. |
| `extract_ec` | On the curve, the extraction is exact: `M = m̂·G`. |
| `extract_exact` | Under the low-order assumption (as a hypothesis), the extracted `(r̂, m̂)` is an exact witness. The integrality of `r̂` is the strong-root assumption and is stated as a hypothesis. |

## How the proofs connect to the fast Rust code

`RefMain.lean` builds an executable (`tsr_ref`): textbook Dirichlet composition followed by the **proven** `reduceFull`. `verify.sh` compares it line by line with the optimized Rust NUCOMP/NUDUPL (`crates/tsr-cl`: fixed-width double-word Lehmer, NUCOMP/NUDUPL, no heap allocation in the GCD) on random production-size forms, including small-`a` and `d1 > 1` edge cases. They are identical.

Independent oracles for the Rust core, outside Lean:
- PARI/GP (generator `g`, hashed generator `g₂`);

## Trusted base and scope

- **Trusted:** the Lean 4 kernel, Mathlib, and `#print axioms` output.
- **Fast arithmetic equals the textbook product:** `fast_eq_textbook`, with `nudupl_same_class` / `nucomp_same_class` and Gauss's `canon_unique`.
- **Code-level link, two layers.**
  - **Source extraction (§9):** the fixed-width inner core (`quot`, `lin_add_n`, `lin_sub_n`, `lehmer_matrix2`) is proved on its own Rust source, for all inputs.
  - **Translation validation (§7):** any NUDUPL/NUCOMP call can be certified by a proven checker, and the test runs certify complete exponentiations.
  - **Not extracted:** the outer composition code in `tsr-cl` (which calls `num-bigint`). It is covered by §4 and §7, by the differential test and by PARI/GP, not by an extraction proof.
- **Extraction trust base:** hax's translation of Rust semantics into `RustM`, and hax's `core` models (`Range::next`, `overflowing_sub`, `unsigned_abs`, `array::repeat`). hax's own proven specifications are used where hax provides them (`IteratorRange_next_spec_usize`); everything else relied on is proved from the model definitions.
- **Hiding:** Lemma A, the shift lemma, the behaviour of unscaled integer sharing, the integral-shift existence for scaled sharing, and Lemma C (`lemmaC_complete`) are mechanized (§6, §8). The full simulation-based security argument that uses them is on paper (`docs/SPEC.md`).
