/-
  TSR — Lean: the combinatorial core of the masked-resharing hiding argument (doc 04).

    H1  shift_diff_card     uniform on [0, N) vs. its shift by x (0 ≤ x ≤ N) differ on exactly x points
    H2  shift_tv_le         hence the statistical distance x / N is ≤ 2^(−κ) whenever x · 2^κ ≤ N:
                            a mask of μ bits hides any contribution of at most μ − κ bits (Lemma B)
    H3  honest_partner      Lemma A: |S| ≥ t + 1 and at most t − 1 corrupt members of S  ⇒  every honest
                            dealer in S has an honest partner (the reason resharing requires |S| ≥ t+1)
    H4  honest_partner_fails_at_t   …and with |S| = t the guarantee is false (the hole is real)
    H5  unscaled_share_leaks   integer Shamir of the secret ITSELF leaks: node i's share is ≡ secret (mod i)
                               for any coefficients (e.g. node 2 learns the secret's parity)
    H6  scaled_shift_exists    sharing S·secret with ∏_{i∈K} i ∣ S: for ANY two secrets there is an integer
                               coefficient shift δ making the corrupted views (on K) identical, so the
                               views differ only by a coefficient shift (bounded via H1/H2) — Lemma C
    H7  box_shift_escape       union bound: in the box [0,B)^m of padding coefficients, a shift δ moves at
                               most Σ_k |δ_k|·B^(m−1) points out of the box, so (with H6) the statistical
                               distance between the corrupted views for two secrets is ≤ Σ_k |δ_k| / B
    H8  shift_poly_degree      the shift polynomial of H6 has degree ≤ |K| (fits in the padding)
    H9  box_shift_escape_abs   H7 for shifts of either sign: escape count ≤ Σ_k |δ_k|·B^(m−1)
    H10 lemmaC                 LEMMA C (complete): for EVERY event E on the corrupted nodes' view,
                               #{a : E(view_σ(a))} ≤ #{b : E(view_σ'(b))} + Σ_k |δ_k|·B^(m−1)  (and symmetric),
                               i.e. statistical distance ≤ Σ_k |δ_k| / B between the views for σ and σ'
    H11 lemmaC_complete        H10 with NO shift hypothesis: δ is the coefficient vector of H6's polynomial,
                               for any corrupted set K with |K| ≤ m and c·∏_K idx = S·(σ − σ')
-/
import Mathlib

namespace TSR.Hiding

/-- H1. -/
theorem shift_diff_card (N x : ℤ) (hx : 0 ≤ x) (hxN : x ≤ N) :
    ((Finset.Ico (0 : ℤ) N) \ (Finset.Ico x (x + N))).card = x.toNat := by
  have : (Finset.Ico (0 : ℤ) N) \ (Finset.Ico x (x + N)) = Finset.Ico 0 x := by
    ext m; simp only [Finset.mem_sdiff, Finset.mem_Ico]; omega
  rw [this, Int.card_Ico, sub_zero]

/-- The shift of [0, N) by x is [x, x + N). -/
theorem image_shift (N x : ℤ) :
    (Finset.Ico (0 : ℤ) N).image (· + x) = Finset.Ico x (x + N) := by
  ext m; simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨a, ⟨h0, h1⟩, rfl⟩; omega
  · intro h; exact ⟨m - x, by omega, by ring⟩

/-- H2: total-variation distance (support difference over N) is at most 2^(−κ). -/
theorem shift_tv_le (N x : ℤ) (κ : ℕ) (hx : 0 ≤ x) (hN : 0 < N) (hsmall : x * 2 ^ κ ≤ N) :
    (((Finset.Ico (0 : ℤ) N) \ ((Finset.Ico (0 : ℤ) N).image (· + x))).card : ℚ) / N
      ≤ 1 / 2 ^ κ := by
  have hxN : x ≤ N := le_trans (le_mul_of_one_le_right hx (one_le_pow₀ (by norm_num))) hsmall
  rw [image_shift, shift_diff_card N x hx hxN]
  have hcast : ((x.toNat : ℕ) : ℚ) = (x : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hx
  rw [hcast]
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have h2 : (0 : ℚ) < 2 ^ κ := by positivity
  rw [div_le_div_iff₀ hNq h2, one_mul]
  exact_mod_cast hsmall

/-- H3 (Lemma A). -/
theorem honest_partner {ι : Type*} [DecidableEq ι] (S C : Finset ι) (t : ℕ)
    (hS : t + 1 ≤ S.card) (hC : (S ∩ C).card + 1 ≤ t) {j : ι} (hj : j ∈ S) (hjc : j ∉ C) :
    ∃ k ∈ S, k ∉ C ∧ k ≠ j := by
  have hcard : (S \ C).card + (S ∩ C).card = S.card := Finset.card_sdiff_add_card_inter S C
  have h2 : 1 < (S \ C).card := by omega
  obtain ⟨k, hk, hne⟩ := Finset.exists_mem_ne h2 j
  rw [Finset.mem_sdiff] at hk
  exact ⟨k, hk.1, hk.2, hne⟩

/-- H4: with |S| = t the adversary CAN corrupt every partner of an honest dealer. -/
theorem honest_partner_fails_at_t (t : ℕ) (ht : 1 ≤ t) :
    ∃ (S C : Finset ℕ) (j : ℕ), S.card = t ∧ (S ∩ C).card + 1 ≤ t ∧ j ∈ S ∧ j ∉ C ∧
      ¬ ∃ k ∈ S, k ∉ C ∧ k ≠ j := by
  refine ⟨Finset.range t, (Finset.range t).erase 0, 0, by simp, ?_, by simp; omega, by simp, ?_⟩
  · have hsub : Finset.range t ∩ (Finset.range t).erase 0 = (Finset.range t).erase 0 :=
      Finset.inter_eq_right.mpr (Finset.erase_subset _ _)
    rw [hsub, Finset.card_erase_of_mem (by simp; omega)]; simp; omega
  · rintro ⟨k, hk, hkc, hne⟩
    exact hkc (Finset.mem_erase.mpr ⟨hne, hk⟩)

/-- H5: unscaled integer Shamir leaks the secret modulo each corrupted node's index: for ANY integer
sharing polynomial P (any coefficients), node i's share P(i) is ≡ P(0) = secret (mod i). -/
theorem unscaled_share_leaks (P : Polynomial ℤ) (i : ℤ) : P.eval i ≡ P.eval 0 [ZMOD i] := by
  have := Polynomial.sub_dvd_eval_sub i 0 P
  rw [sub_zero] at this
  exact (Int.modEq_iff_dvd.mpr this).symm

/-- Concretely: node 2's share has the parity of the secret. -/
theorem node2_learns_parity (secret a1 a2 : ℤ) :
    (secret + a1 * 2 + a2 * 2 ^ 2) % 2 = secret % 2 := by
  omega

/-- H6 (core of Lemma C): with the shared value scaled by S, where every corrupted index divides S
(e.g. S = N_max!), the difference of two candidate shared values S·σ and S·σ' is hit EXACTLY on the
corrupted set by an integer polynomial δ(z) = (S·(σ − σ')/∏ i)·(∏ i − ∏ (i − z)) with δ(0) = 0: views
for σ and σ' differ only by an integer shift of the padding coefficients. -/
theorem scaled_shift_exists {ι : Type*} (K : Finset ι) (idx : ι → ℤ) (S σ σ' : ℤ)
    (hdiv : (∏ i ∈ K, idx i) ∣ S) :
    ∃ δ : Polynomial ℤ, δ.eval 0 = 0 ∧ ∀ i ∈ K, δ.eval (idx i) = S * σ - S * σ' := by
  obtain ⟨m, hm⟩ := hdiv
  refine ⟨Polynomial.C (m * (σ - σ')) *
      (Polynomial.C (∏ i ∈ K, idx i) - ∏ i ∈ K, (Polynomial.C (idx i) - Polynomial.X)), ?_, ?_⟩
  · simp [Polynomial.eval_prod]
  · intro i hi
    have hzero : (∏ j ∈ K, (Polynomial.C (idx j) - Polynomial.X)).eval (idx i) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, hzero, sub_zero]
    rw [hm]; ring

/-- The box [0, B)^m of padding coefficient vectors. -/
def box (m : ℕ) (B : ℤ) : Finset (Fin m → ℤ) := Fintype.piFinset (fun _ => Finset.Ico (0 : ℤ) B)

/-- H7: vectors whose shift by δ leaves the box are covered, coordinate by coordinate, by sets of
size |δ_k|·B^(m−1) (for 0 ≤ δ_k ≤ B; the negative case is symmetric). -/
theorem box_shift_escape (m : ℕ) (B : ℤ) (hB : 0 ≤ B) (δ : Fin m → ℤ)
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ B) :
    (((box m B).filter (fun a => (fun k => a k + δ k) ∉ box m B)).card : ℤ)
      ≤ ∑ k, δ k * B ^ (m - 1) := by
  classical
  -- coordinate-k escape set: a_k ∈ [B − δ_k, B), other coordinates free
  let T : Fin m → Finset (Fin m → ℤ) := fun k =>
    Fintype.piFinset (fun j => if j = k then Finset.Ico (B - δ k) B else Finset.Ico (0 : ℤ) B)
  have hsub : (box m B).filter (fun a => (fun k => a k + δ k) ∉ box m B) ⊆ Finset.univ.biUnion T := by
    intro a ha
    simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Ico, not_forall] at ha
    obtain ⟨hin, k, hk⟩ := ha
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T, Fintype.mem_piFinset]
    refine ⟨k, fun j => ?_⟩
    split_ifs with hj
    · subst hj; have := hin j; have := hδ j; simp only [Finset.mem_Ico]; omega
    · simpa [Finset.mem_Ico] using hin j
  have hcardT : ∀ k, ((T k).card : ℤ) = δ k * B ^ (m - 1) := by
    intro k
    simp only [T, Fintype.card_piFinset]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k)]
    have h1 : (if k = k then Finset.Ico (B - δ k) B else Finset.Ico (0 : ℤ) B).card = (δ k).toNat := by
      simp [Int.card_Ico]
    have h2 : ∏ x ∈ Finset.univ \ {k},
        (if x = k then Finset.Ico (B - δ k) B else Finset.Ico (0 : ℤ) B).card = B.toNat ^ (m - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => B.toNat) (fun x hx => by
        have : x ≠ k := by simpa using hx
        simp [this, Int.card_Ico])]
      rw [Finset.prod_const]
      congr 1
      simp [Finset.card_sdiff]
    rw [h1, h2]
    push_cast
    rw [Int.toNat_of_nonneg (hδ k).1, Int.toNat_of_nonneg hB]
  calc (((box m B).filter (fun a => (fun k => a k + δ k) ∉ box m B)).card : ℤ)
      ≤ ((Finset.univ.biUnion T).card : ℤ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k, ((T k).card : ℤ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ k, δ k * B ^ (m - 1) := by simp_rw [hcardT]

/-- The explicit shift polynomial of H6. -/
noncomputable def shiftPoly {ι : Type*} (K : Finset ι) (idx : ι → ℤ) (c : ℤ) : Polynomial ℤ :=
  Polynomial.C c * (Polynomial.C (∏ i ∈ K, idx i) - ∏ i ∈ K, (Polynomial.C (idx i) - Polynomial.X))

theorem shiftPoly_eval_zero {ι : Type*} (K : Finset ι) (idx : ι → ℤ) (c : ℤ) :
    (shiftPoly K idx c).eval 0 = 0 := by
  simp [shiftPoly, Polynomial.eval_prod]

theorem shiftPoly_eval_K {ι : Type*} (K : Finset ι) (idx : ι → ℤ) (c : ℤ) {i : ι} (hi : i ∈ K) :
    (shiftPoly K idx c).eval (idx i) = c * ∏ j ∈ K, idx j := by
  have hzero : (∏ j ∈ K, (Polynomial.C (idx j) - Polynomial.X)).eval (idx i) = 0 := by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hi (by simp)
  simp only [shiftPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, hzero, sub_zero]

/-- H8. -/
theorem shift_poly_degree {ι : Type*} (K : Finset ι) (idx : ι → ℤ) (c : ℤ) :
    (shiftPoly K idx c).natDegree ≤ K.card := by
  have hfac : ∀ i ∈ K, (Polynomial.C (idx i) - Polynomial.X).natDegree ≤ 1 := by
    intro i _
    have h1 : (Polynomial.C (idx i) - Polynomial.X : Polynomial ℤ).natDegree
        ≤ max (Polynomial.C (idx i)).natDegree (Polynomial.X : Polynomial ℤ).natDegree :=
      Polynomial.natDegree_sub_le _ _
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X] at h1
    simpa using h1
  have hprod : (∏ i ∈ K, (Polynomial.C (idx i) - Polynomial.X)).natDegree ≤ K.card := by
    calc (∏ i ∈ K, (Polynomial.C (idx i) - Polynomial.X)).natDegree
        ≤ ∑ i ∈ K, (Polynomial.C (idx i) - Polynomial.X).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i ∈ K, 1 := Finset.sum_le_sum (f := fun i => (Polynomial.C (idx i) - Polynomial.X).natDegree) hfac
      _ = K.card := by simp
  have hsub : (Polynomial.C (∏ i ∈ K, idx i) - ∏ i ∈ K, (Polynomial.C (idx i) - Polynomial.X)).natDegree
      ≤ K.card := by
    have := Polynomial.natDegree_sub_le (Polynomial.C (∏ i ∈ K, idx i))
      (∏ i ∈ K, (Polynomial.C (idx i) - Polynomial.X))
    rw [Polynomial.natDegree_C] at this
    omega
  calc (shiftPoly K idx c).natDegree
      ≤ (Polynomial.C (∏ i ∈ K, idx i) - ∏ i ∈ K, (Polynomial.C (idx i) - Polynomial.X)).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ K.card := hsub

/-- H9: escape count for shifts of either sign. -/
theorem box_shift_escape_abs (m : ℕ) (B : ℤ) (hB : 0 ≤ B) (δ : Fin m → ℤ) (hδ : ∀ k, |δ k| ≤ B) :
    (((box m B).filter (fun a => (fun k => a k + δ k) ∉ box m B)).card : ℤ)
      ≤ ∑ k, |δ k| * B ^ (m - 1) := by
  classical
  let I : Fin m → Finset ℤ := fun k => if 0 ≤ δ k then Finset.Ico (B - δ k) B else Finset.Ico 0 (-δ k)
  let T : Fin m → Finset (Fin m → ℤ) := fun k =>
    Fintype.piFinset (fun j => if j = k then I k else Finset.Ico (0 : ℤ) B)
  have hsub : (box m B).filter (fun a => (fun k => a k + δ k) ∉ box m B) ⊆ Finset.univ.biUnion T := by
    intro a ha
    simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Ico, not_forall] at ha
    obtain ⟨hin, k, hk⟩ := ha
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T, Fintype.mem_piFinset]
    refine ⟨k, fun j => ?_⟩
    split_ifs with hj
    · subst hj
      have h1 := hin j
      have h2 := hδ j
      rw [abs_le] at h2
      simp only [I]
      split_ifs with hs <;> simp only [Finset.mem_Ico] <;> omega
    · simpa [Finset.mem_Ico] using hin j
  have hI : ∀ k, (I k).card = (|δ k|).toNat := by
    intro k; simp only [I]; split_ifs with hs
    · simp [Int.card_Ico, abs_of_nonneg hs]
    · simp [Int.card_Ico, abs_of_neg (lt_of_not_ge hs)]
  have hcardT : ∀ k, ((T k).card : ℤ) = |δ k| * B ^ (m - 1) := by
    intro k
    simp only [T, Fintype.card_piFinset]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k)]
    have h1 : (if k = k then I k else Finset.Ico (0 : ℤ) B).card = (|δ k|).toNat := by
      simp [hI]
    have h2 : ∏ x ∈ Finset.univ \ {k},
        (if x = k then I k else Finset.Ico (0 : ℤ) B).card = B.toNat ^ (m - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => B.toNat) (fun x hx => by
        have : x ≠ k := by simpa using hx
        simp [this, Int.card_Ico])]
      rw [Finset.prod_const]; congr 1; simp [Finset.card_sdiff]
    rw [h1, h2]; push_cast
    rw [Int.toNat_of_nonneg (abs_nonneg _), Int.toNat_of_nonneg hB]
  calc (((box m B).filter (fun a => (fun k => a k + δ k) ∉ box m B)).card : ℤ)
      ≤ ((Finset.univ.biUnion T).card : ℤ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k, ((T k).card : ℤ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ k, |δ k| * B ^ (m - 1) := by simp_rw [hcardT]

/-- The corrupted nodes' view: shares S·σ + Σ_{k<m} a_k · idx(i)^(k+1) at every i (padding a ∈ box). -/
def view {ι : Type*} (idx : ι → ℤ) (S σ : ℤ) (m : ℕ) (a : Fin m → ℤ) : ι → ℤ :=
  fun i => S * σ + ∑ k : Fin m, a k * idx i ^ ((k : ℕ) + 1)

/-- H10: LEMMA C. If δ shifts the padding so that the views for σ and σ' coincide (as the integer
polynomial of H6/H8 provides), then for EVERY event E on the view,
#{a ∈ box : E(view_σ a)} ≤ #{b ∈ box : E(view_σ' b)} + #(escapes) ≤ … + Σ_k |δ_k|·B^(m−1). -/
theorem lemmaC {ι : Type*} (idx : ι → ℤ) (S σ σ' : ℤ) (m : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (δ : Fin m → ℤ) (hδ : ∀ k, |δ k| ≤ B)
    (hshift : ∀ a, view idx S σ m a = view idx S σ' m (fun k => a k + δ k))
    (E : (ι → ℤ) → Prop) [DecidablePred E] :
    (((box m B).filter (fun a => E (view idx S σ m a))).card : ℤ)
      ≤ ((box m B).filter (fun b => E (view idx S σ' m b))).card + ∑ k, |δ k| * B ^ (m - 1) := by
  classical
  let sh : (Fin m → ℤ) → (Fin m → ℤ) := fun a k => a k + δ k
  have hinj : Function.Injective sh := by
    intro a b h; funext k; have := congrFun h k; simp only [sh] at this; linarith
  set A := (box m B).filter (fun a => E (view idx S σ m a))
  set Esc := (box m B).filter (fun a => sh a ∉ box m B)
  -- every a ∈ A either escapes, or lands (via sh) in the σ'-event set
  have hsplit : A ⊆ Esc ∪ (A.filter (fun a => sh a ∈ box m B)) := by
    intro a ha; by_cases h : sh a ∈ box m B
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, h⟩)
  have himg : ((A.filter (fun a => sh a ∈ box m B)).image sh)
      ⊆ (box m B).filter (fun b => E (view idx S σ' m b)) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨haA, hin⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨hin, ?_⟩
    have := (Finset.mem_filter.mp haA).2
    rwa [hshift a] at this
  have hc1 : (A.card : ℤ) ≤ Esc.card + (A.filter (fun a => sh a ∈ box m B)).card := by
    exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have hc2 : ((A.filter (fun a => sh a ∈ box m B)).card : ℤ)
      ≤ ((box m B).filter (fun b => E (view idx S σ' m b))).card := by
    rw [← Finset.card_image_of_injective _ hinj]; exact_mod_cast Finset.card_le_card himg
  have hc3 := box_shift_escape_abs m B hB δ hδ
  linarith

/-- Evaluation through the padding coefficients: Σ_{k<m} D.coeff(k+1)·x^(k+1) = D(x) when
deg D ≤ m and D(0) = 0. -/
theorem eval_via_coeffs (D : Polynomial ℤ) (m : ℕ) (hdeg : D.natDegree ≤ m) (h0 : D.eval 0 = 0) (x : ℤ) :
    ∑ k : Fin m, D.coeff ((k : ℕ) + 1) * x ^ ((k : ℕ) + 1) = D.eval x := by
  have hc0 : D.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0
  rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by omega), Finset.sum_range_succ', hc0, zero_mul, add_zero]
  exact Fin.sum_univ_eq_sum_range (fun k => D.coeff (k + 1) * x ^ (k + 1)) m

/-- H11: Lemma C, complete. The corrupted nodes (indices K, |K| ≤ m) see shares of S·σ with uniform padding
a ∈ [0,B)^m. If c·∏_K idx = S·(σ − σ') (always solvable when ∏_K idx ∣ S, e.g. S = N_max!), then for EVERY
event E on their view, the counts for σ and σ' differ by at most Σ_k |δ_k|·B^(m−1), δ = coefficients of the
explicit shift polynomial. -/
theorem lemmaC_complete {ι : Type*} (K : Finset ι) (idx : ι → ℤ) (S σ σ' c : ℤ) (m : ℕ) (B : ℤ)
    (hB : 0 ≤ B) (hK : K.card ≤ m) (hc : c * ∏ j ∈ K, idx j = S * σ - S * σ')
    (hδ : ∀ k : Fin m, |(shiftPoly K idx c).coeff ((k : ℕ) + 1)| ≤ B)
    (E : (K → ℤ) → Prop) [DecidablePred E] :
    (((box m B).filter (fun a => E (view (fun i : K => idx i) S σ m a))).card : ℤ)
      ≤ ((box m B).filter (fun b => E (view (fun i : K => idx i) S σ' m b))).card
        + ∑ k : Fin m, |(shiftPoly K idx c).coeff ((k : ℕ) + 1)| * B ^ (m - 1) := by
  apply lemmaC (fun i : K => idx i) S σ σ' m B hB (fun k => (shiftPoly K idx c).coeff ((k : ℕ) + 1)) hδ
  intro a
  funext i
  have hev := eval_via_coeffs (shiftPoly K idx c) m ((shift_poly_degree K idx c).trans hK)
    (shiftPoly_eval_zero K idx c) (idx i)
  rw [shiftPoly_eval_K K idx c i.2, hc] at hev
  simp only [view, add_mul, Finset.sum_add_distrib]
  linarith

end TSR.Hiding
