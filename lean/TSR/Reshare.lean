/-
  TSR — Lean: algebra of constant-size resharing with zero-sum masks (doc 03).
  Everything over ℤ (class-group order unknown ⇒ integer sharing).

    R1  masks_sum_zero        Z_j = Σ_k (R j k − R k j)  ⇒  Σ_j Z_j = 0
    R2  dealt_sum_eq          with Σ_j λ_j sk_j = Δ·sk, the sum of all dealt values at
                              point i equals Δ · N(i), where
                              N = C sk + Σ_j Cj  (Cj = dealer j's padding, Cj(0) = 0)
    R3  new_share_exact       (Σ_j Q_j(i)) / Δ = N(i)   (exact division, Δ ≠ 0)
    R4  new_poly_at_zero      N(0) = sk: the new shares share EXACTLY the old secret
    R5  new_poly_degree       deg Cj < t for all j  ⇒  deg N < t (same threshold)
  This is the algebra only. The hiding argument is the written proof in doc 03.
-/
import Mathlib

open Polynomial BigOperators

namespace TSR.Reshare

/-- R1: pairwise antisymmetric masks sum to zero. -/
theorem masks_sum_zero {ι : Type*} (S : Finset ι) (R : ι → ι → ℤ) :
    (∑ j ∈ S, ∑ k ∈ S, (R j k - R k j)) = 0 := by
  rw [show (∑ j ∈ S, ∑ k ∈ S, (R j k - R k j))
        = (∑ j ∈ S, ∑ k ∈ S, R j k) - ∑ j ∈ S, ∑ k ∈ S, R k j by
        simp [Finset.sum_sub_distrib]]
  rw [Finset.sum_comm (f := fun j k => R k j)]
  ring

variable {ι : Type*} (S : Finset ι)

/-- Dealer j's polynomial: free term λ_j·sk_j + Z_j, padding Δ·Cj with Cj(0) = 0. -/
noncomputable def Q (lam sk_old Z : ι → ℤ) (Δ : ℤ) (Cp : ι → ℤ[X]) (j : ι) : ℤ[X] :=
  Polynomial.C (lam j * sk_old j + Z j) + Polynomial.C Δ * Cp j

/-- The new sharing polynomial. -/
noncomputable def Npoly (sk : ℤ) (Cp : ι → ℤ[X]) : ℤ[X] :=
  Polynomial.C sk + ∑ j ∈ S, Cp j

/-- R2: the dealt values at any point sum to Δ·N(i). -/
theorem dealt_sum_eq (lam sk_old Z : ι → ℤ) (Δ sk : ℤ) (Cp : ι → ℤ[X])
    (hlag : ∑ j ∈ S, lam j * sk_old j = Δ * sk)
    (hmask : ∑ j ∈ S, Z j = 0) (x : ℤ) :
    (∑ j ∈ S, (Q lam sk_old Z Δ Cp j).eval x) = Δ * (Npoly S sk Cp).eval x := by
  simp only [Q, Npoly, eval_add, eval_C, eval_mul, eval_finsetSum, Finset.sum_add_distrib,
    Finset.mul_sum, mul_add]
  rw [hlag, hmask]
  ring

/-- R3: the new share is the exact quotient by Δ. -/
theorem new_share_exact (lam sk_old Z : ι → ℤ) (Δ sk : ℤ) (Cp : ι → ℤ[X]) (hΔ : Δ ≠ 0)
    (hlag : ∑ j ∈ S, lam j * sk_old j = Δ * sk)
    (hmask : ∑ j ∈ S, Z j = 0) (x : ℤ) :
    (∑ j ∈ S, (Q lam sk_old Z Δ Cp j).eval x) / Δ = (Npoly S sk Cp).eval x := by
  rw [dealt_sum_eq S lam sk_old Z Δ sk Cp hlag hmask x]
  exact Int.mul_ediv_cancel_left _ hΔ

/-- R4: the new polynomial's value at 0 is exactly the old secret. -/
theorem new_poly_at_zero (sk : ℤ) (Cp : ι → ℤ[X]) (h0 : ∀ j ∈ S, (Cp j).eval 0 = 0) :
    (Npoly S sk Cp).eval 0 = sk := by
  simp only [Npoly, eval_add, eval_C, eval_finsetSum]
  rw [Finset.sum_eq_zero h0]
  ring

/-- R5: the new polynomial keeps the threshold (degree < t). -/
theorem new_poly_degree (sk : ℤ) (Cp : ι → ℤ[X]) (t : ℕ) (ht : 0 < t)
    (hdeg : ∀ j ∈ S, (Cp j).degree < t) :
    (Npoly S sk Cp).degree < t := by
  unfold Npoly
  have hC : (Polynomial.C sk).degree < t := lt_of_le_of_lt degree_C_le (by exact_mod_cast ht)
  have hS : (∑ j ∈ S, Cp j).degree < t := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (by exact WithBot.bot_lt_coe t)).2 hdeg
  exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hC hS)

end TSR.Reshare
