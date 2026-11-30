/-
  TSR — Lean layer L1: protocol logic of sealed-register UNSEAL.
  Abstract over any field `F` (the curve's scalar field ZMod q in practice),
  any group `G` that is an `F`-module (the curve group), and any linearly
  homomorphic encryption (CL in practice).

  What is proved here:
    T1  shift_degree_lt          v - m_i shares keep the Shamir degree bound
    T2  unseal_reconstructs      any t of the shares v - m_i interpolate to x
    T3  seal_sum_correct         Σ Enc(x_d) decrypts to Σ x_d   (seal)
    T3' unseal_value_correct     Enc(x) + Σ Enc(m_d) decrypts to x + Σ m_d
    T4  integrity_check_sound    v·g − M = X  ⇒  v = x + m       (one-equation check)
    T4' integrity_check_complete v = x + m    ⇒  check passes
    T5  unseal_check_then_shares check passes ⇒ the derived shares reconstruct x
    T6  mask_fiber_card          for every x and every adversarial δ, each public
                                 value v arises from exactly one honest mask m
                                 (so a uniform honest mask makes v uniform,
                                 whatever x and δ are)
-/
import Mathlib

open Polynomial

namespace TSR

variable {F : Type*} [Field F]

/-! ## Shamir shift (T1, T2) -/

/-- T1: if the mask polynomial has degree `< t`, so does `C v - pm`. -/
theorem shift_degree_lt (pm : F[X]) (v : F) (t : ℕ) (ht : 0 < t)
    (hdeg : pm.degree < t) : (C v - pm).degree < t := by
  have hC : (C v).degree < t :=
    lt_of_le_of_lt degree_C_le (by exact_mod_cast ht)
  exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hC hdeg)

/-- T2: unseal correctness. `pm` is the Shamir polynomial of the mask `m = pm(0)`,
node `i` holds `pm(α i)`. The public value is `v = x + m`. Node `i` sets its share of
`x` to `v - pm(α i)`. Then ANY set `s` of nodes (with `deg pm < |s|`, distinct
evaluation points) interpolates these shares to exactly `x` at zero. -/
theorem unseal_reconstructs {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → F)
    (hα : Set.InjOn α s) (pm : F[X]) (x : F)
    (hdeg : pm.degree < s.card) (hcard : 0 < s.card) :
    (Lagrange.interpolate s α (fun i => (x + pm.eval 0) - pm.eval (α i))).eval 0 = x := by
  have hf : (C (x + pm.eval 0) - pm).degree < s.card :=
    shift_degree_lt pm _ _ hcard hdeg
  have key := Lagrange.eq_interpolate (s := s) (v := α) hα hf
  have heq : (fun i => (C (x + pm.eval 0) - pm).eval (α i))
      = (fun i => (x + pm.eval 0) - pm.eval (α i)) := by
    funext i; simp
  rw [heq] at key
  rw [← key]
  simp

/-! ## Linearly homomorphic encryption (T3, T3') -/

/-- An abstract linearly homomorphic encryption: encryption is additive in
(message, randomness) and decryption inverts it. CL encryption has this shape. -/
structure LHE (F R C : Type*) [AddCommGroup F] [AddCommGroup R] [AddCommGroup C] where
  enc : F × R →+ C
  dec : C → F
  dec_enc : ∀ a r, dec (enc (a, r)) = a

variable {R C : Type*} [AddCommGroup R] [AddCommGroup C]

private lemma sum_pair {ι : Type*} (s : Finset ι) (a : ι → F) (r : ι → R) :
    (∑ d ∈ s, ((a d, r d) : F × R)) = (∑ d ∈ s, a d, ∑ d ∈ s, r d) := by
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- T3 (seal): summing every dealer's encrypted contribution gives an encryption
of the summed secret. -/
theorem seal_sum_correct (E : LHE F R C) {ι : Type*} (s : Finset ι)
    (xd : ι → F) (rd : ι → R) :
    E.dec (∑ d ∈ s, E.enc (xd d, rd d)) = ∑ d ∈ s, xd d := by
  rw [← map_sum E.enc (fun d => (xd d, rd d)) s, sum_pair, E.dec_enc]

/-- T3' (unseal): adding the mask ciphertexts to the sealed register and
decrypting gives `x + Σ m_d`. -/
theorem unseal_value_correct (E : LHE F R C) {ι : Type*} (s : Finset ι)
    (x : F) (r : R) (md : ι → F) (rd : ι → R) :
    E.dec (E.enc (x, r) + ∑ d ∈ s, E.enc (md d, rd d)) = x + ∑ d ∈ s, md d := by
  rw [← map_sum E.enc (fun d => (md d, rd d)) s, sum_pair, ← map_add, Prod.mk_add_mk,
    E.dec_enc]

/-! ## The one-equation integrity check (T4, T4', T5) -/

variable {G : Type*} [AddCommGroup G] [Module F G]

/-- T4: if the published value passes `v•g − M = X` (with `M = m•g`, `X = x•g`,
`g ≠ 0`), then `v = x + m`, so the decryption was correct. -/
theorem integrity_check_sound {g : G} (hg : g ≠ 0) (v x m : F)
    (h : v • g - m • g = x • g) : v = x + m := by
  have h2 : (v - m) • g = x • g := by rw [sub_smul]; exact h
  have h3 : v - m = x := smul_left_injective F hg h2
  linear_combination h3

/-- T4': an honest unseal always passes the check. -/
theorem integrity_check_complete (g : G) (x m : F) :
    (x + m) • g - m • g = x • g := by
  rw [add_smul]; abel

/-- T5: passing the check is enough. Any `|s|` nodes' derived shares `v − pm(α i)`
reconstruct the register's secret `x`. -/
theorem unseal_check_then_shares {g : G} (hg : g ≠ 0)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → F) (hα : Set.InjOn α s)
    (pm : F[X]) (x v : F) (hdeg : pm.degree < s.card) (hcard : 0 < s.card)
    (hcheck : v • g - (pm.eval 0) • g = x • g) :
    (Lagrange.interpolate s α (fun i => v - pm.eval (α i))).eval 0 = x := by
  have hv : v = x + pm.eval 0 := integrity_check_sound hg v x (pm.eval 0) hcheck
  subst hv
  exact unseal_reconstructs s α hα pm x hdeg hcard

/-! ## Privacy of the published value (T6) -/

/-- T6: for every secret `x` and every adversarial offset `δ` (which may depend on
`x` in any way, but not on the honest mask), the map `m ↦ x + δ + m` is a bijection,
so each public value `v` comes from exactly one honest mask. A uniform honest mask
therefore makes `v` uniform, whatever `x` and `δ` are. -/
theorem mask_fiber_card [Fintype F] [DecidableEq F] (x δ v : F) :
    (Finset.univ.filter (fun m : F => x + δ + m = v)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨v - (x + δ), ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor <;> intro h <;> linear_combination h

end TSR
