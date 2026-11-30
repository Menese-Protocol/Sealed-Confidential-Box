/-
  Proofs about the EXTRACTED production limb routine `tsr_core::lin_add_n`.

  L1  lin_add_n_loop_spec   loop invariant: after limbs 0..i,
                              p·X_i + q·Y_i = OUT_i + 2^(64 i)·(c1 + c2 + c3)
                            (X_i = value of the first i limbs of x; all arithmetic checked: no overflow,
                             no out-of-bounds index)
-/
module
public import TsrCore.Extraction
public import Hax.MissingAeneas
public import Hax.Tactic.ForLoopWithInvariantSpec
public import Mathlib.Tactic.LinearCombination
public import TsrCore.Verification.Repeat
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

namespace tsr_core

/-- Value of the first k limbs (little-endian, 64-bit limbs). -/
def limbs (a : Array Std.U64 20#usize) (k : Nat) : Nat :=
  ∑ j ∈ Finset.range k, (a.val.getD j 0#u64).val * 2 ^ (64 * j)

theorem limbs_zero (a : Array Std.U64 20#usize) : limbs a 0 = 0 := by simp [limbs]

theorem limbs_succ (a : Array Std.U64 20#usize) (k : Nat) :
    limbs a (k + 1) = limbs a k + (a.val.getD k 0#u64).val * 2 ^ (64 * k) := by
  simp [limbs, Finset.sum_range_succ]

/-- Writing limb i does not change the value of a prefix of length k ≤ i. -/
theorem limbs_set_ge (a : Array Std.U64 20#usize) (k : Nat) (i : Std.Usize) (v : Std.U64)
    (hk : k ≤ i.val) : limbs (a.set i v) k = limbs a k := by
  unfold limbs
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i.val := by simp at hj; omega
  simp [Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]

/-- Writing limb i extends the prefix value by v·2^(64 i). -/
theorem limbs_set_succ (a : Array Std.U64 20#usize) (i : Std.Usize) (v : Std.U64)
    (hi : i.val < 20) : limbs (a.set i v) (i.val + 1) = limbs a i.val + v.val * 2 ^ (64 * i.val) := by
  rw [limbs_succ, limbs_set_ge a i.val i v (le_refl _)]
  congr 2
  have hlen : i.val < a.val.length := by simp [Array.property]; omega
  simp [Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_self hlen]

/-- `Range<usize>::next` as an Aeneas `@[step]` lemma, derived from hax's proven `Std.Do` spec
(`Hax.IteratorRange_next_spec_usize`) via `triple_iff_exists_ok`: no new modelling. -/
@[step]
theorem range_next_usize_spec (i e : Std.Usize) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next core.Usize.Insts.CoreIterRangeStep
      { start := i, «end» := e } ⦃ fun r =>
      (i.val < e.val → r.1 = some i ∧ r.2.«end» = e ∧ r.2.start.val = i.val + 1) ∧
      (e.val ≤ i.val → r.1 = none ∧ r.2 = { start := i, «end» := e }) ⦄ := by
  have h := Hax.IteratorRange_next_spec_usize i e
    (Q := ⇓ r => ⌜ (i.val < e.val → r.1 = some i ∧ r.2.«end» = e ∧ r.2.start.val = i.val + 1) ∧
                   (e.val ≤ i.val → r.1 = none ∧ r.2 = { start := i, «end» := e }) ⌝)
    (by intro hlt s hs; simp; omega)
    (by intro hge; simp; omega)
  obtain ⟨v, hv, hP⟩ := triple_iff_exists_ok.1 h
  simp only [core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next] at *
  rw [hv, WP.spec_ok]; exact hP

/-- The loop invariant at range position `it`. -/
def LinInv (p q : Std.U64) (x y : Array Std.U64 20#usize) (e : Std.Usize)
    (st : core.ops.range.Range Std.Usize × Array Std.U64 20#usize × Std.U64 × Std.U64 × Std.U64) : Prop :=
  st.1.«end» = e ∧ st.1.start.val ≤ e.val ∧
  p.val * limbs x st.1.start.val + q.val * limbs y st.1.start.val
    = limbs st.2.1 st.1.start.val + 2 ^ (64 * st.1.start.val) * (st.2.2.1.val + st.2.2.2.1.val + st.2.2.2.2.val)

/-- L1: the extracted `lin_add_n` loop maintains the carry invariant to the end of the range. -/
theorem lin_add_n_loop_spec (p q : Std.U64) (x y out : Array Std.U64 20#usize) (c1 c2 c3 : Std.U64)
    (iter : core.ops.range.Range Std.Usize) (hlo : iter.start.val ≤ iter.«end».val) (hend : iter.«end».val ≤ 20)
    (hinv : p.val * limbs x iter.start.val + q.val * limbs y iter.start.val
            = limbs out iter.start.val + 2 ^ (64 * iter.start.val) * (c1.val + c2.val + c3.val)) :
    lin_add_n_loop iter p x q y out c1 c2 c3 ⦃ fun r =>
      p.val * limbs x iter.«end».val + q.val * limbs y iter.«end».val
        = limbs r.1 iter.«end».val + 2 ^ (64 * iter.«end».val) * (r.2.1.val + r.2.2.1.val + r.2.2.2.val) ⦄ := by
  unfold lin_add_n_loop
  apply loop.spec_decr_nat (fun st => st.1.«end».val - st.1.start.val) (LinInv p q x y iter.«end»)
  · rintro ⟨⟨st, en⟩, o, d1, d2, d3⟩ ⟨hE, hle, hI⟩
    simp only at hE hle hI ⊢
    unfold lin_add_n_loop.body
    step*
    -- the only remaining obligation: the `some i` (loop continues) branch re-establishes the invariant
    have hoi : o = some i := ‹_›
    have hst : st.val < en.val := by
      by_contra hc
      have := (o_post1 (by omega)).1
      rw [this] at hoi; cases hoi
    have hi : i = st := by
      have := (o_post hst).1; rw [this] at hoi; exact (Option.some.inj hoi).symm
    subst hi
    have hEv : en.val = iter.«end».val := by rw [hE]
    obtain ⟨-, hen1, hst1⟩ := o_post hst
    have h20 : i.val < 20 := by omega
    -- value facts for every cast (widening casts are exact; narrowing casts are `mod 2^64`)
    have up : ∀ v : Std.U64, (UScalar.cast UScalarTy.U128 v).val = v.val := fun v =>
      UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)
    have down : ∀ v : Std.U128, (UScalar.cast UScalarTy.U64 v).val = v.val % 2 ^ 64 := fun v => by
      rw [UScalar.cast_val_eq]; rfl
    have bt1 : t1.val < 2 ^ 128 := by scalar_tac
    have bt2 : t2.val < 2 ^ 128 := by scalar_tac
    have bs : s.val < 2 ^ 128 := by scalar_tac
    have hT1 : t1.val = p.val * i2.val + d1.val := by
      rw [t1_post, i4_post, i1_post, i3_post, i5_post, up, up, up]
    have hT2 : t2.val = q.val * i7.val + d2.val := by
      rw [t2_post, i9_post, i6_post, i8_post, i10_post, up, up, up]
    have hS : s.val = t1.val % 2 ^ 64 + t2.val % 2 ^ 64 + d3.val := by
      rw [s_post, i17_post, i14_post, i16_post, i18_post, up, up, up, i13_post, i15_post, down, down]
    have hW : i19.val = s.val % 2 ^ 64 := by rw [i19_post, down]
    have hC1 : c11.val = t1.val / 2 ^ 64 := by
      rw [c11_post, down, i11_post, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
    have hC2 : c21.val = t2.val / 2 ^ 64 := by
      rw [c21_post, down, i12_post, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
    have hC3 : c31.val = s.val / 2 ^ 64 := by
      rw [c31_post, down, i20_post, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
    have hX : (x.val.getD i.val 0#u64).val = i2.val := by
      rw [i2_post1, List.getD_eq_getElem]
    have hY : (y.val.getD i.val 0#u64).val = i7.val := by
      rw [i7_post1, List.getD_eq_getElem]
    have d1e := (Nat.div_add_mod t1.val (2 ^ 64)).symm
    have d2e := (Nat.div_add_mod t2.val (2 ^ 64)).symm
    have d3e := (Nat.div_add_mod s.val (2 ^ 64)).symm
    simp only [LinInv]
    refine ⟨⟨by rw [hen1, hE], by omega, ?_⟩, by rw [hen1]; omega⟩
    rw [hst1, limbs_succ, limbs_succ, a_post, limbs_set_succ _ _ _ h20, hX, hY]
    rw [← hC1] at d1e; rw [← hC2] at d2e; rw [← hC3, ← hW] at d3e
    generalize t1.val % 2 ^ 64 = lo1 at *
    generalize t2.val % 2 ^ 64 = lo2 at *
    zify at *
    linear_combination hI + 2 ^ (64 * i.val) * (-hT1 - hT2 + d1e + d2e - hS + d3e)
  · exact ⟨rfl, hlo, hinv⟩

/-- L2: `lin_add_n` (extracted) computes p·X + q·Y exactly over n ≤ 20 limbs, and never panics when the
result fits in n limbs (its three carry assertions are then provably true). -/
theorem lin_add_n_spec (p q : Std.U64) (x y : Array Std.U64 20#usize) (n : Std.Usize) (hn : n.val ≤ 20)
    (hfit : p.val * limbs x n.val + q.val * limbs y n.val < 2 ^ (64 * n.val)) :
    lin_add_n p x q y n ⦃ r => limbs r n.val = p.val * limbs x n.val + q.val * limbs y n.val ⦄ := by
  unfold lin_add_n
  obtain ⟨z, hz, -⟩ := repeat20_spec 0#u64
  rw [hz, bind_ok]
  have hloop := lin_add_n_loop_spec p q x y z 0#u64 0#u64 0#u64 { start := 0#usize, «end» := n }
    (by simp) hn (by simp [limbs_zero])
  simp only at hloop
  step with hloop as ⟨res, d1, d2, d3, heq⟩
  -- the result fits in n limbs, so all three final carries are zero (the assertions hold)
  have hsum : d1.val + d2.val + d3.val = 0 := by
    by_contra hne
    have hB : 2 ^ (64 * n.val) ≤ 2 ^ (64 * n.val) * (d1.val + d2.val + d3.val) :=
      Nat.le_mul_of_pos_right _ (by omega)
    generalize 2 ^ (64 * n.val) * (d1.val + d2.val + d3.val) = P at *
    generalize 2 ^ (64 * n.val) = B at *
    omega
  have e1 : d1 = 0#u64 := by scalar_tac
  have e2 : d2 = 0#u64 := by scalar_tac
  have e3 : d3 = 0#u64 := by scalar_tac
  have hval : limbs res n.val = p.val * limbs x n.val + q.val * limbs y n.val := by
    rw [heq, hsum]; simp
  subst e1 e2 e3
  split
  · rename_i hnN
    have hn20 : n.val < 20 := by
      have h' : n.val < N.val := hnN
      have hN : N.val = 20 := by unfold N; rfl
      omega
    step*
    all_goals (try (rw [out2_post, limbs_set_ge _ _ _ _ (le_refl _), hval]; done))
    all_goals (simp only [Array.length, Array.property]; scalar_tac)
  · step*

end tsr_core
