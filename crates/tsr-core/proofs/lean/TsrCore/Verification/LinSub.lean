/-
  Proofs about the EXTRACTED production limb routine `tsr_core::lin_sub_n`.

  S0  overflowing_sub_u64_spec  hax's `u64::overflowing_sub`: d + b = a + 2^64·[a < b]
  S1  lin_sub_n_loop_spec       invariant (over ℤ): p·X_i − q·Y_i = OUT_i + 2^(64 i)·(c1 − c2 − borrow)
  S2  lin_sub_n_spec            0 ≤ p·X − q·Y < 2^(64 n), n ≤ 20  ⟹  no panic, result = p·X − q·Y exactly

  S2 is the statement that exposed the original assertion `c1 == c2 && borrow == 0` as too strong
  (a carry of 1 is legitimately cancelled by a borrow of 1, e.g. 2·2^63 − 1·1): with that assertion the
  theorem is FALSE; with the exact assertion `c1 = c2 + borrow` it is proved below.
-/
module
public import TsrCore.Verification.LinAdd
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

namespace tsr_core

@[step]
theorem overflowing_sub_u64_spec (a b : Std.U64) :
    core.num.U64.overflowing_sub a b ⦃ r =>
      r.1.val + b.val = a.val + 2 ^ 64 * r.2.toNat ∧ (r.2 = true ↔ a.val < b.val) ⦄ := by
  unfold core.num.U64.overflowing_sub rust_primitives.arithmetic.overflowing_sub_u64 uoverflowing_sub
  simp only [bind_ok, WP.spec_ok]
  have hv : (⟨a.bv - b.bv⟩ : Std.U64).val = (a.val + (2 ^ 64 - b.val)) % 2 ^ 64 := by
    show (a.bv - b.bv).toNat = _
    simp [BitVec.toNat_sub, Nat.add_comm]
  rw [hv]
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  by_cases h : a.val < b.val
  · have hm : (a.val + (2 ^ 64 - b.val)) % 2 ^ 64 = a.val + (2 ^ 64 - b.val) := Nat.mod_eq_of_lt (by omega)
    rw [hm]; simp only [h, decide_true, Bool.toNat_true, true_iff, and_true]; omega
  · have hm : (a.val + (2 ^ 64 - b.val)) % 2 ^ 64 = a.val - b.val := by
      rw [show a.val + (2 ^ 64 - b.val) = (a.val - b.val) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm]; simp only [h, decide_false, Bool.toNat_false, iff_false, mul_zero, add_zero]
    exact ⟨by omega, by simp⟩

/-- A k-limb prefix is below 2^(64k). -/
theorem limbs_lt (a : Array Std.U64 20#usize) (k : Nat) : limbs a k < 2 ^ (64 * k) := by
  induction k with
  | zero => simp [limbs_zero]
  | succ k ih =>
    rw [limbs_succ]
    have hl : (a.val.getD k 0#u64).val < 2 ^ 64 := by
      have := (a.val.getD k 0#u64).hBounds; simpa using this
    have : (a.val.getD k 0#u64).val * 2 ^ (64 * k) ≤ (2 ^ 64 - 1) * 2 ^ (64 * k) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [show 64 * (k + 1) = 64 * k + 64 by ring, pow_add]
    have e : (2 ^ 64 - 1) * 2 ^ (64 * k) + 2 ^ (64 * k) = 2 ^ (64 * k) * 2 ^ 64 := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity))]; ring
    omega

def LinSubInv (p q : Std.U64) (x y : Array Std.U64 20#usize) (e : Std.Usize)
    (st : core.ops.range.Range Std.Usize × Array Std.U64 20#usize × Std.U64 × Std.U64 × Std.U64) : Prop :=
  st.1.«end» = e ∧ st.1.start.val ≤ e.val ∧
  (p.val * limbs x st.1.start.val : ℤ) - q.val * limbs y st.1.start.val
    = limbs st.2.1 st.1.start.val
      + 2 ^ (64 * st.1.start.val) * ((st.2.2.1.val : ℤ) - st.2.2.2.1.val - st.2.2.2.2.val)

/-- S1: the extracted `lin_sub_n` loop maintains the signed carry/borrow invariant. -/
theorem lin_sub_n_loop_spec (p q : Std.U64) (x y out : Array Std.U64 20#usize) (c1 c2 bw : Std.U64)
    (iter : core.ops.range.Range Std.Usize) (hlo : iter.start.val ≤ iter.«end».val) (hend : iter.«end».val ≤ 20)
    (hinv : (p.val * limbs x iter.start.val : ℤ) - q.val * limbs y iter.start.val
            = limbs out iter.start.val + 2 ^ (64 * iter.start.val) * ((c1.val : ℤ) - c2.val - bw.val)) :
    lin_sub_n_loop iter p x q y out c1 c2 bw ⦃ fun r =>
      (p.val * limbs x iter.«end».val : ℤ) - q.val * limbs y iter.«end».val
        = limbs r.1 iter.«end».val
          + 2 ^ (64 * iter.«end».val) * ((r.2.1.val : ℤ) - r.2.2.1.val - r.2.2.2.val) ⦄ := by
  unfold lin_sub_n_loop
  apply loop.spec_decr_nat (fun st => st.1.«end».val - st.1.start.val) (LinSubInv p q x y iter.«end»)
  · rintro ⟨⟨st, en⟩, o, k1, k2, k3⟩ ⟨hE, hle, hI⟩
    simp only at hE hle hI ⊢
    unfold lin_sub_n_loop.body
    step*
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
    have up : ∀ v : Std.U64, (UScalar.cast UScalarTy.U128 v).val = v.val := fun v =>
      UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)
    have down : ∀ v : Std.U128, (UScalar.cast UScalarTy.U64 v).val = v.val % 2 ^ 64 := fun v => by
      rw [UScalar.cast_val_eq]; rfl
    have bt1 : t1.val < 2 ^ 128 := by scalar_tac
    have bt2 : t2.val < 2 ^ 128 := by scalar_tac
    have hT1 : t1.val = p.val * i2.val + k1.val := by
      rw [t1_post, i4_post, i1_post, i3_post, i5_post, up, up, up]
    have hT2 : t2.val = q.val * i7.val + k2.val := by
      rw [t2_post, i9_post, i6_post, i8_post, i10_post, up, up, up]
    have hC1 : c11.val = t1.val / 2 ^ 64 := by
      rw [c11_post, down, i11_post, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
    have hC2 : c21.val = t2.val / 2 ^ 64 := by
      rw [c21_post, down, i12_post, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
    have hL1 : i13.val = t1.val % 2 ^ 64 := by rw [i13_post, down]
    have hL2 : i14.val = t2.val % 2 ^ 64 := by rw [i14_post, down]
    have hB : borrow1.val = b1.toNat + b2.toNat := by
      simp [borrow1_post, i15_post, i16_post, UScalar.cast_fromBool_val_eq]
    have hX : (x.val.getD i.val 0#u64).val = i2.val := by
      rw [i2_post1, List.getD_eq_getElem]
    have hY : (y.val.getD i.val 0#u64).val = i7.val := by
      rw [i7_post1, List.getD_eq_getElem]
    have e1 := (Nat.div_add_mod t1.val (2 ^ 64)).symm
    have e2 := (Nat.div_add_mod t2.val (2 ^ 64)).symm
    have s1 := d_post
    have s2 := d1_post
    simp only [LinSubInv]
    refine ⟨⟨by rw [hen1, hE], by omega, ?_⟩, by rw [hen1]; omega⟩
    rw [hst1, limbs_succ, limbs_succ, a_post, limbs_set_succ _ _ _ h20, hX, hY]
    rw [← hC1] at e1; rw [← hC2] at e2; rw [← hL1] at e1; rw [← hL2] at e2
    zify at *
    rw [hB]
    linear_combination hI + 2 ^ (64 * i.val) * (-hT1 + hT2 + e1 - e2 - s1 - s2)
  · exact ⟨rfl, hlo, hinv⟩

/-- S2: `lin_sub_n` (extracted) returns exactly p·X − q·Y over n ≤ 20 limbs and never panics, whenever
0 ≤ p·X − q·Y < 2^(64 n) (its single assertion `c1 = c2 + borrow` is then provably true). -/
theorem lin_sub_n_spec (p q : Std.U64) (x y : Array Std.U64 20#usize) (n : Std.Usize) (hn : n.val ≤ 20)
    (hge : q.val * limbs y n.val ≤ p.val * limbs x n.val)
    (hfit : p.val * limbs x n.val - q.val * limbs y n.val < 2 ^ (64 * n.val)) :
    lin_sub_n p x q y n ⦃ r => limbs r n.val = p.val * limbs x n.val - q.val * limbs y n.val ⦄ := by
  unfold lin_sub_n
  obtain ⟨z, hz, -⟩ := repeat20_spec 0#u64
  rw [hz, bind_ok]
  have hloop := lin_sub_n_loop_spec p q x y z 0#u64 0#u64 0#u64 { start := 0#usize, «end» := n }
    (by simp) hn (by simp [limbs_zero])
  simp only at hloop
  step with hloop as ⟨res, d1, d2, d3, heq⟩
  have hlt := limbs_lt res n.val
  -- k := c1 − c2 − borrow must be 0: OUT ∈ [0, B) and the true difference ∈ [0, B)
  have hk : (d1.val : ℤ) - d2.val - d3.val = 0 := by
    generalize hK : (d1.val : ℤ) - d2.val - d3.val = k at heq
    have hD : (0 : ℤ) ≤ (p.val * limbs x n.val : ℤ) - q.val * limbs y n.val := by
      have : (q.val * limbs y n.val : ℤ) ≤ p.val * limbs x n.val := by exact_mod_cast hge
      linarith
    have hD' : (p.val * limbs x n.val : ℤ) - q.val * limbs y n.val < 2 ^ (64 * n.val) := by
      have := hfit; zify [hge] at this; exact this
    have hO : (limbs res n.val : ℤ) < 2 ^ (64 * n.val) := by exact_mod_cast hlt
    have hB : (0 : ℤ) < 2 ^ (64 * n.val) := by positivity
    rcases lt_trichotomy k 0 with h | h | h
    · have : (2 : ℤ) ^ (64 * n.val) * k ≤ -2 ^ (64 * n.val) := by nlinarith
      have : (0 : ℤ) ≤ limbs res n.val := by positivity
      linarith
    · exact h
    · have : (2 : ℤ) ^ (64 * n.val) ≤ 2 ^ (64 * n.val) * k := by nlinarith
      have : (0 : ℤ) ≤ limbs res n.val := by positivity
      linarith
  have hval : limbs res n.val = p.val * limbs x n.val - q.val * limbs y n.val := by
    rw [hk, mul_zero, add_zero] at heq
    zify [hge]; linarith
  step*

end tsr_core
