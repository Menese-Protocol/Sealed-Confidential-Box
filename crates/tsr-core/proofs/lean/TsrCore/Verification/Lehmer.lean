/-
  Proofs about the EXTRACTED production `tsr_core::lehmer_matrix2` (double-word Lehmer step matrix).
-/
module
public import TsrCore.Verification.Quot
public import TsrCore.Verification.LinSub
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

namespace tsr_core

@[step]
theorem quot_step (x y : Std.U128) (hy : 0 < y.val) : quot x y ⦃ r => r.val = x.val / y.val ⦄ :=
  quot_spec x y hy

@[step]
theorem lim_spec : lehmer_matrix2.LIM ⦃ r => r.val = 2 ^ 62 ⦄ := by
  unfold lehmer_matrix2.LIM
  step*

/-- The Lehmer loop invariant over ℤ (x0, y0 = the inputs; k = number of accepted steps). -/
structure LInv (x0 y0 x y a b c d : ℤ) (k : ℕ) : Prop where
  hx : x = a * x0 + b * y0
  hy : y = c * x0 + d * y0
  det : a * d - b * c = (-1) ^ k
  sac : a * c ≤ 0
  sbd : b * d ≤ 0
  ba : |a| < 2 ^ 62
  bb : |b| < 2 ^ 62
  bc : |c| < 2 ^ 62
  bd : |d| < 2 ^ 62
  mono : |a| + |b| ≤ |c| + |d|
  grow : (2 : ℤ) ^ k ≤ 2 * (|a| + |b|) * (|c| + |d|)
  init : k = 0 → a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1
  desc : 0 < k → y < x

theorem LInv.start (x0 y0 : ℤ) : LInv x0 y0 x0 y0 1 0 0 1 0 :=
  ⟨by ring, by ring, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num, by norm_num, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h (lt_irrefl 0)⟩

theorem abs_sub_mul_of_opp {a c q : ℤ} (hac : a * c ≤ 0) (hq : 0 ≤ q) : |a - q * c| = |a| + q * |c| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 c with hc | hc
  · -- a ≥ 0, c ≥ 0, a·c ≤ 0 ⇒ a = 0 ∨ c = 0
    rcases (mul_eq_zero.mp (le_antisymm hac (mul_nonneg ha hc))) with h | h <;> subst h <;>
      simp [abs_mul, abs_of_nonneg hq, abs_of_nonneg ha, abs_of_nonneg hc]
  · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg ha, abs_of_nonpos hc]; ring
  · rw [abs_of_nonpos (by nlinarith), abs_of_nonpos ha, abs_of_nonneg hc]; ring
  · rcases (mul_eq_zero.mp (le_antisymm hac (mul_nonneg_of_nonpos_of_nonpos ha hc))) with h | h <;> subst h <;>
      simp [abs_mul, abs_of_nonneg hq, abs_of_nonpos ha, abs_of_nonpos hc]

/-- One accepted step (x, y) ↦ (y, x − q y), (a b; c d) ↦ (c d; a−qc  b−qd) preserves the invariant. -/
theorem LInv.step {x0 y0 x y a b c d q : ℤ} {k : ℕ} (h : LInv x0 y0 x y a b c d k)
    (hy0 : 0 < y) (hy0x : 0 ≤ x) (hq0 : 0 ≤ q) (hq : q = x / y)
    (hnc : |a - q * c| < 2 ^ 62) (hnd : |b - q * d| < 2 ^ 62) :
    LInv x0 y0 y (x - q * y) c d (a - q * c) (b - q * d) (k + 1) ∧ x - q * y < y ∧ 0 ≤ x - q * y := by
  have hmod : x - q * y = x % y := by rw [hq, Int.emod_def]; ring
  have hlt : x - q * y < y := by rw [hmod]; exact Int.emod_lt_of_pos x hy0
  have hge : 0 ≤ x - q * y := by rw [hmod]; exact Int.emod_nonneg x (ne_of_gt hy0)
  have ec := abs_sub_mul_of_opp h.sac hq0
  have ed := abs_sub_mul_of_opp h.sbd hq0
  set Sp := |a| + |b|
  set S := |c| + |d|
  have hS' : |a - q * c| + |b - q * d| = Sp + q * S := by rw [ec, ed]; ring
  have hSp0 : 0 ≤ Sp := by positivity
  -- q = 0 only on the first step (afterwards y < x); there the matrix is the identity
  have hq1 : 1 ≤ q ∨ (k = 0 ∧ Sp = 1 ∧ S = 1) := by
    rcases eq_or_lt_of_le hq0 with h0 | h0
    · right
      have hxy : x < y := by
        by_contra hc; push Not at hc
        have : 1 ≤ x / y := by rw [Int.le_ediv_iff_mul_le hy0]; linarith
        omega
      have hk : k = 0 := by
        by_contra hk; have := h.desc (Nat.pos_of_ne_zero hk); linarith
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h.init hk
      exact ⟨hk, by simp [Sp], by simp [S]⟩
    · left; omega
  refine ⟨⟨by linarith [h.hy], by rw [h.hx, h.hy]; ring, ?_, ?_, ?_, h.bc, h.bd, hnc, hnd, ?_, ?_, ?_, ?_⟩,
    hlt, hge⟩
  · have := h.det; rw [pow_succ]; linear_combination -this
  · nlinarith [h.sac, sq_nonneg c]
  · nlinarith [h.sbd, sq_nonneg d]
  · show S ≤ |a - q * c| + |b - q * d|
    rw [hS']
    rcases hq1 with h1 | ⟨-, h2, h3⟩
    · nlinarith [h.mono]
    · rw [h2, h3]; nlinarith
  · show (2 : ℤ) ^ (k + 1) ≤ 2 * S * (|a - q * c| + |b - q * d|)
    rw [hS', pow_succ]
    rcases hq1 with h1 | ⟨hk, h2, h3⟩
    · have hg := h.grow; have hm := h.mono
      have hS0 : 0 ≤ S := by positivity
      have e1 : S * S ≤ q * S * S := by nlinarith [mul_nonneg hS0 hS0]
      have e2 : Sp * S ≤ S * S := mul_le_mul_of_nonneg_right hm hS0
      nlinarith
    · rw [hk, h2, h3]; nlinarith
  · intro hk; omega
  · intro _; exact hlt

/-- The invariant caps the step count: 2^k ≤ 2·2^63·2^63, so k ≤ 127 (the `u32` counter cannot overflow). -/
theorem LInv.k_le {x0 y0 x y a b c d : ℤ} {k : ℕ} (h : LInv x0 y0 x y a b c d k) : k ≤ 127 := by
  have hg := h.grow
  have h1 : |a| + |b| < 2 ^ 63 := by linarith [h.ba, h.bb]
  have h2 : |c| + |d| < 2 ^ 63 := by linarith [h.bc, h.bd]
  have h0 : (0 : ℤ) ≤ |a| + |b| := by positivity
  have : (2 : ℤ) ^ k < 2 ^ 128 := by
    calc (2 : ℤ) ^ k ≤ 2 * (|a| + |b|) * (|c| + |d|) := hg
      _ < 2 * 2 ^ 63 * 2 ^ 63 := by
          have : (|a| + |b|) * (|c| + |d|) < 2 ^ 63 * 2 ^ 63 := by
            rcases eq_or_lt_of_le h0 with e | e
            · rw [← e]; norm_num
            · exact mul_lt_mul'' h1 h2 h0 (by positivity)
          nlinarith
      _ = 2 ^ 127 := by norm_num
      _ < 2 ^ 128 := by norm_num
  by_contra hc; push Not at hc
  have : (2 : ℤ) ^ 128 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem ite_ok_u128 (cnd : Prop) [Decidable cnd] (u v : Std.U128) :
    (if cnd then (ok u : RustM Std.U128) else ok v) = ok (if cnd then u else v) := by
  split <;> rfl

theorem ite_ok_u64 (cnd : Prop) [Decidable cnd] (u v : Std.U64) :
    (if cnd then (ok u : RustM Std.U64) else ok v) = ok (if cnd then u else v) := by
  split <;> rfl

theorem ite_max_lt (u v w : Std.U128) (h : ¬ (if u > v then u else v) ≥ w) : u.val < w.val ∧ v.val < w.val := by
  by_cases huv : u > v
  · rw [if_pos huv] at h; constructor <;> scalar_tac
  · rw [if_neg huv] at h; constructor <;> scalar_tac

theorem ite_val_lt128 (u v : Std.U128) (B : Nat) (hu : u.val < B) (hv : v.val < B) :
    (if u > v then u else v).val < B := by
  split <;> assumption

theorem ite_val_lt64 (u v : Std.U64) (B : Nat) (hu : u.val < B) (hv : v.val < B) :
    (if u > v then u else v).val < B := by
  split <;> assumption

/-! ### The magnitude representation used by the production code

After k steps the signed matrix is (+A, −B; −C, +D) for even k and (−A, +B; +C, −D) for odd k. -/

/-- Invariant on magnitudes: the signed matrix read through the parity signs satisfies `LInv`. -/
def MInv (x0 y0 x y A B C D : ℤ) (k : ℕ) : Prop :=
  LInv x0 y0 x y ((-1) ^ k * A) (-((-1) ^ k) * B) (-((-1) ^ k) * C) ((-1) ^ k * D) k

theorem MInv.start (x0 y0 : ℤ) : MInv x0 y0 x0 y0 1 0 0 1 0 := by
  simpa [MInv] using LInv.start x0 y0

theorem abs_negOnePow_mul (k : ℕ) {z : ℤ} (hz : 0 ≤ z) : |(-1 : ℤ) ^ k * z| = z := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hz]

theorem abs_neg_negOnePow_mul (k : ℕ) {z : ℤ} (hz : 0 ≤ z) : |-((-1 : ℤ) ^ k) * z| = z := by
  rw [neg_mul, abs_neg, abs_negOnePow_mul k hz]

theorem MInv.bounds {x0 y0 x y A B C D : ℤ} {k : ℕ} (h : MInv x0 y0 x y A B C D k)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    A < 2 ^ 62 ∧ B < 2 ^ 62 ∧ C < 2 ^ 62 ∧ D < 2 ^ 62 := by
  have ha := h.ba; have hb := h.bb; have hc := h.bc; have hd := h.bd
  rw [abs_negOnePow_mul k hA] at ha; rw [abs_neg_negOnePow_mul k hB] at hb
  rw [abs_neg_negOnePow_mul k hC] at hc; rw [abs_negOnePow_mul k hD] at hd
  exact ⟨ha, hb, hc, hd⟩

/-- One accepted step on magnitudes: (A B; C D) ↦ (C D; A+qC  B+qD). It IS the signed step:
a − q·c = (−1)^k·A + q·(−1)^k·C = (−1)^k·(A + q·C). -/
theorem MInv.step {x0 y0 x y A B C D q : ℤ} {k : ℕ} (h : MInv x0 y0 x y A B C D k)
    (hy0 : 0 < y) (hx : 0 ≤ x) (hq0 : 0 ≤ q) (hq : q = x / y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hnc : A + q * C < 2 ^ 62) (hnd : B + q * D < 2 ^ 62) :
    MInv x0 y0 y (x - q * y) C D (A + q * C) (B + q * D) (k + 1) ∧ x - q * y < y ∧ 0 ≤ x - q * y := by
  have e1 : (-1 : ℤ) ^ k * A - q * (-((-1) ^ k) * C) = (-1) ^ k * (A + q * C) := by ring
  have e2 : -((-1 : ℤ) ^ k) * B - q * ((-1) ^ k * D) = -((-1) ^ k) * (B + q * D) := by ring
  have hac : |(-1 : ℤ) ^ k * A - q * (-((-1) ^ k) * C)| < 2 ^ 62 := by
    rw [e1, abs_negOnePow_mul k (by positivity)]; exact hnc
  have hbd : |-((-1 : ℤ) ^ k) * B - q * ((-1) ^ k * D)| < 2 ^ 62 := by
    rw [e2, abs_neg_negOnePow_mul k (by positivity)]; exact hnd
  obtain ⟨hL, hlt, hge⟩ := LInv.step h hy0 hx hq0 hq hac hbd
  refine ⟨?_, hlt, hge⟩
  unfold MInv
  rw [e1, e2] at hL
  have p1 : (-1 : ℤ) ^ (k + 1) = -((-1) ^ k) := by rw [pow_succ]; ring
  rw [p1]
  convert hL using 2 <;> ring

abbrev LSt := Std.U128 × Std.U128 × core.option.Option Std.U128 × Std.U64 × Std.U64 × Std.U64 × Std.U64 × Std.U32

def MInvSt (x0 y0 : ℤ) (st : LSt) : Prop :=
  MInv x0 y0 st.1.val st.2.1.val st.2.2.2.1.val st.2.2.2.2.1.val st.2.2.2.2.2.1.val st.2.2.2.2.2.2.1.val
    st.2.2.2.2.2.2.2.val

set_option maxHeartbeats 8000000 in
theorem lehmer_matrix2_loop_spec (exact : Bool) (x0 y0 : ℤ) (x y : Std.U128) (s : core.option.Option Std.U128)
    (a b c d : Std.U64) (k : Std.U32) (h : MInv x0 y0 x.val y.val a.val b.val c.val d.val k.val) :
    lehmer_matrix2_loop x y exact s a b c d k ⦃ r =>
      ∃ xf yf : ℤ, 0 ≤ yf ∧ 0 ≤ xf ∧
        MInv x0 y0 xf yf r.1.val r.2.1.val r.2.2.1.val r.2.2.2.1.val r.2.2.2.2.val ⦄ := by
  unfold lehmer_matrix2_loop
  apply loop.spec_decr_nat (fun st : LSt => st.2.1.val) (MInvSt x0 y0)
  · rintro ⟨x1, y1, s1, aa, bb, cc, dd, kk⟩ hI
    simp only [MInvSt] at hI ⊢
    have hk := LInv.k_le hI
    obtain ⟨hA62, hB62, hC62, hD62⟩ := MInv.bounds hI (by positivity) (by positivity) (by positivity) (by positivity)
    have hA : aa.val < 2 ^ 62 := by exact_mod_cast hA62
    have hB : bb.val < 2 ^ 62 := by exact_mod_cast hB62
    have hC : cc.val < 2 ^ 62 := by exact_mod_cast hC62
    have hD : dd.val < 2 ^ 62 := by exact_mod_cast hD62
    have up : ∀ v : Std.U64, (UScalar.cast UScalarTy.U128 v).val = v.val := fun v =>
      UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)
    unfold lehmer_matrix2_loop.body
    simp only [ite_ok_u128, ite_ok_u64]
    cases s1 <;> cases exact <;> step*
    -- loop exits: the current (x1, y1) witness the invariant
    all_goals (try exact ⟨_, _, Int.natCast_nonneg _, Int.natCast_nonneg _, hI⟩)
    all_goals
      have hy0 : 0 < y1.val := by have := ‹(y1 != 0#u128) = true›; simp at this; scalar_tac
      have hi1 : i1.val = 2 ^ 62 := by rw [i1_post, up, i_post]
      have hq62 : q.val < 2 ^ 62 := by have := ‹¬ q ≥ i1›; scalar_tac
      have hqy : q.val * y1.val ≤ x1.val := by rw [q_post]; exact Nat.div_mul_le_self _ _
      have hxm : x1.val ≤ U128.max := by scalar_tac
      have hqc : q.val * cc.val ≤ 2 ^ 62 * 2 ^ 62 := Nat.mul_le_mul hq62.le hC.le
      have hqd : q.val * dd.val ≤ 2 ^ 62 * 2 ^ 62 := Nat.mul_le_mul hq62.le hD.le
    all_goals (try (first
      | (rw [i3_post, up]; rw [U128.max_eq]; omega)
      | (rw [i6_post, up]; rw [U128.max_eq]; omega)
      | (rw [i2_post, i4_post, i3_post, up, up]; rw [U128.max_eq]; omega)
      | (rw [i5_post, i7_post, i6_post, up, up]; rw [U128.max_eq]; omega)
      | (rw [i9_post]; exact hqy)
      | exact le_trans hqy hxm
      | (rw [ny_post, i9_post, q_post]
         have e := Nat.div_add_mod' x1.val y1.val
         have m := Nat.mod_lt x1.val hy0
         generalize x1.val / y1.val * y1.val = P at *
         omega)))
    all_goals
      have hi8 : i8.val = 2 ^ 62 := by rw [i8_post, up, i_post]
      have hmn := ite_max_lt nc nd i8 ‹_›
      rw [hi8] at hmn
    -- m_cur + m_new fits (inexact branches)
    all_goals (try (
      have h1 : m_cur.val < 2 ^ 62 := by rw [m_cur_post, up, c1_post]; exact ite_val_lt64 cc dd _ hC hD
      have h2 := ite_val_lt128 nc nd (2 ^ 62) hmn.1 hmn.2
      rw [U128.max_eq]; omega))
    -- an accepted step: the invariant is carried by `MInv.step`
    all_goals
      have hnc : nc.val = aa.val + q.val * cc.val := by rw [nc_post, i2_post, i4_post, i3_post, up, up]
      have hnd : nd.val = bb.val + q.val * dd.val := by rw [nd_post, i5_post, i7_post, i6_post, up, up]
      have hqd' : (q.val : ℤ) = (x1.val : ℤ) / (y1.val : ℤ) := by rw [q_post]; push_cast; rfl
      have hncZ : (aa.val : ℤ) + q.val * cc.val < 2 ^ 62 := by
        have := hmn.1; rw [hnc] at this; exact_mod_cast this
      have hndZ : (bb.val : ℤ) + q.val * dd.val < 2 ^ 62 := by
        have := hmn.2; rw [hnd] at this; exact_mod_cast this
      obtain ⟨hL, hlt, -⟩ := MInv.step hI (by exact_mod_cast hy0) (by positivity) (by positivity) hqd'
        (by positivity) (by positivity) (by positivity) (by positivity) hncZ hndZ
      have hi9 : i9.val ≤ x1.val := by rw [i9_post]; exact hqy
      have eny : (ny.val : ℤ) = x1.val - q.val * y1.val := by
        rw [ny_post, Nat.cast_sub hi9, i9_post]; push_cast; ring
      have ec2 : (c2.val : ℤ) = aa.val + q.val * cc.val := by
        have : c2.val = nc.val := by
          rw [c2_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
        rw [this, hnc]; push_cast; ring
      have ed1 : (d1.val : ℤ) = bb.val + q.val * dd.val := by
        have : d1.val = nd.val := by
          rw [d1_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
        rw [this, hnd]; push_cast; ring
      have ek : k1.val = kk.val + 1 := by scalar_tac
      refine ⟨?_, ?_⟩
      · rw [eny, ec2, ed1, ek]; exact hL
      · have : (ny.val : ℤ) < y1.val := by rw [eny]; exact hlt
        exact_mod_cast this
  · exact h

/-- LM: `lehmer_matrix2` (extracted, u64-magnitude implementation) never panics, on ANY input, and
returns the magnitudes and signs of a unimodular cofactor matrix M = (a b; c d), det M = (−1)^k, with
alternating signs (a·c ≤ 0, b·d ≤ 0), entries below 2^62, k ≤ 127 steps, and M·(x, y) = (x', y') with
x', y' ≥ 0: exactly the facts the caller (`fixed.rs`) relies on when it applies the matrix to the
full-precision remainders. -/
theorem lehmer_matrix2_spec (x y : Std.U128) (exact : Bool) (stop_hi : core.option.Option Std.U128) :
    lehmer_matrix2 x y exact stop_hi ⦃ r =>
      ∃ a b c d xf yf : ℤ, 0 ≤ xf ∧ 0 ≤ yf ∧
        LInv x.val y.val xf yf a b c d r.2.2.2.2.2.2.val ∧
        r.1.val = a.natAbs ∧ r.2.1.val = b.natAbs ∧ r.2.2.1.val = c.natAbs ∧ r.2.2.2.1.val = d.natAbs ∧
        (r.2.2.2.2.1 = true ↔ 0 < b) ∧ (r.2.2.2.2.2.1 = true ↔ 0 < d) ⦄ := by
  unfold lehmer_matrix2
  have hl := lehmer_matrix2_loop_spec exact x.val y.val x y stop_hi 1#u64 0#u64 0#u64 1#u64 0#u32
    (by simpa using MInv.start (x.val : ℤ) (y.val : ℤ))
  step with hl as ⟨A, B, C, D, k, xf, yf, hyf, hxf, hM⟩
  split <;> step*
  all_goals
    refine ⟨(-1) ^ k.val * A.val, -((-1) ^ k.val) * B.val, -((-1) ^ k.val) * C.val, (-1) ^ k.val * D.val,
      xf, yf, hxf, hyf, hM, by simp [Int.natAbs_mul, Int.natAbs_pow], by simp [Int.natAbs_mul, Int.natAbs_pow],
      by simp [Int.natAbs_mul, Int.natAbs_pow], by simp [Int.natAbs_mul, Int.natAbs_pow], ?_, ?_⟩
  all_goals
    simp only [bne_iff_ne, ne_eq, Bool.not_eq_true, beq_iff_eq] at *
    rcases Nat.even_or_odd k.val with he | ho
    · have hk := Nat.even_iff.mp he
      rw [he.neg_one_pow]
      first
        | (simp only [decide_eq_true_eq]; constructor <;> intro hh <;> (try simp at hh) <;> scalar_tac)
        | (simp; scalar_tac)
        | simp_all
    · have hk := Nat.odd_iff.mp ho
      rw [ho.neg_one_pow]
      first
        | (simp only [decide_eq_true_eq]; constructor <;> intro hh <;> (try simp at hh) <;> scalar_tac)
        | (simp; scalar_tac)
        | simp_all

end tsr_core
