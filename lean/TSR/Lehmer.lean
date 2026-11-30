/-
  TSR — Lean: the reasoning that makes the fast fixed-width GCD (`crates/tsr-cl/src/fixed.rs`) correct.

  The Rust code runs Euclid on truncated leading digits (x, y) of the true remainders (X, Y) and accepts
  a digit quotient only under a rule derived for this project. It also tracks cofactor MAGNITUDES only
  and recovers signs from the step-count parity. This file proves both ideas.

    L1  quotient_of_bounds    0 ≤ X − q·Y < Y  ⇒  q = X / Y   (the digit quotient IS the true quotient)
    L2  err_bound             A·B ≤ 0, 0 ≤ ε₀, ε₁ < P, max(|A|,|B|) ≤ M  ⇒  |A·ε₀ + B·ε₁| < M·P (M ≥ 1)
    L3  lehmer_accept         the acceptance rule  ny ≥ M_new ∧ y − ny ≥ M_cur + M_new
                              (with truncation errors |e| < M·P)  ⇒  0 ≤ R_new < R_cur, so q is exact
    L4  stop_safe             the stop rule  y − M_cur > sh + 1  (stop < (sh+1)·P)  ⇒  Y > stop
    L5  cofactor_signs        for quotients q ≥ 0 from (s₀, s₁) = (0, 1): after t steps
                              (−1)^t·s_{t+1} ≥ 0 and (−1)^t·s_t ≤ 0  (signs alternate, fixed by parity)
    L6  cofactor_magnitude    hence |s_{t+2}| = |s_t| + q·|s_{t+1}|  (magnitudes add, as the code computes)
-/
import Mathlib

namespace TSR.Lehmer

/-- L1. -/
theorem quotient_of_bounds {X Y q : ℤ} (h0 : 0 ≤ X - q * Y) (h1 : X - q * Y < Y) : q = X / Y := by
  have hY : 0 < Y := by linarith
  have := (Int.ediv_emod_unique (a := X) (r := X - q * Y) (q := q) hY).mpr ⟨by ring, h0, h1⟩
  exact this.1.symm

/-- L2: truncation error of a row with cofactors of opposite sign. -/
theorem err_bound {A B e0 e1 P M : ℤ} (hAB : A * B ≤ 0) (h0 : 0 ≤ e0) (h0' : e0 < P)
    (h1 : 0 ≤ e1) (h1' : e1 < P) (hA : |A| ≤ M) (hB : |B| ≤ M) (hM : 1 ≤ M) :
    |A * e0 + B * e1| < M * P := by
  have hP : 0 < P := by linarith
  rcases le_total 0 A with hA0 | hA0
  · -- A ≥ 0 ≥ B (or B = 0)
    have hB0 : B ≤ 0 ∨ A = 0 := by
      by_contra h; push Not at h; nlinarith [mul_pos (lt_of_le_of_ne hA0 (Ne.symm h.2)) h.1]
    rw [abs_lt]
    constructor
    · rcases hB0 with hB0 | hA00
      · have : -B ≤ M := by rw [abs_of_nonpos hB0] at hB; linarith
        nlinarith [mul_nonneg hA0 h0]
      · subst hA00; simp
        have : |B| * e1 < M * P := by
          calc |B| * e1 ≤ M * e1 := mul_le_mul_of_nonneg_right hB h1
            _ < M * P := by nlinarith
        nlinarith [neg_abs_le B, abs_nonneg B]
    · have hAe : A * e0 < M * P := by
        calc A * e0 ≤ M * e0 := by nlinarith [abs_of_nonneg hA0]
          _ < M * P := by nlinarith
      rcases hB0 with hB0 | hA00
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hB0 h1]
      · subst hA00
        have : B * e1 ≤ |B| * e1 := mul_le_mul_of_nonneg_right (le_abs_self B) h1
        nlinarith
  · -- A ≤ 0: symmetric
    have hB0 : 0 ≤ B ∨ A = 0 := by
      by_contra h; push Not at h; nlinarith [mul_pos_of_neg_of_neg (lt_of_le_of_ne hA0 h.2) h.1]
    rw [abs_lt]
    have hAabs : -A ≤ M := by rw [abs_of_nonpos hA0] at hA; linarith
    constructor
    · rcases hB0 with hB0 | hA00
      · nlinarith [mul_nonneg hB0 h1]
      · subst hA00
        have : -(|B| * e1) ≤ B * e1 := by nlinarith [neg_abs_le B]
        nlinarith
    · rcases hB0 with hB0 | hA00
      · have : B ≤ M := by rw [abs_of_nonneg hB0] at hB; exact hB
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hA0 h0]
      · subst hA00
        have : B * e1 ≤ |B| * e1 := mul_le_mul_of_nonneg_right (le_abs_self B) h1
        nlinarith

/-- L3: the acceptance rule. True values X = x·P + ex, Y = y·P + ey; the step x ↦ ny = x − q·y has
true remainder R_new = X − q·Y = ny·P + en with |ey| < Mc·P and |en| < Mn·P (L2). -/
theorem lehmer_accept {x y q P ex ey Mc Mn : ℤ} (hP : 0 < P)
    (hey : |ey| < Mc * P) (hen : |ex - q * ey| < Mn * P)
    (hacc1 : Mn ≤ x - q * y) (hacc2 : Mc + Mn ≤ y - (x - q * y)) :
    0 ≤ (x * P + ex) - q * (y * P + ey) ∧ (x * P + ex) - q * (y * P + ey) < y * P + ey := by
  have hR : (x * P + ex) - q * (y * P + ey) = (x - q * y) * P + (ex - q * ey) := by ring
  rw [hR]
  have h1 := (abs_lt.mp hen); have h2 := (abs_lt.mp hey)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hacc1 hP.le]
  · nlinarith [mul_le_mul_of_nonneg_right hacc2 hP.le]

/-- L3': the accepted digit quotient is the true quotient. -/
theorem lehmer_accept_exact {x y q P ex ey Mc Mn : ℤ} (hP : 0 < P)
    (hey : |ey| < Mc * P) (hen : |ex - q * ey| < Mn * P)
    (hacc1 : Mn ≤ x - q * y) (hacc2 : Mc + Mn ≤ y - (x - q * y)) :
    q = (x * P + ex) / (y * P + ey) := by
  obtain ⟨h0, h1⟩ := lehmer_accept hP hey hen hacc1 hacc2
  exact quotient_of_bounds h0 h1

/-- L4: the stop rule only ever takes a step whose true remainder is above the stop bound. -/
theorem stop_safe {y P ey Mc sh stop : ℤ} (hP : 0 < P) (hey : |ey| < Mc * P)
    (hstop : stop < (sh + 1) * P) (hrule : sh + 1 < y - Mc) : stop < y * P + ey := by
  have := (abs_lt.mp hey).1
  nlinarith [mul_le_mul_of_nonneg_right hrule.le hP.le]

/-- Cofactor recurrence: (s₀, s₁) ↦ (s₁, s₀ − q·s₁). -/
def cstep (q : ℤ) (s : ℤ × ℤ) : ℤ × ℤ := (s.2, s.1 - q * s.2)

def crun : List ℤ → ℤ × ℤ → ℤ × ℤ
  | [], s => s
  | q :: qs, s => crun qs (cstep q s)

/-- L5: sign alternation, decided by the parity of the number of steps. -/
theorem cofactor_signs : ∀ (qs : List ℤ) (s : ℤ × ℤ) (t : ℕ), (∀ q ∈ qs, 0 ≤ q) →
    0 ≤ (-1) ^ t * s.2 → (-1) ^ t * s.1 ≤ 0 →
    0 ≤ (-1) ^ (t + qs.length) * (crun qs s).2 ∧ (-1) ^ (t + qs.length) * (crun qs s).1 ≤ 0
  | [], s, t, _, h2, h1 => by simpa [crun] using And.intro h2 h1
  | q :: qs, s, t, hq, h2, h1 => by
      have hq0 : 0 ≤ q := hq q (List.mem_cons_self ..)
      have := cofactor_signs qs (cstep q s) (t + 1) (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq'))
        (by simp only [cstep, pow_succ]; nlinarith [mul_nonneg hq0 h2])
        (by simp only [cstep, pow_succ]; linarith)
      simp only [crun, List.length_cons]
      rw [show t + (qs.length + 1) = t + 1 + qs.length by ring]
      exact this

/-- L6: with opposite signs (s₀·s₁ ≤ 0) and q ≥ 0, magnitudes add. -/
theorem cofactor_magnitude {s0 s1 q : ℤ} (hq : 0 ≤ q) (hopp : s0 * s1 ≤ 0) :
    |s0 - q * s1| = |s0| + q * |s1| := by
  rcases le_total 0 s1 with h1 | h1
  · have h0 : s0 ≤ 0 ∨ s1 = 0 := by
      by_contra h; push Not at h; nlinarith [mul_pos h.1 (lt_of_le_of_ne h1 (Ne.symm h.2))]
    rcases h0 with h0 | h0
    · rw [abs_of_nonpos (by nlinarith), abs_of_nonpos h0, abs_of_nonneg h1]; ring
    · subst h0; simp
  · have h0 : 0 ≤ s0 ∨ s1 = 0 := by
      by_contra h; push Not at h; nlinarith [mul_pos_of_neg_of_neg h.1 (lt_of_le_of_ne h1 h.2)]
    rcases h0 with h0 | h0
    · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg h0, abs_of_nonpos h1]; ring
    · subst h0; simp

end TSR.Lehmer
