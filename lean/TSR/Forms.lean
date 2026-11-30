/-
  TSR — Lean layer L2: binary quadratic forms (the arithmetic under CL encryption).

  A form f = (a, b, c) represents f(x, y) = a x² + b x y + c y², discriminant b² − 4ac.
  The fast Rust core (`crates/tsr-cl`) only ever applies the operations below; this file proves
  what each one preserves. Results:

    F1  disc_act            acting by ANY integer 2×2 matrix M multiplies the discriminant by det(M)²
    F2  disc_translate      the normalisation step b ↦ b + 2ar           preserves the discriminant
    F3  disc_swap           the swap (a, b, c) ↦ (c, −b, a)              preserves the discriminant
    F4  four_a_eval         4a·f(x, y) = (2ax + by)² − D·y²              (completing the square)
    F5  posdef_eval_pos     D < 0, a > 0, (x, y) ≠ 0  ⇒  f(x, y) > 0      (positive definite)
    F6  act_posdef          SL₂(ℤ)-action keeps a form positive definite
    F7  reduce_disc         `reduce` (any fuel) preserves the discriminant
    F8  reduce_posdef       `reduce` keeps the form positive definite
    F9  reduce_reduced      with fuel ≥ a + 1, `reduce` returns a REDUCED form: |b| ≤ a ≤ c
                            (so reduction always terminates within a + 1 swaps)
    F10 kernel_disc         the closed form of f^m, (q², L·q, (L² − Δ_K)/4), has discriminant q²·Δ_K
    F11 reduceFull_correct  full reduction + canonical step: same discriminant and reduced (|b| ≤ a ≤ c)
    (+) compose             executable textbook Dirichlet composition, the reference for the Rust
                            differential test (`RefMain.lean`)
-/
import Mathlib

namespace TSR.Forms

/-- A binary quadratic form a x² + b x y + c y². -/
@[ext] structure BQF where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq, Repr

def disc (f : BQF) : ℤ := f.b ^ 2 - 4 * f.a * f.c

def eval (f : BQF) (x y : ℤ) : ℤ := f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

/-- Action of the integer matrix [[p, q], [r, s]]: (f·M)(x, y) = f(p x + q y, r x + s y). -/
def act (f : BQF) (p q r s : ℤ) : BQF where
  a := f.a * p ^ 2 + f.b * p * r + f.c * r ^ 2
  b := 2 * f.a * p * q + f.b * (p * s + q * r) + 2 * f.c * r * s
  c := f.a * q ^ 2 + f.b * q * s + f.c * s ^ 2

/-- F1: the discriminant transforms by det(M)². -/
theorem disc_act (f : BQF) (p q r s : ℤ) :
    disc (act f p q r s) = (p * s - q * r) ^ 2 * disc f := by
  simp only [disc, act]; ring

theorem eval_act (f : BQF) (p q r s x y : ℤ) :
    eval (act f p q r s) x y = eval f (p * x + q * y) (r * x + s * y) := by
  simp only [eval, act]; ring

/-- The normalisation step: b ↦ b + 2ar, c ↦ a r² + b r + c (matrix [[1, r], [0, 1]]). -/
def translate (f : BQF) (r : ℤ) : BQF := ⟨f.a, f.b + 2 * f.a * r, f.a * r ^ 2 + f.b * r + f.c⟩

/-- The swap step (matrix [[0, −1], [1, 0]]). -/
def swap (f : BQF) : BQF := ⟨f.c, -f.b, f.a⟩

theorem translate_eq_act (f : BQF) (r : ℤ) : translate f r = act f 1 r 0 1 := by
  ext <;> simp [translate, act] <;> ring

theorem swap_eq_act (f : BQF) : swap f = act f 0 (-1) 1 0 := by
  ext <;> simp [swap, act]

/-- F2. -/
theorem disc_translate (f : BQF) (r : ℤ) : disc (translate f r) = disc f := by
  rw [translate_eq_act, disc_act]; ring

/-- F3. -/
theorem disc_swap (f : BQF) : disc (swap f) = disc f := by
  rw [swap_eq_act, disc_act]; ring

/-- F4: completing the square. -/
theorem four_a_eval (f : BQF) (x y : ℤ) :
    4 * f.a * eval f x y = (2 * f.a * x + f.b * y) ^ 2 - disc f * y ^ 2 := by
  simp only [eval, disc]; ring

/-- Positive definite: negative discriminant and a > 0. -/
def PosDef (f : BQF) : Prop := disc f < 0 ∧ 0 < f.a

/-- F5: a positive definite form is positive away from the origin. -/
theorem posdef_eval_pos {f : BQF} (hf : PosDef f) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < eval f x y := by
  obtain ⟨hD, ha⟩ := hf
  have key := four_a_eval f x y
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    have hx : x ≠ 0 := by tauto
    simp only [eval]
    have : 0 < x ^ 2 := by positivity
    nlinarith
  · have hy2 : 0 < y ^ 2 := by positivity
    have h1 : 0 < -(disc f) * y ^ 2 := mul_pos (by linarith) hy2
    have h2 : 0 ≤ (2 * f.a * x + f.b * y) ^ 2 := sq_nonneg _
    have h4 : 0 < 4 * f.a * eval f x y := by linarith
    have h4a : 0 < 4 * f.a := by linarith
    exact pos_of_mul_pos_right h4 h4a.le

/-- F6: the SL₂(ℤ) action preserves positive definiteness. -/
theorem act_posdef {f : BQF} (hf : PosDef f) {p q r s : ℤ} (hdet : p * s - q * r = 1) :
    PosDef (act f p q r s) := by
  refine ⟨?_, ?_⟩
  · rw [disc_act, hdet]; simpa using hf.1
  · have hpr : p ≠ 0 ∨ r ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨hp, hr⟩ := h
      rw [hp, hr] at hdet
      simp at hdet
    have := posdef_eval_pos hf (x := p) (y := r) hpr
    simpa [eval, act] using this

theorem translate_posdef {f : BQF} (hf : PosDef f) (r : ℤ) : PosDef (translate f r) := by
  rw [translate_eq_act]; exact act_posdef hf (by ring)

theorem swap_posdef {f : BQF} (hf : PosDef f) : PosDef (swap f) := by
  rw [swap_eq_act]; exact act_posdef hf (by ring)

/-- Reduced: |b| ≤ a ≤ c (normalisation of the boundary cases is a separate, cosmetic step). -/
def Reduced (f : BQF) : Prop := |f.b| ≤ f.a ∧ f.a ≤ f.c

/-- Normalise b into (−a, a]: the translation with r = ⌊(a − b) / 2a⌋. -/
def normalize (f : BQF) : BQF := translate f ((f.a - f.b) / (2 * f.a))

/-- Gauss reduction with explicit fuel (total by construction). -/
def reduce : ℕ → BQF → BQF
  | 0, f => normalize f
  | fuel + 1, f =>
      let g := normalize f
      if g.c < g.a then reduce fuel (swap g) else g

theorem disc_normalize (f : BQF) : disc (normalize f) = disc f := disc_translate _ _

/-- F7. -/
theorem reduce_disc : ∀ (fuel : ℕ) (f : BQF), disc (reduce fuel f) = disc f
  | 0, f => disc_normalize f
  | fuel + 1, f => by
      simp only [reduce]
      split_ifs
      · rw [reduce_disc fuel, disc_swap, disc_normalize]
      · exact disc_normalize f

/-- F8. -/
theorem reduce_posdef : ∀ (fuel : ℕ) {f : BQF}, PosDef f → PosDef (reduce fuel f)
  | 0, _, hf => translate_posdef hf _
  | fuel + 1, f, hf => by
      simp only [reduce]
      split_ifs
      · exact reduce_posdef fuel (swap_posdef (translate_posdef hf _))
      · exact translate_posdef hf _

/-- After normalisation, −a < b ≤ a (a > 0). -/
theorem normalize_b_bound (f : BQF) (ha : 0 < f.a) :
    -(normalize f).a < (normalize f).b ∧ (normalize f).b ≤ (normalize f).a := by
  simp only [normalize, translate]
  set r := (f.a - f.b) / (2 * f.a)
  have h2a : 0 < 2 * f.a := by linarith
  have hlo := Int.ediv_mul_le (f.a - f.b) h2a.ne'
  have hhi := Int.lt_ediv_add_one_mul_self (f.a - f.b) h2a
  constructor <;> nlinarith [hlo, hhi]

/-- F9: with enough fuel the result is reduced. Each swap strictly lowers a (a > c before it),
and a stays a positive integer, so at most a + 1 rounds are needed. -/
theorem reduce_reduced : ∀ (fuel : ℕ) (f : BQF), PosDef f → f.a.toNat < fuel + 1 →
    Reduced (reduce fuel f)
  | 0, f, hf, hfuel => by
      exfalso
      have := hf.2
      omega
  | fuel + 1, f, hf, hfuel => by
      simp only [reduce]
      set g := normalize f with hg
      have hga : g.a = f.a := rfl
      have hgpd : PosDef g := translate_posdef hf _
      split_ifs with hlt
      · apply reduce_reduced fuel (swap g) (swap_posdef hgpd)
        have : (swap g).a < f.a := by simp [swap]; omega
        have hpos := (swap_posdef hgpd).2
        omega
      · have hb := normalize_b_bound f hf.2
        refine ⟨?_, by omega⟩
        rw [abs_le]
        exact ⟨by linarith [hb.1], hb.2⟩

/-- F10: the CL kernel element f^m = (q², L·q, (L² − Δ_K)/4) has discriminant q²·Δ_K
(given 4 | L² − Δ_K, true for L odd and Δ_K ≡ 1 mod 4). -/
theorem kernel_disc (q L ΔK c : ℤ) (hc : 4 * c = L ^ 2 - ΔK) :
    disc ⟨q ^ 2, L * q, c⟩ = q ^ 2 * ΔK := by
  simp only [disc]
  linear_combination (-(q ^ 2)) * hc


/-- Final canonical step: on the boundary a = c the reduced representative has b ≥ 0. -/
def canon (f : BQF) : BQF := if f.a = f.c ∧ f.b < 0 then swap f else f

theorem disc_canon (f : BQF) : disc (canon f) = disc f := by
  unfold canon; split_ifs
  · exact disc_swap f
  · rfl

theorem canon_reduced {f : BQF} (h : Reduced f) : Reduced (canon f) := by
  unfold canon; split_ifs with hc
  · obtain ⟨hac, _⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [swap, abs_neg] <;> [exact hac ▸ h.1; exact hac ▸ le_refl _]
  · exact h

/-- F11: full reduction (proven fuel bound) followed by the canonical step. -/
def reduceFull (f : BQF) : BQF := canon (reduce (f.a.toNat + 1) f)

theorem reduceFull_correct {f : BQF} (hf : PosDef f) :
    disc (reduceFull f) = disc f ∧ Reduced (reduceFull f) := by
  refine ⟨by rw [reduceFull, disc_canon, reduce_disc], canon_reduced (reduce_reduced _ f hf ?_)⟩
  omega

/-- Textbook Dirichlet composition (the reference the fast NUCOMP must agree with). -/
def compose (f g : BQF) : BQF :=
  let D := disc f
  let s := (f.b + g.b) / 2
  let g1 : ℤ := Int.gcd f.a g.a
  let x1 := Int.gcdA f.a g.a
  let y1 := Int.gcdB f.a g.a
  let n : ℤ := Int.gcd g1 s
  let x2 := Int.gcdA g1 s
  let z := Int.gcdB g1 s
  let A := f.a * g.a / (n * n)
  let Bn := f.a * g.b * (x2 * x1) + g.a * f.b * (x2 * y1) + z * ((f.b * g.b + D) / 2)
  let B := (Bn / n) % (2 * A)
  reduceFull ⟨A, B, (B * B - D) / (4 * A)⟩

/-- Executable check used by the Rust↔Lean differential test. -/
def isReducedB (f : BQF) : Bool := decide (|f.b| ≤ f.a ∧ f.a ≤ f.c)

end TSR.Forms
