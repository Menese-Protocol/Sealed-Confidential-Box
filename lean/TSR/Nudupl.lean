/-
  TSR — Lean layer L2: NUDUPL (squaring) produces a form of the SAME discriminant.

  NUDUPL (Shanks; Cohen Alg. 5.4.8) is the squaring routine of the fast Rust core
  (`crates/tsr-cl/src/lib.rs::nudupl`). Its correctness rests on three ingredients, all proved here:

    E1  peucl_step_inv     one Euclid step (ANY quotient q) preserves the partial-Euclid invariants
                             A ∣ d − v·C,  A ∣ v3 − v2·C,  d·v2 − v3·v = σ·A  (σ flips each step)
    E2  peucl_run_inv      … hence so does any sequence of steps (any stopping rule, any length)
    E3  peucl_finish_inv   Cohen's final sign fix (negate v2, v3 when the step count is odd)
                             yields the determinant  d·v2 − v3·v = A
    N1  nudupl_disc        general branch (≥ 1 Euclid step, any g = gcd(a, b) = d1):
                             the output (d² + e·d1·v, d1·(e·v2 + v·g) + 2·d·v3, v3² + g·d1·v2)
                             has the discriminant of the input (d1·A, d1·B, c)
    N2  nudupl_disc_z0     zero-step branch: (d², d1·B + 2·d·v3, v3² + g·d1)

  The exact divisions in the Rust code (e = (c·v + B·d)/A, g = (e·v2 − B)/v) appear as hypotheses
  `e * A = …`, `g * v = …`; the theorems show the output is correct WHENEVER those divisions are exact,
  and the Rust code asserts exactness at runtime. The polynomial certificates for N1 were found with a
  computer-algebra system and are checked here by Lean; the CAS is not trusted.

  Rust ↔ Lean names: a = d1·A, b = d1·B (A = a/d1, B = b/d1), u = xgcd cofactor, C = cc,
  (v, d, v2, v3) = parteucl output, e, g as in the code.
-/
import Mathlib
import TSR.Forms

namespace TSR.Nudupl
open TSR.Forms

/-- Partial-Euclid state for reducing C modulo A. -/
structure PE where
  v : ℤ
  d : ℤ
  v2 : ℤ
  v3 : ℤ

/-- The invariant, with σ = ±1 tracking the parity of the step count. -/
def Inv (A C σ : ℤ) (s : PE) : Prop :=
  A ∣ s.d - s.v * C ∧ A ∣ s.v3 - s.v2 * C ∧ s.d * s.v2 - s.v3 * s.v = σ * A

def start (A C : ℤ) : PE := ⟨0, A, 1, C⟩

/-- One Euclid step with quotient q: (v, d, v2, v3) ↦ (v2, v3, v − q·v2, d − q·v3). -/
def step (q : ℤ) (s : PE) : PE := ⟨s.v2, s.v3, s.v - q * s.v2, s.d - q * s.v3⟩

theorem start_inv (A C : ℤ) : Inv A C 1 (start A C) := by
  refine ⟨⟨1, by simp [start]⟩, ⟨0, by simp [start]⟩, by simp [start]⟩

/-- E1. -/
theorem peucl_step_inv {A C σ : ℤ} {s : PE} (h : Inv A C σ s) (q : ℤ) :
    Inv A C (-σ) (step q s) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, ?_, ?_⟩
  · have : (s.d - q * s.v3) - (s.v - q * s.v2) * C = (s.d - s.v * C) - q * (s.v3 - s.v2 * C) := by ring
    simp only [step]; rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_right h2 q)
  · simp only [step]; linear_combination (-1 : ℤ) * h3

/-- Run a list of quotients. -/
def run : List ℤ → PE → PE
  | [], s => s
  | q :: qs, s => run qs (step q s)

/-- E2: any run preserves the invariant, with σ = (−1)^steps. -/
theorem peucl_run_inv {A C : ℤ} : ∀ (qs : List ℤ) {σ : ℤ} {s : PE}, Inv A C σ s →
    Inv A C (σ * (-1) ^ qs.length) (run qs s)
  | [], σ, s, h => by simpa [run] using h
  | q :: qs, σ, s, h => by
      have := peucl_run_inv qs (peucl_step_inv h q)
      have hσ : σ * (-1) ^ (qs.length + 1) = -σ * (-1) ^ qs.length := by ring
      simp only [run, List.length_cons]
      rw [hσ]
      exact this

/-- Cohen's final sign fix: negate (v2, v3) after an odd number of steps. -/
def finish (odd : Bool) (s : PE) : PE := if odd then ⟨s.v, s.d, -s.v2, -s.v3⟩ else s

/-- E3: after the fix the determinant is exactly +A, and the congruences survive. -/
theorem peucl_finish_inv {A C : ℤ} (qs : List ℤ) :
    let s := finish (qs.length % 2 == 1) (run qs (start A C))
    A ∣ s.d - s.v * C ∧ A ∣ s.v3 - s.v2 * C ∧ s.d * s.v2 - s.v3 * s.v = A := by
  have h := peucl_run_inv qs (start_inv A C)
  obtain ⟨h1, h2, h3⟩ := h
  rcases Nat.even_or_odd qs.length with he | ho
  · have hpar : (qs.length % 2 == 1) = false := by
      simp [Nat.even_iff.mp he]
    simp only [hpar, finish, Bool.false_eq_true, ↓reduceIte]
    refine ⟨h1, h2, ?_⟩
    rw [h3, he.neg_one_pow]; ring
  · have hpar : (qs.length % 2 == 1) = true := by
      simp [Nat.odd_iff.mp ho]
    simp only [hpar, finish, ↓reduceIte]
    refine ⟨h1, ?_, ?_⟩
    · have : -(run qs (start A C)).v3 - -(run qs (start A C)).v2 * C
          = -((run qs (start A C)).v3 - (run qs (start A C)).v2 * C) := by ring
      rw [this]; exact (dvd_neg).2 h2
    · rw [ho.neg_one_pow] at h3; linear_combination (-1 : ℤ) * h3

/-- N1: NUDUPL general branch preserves the discriminant (any d1 = gcd(a, b)). -/
theorem nudupl_disc (A B c d1 u y k C v d v2 v3 e g : ℤ)
    (hA : A ≠ 0) (hv : v ≠ 0)
    (hu : u * B = 1 + y * A)                  -- xgcd: u·B ≡ 1 (mod A)
    (hC : C = -c * u + k * A)                 -- C ≡ −c·u (mod A)
    (hd : A ∣ d - v * C) (hv3 : A ∣ v3 - v2 * C)
    (hdet : d * v2 - v3 * v = A)              -- E3
    (he : e * A = c * v + B * d)              -- exact division in the code
    (hg : g * v = e * v2 - B)                 -- exact division in the code
    : disc ⟨d ^ 2 + e * (d1 * v), d1 * (e * v2 + v * g) + 2 * d * v3, v3 ^ 2 + g * (d1 * v2)⟩
        = disc ⟨d1 * A, d1 * B, c⟩ := by
  obtain ⟨w1, hw1⟩ := hd
  obtain ⟨w2, hw2⟩ := hv3
  have hd' : d = v * C + A * w1 := by linarith
  have hv3' : v3 = v2 * C + A * w2 := by linarith
  -- the determinant forces w1·v2 − w2·v = 1
  have hw : w1 * v2 - w2 * v = 1 := by
    apply mul_left_cancel₀ hA
    linear_combination hdet - v2 * hw1 + v * hw2
  -- closed forms of the two exact quotients
  have he' : e = v * (B * k - c * y) + B * w1 := by
    apply mul_left_cancel₀ hA
    rw [mul_comm A e, he, hd', hC]
    linear_combination (-(v * c)) * hu
  have hg' : g = v2 * (B * k - c * y) + B * w2 := by
    apply mul_left_cancel₀ hv
    rw [mul_comm v g, hg, he']
    linear_combination B * hw
  subst hd' hv3' he' hg' hC
  simp only [disc]
  linear_combination (-4 * A * c * d1 * (v * w2 - v2 * w1) ^ 2) * hu
    + (d1 * (4 * A * c - B ^ 2 * d1) * (v * w2 - v2 * w1 - 1)) * hw

/-- N2: NUDUPL zero-step branch (v = 0, v2 = 1, d = A, v3 = C). -/
theorem nudupl_disc_z0 (A B c d1 C g : ℤ) (hg : g * A = B * C + c) :
    disc ⟨A ^ 2, d1 * B + 2 * A * C, C ^ 2 + g * d1⟩ = disc ⟨d1 * A, d1 * B, c⟩ := by
  simp only [disc]
  linear_combination (-4 * A * d1) * hg

end TSR.Nudupl
