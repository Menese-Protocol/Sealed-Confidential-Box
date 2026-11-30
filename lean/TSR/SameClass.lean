/-
  TSR — Lean layer L2: the fast routines compute EXACTLY the textbook class-group product.

    S1  nudupl_same_class   the NUDUPL output G equals F·M, F = textbook (Dirichlet) square of the input,
                            M = [[w1, w2], [v, v2]] built from the partial-Euclid cofactors, det M = 1
    S2  nucomp_same_class   the NUCOMP output G equals F·M, F = textbook Dirichlet composite
                            (v1·v2, b2 + 2·v2·r, c_F), M = [[w1, w2], [pv, pv2]], det M = 1
    S3  fast_eq_textbook    for F positive definite and G ~ F:  reduceFull G = reduceFull F.
                            With S1/S2: the canonical reduced result of the optimised code IS the textbook
                            product, for every input satisfying the code's own invariants (Gauss, G6–G7).

  With TSR.Gauss this turns the Rust↔Lean differential test from evidence into a consequence.
  Certificates: sympy (remainder 0), re-checked by Lean.
-/
import Mathlib
import TSR.Forms
import TSR.Gauss

namespace TSR.SameClass
open TSR.Forms

/-- S1. -/
theorem nudupl_same_class (A B c d1 u y k C v d v2 v3 e g g0 : ℤ)
    (hA : A ≠ 0) (hv : v ≠ 0)
    (hu : u * B = 1 + y * A) (hC : C = -c * u + k * A)
    (hd : A ∣ d - v * C) (hv3 : A ∣ v3 - v2 * C) (hdet : d * v2 - v3 * v = A)
    (he : e * A = c * v + B * d) (hg : g * v = e * v2 - B)
    (hg0 : g0 * A = B * C + c) :
    Equiv ⟨A ^ 2, d1 * B + 2 * A * C, C ^ 2 + g0 * d1⟩
          ⟨d ^ 2 + e * (d1 * v), d1 * (e * v2 + v * g) + 2 * d * v3, v3 ^ 2 + g * (d1 * v2)⟩ := by
  obtain ⟨w1, hw1⟩ := hd
  obtain ⟨w2, hw2⟩ := hv3
  have hd' : d = v * C + A * w1 := by linarith
  have hv3' : v3 = v2 * C + A * w2 := by linarith
  have hw : w1 * v2 - w2 * v = 1 := by
    apply mul_left_cancel₀ hA
    linear_combination hdet - v2 * hw1 + v * hw2
  have he' : e = v * (B * k - c * y) + B * w1 := by
    apply mul_left_cancel₀ hA
    rw [mul_comm A e, he, hd', hC]
    linear_combination (-(v * c)) * hu
  have hg' : g = v2 * (B * k - c * y) + B * w2 := by
    apply mul_left_cancel₀ hv
    rw [mul_comm v g, hg, he']
    linear_combination B * hw
  have hg0' : g0 = B * k - c * y := by
    apply mul_left_cancel₀ hA
    rw [mul_comm A g0, hg0, hC]
    linear_combination (-c) * hu
  subst hd' hv3' he' hg' hg0' hC
  refine ⟨w1, w2, v, v2, hw, ?_⟩
  ext <;> simp only [act]
  · ring
  · ring
  · ring

/-- S2. -/
theorem nucomp_same_class (d1 v1 v2 c1 c2 sd dd n y1 t x2 Y k r pv pd pv2 pv3 bq e f g cF : ℤ)
    (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hpv : pv ≠ 0) (hpd0 : pd ≠ 0)
    (hR1 : y1 * v2 = dd + t * v1) (hR2 : x2 * sd + Y * dd = 1)
    (hD : n * sd = v2 * c2 - v1 * c1) (hr : r = -y1 * Y * n - x2 * c2 + k * v1)
    (hpdv : v1 ∣ pd - pv * r) (hpv3v : v1 ∣ pv3 - pv2 * r) (hdet : pd * pv2 - pv3 * pv = v1)
    (hbq : bq * v1 = v2 * pd + n * pv) (he : e * v1 = sd * pd + c2 * pv)
    (hf : f * pd = bq * pv3 + n) (hg : g * pv = e * pv2 - sd)
    (hcF : cF * (4 * (v1 * v2)) = (d1 * sd + n + 2 * v2 * r) ^ 2
                                   - ((d1 * sd + n) ^ 2 - 4 * (d1 * v2) * c2)) :
    Equiv ⟨v1 * v2, d1 * sd + n + 2 * v2 * r, cF⟩
          ⟨pd * bq + e * (d1 * pv),
           bq * pv3 + (bq * pv3 + n) + d1 * (e * pv2 + (e * pv2 - sd)),
           pv3 * f + g * (d1 * pv2)⟩ := by
  obtain ⟨w1, hw1⟩ := hpdv
  obtain ⟨w2, hw2⟩ := hpv3v
  have hpd' : pd = pv * r + v1 * w1 := by linarith
  have hpv3' : pv3 = pv2 * r + v1 * w2 := by linarith
  subst hpd' hpv3'
  subst hr
  have hw : w1 * pv2 - w2 * pv = 1 := by
    apply mul_left_cancel₀ hv1
    linear_combination hdet
  have hcF' : cF = (-y1 * Y * n - x2 * c2 + k * v1) * (-x2 * c1 - t * Y * n + k * v2) + d1 * (Y * (y1 * c1 - t * c2) + sd * k) := by
    have h4 : (4 * (v1 * v2)) ≠ 0 := by
      have := mul_ne_zero hv1 hv2; omega
    apply mul_right_cancel₀ h4
    linear_combination hcF + (4*Y^2*dd*n^2 + 4*Y^2*n^2*v2*y1 - 4*Y*c1*d1*v1 - 4*Y*c1*n*v1*x2 + 8*Y*c2*n*v2*x2 - 4*Y*d1*n*sd - 4*Y*k*n*v1*v2 - 4*Y*n^2) * hR1 + (4*Y*dd*n^2 + 4*Y*n^2*t*v1 - 4*c1*d1*v1 - 4*c1*n*v1*x2 + 8*c2*n*v2*x2 - 4*d1*n*sd - 4*k*n*v1*v2 - 4*n^2*sd*x2) * hR2 + (-4*Y*d1*t*v1 - 4*Y*n*t*v1*x2 - 4*c2*v2*x2^2 + 4*d1*sd*x2 - 4*d1 + 4*k*v1*v2*x2 + 4*n*sd*x2^2 - 4*n*x2) * hD
  have hbq' : bq = pv * (-x2 * c1 - t * Y * n + k * v2) + v2 * w1 := by
    apply mul_left_cancel₀ hv1
    linear_combination hbq + (-Y*n*pv) * hR1 + (-n*pv) * hR2 + (pv*x2) * hD
  have he' : e = pv * (Y * (y1 * c1 - t * c2) + sd * k) + sd * w1 := by
    apply mul_left_cancel₀ hv1
    linear_combination he + (-Y*c2*pv) * hR1 + (-c2*pv) * hR2 + (-Y*pv*y1) * hD
  subst hbq' he'
  have hf' : f = pv2 * (-x2 * c1 - t * Y * n + k * v2) + v2 * w2 := by
    apply mul_left_cancel₀ hpd0
    linear_combination hf + (Y*n*pv*w2 - Y*n*pv2*w1) * hR1 + (n*pv*w2 - n*pv2*w1) * hR2 + (-pv*w2*x2 + pv2*w1*x2) * hD + (-n) * hw
  have hg' : g = (Y * (y1 * c1 - t * c2) + sd * k) * pv2 + sd * w2 := by
    apply mul_left_cancel₀ hpv
    linear_combination hg + (sd) * hw
  subst hf' hg' hcF'
  refine ⟨w1, w2, pv, pv2, hw, ?_⟩
  ext <;> simp only [act]
  · linear_combination (Y*n*pv*w1) * hR1 + (n*pv*w1) * hR2 + (-pv*w1*x2) * hD
  · linear_combination (2*Y*n*pv*w2) * hR1 + (2*n*pv*w2) * hR2 + (-2*pv*w2*x2) * hD + (d1*sd - n) * hw
  · linear_combination (Y*n*pv2*w2) * hR1 + (n*pv2*w2) * hR2 + (-pv2*w2*x2) * hD

/-- S3: the canonical reduced form of anything equivalent to F is reduceFull F. -/
theorem fast_eq_textbook {F G : BQF} (hF : PosDef F) (hE : Equiv F G) :
    reduceFull G = reduceFull F := by
  have hGpd : PosDef G := by
    obtain ⟨p, q, r, s, hd, h⟩ := hE; rw [h]; exact act_posdef hF hd
  exact eq_reduceFull hF (reduceFull_canon hGpd) (hE.trans (reduceFull_equiv G))

end TSR.SameClass
