/-
  TSR — Lean layer L2: NUCOMP (composition of two DIFFERENT forms) preserves the discriminant.

  NUCOMP (Shanks–Atkin; structure of Cohen Alg. 5.4.9) is the multiplication routine of the fast Rust
  core (`crates/tsr-cl/src/lib.rs::nucomp`). The theorem covers the general branch for every
  d1 = gcd(a1, a2, s), including the case a2 | a1.

    M1  nucomp_disc   output (pd·bq + e·d1·pv,  q1 + q2 + d1·(q3 + q4),  pv3·f + g·d1·pv2)
                      has the discriminant of the inputs, given only:
                        • the two extended-gcd relations the code computes,
                        • that both inputs share one discriminant (hD, derived from it),
                        • the partial-Euclid invariants (proved in TSR.Nudupl, E1–E3),
                        • exactness of the four divisions the code performs (asserted at runtime).

  Rust ↔ Lean: a1 = d1·v1, a2 = d1·v2, s = (b1 + b2)/2 = d1·sd, d = gcd(a1, a2) = d1·dd,
  n = b2 − s, y2 = −Y, (pv, pd, pv2, pv3) = parteucl(v1, r), bq/e/f/g as in the code.
  hD: equal discriminants ⇔ s·n = a2·c2 − a1·c1 ⇔ sd·n = v2·c2 − v1·c1.

  Proof: the four exact quotients are first given closed forms (cancelling v1, pd, pv ≠ 0), then the
  discriminant identity is a polynomial identity modulo hR1, hR2, hD, hw. All certificates were produced
  by a computer-algebra system (sympy, remainder 0) and are re-checked here by Lean's `ring`; the CAS is
  not trusted.
-/
import Mathlib
import TSR.Forms

namespace TSR.Nucomp
open TSR.Forms

theorem nucomp_disc (d1 v1 v2 c1 c2 sd dd n y1 t x2 Y k r pv pd pv2 pv3 bq e f g : ℤ)
    (hv1 : v1 ≠ 0) (hpv : pv ≠ 0) (hpd0 : pd ≠ 0)
    (hR1 : y1 * v2 = dd + t * v1)              -- 1st xgcd: y1·a2 ≡ d (mod a1), divided by d1
    (hR2 : x2 * sd + Y * dd = 1)               -- 2nd xgcd: x2·s + Y·d = d1, divided by d1
    (hD : n * sd = v2 * c2 - v1 * c1)          -- both inputs have the same discriminant
    (hr : r = -y1 * Y * n - x2 * c2 + k * v1)  -- r ≡ y1·y2·n − x2·c2 (mod v1)
    (hpdv : v1 ∣ pd - pv * r) (hpv3v : v1 ∣ pv3 - pv2 * r)
    (hdet : pd * pv2 - pv3 * pv = v1)          -- partial-Euclid determinant (TSR.Nudupl E3)
    (hbq : bq * v1 = v2 * pd + n * pv)         -- exact division in the code
    (he : e * v1 = sd * pd + c2 * pv)          -- exact division in the code
    (hf : f * pd = bq * pv3 + n)               -- exact division in the code
    (hg : g * pv = e * pv2 - sd) :             -- exact division in the code
    disc ⟨pd * bq + e * (d1 * pv),
          bq * pv3 + (bq * pv3 + n) + d1 * (e * pv2 + (e * pv2 - sd)),
          pv3 * f + g * (d1 * pv2)⟩
      = disc ⟨d1 * v2, d1 * sd + n, c2⟩ := by
  obtain ⟨w1, hw1⟩ := hpdv
  obtain ⟨w2, hw2⟩ := hpv3v
  have hpd' : pd = pv * r + v1 * w1 := by linarith
  have hpv3' : pv3 = pv2 * r + v1 * w2 := by linarith
  subst hpd' hpv3'
  subst hr
  have hw : w1 * pv2 - w2 * pv = 1 := by
    apply mul_left_cancel₀ hv1
    linear_combination hdet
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
  subst hf' hg'
  simp only [disc]
  linear_combination (4*Y^3*n^3*pv^2*pv2*t*w2*y1 - 4*Y^3*n^3*pv*pv2^2*t*w1*y1 + 4*Y^2*c1*d1*n*pv^2*pv2*w2*y1 - 4*Y^2*c1*d1*n*pv*pv2^2*w1*y1 + 4*Y^2*c1*n^2*pv^2*pv2*w2*x2*y1 - 4*Y^2*c1*n^2*pv*pv2^2*w1*x2*y1 - 4*Y^2*c2*d1*n*pv^2*pv2*t*w2 + 4*Y^2*c2*d1*n*pv*pv2^2*t*w1 + 4*Y^2*c2*n^2*pv^2*pv2*t*w2*x2 - 4*Y^2*c2*n^2*pv*pv2^2*t*w1*x2 - 4*Y^2*dd*k*n^2*pv^2*pv2*w2 + 4*Y^2*dd*k*n^2*pv*pv2^2*w1 - 4*Y^2*dd*n^2*pv*pv2*w1*w2 + 4*Y^2*dd*n^2*pv2^2*w1^2 - 4*Y^2*k*n^2*pv^2*pv2*t*v1*w2 - 4*Y^2*k*n^2*pv^2*pv2*v2*w2*y1 + 4*Y^2*k*n^2*pv*pv2^2*t*v1*w1 + 4*Y^2*k*n^2*pv*pv2^2*v2*w1*y1 - 4*Y^2*n^2*pv^2*t*v1*w2^2 + 4*Y^2*n^2*pv*pv2*t*v1*w1*w2 - 4*Y^2*n^2*pv*pv2*v2*w1*w2*y1 + 4*Y^2*n^2*pv2^2*v2*w1^2*y1 + 4*Y*c1*c2*n*pv^2*pv2*w2*x2^2 - 4*Y*c1*c2*n*pv*pv2^2*w1*x2^2 - 4*Y*c1*d1*pv^2*v1*w2^2 + 8*Y*c1*d1*pv*pv2*v1*w1*w2 - 4*Y*c1*d1*pv2^2*v1*w1^2 - 4*Y*c1*n*pv^2*v1*w2^2*x2 + 8*Y*c1*n*pv*pv2*v1*w1*w2*x2 - 4*Y*c1*n*pv2^2*v1*w1^2*x2 - 8*Y*c2*k*n*pv^2*pv2*v2*w2*x2 + 8*Y*c2*k*n*pv*pv2^2*v2*w1*x2 - 8*Y*c2*n*pv*pv2*v2*w1*w2*x2 + 8*Y*c2*n*pv2^2*v2*w1^2*x2 + 8*Y*d1*k*n*pv^2*pv2*sd*w2 - 8*Y*d1*k*n*pv*pv2^2*sd*w1 + 4*Y*d1*k*n*pv*pv2*sd + 8*Y*d1*n*pv*pv2*sd*w1*w2 - 8*Y*d1*n*pv2^2*sd*w1^2 + 4*Y*d1*n*pv2*sd*w1 + 4*Y*k^2*n*pv^2*pv2*v1*v2*w2 - 4*Y*k^2*n*pv*pv2^2*v1*v2*w1 - 4*Y*k*n^2*pv*pv2 + 4*Y*k*n*pv^2*v1*v2*w2^2 - 4*Y*k*n*pv2^2*v1*v2*w1^2 - 4*Y*n^2*pv2*w1 + 4*Y*n*pv*v1*v2*w1*w2^2 - 4*Y*n*pv2*v1*v2*w1^2*w2) * hR1 + (4*Y^2*n^3*pv^2*pv2*t*w2*y1 - 4*Y^2*n^3*pv*pv2^2*t*w1*y1 + 4*Y*c1*d1*n*pv^2*pv2*w2*y1 - 4*Y*c1*d1*n*pv*pv2^2*w1*y1 + 4*Y*c1*n^2*pv^2*pv2*w2*x2*y1 - 4*Y*c1*n^2*pv*pv2^2*w1*x2*y1 - 4*Y*c2*d1*n*pv^2*pv2*t*w2 + 4*Y*c2*d1*n*pv*pv2^2*t*w1 + 4*Y*c2*n^2*pv^2*pv2*t*w2*x2 - 4*Y*c2*n^2*pv*pv2^2*t*w1*x2 - 4*Y*dd*k*n^2*pv^2*pv2*w2 + 4*Y*dd*k*n^2*pv*pv2^2*w1 - 4*Y*dd*n^2*pv*pv2*w1*w2 + 4*Y*dd*n^2*pv2^2*w1^2 - 8*Y*k*n^2*pv^2*pv2*t*v1*w2 + 8*Y*k*n^2*pv*pv2^2*t*v1*w1 - 4*Y*n^2*pv^2*t*v1*w2^2 + 4*Y*n^2*pv2^2*t*v1*w1^2 + 4*c1*c2*n*pv^2*pv2*w2*x2^2 - 4*c1*c2*n*pv*pv2^2*w1*x2^2 - 4*c1*d1*pv^2*v1*w2^2 + 8*c1*d1*pv*pv2*v1*w1*w2 - 4*c1*d1*pv2^2*v1*w1^2 - 4*c1*n*pv^2*v1*w2^2*x2 + 8*c1*n*pv*pv2*v1*w1*w2*x2 - 4*c1*n*pv2^2*v1*w1^2*x2 - 8*c2*k*n*pv^2*pv2*v2*w2*x2 + 8*c2*k*n*pv*pv2^2*v2*w1*x2 - 8*c2*n*pv*pv2*v2*w1*w2*x2 + 8*c2*n*pv2^2*v2*w1^2*x2 + 8*d1*k*n*pv^2*pv2*sd*w2 - 8*d1*k*n*pv*pv2^2*sd*w1 + 4*d1*k*n*pv*pv2*sd + 8*d1*n*pv*pv2*sd*w1*w2 - 8*d1*n*pv2^2*sd*w1^2 + 4*d1*n*pv2*sd*w1 + 4*k^2*n*pv^2*pv2*v1*v2*w2 - 4*k^2*n*pv*pv2^2*v1*v2*w1 + 4*k*n^2*pv^2*pv2*sd*w2*x2 - 4*k*n^2*pv^2*pv2*w2 - 4*k*n^2*pv*pv2^2*sd*w1*x2 + 4*k*n^2*pv*pv2^2*w1 - 4*k*n^2*pv*pv2 + 4*k*n*pv^2*v1*v2*w2^2 - 4*k*n*pv2^2*v1*v2*w1^2 + 4*n^2*pv*pv2*sd*w1*w2*x2 - 4*n^2*pv*pv2*w1*w2 - 4*n^2*pv2^2*sd*w1^2*x2 + 4*n^2*pv2^2*w1^2 - 4*n^2*pv2*w1 + 4*n*pv*v1*v2*w1*w2^2 - 4*n*pv2*v1*v2*w1^2*w2) * hR2 + (-4*Y^2*n^2*pv^2*pv2*t*w2*x2*y1 + 4*Y^2*n^2*pv*pv2^2*t*w1*x2*y1 - 4*Y*c1*d1*pv^2*pv2*w2*x2*y1 + 4*Y*c1*d1*pv*pv2^2*w1*x2*y1 - 4*Y*c1*n*pv^2*pv2*w2*x2^2*y1 + 4*Y*c1*n*pv*pv2^2*w1*x2^2*y1 + 4*Y*c2*d1*pv^2*pv2*t*w2*x2 - 4*Y*c2*d1*pv*pv2^2*t*w1*x2 - 4*Y*c2*n*pv^2*pv2*t*w2*x2^2 + 4*Y*c2*n*pv*pv2^2*t*w1*x2^2 - 4*Y*d1*pv^2*t*v1*w2^2 + 8*Y*d1*pv*pv2*t*v1*w1*w2 - 4*Y*d1*pv2^2*t*v1*w1^2 + 8*Y*k*n*pv^2*pv2*t*v1*w2*x2 - 8*Y*k*n*pv*pv2^2*t*v1*w1*x2 + 4*Y*n*pv^2*t*v1*w2^2*x2 - 4*Y*n*pv2^2*t*v1*w1^2*x2 - 4*c1*c2*pv^2*pv2*w2*x2^3 + 4*c1*c2*pv*pv2^2*w1*x2^3 + 4*c1*k*pv^2*pv2*v1*w2*x2^2 - 4*c1*k*pv*pv2^2*v1*w1*x2^2 + 4*c1*pv^2*v1*w2^2*x2^2 - 4*c1*pv*pv2*v1*w1*w2*x2^2 + 4*c2*k*pv^2*pv2*v2*w2*x2^2 - 4*c2*k*pv*pv2^2*v2*w1*x2^2 + 4*c2*pv*pv2*v2*w1*w2*x2^2 - 4*c2*pv2^2*v2*w1^2*x2^2 + 4*d1*k*pv*pv2*sd*x2 + 4*d1*pv^2*sd*w2^2*x2 - 4*d1*pv^2*w2^2 - 8*d1*pv*pv2*sd*w1*w2*x2 + 8*d1*pv*pv2*w1*w2 + 4*d1*pv*sd*w2*x2 + 4*d1*pv2^2*sd*w1^2*x2 - 4*d1*pv2^2*w1^2 - 4*k^2*pv^2*pv2*v1*v2*w2*x2 + 4*k^2*pv*pv2^2*v1*v2*w1*x2 - 4*k*n*pv^2*pv2*sd*w2*x2^2 + 4*k*n*pv*pv2^2*sd*w1*x2^2 - 4*k*n*pv*pv2*x2 - 4*k*pv^2*v1*v2*w2^2*x2 + 4*k*pv2^2*v1*v2*w1^2*x2 - 4*n*pv^2*w2^2*x2 - 4*n*pv*pv2*sd*w1*w2*x2^2 + 8*n*pv*pv2*w1*w2*x2 - 4*n*pv*w2*x2 + 4*n*pv2^2*sd*w1^2*x2^2 - 4*n*pv2^2*w1^2*x2 - 4*pv*v1*v2*w1*w2^2*x2 + 4*pv2*v1*v2*w1^2*w2*x2) * hD + (4*Y^2*d1*n^2*pv*pv2*sd*t*y1 - 4*Y^2*n^3*pv*pv2*t*y1 + 4*Y*c1*d1^2*pv*pv2*sd*y1 + 4*Y*c1*d1*n*pv*pv2*sd*x2*y1 - 4*Y*c1*d1*n*pv*pv2*y1 - 4*Y*c1*n^2*pv*pv2*x2*y1 - 4*Y*c2*d1^2*pv*pv2*sd*t + 4*Y*c2*d1*n*pv*pv2*sd*t*x2 + 4*Y*c2*d1*n*pv*pv2*t - 4*Y*c2*n^2*pv*pv2*t*x2 - 8*Y*d1*k*n*pv*pv2*sd*t*v1 - 4*Y*d1*n*pv*sd*t*v1*w2 - 4*Y*d1*n*pv2*sd*t*v1*w1 + 8*Y*k*n^2*pv*pv2*t*v1 + 4*Y*n^2*pv*t*v1*w2 + 4*Y*n^2*pv2*t*v1*w1 + 4*c1*c2*d1*pv*pv2*sd*x2^2 - 4*c1*c2*n*pv*pv2*x2^2 - 8*c2*d1*k*pv*pv2*sd*v2*x2 - 4*c2*d1*pv*sd*v2*w2*x2 + 4*c2*d1*pv*v2*w2 - 4*c2*d1*pv2*sd*v2*w1*x2 - 4*c2*d1*pv2*v2*w1 - 4*c2*d1*v2 + 8*c2*k*n*pv*pv2*v2*x2 + 4*c2*n*pv*v2*w2*x2 + 4*c2*n*pv2*v2*w1*x2 + 4*d1^2*k*pv*pv2*sd^2 + 4*d1^2*pv2*sd^2*w1 + 4*d1*k^2*pv*pv2*sd*v1*v2 + 8*d1*k*n*pv*pv2*sd^2*x2 - 8*d1*k*n*pv*pv2*sd + 4*d1*k*pv*sd*v1*v2*w2 + 4*d1*k*pv2*sd*v1*v2*w1 + 4*d1*n*pv*sd^2*w2*x2 - 4*d1*n*pv*sd*w2 + 4*d1*n*pv2*sd^2*w1*x2 - 4*d1*n*pv2*sd*w1 + 4*d1*n*sd + 4*d1*sd*v1*v2*w1*w2 - 4*k^2*n*pv*pv2*v1*v2 - 8*k*n^2*pv*pv2*sd*x2 + 4*k*n^2*pv*pv2 - 4*k*n*pv*v1*v2*w2 - 4*k*n*pv2*v1*v2*w1 - 4*n^2*pv*sd*w2*x2 - 4*n^2*pv2*sd*w1*x2 + 4*n^2*pv2*w1 - 4*n*v1*v2*w1*w2) * hw

end TSR.Nucomp
