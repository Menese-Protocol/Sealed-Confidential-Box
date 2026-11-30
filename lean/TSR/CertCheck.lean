/-
  TSR — translation validation: every NUDUPL / NUCOMP call made by the fast Rust code can be CERTIFIED.

  Rust (`crates/tsr-cl/src/cert.rs`) emits, per call, the intermediate values of the very arithmetic the
  production routine performs, and the result the production routine returned. `DupCert.Valid` /
  `ComCert.Valid` are decidable conditions: the hypotheses of the proven theorems, plus "the returned
  result equals Lean's proven `reduceFull` of the fast output". The SOUNDNESS theorems say that a valid
  certificate proves, for that call:

    C1  DupCert.sound   Rust's squaring result = reduceFull F, with F the textbook (Dirichlet) square:
                        F.a = A², F.b = b + 2·A·C, disc F = disc input.
    C2  ComCert.sound   Rust's composition result = reduceFull F, with F a Dirichlet composite of the two
                        inputs: F.a·d1² = a1·a2, F.b ≡ b1 (mod 2a1/d1), F.b ≡ b2 (mod 2a2/d1),
                        disc F = disc inputs.

  The executable `tsr_check` decides `Valid` on every emitted line (`#eval`-style, using these exact
  definitions), so each checked line is backed by C1/C2.
-/
import Mathlib
import TSR.Forms
import TSR.Gauss
import TSR.Nudupl
import TSR.SameClass

namespace TSR.CertCheck
open TSR.Forms

/-! ### NUDUPL certificates -/

structure DupCert where
  (a b c d1 A B u y C k z v d v2 v3 e g g0 ra rb rc : ℤ)

namespace DupCert
variable (x : DupCert)

def F : BQF := ⟨x.A ^ 2, x.d1 * x.B + 2 * x.A * x.C, x.C ^ 2 + x.g0 * x.d1⟩
def Gfast : BQF := ⟨x.d ^ 2 + x.e * (x.d1 * x.v), x.d1 * (x.e * x.v2 + x.v * x.g) + 2 * x.d * x.v3,
                    x.v3 ^ 2 + x.g * (x.d1 * x.v2)⟩
def G : BQF := if x.z = 0 then x.F else x.Gfast
def R : BQF := ⟨x.ra, x.rb, x.rc⟩
def input : BQF := ⟨x.a, x.b, x.c⟩

def Valid : Prop :=
  x.a = x.d1 * x.A ∧ x.b = x.d1 * x.B ∧ 0 < x.a ∧ disc x.input < 0 ∧ x.A ≠ 0 ∧
  x.u * x.B = 1 + x.y * x.A ∧ x.C = -x.c * x.u + x.k * x.A ∧ x.g0 * x.A = x.B * x.C + x.c ∧
  (x.z ≠ 0 → x.v ≠ 0 ∧ x.A ∣ x.d - x.v * x.C ∧ x.A ∣ x.v3 - x.v2 * x.C ∧
              x.d * x.v2 - x.v3 * x.v = x.A ∧ x.e * x.A = x.c * x.v + x.B * x.d ∧
              x.g * x.v = x.e * x.v2 - x.B) ∧
  x.R = reduceFull x.G

instance : Decidable x.Valid := by unfold Valid; infer_instance

theorem F_disc (h : x.Valid) : disc x.F = disc x.input := by
  obtain ⟨ha, hb, -, -, -, -, -, hg0, -⟩ := h
  have := TSR.Nudupl.nudupl_disc_z0 x.A x.B x.c x.d1 x.C x.g0 hg0
  simpa [F, input, ha, hb] using this

/-- C1. -/
theorem sound (h : x.Valid) :
    x.R = reduceFull x.F ∧ disc x.F = disc x.input ∧ x.F.a = x.A ^ 2 ∧ x.F.b = x.b + 2 * x.A * x.C := by
  have hdisc := x.F_disc h
  obtain ⟨ha, hb, hapos, hD, hA, hu, hC, hg0, hgen, hR⟩ := h
  have hFpd : PosDef x.F := ⟨by rw [hdisc]; exact hD, by simp only [F]; positivity⟩
  refine ⟨?_, hdisc, rfl, by simp only [F]; rw [hb]⟩
  rw [hR]
  unfold G
  split_ifs with hz
  · rfl
  · obtain ⟨hv, hd, hv3, hdet, he, hg⟩ := hgen hz
    have hE := TSR.SameClass.nudupl_same_class x.A x.B x.c x.d1 x.u x.y x.k x.C x.v x.d x.v2 x.v3
      x.e x.g x.g0 hA hv hu hC hd hv3 hdet he hg hg0
    exact TSR.SameClass.fast_eq_textbook hFpd hE

end DupCert

/-! ### NUCOMP certificates -/

structure ComCert where
  (a1 b1 c1 a2 b2 c2 d1 v1 v2 sd dd n y1 t x2 Y k r z pv pd pv2 pv3 bq e f g cF ra rb rc : ℤ)

namespace ComCert
variable (x : ComCert)

def F : BQF := ⟨x.v1 * x.v2, x.d1 * x.sd + x.n + 2 * x.v2 * x.r, x.cF⟩
def Gfast : BQF := ⟨x.pd * x.bq + x.e * (x.d1 * x.pv),
                    x.bq * x.pv3 + (x.bq * x.pv3 + x.n) + x.d1 * (x.e * x.pv2 + (x.e * x.pv2 - x.sd)),
                    x.pv3 * x.f + x.g * (x.d1 * x.pv2)⟩
def G : BQF := if x.z = 0 then x.F else x.Gfast
def R : BQF := ⟨x.ra, x.rb, x.rc⟩
def f1 : BQF := ⟨x.a1, x.b1, x.c1⟩
def f2 : BQF := ⟨x.a2, x.b2, x.c2⟩

def Valid : Prop :=
  x.a1 = x.d1 * x.v1 ∧ x.a2 = x.d1 * x.v2 ∧ x.b1 = x.d1 * x.sd - x.n ∧ x.b2 = x.d1 * x.sd + x.n ∧
  0 < x.d1 ∧ 0 < x.v1 ∧ 0 < x.v2 ∧ disc x.f2 < 0 ∧ disc x.f1 = disc x.f2 ∧
  x.y1 * x.v2 = x.dd + x.t * x.v1 ∧ x.x2 * x.sd + x.Y * x.dd = 1 ∧
  x.n * x.sd = x.v2 * x.c2 - x.v1 * x.c1 ∧ x.r = -x.y1 * x.Y * x.n - x.x2 * x.c2 + x.k * x.v1 ∧
  x.cF * (4 * (x.v1 * x.v2)) = (x.d1 * x.sd + x.n + 2 * x.v2 * x.r) ^ 2
                                 - ((x.d1 * x.sd + x.n) ^ 2 - 4 * (x.d1 * x.v2) * x.c2) ∧
  x.v1 ∣ x.v2 * x.r + x.n ∧
  (x.z ≠ 0 → x.pv ≠ 0 ∧ x.pd ≠ 0 ∧ x.v1 ∣ x.pd - x.pv * x.r ∧ x.v1 ∣ x.pv3 - x.pv2 * x.r ∧
              x.pd * x.pv2 - x.pv3 * x.pv = x.v1 ∧ x.bq * x.v1 = x.v2 * x.pd + x.n * x.pv ∧
              x.e * x.v1 = x.sd * x.pd + x.c2 * x.pv ∧ x.f * x.pd = x.bq * x.pv3 + x.n ∧
              x.g * x.pv = x.e * x.pv2 - x.sd) ∧
  x.R = reduceFull x.G

instance : Decidable x.Valid := by unfold Valid; infer_instance

/-- C2. -/
theorem sound (h : x.Valid) :
    x.R = reduceFull x.F ∧ x.F.a * x.d1 ^ 2 = x.a1 * x.a2 ∧ disc x.F = disc x.f2 ∧
    2 * x.v2 ∣ x.F.b - x.b2 ∧ 2 * x.v1 ∣ x.F.b - x.b1 := by
  obtain ⟨ha1, ha2, hb1, hb2, hd1, hv1, hv2, hD2, -, hR1, hR2, hD, hr, hcF, hdir, hgen, hR⟩ := h
  have hdisc : disc x.F = disc x.f2 := by
    simp only [disc, F, f2]; rw [ha2, hb2]; linear_combination (-1 : ℤ) * hcF
  have hFpd : PosDef x.F := ⟨by rw [hdisc]; exact hD2, by simp only [F]; positivity⟩
  refine ⟨?_, by simp only [F]; rw [ha1, ha2]; ring, hdisc, ⟨x.r, by simp only [F]; rw [hb2]; ring⟩, ?_⟩
  · rw [hR]; unfold G
    split_ifs with hz
    · rfl
    · obtain ⟨hpv, hpd, hpdv, hpv3v, hdet, hbq, he, hf, hg⟩ := hgen hz
      have hE := TSR.SameClass.nucomp_same_class x.d1 x.v1 x.v2 x.c1 x.c2 x.sd x.dd x.n x.y1 x.t x.x2
        x.Y x.k x.r x.pv x.pd x.pv2 x.pv3 x.bq x.e x.f x.g x.cF hv1.ne' hv2.ne' hpv hpd hR1 hR2 hD hr
        hpdv hpv3v hdet hbq he hf hg hcF
      exact TSR.SameClass.fast_eq_textbook hFpd hE
  · obtain ⟨w, hw⟩ := hdir
    exact ⟨w, by simp only [F]; rw [hb1]; linear_combination 2 * hw⟩

end ComCert
end TSR.CertCheck
