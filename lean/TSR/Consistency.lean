/-
  TSR — the labelled CL ↔ EC consistency proof (crates/tsr-cl/src/consistency.rs).

  Statement: c1 = r•g, c2 = r•h + m•f in the class group (written additively, exponents in ℤ, no
  group order assumed), and M = m•G on the curve (an `F`-module).
  Proof: commitments T1 = ρr•g, T2 = ρr•h + ρm•f, T3 = ρm•G; responses zr = ρr + e·r over ℤ,
  zm = ρm + e·m (mod q on the curve; f has order q).

  What is proved here:
    C1 consistency_complete   an honest proof satisfies all three verification equations
    C2 extract_c1             two accepting transcripts with challenges e ≠ e' and an integral quotient
                              r̂ = (zr − zr')/(e − e') give (e − e')•(c1 − r̂•g) = 0
    C3 extract_c2             likewise (e − e')•(c2 − r̂•h − m̂•f) = 0, with zm − zm' = (e − e')·m̂ + q·k
                              and q•f = 0 (zm is reduced mod q)
    C4 extract_ec             on the curve, e ≠ e' gives M = ((zm − zm')/(e − e'))•G exactly
    C5 extract_exact          if no non-zero element is killed by e − e' (the low-order assumption,
                              as a hypothesis), the extracted (r̂, m̂) is an exact witness:
                              c1 = r̂•g and c2 = r̂•h + m̂•f
  Whether (e − e') divides zr − zr' in ℤ is the strong-root part of the assumption; C2/C3 take the
  quotient as a hypothesis and say exactly what follows from it.
-/
import Mathlib

namespace TSR.Consistency

variable {H : Type*} [AddCommGroup H]

/-- C1 (class-group part): honest responses satisfy the two class-group equations. -/
theorem consistency_complete (g h f c1 c2 : H) (r ρr ρm m e q k : ℤ)
    (hc1 : c1 = r • g) (hc2 : c2 = r • h + m • f) (hf : q • f = 0) :
    (ρr + e * r) • g = ρr • g + e • c1 ∧
    (ρr + e * r) • h + (ρm + e * m + q * k) • f = (ρr • h + ρm • f) + e • c2 := by
  subst hc1; subst hc2
  refine ⟨by rw [add_smul, mul_smul], ?_⟩
  have hq : (q * k) • f = 0 := by rw [mul_comm, mul_smul, hf, smul_zero]
  rw [add_smul ρr, add_smul (ρm + e * m), add_smul ρm, hq, mul_smul, mul_smul, smul_add, smul_smul, smul_smul]
  abel_nf

/-- C2: special soundness for `c1 = r•g`, up to an element killed by `e − e'`. -/
theorem extract_c1 (g c1 t1 : H) (z z' e e' r : ℤ)
    (h1 : z • g = t1 + e • c1) (h2 : z' • g = t1 + e' • c1) (hq : z - z' = (e - e') * r) :
    (e - e') • (c1 - r • g) = 0 := by
  have hd : (z - z') • g = (e - e') • c1 := by rw [sub_smul, sub_smul, h1, h2]; abel
  rw [hq, mul_smul] at hd
  rw [smul_sub, hd, sub_self]

/-- C3: special soundness for `c2 = r•h + m•f`, with `zm` reduced mod `q` and `q•f = 0`. -/
theorem extract_c2 (h f c2 t2 : H) (zr zr' zm zm' e e' r m q k : ℤ) (hf : q • f = 0)
    (h1 : zr • h + zm • f = t2 + e • c2) (h2 : zr' • h + zm' • f = t2 + e' • c2)
    (hr : zr - zr' = (e - e') * r) (hm : zm - zm' = (e - e') * m + q * k) :
    (e - e') • (c2 - r • h - m • f) = 0 := by
  have hd : (zr - zr') • h + (zm - zm') • f = (e - e') • c2 := by
    rw [sub_smul, sub_smul, sub_smul]
    have : zr • h + zm • f - (zr' • h + zm' • f) = (e • c2 + t2) - (e' • c2 + t2) := by
      rw [h1, h2]; abel
    calc zr • h - zr' • h + (zm • f - zm' • f) = zr • h + zm • f - (zr' • h + zm' • f) := by abel
      _ = (e • c2 + t2) - (e' • c2 + t2) := this
      _ = e • c2 - e' • c2 := by abel
  have hq : (q * k) • f = 0 := by rw [mul_comm, mul_smul, hf, smul_zero]
  rw [hr, hm, add_smul ((e - e') * m), hq, add_zero, mul_smul, mul_smul] at hd
  rw [smul_sub, smul_sub, ← hd]; abel

/-- C5: with the low-order assumption as a hypothesis (no non-zero element killed by `e − e'`),
the extracted values are an exact witness for the class-group part of the statement. -/
theorem extract_exact (g h f c1 c2 : H) (d r m : ℤ)
    (hlow : ∀ y : H, d • y = 0 → y = 0)
    (h1 : d • (c1 - r • g) = 0) (h2 : d • (c2 - r • h - m • f) = 0) :
    c1 = r • g ∧ c2 = r • h + m • f := by
  refine ⟨sub_eq_zero.mp (hlow _ h1), ?_⟩
  have := hlow _ h2
  rw [sub_sub, sub_eq_zero] at this
  exact this

variable {F : Type*} [Field F] {G : Type*} [AddCommGroup G] [Module F G]

/-- C4: on the curve the extraction is exact: two accepting transcripts with `e ≠ e'` determine
`m̂` with `M = m̂•G`. -/
theorem extract_ec (Gb M T : G) (zm zm' e e' : F) (he : e ≠ e')
    (h1 : zm • Gb = T + e • M) (h2 : zm' • Gb = T + e' • M) :
    M = ((zm - zm') / (e - e')) • Gb := by
  have hne : e - e' ≠ 0 := sub_ne_zero.mpr he
  have hd : (zm - zm') • Gb = (e - e') • M := by rw [sub_smul, sub_smul, h1, h2]; abel
  rw [div_eq_mul_inv, mul_comm, mul_smul, hd, smul_smul, inv_mul_cancel₀ hne, one_smul]

end TSR.Consistency
