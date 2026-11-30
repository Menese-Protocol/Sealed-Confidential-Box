/-
  TSR — Lean layer L2: equivalence of forms and Gauss's uniqueness of reduced forms.

    G1  act_act            acting by M then N = acting by M·N
    G2  Equiv (refl/symm/trans)   SL₂(ℤ)-equivalence is an equivalence relation
    G3  reduceFull_equiv   full reduction is an SL₂(ℤ) action:  f ~ reduceFull f
    G4  reduceFull_canon   with a positive definite input, the output is CANONICAL:
                           |b| ≤ a ≤ c, and b ≥ 0 whenever |b| = a or a = c
    G5  value_lb_*         lower bounds on the values of a reduced form
    G6  canon_unique       GAUSS: two equivalent canonical positive definite forms are EQUAL
    G7  eq_reduceFull      any canonical form equivalent to F equals reduceFull F
-/
import Mathlib
import TSR.Forms

namespace TSR.Forms

/-- G1: composition of actions (M = [[p, q], [r, s]] acting on columns). -/
theorem act_act (f : BQF) (p q r s p' q' r' s' : ℤ) :
    act (act f p q r s) p' q' r' s'
      = act f (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
  ext <;> simp only [act] <;> ring

theorem act_id (f : BQF) : act f 1 0 0 1 = f := by
  ext <;> simp [act]

/-- SL₂(ℤ)-equivalence. -/
def Equiv (f g : BQF) : Prop := ∃ p q r s : ℤ, p * s - q * r = 1 ∧ g = act f p q r s

theorem Equiv.refl (f : BQF) : Equiv f f := ⟨1, 0, 0, 1, by ring, (act_id f).symm⟩

theorem Equiv.symm {f g : BQF} (h : Equiv f g) : Equiv g f := by
  obtain ⟨p, q, r, s, hd, rfl⟩ := h
  refine ⟨s, -q, -r, p, by linarith, ?_⟩
  rw [act_act]
  have e1 : p * s + q * -r = 1 := by linarith
  have e2 : p * -q + q * p = 0 := by ring
  have e3 : r * s + s * -r = 0 := by ring
  have e4 : r * -q + s * p = 1 := by linarith
  rw [e1, e2, e3, e4, act_id]

theorem Equiv.trans {f g h : BQF} (h1 : Equiv f g) (h2 : Equiv g h) : Equiv f h := by
  obtain ⟨p, q, r, s, hd, rfl⟩ := h1
  obtain ⟨p', q', r', s', hd', rfl⟩ := h2
  exact ⟨_, _, _, _, by linear_combination (p * s - q * r) * hd' + hd, act_act f p q r s p' q' r' s'⟩

theorem equiv_translate (f : BQF) (r : ℤ) : Equiv f (translate f r) :=
  ⟨1, r, 0, 1, by ring, translate_eq_act f r⟩

theorem equiv_swap (f : BQF) : Equiv f (swap f) := ⟨0, -1, 1, 0, by ring, swap_eq_act f⟩

theorem equiv_normalize (f : BQF) : Equiv f (normalize f) := equiv_translate f _

theorem equiv_reduce : ∀ (fuel : ℕ) (f : BQF), Equiv f (reduce fuel f)
  | 0, f => equiv_normalize f
  | fuel + 1, f => by
      simp only [reduce]
      split_ifs
      · exact (equiv_normalize f).trans ((equiv_swap _).trans (equiv_reduce fuel _))
      · exact equiv_normalize f

theorem equiv_canon (f : BQF) : Equiv f (canon f) := by
  unfold canon; split_ifs
  · exact equiv_swap f
  · exact Equiv.refl f

/-- G3. -/
theorem reduceFull_equiv (f : BQF) : Equiv f (reduceFull f) :=
  (equiv_reduce _ f).trans (equiv_canon _)

/-- Canonical reduced form (the unique representative of its class). -/
def Canon (f : BQF) : Prop :=
  |f.b| ≤ f.a ∧ f.a ≤ f.c ∧ ((|f.b| = f.a ∨ f.a = f.c) → 0 ≤ f.b)

/-- Normal reduced form: −a < b ≤ a ≤ c (what the reduction loop produces). -/
def Normal (f : BQF) : Prop := -f.a < f.b ∧ f.b ≤ f.a ∧ f.a ≤ f.c

theorem reduce_normal : ∀ (fuel : ℕ) (f : BQF), PosDef f → f.a.toNat < fuel + 1 →
    Normal (reduce fuel f)
  | 0, f, hf, hfuel => by
      exfalso; have := hf.2; omega
  | fuel + 1, f, hf, hfuel => by
      simp only [reduce]
      set g := normalize f with hg
      have hga : g.a = f.a := rfl
      have hgpd : PosDef g := translate_posdef hf _
      split_ifs with hlt
      · apply reduce_normal fuel (swap g) (swap_posdef hgpd)
        have : (swap g).a < f.a := by simp [swap]; omega
        have hpos := (swap_posdef hgpd).2
        omega
      · have hb := normalize_b_bound f hf.2
        exact ⟨hb.1, hb.2, by omega⟩

/-- G4. -/
theorem reduceFull_canon {f : BQF} (hf : PosDef f) : Canon (reduceFull f) := by
  have hn := reduce_normal (f.a.toNat + 1) f hf (by omega)
  set g := reduce (f.a.toNat + 1) f
  obtain ⟨h1, h2, h3⟩ := hn
  unfold reduceFull canon
  split_ifs with hc
  · obtain ⟨hac, hneg⟩ := hc
    simp only [Canon, swap]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_neg, abs_of_neg hneg]; linarith
    · linarith
    · intro _; linarith
  · simp only [Canon]
    refine ⟨abs_le.mpr ⟨by linarith, h2⟩, h3, ?_⟩
    rintro (habs | hac)
    · rcases abs_cases g.b with ⟨hb, _⟩ | ⟨hb, _⟩
      · linarith [abs_nonneg g.b]
      · exfalso; rw [hb] at habs; linarith
    · by_contra hneg; push Not at hneg; exact hc ⟨hac, hneg⟩

/-! ### Values of a reduced form (G5) -/

theorem eval_y0 (f : BQF) (x : ℤ) : eval f x 0 = f.a * x ^ 2 := by simp [eval]
theorem eval_x0 (f : BQF) (y : ℤ) : eval f 0 y = f.c * y ^ 2 := by simp [eval]

/-- G5: for |b| ≤ a ≤ c and x, y ≠ 0:  f(x, y) ≥ a + c − |b|. -/
theorem value_lb_xy {f : BQF} (hb : |f.b| ≤ f.a) (hac : f.a ≤ f.c) {x y : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) : f.a + f.c - |f.b| ≤ eval f x y := by
  have hX : 1 ≤ |x| := Int.one_le_abs hx
  have hY : 1 ≤ |y| := Int.one_le_abs hy
  have hbxy : -(|f.b| * (|x| * |y|)) ≤ f.b * x * y := by
    have : |f.b * x * y| = |f.b| * (|x| * |y|) := by rw [abs_mul, abs_mul, mul_assoc]
    rw [← this]; exact neg_abs_le _
  have ha0 : 0 ≤ f.a := le_trans (abs_nonneg _) hb
  have hc0 : 0 ≤ f.c := le_trans ha0 hac
  have hba : 0 ≤ f.a - |f.b| := by linarith
  have hca : 0 ≤ f.c - |f.b| := by linarith
  have hXY : 1 ≤ |x| * |y| := by nlinarith
  have hX2 : 1 ≤ |x| ^ 2 := by nlinarith
  have hY2 : 1 ≤ |y| ^ 2 := by nlinarith
  have hev : eval f x y = f.a * |x| ^ 2 + f.b * x * y + f.c * |y| ^ 2 := by
    simp only [eval, sq_abs]
  rw [hev]
  rcases le_total |y| |x| with hle | hle
  · have h1 : f.a * (|x| * |y|) ≤ f.a * |x| ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg x, abs_nonneg y]) ha0
    have h2 : (f.a - |f.b|) * 1 ≤ (f.a - |f.b|) * (|x| * |y|) := mul_le_mul_of_nonneg_left hXY hba
    have h3 : f.c * 1 ≤ f.c * |y| ^ 2 := mul_le_mul_of_nonneg_left hY2 hc0
    nlinarith
  · have h1 : f.c * (|x| * |y|) ≤ f.c * |y| ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg x, abs_nonneg y]) hc0
    have h2 : (f.c - |f.b|) * 1 ≤ (f.c - |f.b|) * (|x| * |y|) := mul_le_mul_of_nonneg_left hXY hca
    have h3 : f.a * 1 ≤ f.a * |x| ^ 2 := mul_le_mul_of_nonneg_left hX2 ha0
    nlinarith

/-- The smallest nonzero value of a reduced form is a. -/
theorem value_ge_a {f : BQF} (hb : |f.b| ≤ f.a) (hac : f.a ≤ f.c) (ha : 0 < f.a) {x y : ℤ}
    (hxy : x ≠ 0 ∨ y ≠ 0) : f.a ≤ eval f x y := by
  rcases eq_or_ne y 0 with hy | hy
  · subst hy; have hx : x ≠ 0 := by tauto
    rw [eval_y0]; have : 1 ≤ x ^ 2 := by have := Int.one_le_abs hx; nlinarith [sq_abs x]
    nlinarith
  · rcases eq_or_ne x 0 with hx | hx
    · subst hx; rw [eval_x0]; have : 1 ≤ y ^ 2 := by have := Int.one_le_abs hy; nlinarith [sq_abs y]
      nlinarith
    · have := value_lb_xy hb hac hx hy; linarith

/-- With y ≠ 0 the value is at least c. -/
theorem value_ge_c {f : BQF} (hb : |f.b| ≤ f.a) (hac : f.a ≤ f.c) (ha : 0 < f.a) {x y : ℤ}
    (hy : y ≠ 0) : f.c ≤ eval f x y := by
  rcases eq_or_ne x 0 with hx | hx
  · subst hx; rw [eval_x0]; have : 1 ≤ y ^ 2 := by have := Int.one_le_abs hy; nlinarith [sq_abs y]
    nlinarith
  · have := value_lb_xy hb hac hx hy; linarith

/-! ### Gauss uniqueness (G6) -/

theorem act_a (f : BQF) (p q r s : ℤ) : (act f p q r s).a = eval f p r := by simp [act, eval]
theorem act_c (f : BQF) (p q r s : ℤ) : (act f p q r s).c = eval f q s := by simp [act, eval]

/-- One half of the minimum argument: g ~ f, both canonical ⇒ g.a ≥ f.a and g.c ≥ f.c. -/
theorem canon_half {f g : BQF} (hf : PosDef f) (cf : Canon f) (cg : Canon g)
    {p q r s : ℤ} (hd : p * s - q * r = 1) (hg : g = act f p q r s) :
    f.a ≤ g.a ∧ f.c ≤ g.c := by
  obtain ⟨hbf, hacf, _⟩ := cf
  obtain ⟨hbg, hacg, _⟩ := cg
  have ha := hf.2
  have hpr : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hd; simp at hd
  have hA : f.a ≤ g.a := by rw [hg, act_a]; exact value_ge_a hbf hacf ha hpr
  refine ⟨hA, ?_⟩
  rcases eq_or_ne s 0 with hs | hs
  · -- s = 0 ⇒ q·r = −1 ⇒ r ≠ 0 ⇒ g.a ≥ f.c ⇒ f.a = f.c and g.c = a·q² = f.a
    subst hs
    have hqr : q * r = -1 := by linarith
    have hr : r ≠ 0 := by rintro rfl; simp at hqr
    have hq2 : q ^ 2 = 1 := by
      have : (q * r) ^ 2 = 1 := by rw [hqr]; norm_num
      have hr2 : 1 ≤ r ^ 2 := by have := Int.one_le_abs hr; nlinarith [sq_abs r]
      nlinarith [sq_nonneg q, sq_nonneg r]
    have hgc : g.c = f.a := by rw [hg, act_c, eval_y0, hq2, mul_one]
    have hga_c : f.c ≤ g.a := by rw [hg, act_a]; exact value_ge_c hbf hacf ha hr
    linarith
  · rw [hg, act_c]; exact value_ge_c hbf hacf ha hs

/-- G6: Gauss. Equivalent canonical positive definite forms are equal. -/
theorem canon_unique {f g : BQF} (hf : PosDef f) (cf : Canon f) (cg : Canon g) (he : Equiv f g) :
    f = g := by
  obtain ⟨p, q, r, s, hd, hg⟩ := he
  have hgpd : PosDef g := hg ▸ act_posdef hf hd
  obtain ⟨hp1, hp2⟩ := canon_half hf cf cg hd hg
  have hgf : Equiv g f := Equiv.symm ⟨p, q, r, s, hd, hg⟩
  obtain ⟨p', q', r', s', hd', hf'⟩ := hgf
  obtain ⟨hq1, hq2⟩ := canon_half hgpd cg cf hd' hf'
  have hA : g.a = f.a := le_antisymm hq1 hp1
  have hC : g.c = f.c := le_antisymm hq2 hp2
  -- equal discriminants ⇒ b_g² = b_f²
  have hdisc : disc g = disc f := by rw [hg, disc_act, hd]; ring
  have hb2 : g.b ^ 2 = f.b ^ 2 := by
    simp only [disc] at hdisc; rw [hA, hC] at hdisc; linarith
  have hbm : g.b = f.b ∨ g.b = -f.b := sq_eq_sq_iff_eq_or_eq_neg.mp hb2
  have finish : g.b = f.b → f = g := fun h => BQF.ext hA.symm h.symm hC.symm
  rcases hbm with hbeq | hbneg
  · exact finish hbeq
  · by_cases hb0 : f.b = 0
    · exact finish (by rw [hbneg, hb0, neg_zero])
    · exfalso
      obtain ⟨hbf, hacf, hbdf⟩ := cf
      obtain ⟨hbg, hacg, hbdg⟩ := cg
      have ha := hf.2
      have habs : |g.b| = |f.b| := by rw [hbneg, abs_neg]
      -- boundary cases are excluded by the canonical sign condition
      have hstrict : |f.b| < f.a ∧ f.a < f.c := by
        by_contra hns
        have hbd : |f.b| = f.a ∨ f.a = f.c := by
          rcases lt_or_eq_of_le hbf with h1 | h1
          · rcases lt_or_eq_of_le hacf with h2 | h2
            · exact absurd ⟨h1, h2⟩ hns
            · exact Or.inr h2
          · exact Or.inl h1
        have h1 := hbdf hbd
        have hbdg' : |g.b| = g.a ∨ g.a = g.c := by
          rcases hbd with h | h
          · exact Or.inl (by rw [habs, h, hA])
          · exact Or.inr (by rw [hA, hC]; exact h)
        have h2 := hbdg hbdg'
        rw [hbneg] at h2
        exact hb0 (by linarith)
      obtain ⟨hlt1, hlt2⟩ := hstrict
      -- the minimum a < c is attained only with r = 0, p = ±1
      have hr : r = 0 := by
        by_contra hr
        have := value_ge_c hbf hacf ha (x := p) hr
        rw [← act_a, ← hg, hA] at this; linarith
      subst hr
      have hps : p * s = 1 := by linarith
      have hs : s ≠ 0 := by rintro rfl; simp at hps
      -- the value c at column (q, s) with q ≠ 0 would exceed c
      have hq : q = 0 := by
        by_contra hq
        have := value_lb_xy hbf hacf hq hs
        rw [← act_c, ← hg, hC] at this; linarith
      subst hq
      have : g.b = f.b * (p * s) := by rw [hg]; simp only [act]; ring
      rw [hps, mul_one] at this
      exact hb0 (by linarith)

/-- G7: any canonical form equivalent to a positive definite F equals reduceFull F. -/
theorem eq_reduceFull {F O : BQF} (hF : PosDef F) (hO : Canon O) (hE : Equiv F O) :
    O = reduceFull F := by
  have hR := reduceFull_equiv F
  have hRpd : PosDef (reduceFull F) := by
    obtain ⟨p, q, r, s, hd, h⟩ := hR; rw [h]; exact act_posdef hF hd
  exact (canon_unique hRpd (reduceFull_canon hF) hO (hR.symm.trans hE)).symm

end TSR.Forms
