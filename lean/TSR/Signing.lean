/-
  TSR — signing with re-randomized presignatures, and adaptive soundness of optimistic unseal.

  Model: scalars in a field `F` (ZMod q in practice), points in an `F`-module `G` with a fixed
  non-zero base `g`. A point `R = k • g` is identified with its discrete log `k` where the
  statement is about distributions (fiber counts over `F`).

  What is proved here (used by docs/SIGNING-AND-UNSEAL-PROOFS.md):
    S1 bound_share_check        the coordinator's share check s_i•g = K'_i + c•X_i is exactly
                                s_i = (k_i + δ) + c·x_i (complete and sound, g ≠ 0)
    S2 rerand_fiber_card        for every presignature R0 and every adversarial offset u fixed
                                before the beacon, each R' arises from exactly one δ (so a uniform
                                δ makes R' uniform, whatever the adversary chose)
    S3 presig_sim_bijective     (a, b) ↦ (a + b·x, −b) is a bijection F×F → F×F: the simulator's
                                presignature R0 = a•g + b•X and programmed challenge c = −b have
                                exactly the joint distribution of the real game (k, c uniform,
                                independent)
    S4 presig_sim_response      the simulator's response a + δ (computed WITHOUT x) equals the real
                                response k + δ + c·x
    S5 presig_sim_verifies      ... and passes the verification equation
    S6 presig_reuse_reveals_key two sessions on one presignature with different challenges reveal x
                                (why a presignature is bound once)
    S7 ros_combination          the linear identity behind the BLLOR attack: per-session choice
                                between two challenges becomes a free choice of a subset sum
    S8 optimistic_accept_sound  any value accepted by the one-equation check yields shares of x,
                                for EVERY way of producing it (partials chosen adaptively after
                                seeing the honest ones included)
-/
import Mathlib
import TSR.Unseal

open Polynomial

namespace TSR.Signing

variable {F : Type*} [Field F]
variable {G : Type*} [AddCommGroup G] [Module F G]

/-- S1: the coordinator's per-share check against the re-randomized nonce commitment
`K'_i = (k_i + δ)•g` and the verification share `X_i = x_i•g` accepts exactly the correct share. -/
theorem bound_share_check {g : G} (hg : g ≠ 0) (k δ c x s : F) :
    s • g = (k + δ) • g + c • (x • g) ↔ s = k + δ + c * x := by
  constructor
  · intro h
    have h2 : s • g = (k + δ + c * x) • g := by rw [h, add_smul (k + δ), mul_smul]
    exact smul_left_injective F hg h2
  · intro h; rw [h, add_smul (k + δ), mul_smul]

/-- S2: whatever presignature `r0` and whatever offset `u` (e.g. a co-signer's nonce, fixed before
the beacon) the adversary has, each final nonce `r` comes from exactly one rerandomizer `δ`. -/
theorem rerand_fiber_card [Fintype F] [DecidableEq F] (r0 u r : F) :
    (Finset.univ.filter (fun δ : F => r0 + u + δ = r)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨r - (r0 + u), ?_⟩
  ext δ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor <;> intro h <;> linear_combination h

/-- The simulator's map from its private coins `(a, b)` to (presignature discrete log, challenge). -/
def simMap (x : F) (p : F × F) : F × F := (p.1 + p.2 * x, -p.2)

/-- S3: `simMap x` is a bijection, so a uniform `(a, b)` gives a uniform, independent `(k, c)`:
the simulated presignature and programmed challenge are distributed exactly as in the real game. -/
theorem presig_sim_bijective (x : F) : Function.Bijective (simMap x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun q => (q.1 + q.2 * x, -q.2), ?_, ?_⟩
  · intro p; simp only [simMap]; ext <;> simp
  · intro q; simp only [simMap]; ext <;> simp

/-- S4: the simulator answers with `a + δ`, which it knows without `x`; it equals the real
response `k + δ + c·x` for the presignature `k = a + b·x` and the programmed challenge `c = −b`. -/
theorem presig_sim_response (a b x δ : F) :
    a + δ = (a + b * x) + δ + (-b) * x := by ring

/-- S5: the simulated response verifies against `R' = R0 + δ•g` and `X = x•g`. -/
theorem presig_sim_verifies (g : G) (a b x δ : F) :
    (a + δ) • g = ((a + b * x) • g + δ • g) + (-b) • (x • g) := by
  rw [← add_smul, smul_smul, ← add_smul]
  congr 1; ring

/-- S6: one presignature used in two sessions (re-randomizers `δ, δ'`, challenges `c ≠ c'`)
reveals the key. This is why `bind` consumes the presignature and the canister records R0. -/
theorem presig_reuse_reveals_key (k δ δ' c c' x s s' : F) (hc : c ≠ c')
    (h1 : s = k + δ + c * x) (h2 : s' = k + δ' + c' * x) :
    x = (s - s' - δ + δ') / (c - c') := by
  have hne : c - c' ≠ 0 := sub_ne_zero.mpr hc
  rw [eq_div_iff hne, h1, h2]; ring

/-- S7: the identity the BLLOR attack exploits. If in each session the adversary may choose one of
two challenges `c0 i, c1 i` (it picks the message after seeing the nonce), then with weights
`ρ i = w i / (c1 i − c0 i)` the combined challenge is a base value plus a FREE subset sum of the
`w i` (powers of two in the attack): any target is reachable. Binding the nonce to the message
before the beacon leaves one challenge per session, so this freedom does not exist. -/
theorem ros_combination {ι : Type*} (s : Finset ι) (c0 c1 ρ w : ι → F) (b : ι → Bool)
    (hρ : ∀ i ∈ s, ρ i * (c1 i - c0 i) = w i) :
    (∑ i ∈ s, ρ i * (if b i then c1 i else c0 i)) =
      (∑ i ∈ s, ρ i * c0 i) + ∑ i ∈ s, (if b i then w i else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  cases b i
  · simp
  · simp only [ite_true]; rw [← hρ i hi]; ring

/-- S8: adaptive soundness of the optimistic unseal. `combine` is ANY function from the published
partials (of any type `P`) to a candidate value; `partials` may be chosen by the adversary as any
function of the honest ones. If the candidate passes `v•g − M = X`, the derived shares
`v − pm(α i)` reconstruct `x`. No hypothesis is made on how the partials were produced. -/
theorem optimistic_accept_sound {g : G} (hg : g ≠ 0) {P : Type*} (combine : P → F) (partials : P)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → F) (hα : Set.InjOn α s)
    (pm : F[X]) (x : F) (hdeg : pm.degree < s.card) (hcard : 0 < s.card)
    (hcheck : (combine partials) • g - (pm.eval 0) • g = x • g) :
    (Lagrange.interpolate s α (fun i => combine partials - pm.eval (α i))).eval 0 = x :=
  TSR.unseal_check_then_shares hg s α hα pm x (combine partials) hdeg hcard hcheck

end TSR.Signing
