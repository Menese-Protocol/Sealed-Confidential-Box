/-
  Proofs about the EXTRACTED production code (Charon + Aeneas translation of crates/tsr-core).

  Q1  quot_loop_spec   the subtraction loop of `quot` terminates, never overflows, and returns q + r / y
  Q2  quot_spec        `quot x y` (y > 0) returns exactly ⌊x / y⌋, with no panic (no overflow / underflow /
                       division by zero) on ANY 128-bit input
-/
module
public import TsrCore.Extraction
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

namespace tsr_core

theorem quot_loop_spec (y r q : Std.U128) (hy : 0 < y.val)
    (hfit : q.val + r.val / y.val ≤ Std.U128.max) :
    quot_loop y r q ⦃ res => res.val = q.val + r.val / y.val ⦄ := by
  unfold quot_loop
  apply loop.spec_decr_nat (fun (p : Std.U128 × Std.U128) => p.1.val)
    (fun p => p.2.val + p.1.val / y.val = q.val + r.val / y.val ∧ p.2.val + p.1.val / y.val ≤ Std.U128.max)
  · rintro ⟨r1, q1⟩ ⟨hinv, hle⟩
    simp only at hinv hle ⊢
    unfold quot_loop.body
    split
    · rename_i hge
      have hge' : y.val ≤ r1.val := by scalar_tac
      have hdiv : r1.val / y.val = (r1.val - y.val) / y.val + 1 := by
        rw [Nat.div_eq_sub_div hy hge']
      progress as ⟨r2, hr2⟩
      progress as ⟨q2, hq2⟩
      have hr2' : r2.val = r1.val - y.val := by scalar_tac
      have hq2' : q2.val = q1.val + 1 := by scalar_tac
      rw [hr2']
      generalize hk : (r1.val - y.val) / y.val = k at *
      generalize hj : r1.val / y.val = j at *
      generalize hj0 : r.val / y.val = j0 at *
      refine ⟨by omega, by omega, by omega⟩
    · rename_i hlt
      have hlt' : r1.val < y.val := by scalar_tac
      have h0 : r1.val / y.val = 0 := Nat.div_eq_of_lt hlt'
      simp [WP.spec_ok]
      generalize hj0 : r.val / y.val = j0 at *
      rw [h0] at hinv
      omega
  · exact ⟨rfl, hfit⟩

theorem quot_spec (x y : Std.U128) (hy : 0 < y.val) :
    quot x y ⦃ res => res.val = x.val / y.val ⦄ := by
  unfold quot
  progress as ⟨i, hi⟩
  split
  · rename_i hlt
    have hsmall : x.val / y.val < 8 := by
      have h3 : x.val / 8 < y.val := by
        have : i.val = x.val >>> 3 := by simpa using hi
        rw [Nat.shiftRight_eq_div_pow] at this
        scalar_tac
      apply Nat.div_lt_of_lt_mul
      omega
    have := quot_loop_spec y x 0#u128 hy (by simp; scalar_tac)
    simpa using this
  · progress as ⟨d, hd⟩
    simpa using hd

end tsr_core
