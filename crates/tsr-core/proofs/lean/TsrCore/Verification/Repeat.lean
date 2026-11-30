/-
  The Rust array initialiser `[v; N]` (hax model `core.array.repeat`) for `u64`: it never panics and
  yields N copies of v. Proved from the hax model itself (seq_create + array_from_fn + the repeat
  closure that removes one element of the seeded sequence per call), by induction on the index.
-/
module
public import TsrCore.Extraction
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error

namespace tsr_core

/-- `f <$> ok x = ok (f x)` in RustM (an interaction tree, so this is a lawful-monad fact, not defeq). -/
theorem map_ok' {α β : Type} (f : α → β) (x : α) : f <$> (ok x : RustM α) = ok (f x) :=
  map_pure f x

/-- `do`-notation bind on `ok` (the `Bind.bind` of the `Monad RustM` instance). -/
theorem bind_ok' {α β : Type} (x : α) (f : α → RustM β) : ((ok x : RustM α) >>= f) = f x :=
  pure_bind x f

theorem mapM_clone_u64 (l : List Std.U64) :
    l.mapM (core.clone.Clone.clone core.U64.Insts.CoreCloneClone) = ok l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.mapM_cons, ih]
    simp only [core.U64.Insts.CoreCloneClone, core.U64.Insts.CoreCloneClone.clone, bind_ok, bind_ok']
    rfl

/-- Removing the head of a sequence of copies of `v`, as the repeat closure does. -/
theorem repeat_go (v : Std.U64) (n : Nat) :
    ∀ (m : Nat) (c : rust_primitives.sequence.Seq Std.U64), c.val = List.replicate m v → n ≤ m →
    ∃ c' : core.array.repeat.closure Std.U64 20#usize, rust_primitives.slice.array_from_fn_go
        (core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT (N := 20#usize)
          core.U64.Insts.CoreCloneClone) c n = ok (List.replicate n v, c') ∧
      c'.val = List.replicate (m - n) v := by
  induction n with
  | zero => intro m c hc _; exact ⟨c, rfl, by simpa using hc⟩
  | succ n ih =>
    intro m c hc hn
    obtain ⟨c', hgo, hc'⟩ := ih m c hc (by omega)
    have hlen : 0 < c'.val.length := by rw [hc']; simp; omega
    refine ⟨Slice.from (c'.val.take 0 ++ c'.val.drop (0 + 1)) (by
      have := c'.property; simp only [List.length_append, List.length_take, List.length_drop]; omega), ?_, ?_⟩
    · rw [rust_primitives.slice.array_from_fn_go]
      simp only [hgo, bind_ok, core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT,
        core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut,
        rust_primitives.sequence.seq_remove]
      have h0 : (0#usize : Std.Usize).val < c'.val.length := by simpa using hlen
      simp only [h0, _root_.dite_true, bind_ok, bind_ok']
      have hget : (c'.val).get ⟨(0#usize : Std.Usize).val, h0⟩ = v := by
        simp only [List.get_eq_getElem]; simp [hc']
      simp only [hget, List.replicate_succ']
      exact bind_ok _ _
    · rw [Slice.from_val, hc']
      simp only [List.take_zero, List.nil_append, List.drop_replicate]
      congr 1

/-- `[v; 20]` for `u64`: never panics, all twenty limbs equal `v`. -/
theorem repeat20_spec (v : Std.U64) :
    ∃ a : Array Std.U64 20#usize,
      core.array.repeat 20#usize core.U64.Insts.CoreCloneClone v = ok a ∧ a.val = List.replicate 20 v := by
  unfold core.array.repeat
  have hseed : rust_primitives.sequence.seq_create core.U64.Insts.CoreCloneClone v 20#usize
      = (ok (Slice.from (List.replicate 19 v ++ [v]) (by simp; scalar_tac)) :
          RustM (rust_primitives.sequence.Seq Std.U64)) := by
    unfold rust_primitives.sequence.seq_create
    simp only [show (20#usize : Std.Usize).val = 20 from rfl]
    rw [if_neg (by decide), mapM_clone_u64, RustM.match.ok]
    simp only
    rw [dif_pos (by simp; scalar_tac)]
  rw [hseed]
  obtain ⟨c', hgo, -⟩ := repeat_go v 20 20 (Slice.from (List.replicate 19 v ++ [v]) (by simp; scalar_tac))
    (by rw [Slice.from_val, ← List.replicate_succ']) (le_refl _)
  have hl : (List.replicate 20 v).length = (20#usize : Std.Usize).val := by simp
  refine ⟨Array.from (List.replicate 20 v) hl, (bind_ok _ _).trans ?_, by simp [Array.from_val]⟩
  unfold rust_primitives.slice.array_from_fn
  have hgo' : rust_primitives.slice.array_from_fn_go
      (core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT 20#usize core.U64.Insts.CoreCloneClone)
      (Slice.from (List.replicate 19 v ++ [v]) (by simp; scalar_tac)) (20#usize : Std.Usize).val
      = ok (List.replicate 20 v, c') := hgo
  simp only [hgo']
  refine (bind_ok _ _).trans ?_
  exact dif_pos hl

end tsr_core
