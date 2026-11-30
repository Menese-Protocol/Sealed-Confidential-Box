import TSR.Forms
open TSR.Forms

/-- Reads lines "a1 b1 c1 a2 b2 c2" and prints, per line, Lean's reference
    compose(f1, f2) and compose(f1, f1) as "A B C A2 B2 C2". -/
def parseLine (l : String) : Option (BQF × BQF) :=
  match (l.splitOn " ").filter (· ≠ "") |>.map String.toInt? with
  | [some a1, some b1, some c1, some a2, some b2, some c2] => some (⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩)
  | _ => none

partial def loop (h : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  match parseLine ((l.replace "\n" "").replace "\r" "") with
  | some (f, g) =>
      let p := compose f g
      let q := compose f f
      out.putStrLn s!"{p.a} {p.b} {p.c} {q.a} {q.b} {q.c}"
  | none => pure ()
  loop h out

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
