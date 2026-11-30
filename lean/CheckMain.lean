import TSR.CertCheck
open TSR.CertCheck

/-- Reads certificate lines from stdin ("DUP …" / "COM …"), decides `Valid` for each with the exact
    definitions that the soundness theorems DupCert.sound / ComCert.sound are about. -/
def ints (l : String) : List ℤ :=
  ((l.replace "\n" "").replace "\r" "").splitOn " " |>.filter (· ≠ "") |>.filterMap String.toInt?

def checkLine (l : String) : Option Bool :=
  if l.startsWith "DUP" then
    match ints l with
    | [a, b, c, d1, A, B, u, y, C, k, z, v, d, v2, v3, e, g, g0, ra, rb, rc] =>
        some (decide (DupCert.Valid ⟨a, b, c, d1, A, B, u, y, C, k, z, v, d, v2, v3, e, g, g0, ra, rb, rc⟩))
    | _ => some false
  else if l.startsWith "COM" then
    match ints l with
    | [a1, b1, c1, a2, b2, c2, d1, v1, v2, sd, dd, n, y1, t, x2, Y, k, r, z, pv, pd, pv2, pv3, bq, e, f, g,
       cF, ra, rb, rc] =>
        some (decide (ComCert.Valid ⟨a1, b1, c1, a2, b2, c2, d1, v1, v2, sd, dd, n, y1, t, x2, Y, k, r, z,
                                     pv, pd, pv2, pv3, bq, e, f, g, cF, ra, rb, rc⟩))
    | _ => some false
  else none

partial def loop (h : IO.FS.Stream) (ok bad : Nat) : IO (Nat × Nat) := do
  let l ← h.getLine
  if l.isEmpty then return (ok, bad)
  match checkLine l with
  | some true => loop h (ok + 1) bad
  | some false => loop h ok (bad + 1)
  | none => loop h ok bad

def main : IO UInt32 := do
  let (ok, bad) ← loop (← IO.getStdin) 0 0
  IO.println s!"certificates VALID: {ok}   INVALID: {bad}"
  return (if bad = 0 && ok > 0 then 0 else 1)
