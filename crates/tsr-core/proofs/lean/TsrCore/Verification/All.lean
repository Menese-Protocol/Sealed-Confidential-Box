/-
  Root of the proofs about the extracted production code `crates/tsr-core`:
    Quot     Q1-Q2  quot: exact ⌊x/y⌋, no panic, all 128-bit inputs
    Repeat   [v; 20] for u64: never panics, 20 copies of v
    LinAdd   L1-L2  lin_add_n: p·X + q·Y exactly; carry assertions provably true
    LinSub   S0-S2  lin_sub_n: p·X − q·Y exactly; assertion c1 = c2 + borrow provably true
    Lehmer   LM     lehmer_matrix2: never panics on any input; unimodular alternating-sign matrix,
                    entries < 2^62, ≤ 127 steps, maps (x, y) to non-negative remainders
-/
module
public import TsrCore.Verification.Quot
public import TsrCore.Verification.Repeat
public import TsrCore.Verification.LinAdd
public import TsrCore.Verification.LinSub
public import TsrCore.Verification.Lehmer
