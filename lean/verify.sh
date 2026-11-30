#!/usr/bin/env bash
# One-command verification of the TSR Lean development + the Rust<->Lean differential test.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p ../runs
echo "== 1. build (Lean $(cat lean-toolchain), Mathlib pinned in lake-manifest.json)"
lake build TSR tsr_ref 2>&1 | grep -E "error|Build completed"
echo "== 2. no sorry / admit / axiom declarations in the development"
if grep -nE "\bsorry\b|\badmit\b|^axiom " TSR/*.lean; then echo "FOUND - FAIL"; exit 1; else echo "none"; fi
echo "== 3. axioms used by every theorem (expected: subset of propext, Classical.choice, Quot.sound)"
python3 - > $T/tsr_axioms.lean <<'PY'
import glob, re
print("import TSR")
for f in sorted(glob.glob("TSR/*.lean")):
    stack = []
    for line in open(f):
        m = re.match(r"^namespace\s+(\S+)", line)
        if m: stack.append(m.group(1)); continue
        m = re.match(r"^end\s+(\S+)", line)
        if m and stack and stack[-1] == m.group(1): stack.pop(); continue
        m = re.match(r"^theorem\s+([A-Za-z0-9_'.]+)", line)
        if m: print("#print axioms " + ".".join(stack + [m.group(1)]))
PY
lake env lean $T/tsr_axioms.lean 2>&1 | grep -E "depends on axioms|does not depend on any axioms" | tee $T/tsr_axioms.out
# every declared theorem must be reported (an unresolved name would otherwise vanish silently)
if [ "$(grep -c '^#print axioms' $T/tsr_axioms.lean)" != "$(wc -l < $T/tsr_axioms.out)" ]; then echo "THEOREM COUNT MISMATCH - FAIL"; exit 1; fi
if grep -v "does not depend on any axioms" $T/tsr_axioms.out | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$" | grep -q .; then echo "NON-STANDARD AXIOM - FAIL"; exit 1; fi
echo "$(wc -l < $T/tsr_axioms.out) theorems, all on standard axioms only"
echo "== 4. Rust <-> Lean differential test (fast NUCOMP/NUDUPL vs Lean reference compose + proven reduction)"
R=../runs
# always test the CURRENT production code: rebuild the vector/certificate emitters from source first
(cd ../crates/tsr-cl && cargo build --release -q --example dump_vectors --example emit_certs)
if [ -x ../crates/tsr-cl/target/release/examples/dump_vectors ]; then ../crates/tsr-cl/target/release/examples/dump_vectors "${1:-2000}"; fi
./.lake/build/bin/tsr_ref < $R/vec_in.txt > $R/vec_lean.txt
if cmp -s $R/vec_lean.txt $R/vec_rust.txt; then echo "IDENTICAL on $(wc -l < $R/vec_in.txt) pairs (composition + squaring)"; else echo "MISMATCH - FAIL"; exit 1; fi
echo "== 5. translation validation: per-operation certificates from the production Rust code, checked by tsr_check"
lake build tsr_check 2>&1 | grep -E "error" || true
if [ -x ../crates/tsr-cl/target/release/examples/emit_certs ]; then ../crates/tsr-cl/target/release/examples/emit_certs; fi
./.lake/build/bin/tsr_check < $R/certs_random.txt
./.lake/build/bin/tsr_check < $R/certs_pow.txt
if ./.lake/build/bin/tsr_check < $R/certs_tampered.txt >/dev/null; then echo "TAMPERED CERTIFICATES ACCEPTED - FAIL"; exit 1; else echo "tampered certificates: all REJECTED (as required)"; fi
echo "== 6. proofs about the EXTRACTED production code (crates/tsr-core -> Charon/hax -> Lean, Aeneas backend)"
X=../crates/tsr-core/proofs/lean
cp $X/TsrCore/Extraction/Funs.lean $T/tsr_funs_committed.lean
(cd ../crates/tsr-core && cargo hax into lean >/dev/null 2>&1)
if cmp -s $X/TsrCore/Extraction/Funs.lean $T/tsr_funs_committed.lean; then echo "extraction is fresh: Lean model == current Rust source"; else echo "STALE EXTRACTION - FAIL"; exit 1; fi
(cd $X && lake build 2>&1 | grep -E "^error|Build completed")
if grep -nE "\bsorry\b|\badmit\b|^axiom " $X/TsrCore/Verification/*.lean; then echo "FOUND - FAIL"; exit 1; fi
# hax writes Assumptions/{Funs,Types}External.lean for any Rust items it cannot translate; they must declare nothing
if grep -nE "^\s*(@\[[^]]*\]\s*)?(axiom|opaque|def|abbrev|theorem|instance|structure|inductive|class|noncomputable)\b" $X/TsrCore/Assumptions/*.lean; then echo "UNPROVEN ASSUMPTIONS PRESENT - FAIL"; exit 1; else echo "Assumptions/: no declarations (nothing assumed about the Rust code)"; fi
python3 - > $T/tsr_core_axioms.lean <<'PY'
import glob, re
print("import TsrCore.Verification.All")
for f in sorted(glob.glob("../crates/tsr-core/proofs/lean/TsrCore/Verification/*.lean")):
    for line in open(f):
        m = re.match(r"^(?:@\[[^\]]*\]\s*)?theorem\s+([A-Za-z0-9_'.]+)", line)
        if m: print("#print axioms tsr_core." + m.group(1))
PY
(cd $X && lake env lean $T/tsr_core_axioms.lean 2>&1) | grep -E "depends on axioms|does not depend on any axioms" | tee $T/tsr_core_axioms.out
if [ "$(grep -c '^#print axioms' $T/tsr_core_axioms.lean)" != "$(wc -l < $T/tsr_core_axioms.out)" ]; then echo "THEOREM COUNT MISMATCH - FAIL"; exit 1; fi
if grep -v "does not depend on any axioms" $T/tsr_core_axioms.out | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$" | grep -q .; then echo "NON-STANDARD AXIOM - FAIL"; exit 1; fi
echo "$(wc -l < $T/tsr_core_axioms.out) theorems about extracted production code, all on standard axioms only"
echo "ALL VERIFICATION STEPS PASSED"
