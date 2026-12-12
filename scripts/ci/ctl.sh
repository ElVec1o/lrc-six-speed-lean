#!/bin/bash
# Negative controls on the real pipeline (final job; all oleans present).  Each control must FAIL to compile for the
# stated reason; a control that compiles is a CI failure.  Rep 0 is the smallest rep (no child chunks).
#   C1  header mutation: R00000H with h1 = [1,1,2,0,0,0]  -> `top` (decide +kernel) must be false      [tested locally 2026-12-12]
#   C2  slice mutation: R00000W000 with row list [1,2] instead of [1,2,3] compiles alone, but the unmodified
#       R00000A (which states rowYs 0 3 = [1,2,3] by rfl) must then fail                                    [NOT YET RUN: needs a second build]
#   C3  the Controls6 module (non-vacuity of Checked6, lemma-level) must compile with the standard axioms.
# usage: ctl.sh   -> out/ctl/ctl.log, exit 1 on any failure
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"; . scripts/ci/lib.sh
C=out/ctl; mkdir -p $C/src/LRSpectrumFull/Sext6/Gen6/Shards $C/lib $C/lib2 $C/logs; : > $C/ctl.log
G=LRSpectrumFull/Sext6/Gen6/Shards; cd lean
LP="$PWD/.lake/build/lib/lean:$(lake env printenv LEAN_PATH 2>/dev/null || true)"; LEAN="$(elan which lean)"
expect_fail() { # NAME LEANPATH OUTDIR SRCROOT REL PATTERN
  local name=$1 lp=$2 od=$3 sr=$4 rel=$5 pat=$6
  mkdir -p "$ROOT/$od/${rel%/*}"
  if LEAN_PATH="$lp" "$LEAN" -R "$sr" -o "$ROOT/$od/$rel.olean" "$sr/$rel.lean" < /dev/null > "$ROOT/$C/logs/$name.log" 2>&1; then
    echo "CONTROL $name: COMPILED (must fail)" | tee -a "$ROOT/$C/ctl.log"; exit 1; fi
  grep -q "$pat" "$ROOT/$C/logs/$name.log" || { echo "CONTROL $name: failed for another reason"; cat "$ROOT/$C/logs/$name.log"; exit 1; }
  echo "CONTROL $name: rejected as expected ($pat)" | tee -a "$ROOT/$C/ctl.log"
}
# C1
sed 's/h1 := \[1, 1, 1, 0, 0, 0\]/h1 := [1, 1, 2, 0, 0, 0]/' $G/R00000H.lean > "$ROOT/$C/src/$G/R00000H.lean"
grep -q 'h1 := \[1, 1, 2, 0, 0, 0\]' "$ROOT/$C/src/$G/R00000H.lean"
expect_fail C1 "$LP" "$C/lib" "$ROOT/$C/src" "$G/R00000H" "proved that the proposition"
# C2: mutated W compiles; A against it must fail
sed 's/(\[1, 2, 3\] : List Int)/([1, 2] : List Int)/' $G/R00000W000.lean > "$ROOT/$C/src/$G/R00000W000.lean"
grep -q '(\[1, 2\] : List Int)' "$ROOT/$C/src/$G/R00000W000.lean"
mkdir -p "$ROOT/$C/lib/$G"
LEAN_PATH="$LP" "$LEAN" -R "$ROOT/$C/src" -o "$ROOT/$C/lib/$G/R00000W000.olean" "$ROOT/$C/src/$G/R00000W000.lean" > "$ROOT/$C/logs/C2w.log" 2>&1 \
  || { echo "C2: mutated W should compile alone"; cat "$ROOT/$C/logs/C2w.log"; exit 1; }
cp "$G/R00000A.lean" "$ROOT/$C/src/$G/R00000A.lean"
expect_fail C2 "$ROOT/$C/lib:$LP" "$C/lib2" "$ROOT/$C/src" "$G/R00000A" "error"
# C3
compile_module LRSpectrumFull.Sext6.Gen6.Controls6 "$LEAN" "$LP" "$ROOT/$C/logs" "$ROOT/$C/time.txt" 2>&1 | tee -a "$ROOT/$C/ctl.log" || true
grep -q "depends on axioms" "$ROOT/$C/logs/LRSpectrumFull.Sext6.Gen6.Controls6.log"
! grep -q "sorryAx" "$ROOT/$C/logs/LRSpectrumFull.Sext6.Gen6.Controls6.log"
echo "CONTROLS PASS" | tee -a "$ROOT/$C/ctl.log"
