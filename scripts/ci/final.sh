#!/bin/bash
# Final job.  All oleans of base, theory, s1, s2 are unpacked under lean/.lake/build/lib/lean (Mathlib from the cache).
#  1. ledger audit: every unit module (plan s1/s2 + base heavy-H) has exactly one ledger line from THIS run; its source hash is the
#     pinned one (data/bundle.sha256) and the olean on disk is the one the chunk job hashed; no unit olean is missing or extra
#  2. every source on disk equals its committed hash (git files and bundle); no closure file is in module form
#  3. compile the assembly modules (TopData.All, G00..G13, Checked, Main) and Controls6 context; negative controls
#  4. #print axioms in a separate non-module file: exactly [propext, Classical.choice, Quot.sound]
# NOTE (N6 lesson): the N6 data modules were `module` files whose private oleans were deleted, so the axiom file had to be a
# `module`. Here no closure file is a module (checked in step 2), every olean is complete, and a plain importer is correct.
# usage: final.sh
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
cat out/in/ledger-*.tsv > out/ledger-all.tsv
python3 -I - "$ROOT" <<'PY'
import hashlib, os, sys, glob
root = sys.argv[1]
def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()
pinned = {}
for fn in ("data/bundle.sha256", "data/git_files.sha256"):
    for l in open(os.path.join(root, fn)):
        h, p = l.split(None, 1); pinned[p.strip()] = h
want = set(open(os.path.join(root, "out/plan/base.txt")).read().split())
for fn in glob.glob(os.path.join(root, "out/plan/s[12]/job*.tsv")):
    for l in open(fn): want.add(l.split("\t")[1].strip())
want |= set(open(os.path.join(root, "out/plan/theory.txt")).read().split())
got = {}; run = os.environ.get("GITHUB_RUN_ID")
for l in open(os.path.join(root, "out/ledger-all.tsv")):
    f = l.rstrip("\n").split("\t"); assert len(f) == 8, "bad ledger line %r" % l
    m = f[0]; assert m not in got, "duplicate ledger line %s" % m; got[m] = f
    assert run is None or f[6] == run, "ledger line from another run: %s" % m
    rel = m.replace(".", "/")
    assert pinned[rel + ".lean"] == f[1], "pinned hash differs from ledger: %s" % m
    assert sha(os.path.join(root, "lean", rel + ".lean")) == f[1], "source changed after the check: %s" % m
    assert sha(os.path.join(root, "lean/.lake/build/lib/lean", rel + ".olean")) == f[2], "olean differs from the checked one: %s" % m
miss = want - set(got); extra = set(got) - want
assert not miss and not extra, "missing %d (e.g. %s), extra %d (e.g. %s)" % (len(miss), sorted(miss)[:3], len(extra), sorted(extra)[:3])
print("ledger: all %d modules (units, core, theory) built once in this run; sources and oleans match their ledger hashes" % len(want))
mx = max(int(f[4]) for f in got.values()) // 1024
print("largest single-module peak RSS in this run: %d MB" % mx)
PY
scripts/verify_hashes.sh all
scripts/ci/build_list.sh out/plan/asm.txt final mathlib
scripts/ci/ctl.sh
cat > out/Axioms.lean <<'LEAN'
import LRSpectrumFull.Sext6.Gen6.Main
import LRSpectrumFull.Sext6.Gen6.Cor62.Cor62Final
#check @thm_1_10_uncond
#check @cor_6_2_odd_den
#print axioms thm_1_10_uncond
#print axioms gen6_final_uncond
#print axioms Gen6.checked6
#print axioms cor_6_2_odd_den
LEAN
cd lean
LEAN_PATH="$PWD/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)" "$(lake env which lean)" ../out/Axioms.lean | tee ../out/axioms.txt
for t in thm_1_10_uncond gen6_final_uncond Gen6.checked6 cor_6_2_odd_den; do
  grep -q "'$t' depends on axioms: \[propext, Classical.choice, Quot.sound\]" ../out/axioms.txt
done
! grep -qi "sorry" ../out/axioms.txt
echo "FINAL PASS: Theorem 1.10 (six speeds) and its corollary cor_6_2_odd_den (Conjecture 6.2: odd denominators) with standard axioms only"
