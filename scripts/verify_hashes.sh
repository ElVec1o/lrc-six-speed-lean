#!/bin/bash
# Check every Lean source against the committed hashes: the 672 Lean files in git and (after unpacking the bundle) the
# 14,925 shard sources.  usage: scripts/verify_hashes.sh [git|bundle|all]
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT/lean"
SHA="shasum -a 256 -c"; command -v sha256sum >/dev/null && SHA="sha256sum -c"
M=${1:-all}
[ "$M" = bundle ] || $SHA ../data/git_files.sha256 --quiet
[ "$M" = git ] || $SHA ../data/bundle.sha256 --quiet
! grep -lE '^module( |$)' $(sed 's#\.#/#g; s#$#.lean#' ../data/modules_in_git.txt) \
  || { echo "a closure file is in module form: final.sh's axiom step must then use a module file (N6 lesson)"; exit 1; }
echo "hashes OK"
