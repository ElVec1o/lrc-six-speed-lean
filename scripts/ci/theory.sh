#!/bin/bash
# Theory job: the ~130 Mathlib-dependent modules (Gen5/Gen6 lane A/B soundness, Stage I, L5, Delta2, ...), sequentially, one
# `lean` process.  Needs the base oleans (core modules) and the prebuilt Mathlib.   Peak memory is NOT measured for these
# modules in the local run (they were built through lake) [CHECK in the pilot].
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
scripts/ci/build_list.sh out/plan/theory.txt theory mathlib
