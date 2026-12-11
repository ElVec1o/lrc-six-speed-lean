#!/bin/bash
# Stage-2 job K: download the stage-1 artifacts it depends on (names from out/plan/plan.json) and unpack their oleans.
# usage: get_needs.sh K
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
for n in $(python3 -I -c "import json,sys; p=json.load(open('out/plan/plan.json'))['s2'][$1]; print(' '.join(str(x) for x in p['needs_jobs']))"); do
  gh run download "$GITHUB_RUN_ID" -n "oleans-s1-$n" -D "out/in/s1-$n"
  zstd -dc out/in/s1-$n/oleans-s1-$n.tar.zst | tar -xf -
  rm -rf "out/in/s1-$n"
done
