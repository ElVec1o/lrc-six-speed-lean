#!/bin/bash
# Compile a module list sequentially with `lean -o` (base core; theory; assembly).  Ledger as in job.sh.
# usage: build_list.sh LIST NAME [mathlib]     mathlib: LEAN_PATH also gets lake's (Mathlib oleans); else our dir only
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"; . scripts/ci/lib.sh
LIST=$1; NAME=$2; MODE=${3:-core}
mkdir -p out/logs; LEDGER=$ROOT/out/ledger-$NAME.tsv; : > "$LEDGER"; : > out/built-$NAME.txt
cat data/bundle.sha256 data/git_files.sha256 | awk '{print $2 "\t" $1}' > out/srcsha.tsv
cd lean; OUT=.lake/build/lib/lean
if [ "$MODE" = mathlib ]; then LP="$PWD/$OUT:$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"; else LP="$PWD/$OUT"; LEAN="$(elan which lean)"; fi
n=0; total=$(wc -l < "$ROOT/$LIST" | tr -d ' ')
while read -r M; do
  n=$((n+1)); rel=${M//.//}
  want=$(awk -F'\t' -v p="$rel.lean" '$1==p{print $2}' "$ROOT/out/srcsha.tsv"); [ -n "$want" ] || { echo "no pinned hash for $M"; exit 1; }
  [ "$(sha "$rel.lean")" = "$want" ] || { echo "SOURCE HASH MISMATCH $M"; exit 1; }
  compile_module "$M" "$LEAN" "$LP" "$ROOT/out/logs" "$ROOT/out/time.txt"
  read -r secs kb < "$ROOT/out/time.txt"
  echo "[$n/$total] $M ok wall=${secs}s peak=$((kb/1024))MB"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$M" "$want" "$(sha "$OUT/$rel.olean")" "$secs" "$kb" "$NAME" \
    "${GITHUB_RUN_ID:-local}" "${GITHUB_RUN_ATTEMPT:-0}" >> "$LEDGER"
  echo "lean/$OUT/$rel.olean" >> "$ROOT/out/built-$NAME.txt"
  if [ "$NAME" = final ]; then cp "$ROOT/out/logs/$M.log" "$ROOT/out/logs/keep-$M.log"; fi
done < "$ROOT/$LIST"
cd "$ROOT"; tar -cf - -T out/built-$NAME.txt | zstd -3 -T0 -o out/oleans-$NAME.tar.zst
echo "BUILD PASS $NAME ($n modules)"
