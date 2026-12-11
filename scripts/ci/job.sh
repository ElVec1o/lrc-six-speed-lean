#!/bin/bash
# One chunk job (stage s1 or s2): LANES lean processes in parallel; each lane compiles its modules in list order with
# `lean -o`, with LEAN_PATH = our build dir only (units need no Mathlib), after checking the module source against
# data/bundle.sha256 (or data/git_files.sha256).  Ledger line per module:
#   module  src_sha256  olean_sha256  wall_s  peak_kb  job  run_id  attempt
# usage: job.sh STAGE ID      (plan in out/plan/<STAGE>/job<ID>.tsv, lane<TAB>module)
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"; . scripts/ci/lib.sh
ST=$1; J=$2; JOB=out/plan/$ST/job$J.tsv; NAME=$ST-$J
[ -s "$JOB" ] || { echo "no job file $JOB"; exit 1; }
mkdir -p out/logs; LEDGER=$ROOT/out/ledger-$NAME.tsv; : > "$LEDGER"
cat data/bundle.sha256 data/git_files.sha256 | awk '{print $2 "\t" $1}' > out/srcsha.tsv
cd lean; LEAN="$(elan which lean)"; OUT=.lake/build/lib/lean
lane() {
  local ln=$1; : > "$ROOT/out/built-$NAME-lane$ln.txt"
  awk -F'\t' -v l="$ln" '$1==l{print $2}' "$ROOT/$JOB" | while read -r M; do
    rel=${M//.//}
    want=$(awk -F'\t' -v p="$rel.lean" '$1==p{print $2}' "$ROOT/out/srcsha.tsv"); [ -n "$want" ] || { echo "no pinned hash for $M"; exit 1; }
    [ "$(sha "$rel.lean")" = "$want" ] || { echo "SOURCE HASH MISMATCH $M"; exit 1; }
    compile_module "$M" "$LEAN" "$PWD/$OUT" "$ROOT/out/logs" "$ROOT/out/time-$NAME-$ln.txt"
    read -r secs kb < "$ROOT/out/time-$NAME-$ln.txt"
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$M" "$want" "$(sha "$OUT/$rel.olean")" "$secs" "$kb" "$NAME" \
      "${GITHUB_RUN_ID:-local}" "${GITHUB_RUN_ATTEMPT:-0}" >> "$ROOT/out/ledger-$NAME-lane$ln.tsv"
    echo "lane $ln: $M ok wall=${secs}s peak=$((kb/1024))MB"
    echo "lean/$OUT/$rel.olean" >> "$ROOT/out/built-$NAME-lane$ln.txt"
    rm -f "$ROOT/out/logs/$M.log"      # logs of passing modules are not kept (15k files); failures are printed
  done
}
pids=()
for ln in $(cut -f1 "$ROOT/$JOB" | sort -un); do : > "$ROOT/out/ledger-$NAME-lane$ln.tsv"; lane "$ln" & pids+=($!); done
st=0; for p in "${pids[@]}"; do wait "$p" || st=1; done
[ $st = 0 ] || { echo "CHUNK FAIL $NAME"; exit 1; }
cd "$ROOT"; cat out/ledger-$NAME-lane*.tsv > "$LEDGER"
[ "$(wc -l < "$LEDGER" | tr -d ' ')" = "$(wc -l < "$JOB" | tr -d ' ')" ] || { echo "ledger incomplete"; exit 1; }
cat out/built-$NAME-lane*.txt > out/built-$NAME.txt
tar -cf - -T out/built-$NAME.txt | zstd -3 -T0 -o out/oleans-$NAME.tar.zst
echo "CHUNK PASS $NAME ($(wc -l < "$LEDGER" | tr -d ' ') modules, $(du -k out/oleans-$NAME.tar.zst | cut -f1) KB packed oleans)"
