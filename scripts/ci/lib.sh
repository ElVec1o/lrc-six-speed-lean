# shared helpers (sourced)
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }
# timed FILE cmd... : writes "secs peak_kb" (GNU time on Linux; BSD time on macOS for local tests)
timed() { local f=$1; shift
  if [ "$(uname)" = Darwin ]; then local r=0; /usr/bin/time -l "$@" 2> "$f.raw" || r=$?
    awk '/ real /{s=$1} /maximum resident set size/{k=int($1/1024)} END{print s, k}' "$f.raw" > "$f"; return $r
  else /usr/bin/time -f '%e %M' -o "$f" "$@"; fi; }
# compile_module MODULE LEANBIN LEANPATH LOGDIR TIMEFILE : one `lean -o` run, no retries, fails on error/sorry output.
compile_module() { local M=$1 LEANBIN=$2 LP=$3 LOGD=$4 TF=$5; local rel=${M//.//} OUT=.lake/build/lib/lean
  mkdir -p "$OUT/${rel%/*}"
  test ! -e "$OUT/$rel.olean" || { echo "already present before its compilation: $M"; return 1; }
  if ! LEAN_PATH="$LP" timed "$TF" "$LEANBIN" -R . -o "$OUT/$rel.olean" "$rel.lean" < /dev/null > "$LOGD/$M.log" 2>&1; then
    cat "$LOGD/$M.log" "$TF"; echo "BUILD FAIL $M"; return 1; fi
  if grep -qE "error|declaration uses 'sorry'|sorry" "$LOGD/$M.log"; then cat "$LOGD/$M.log"; echo "BUILD FAIL (error or sorry) $M"; return 1; fi
  test -s "$OUT/$rel.olean" || { echo "no olean for $M"; return 1; }
}
