#!/bin/bash
# Pack the 14,925 shard sources of the closure (data/modules_in_bundle.txt) from a source tree into the release asset.
# usage: scripts/pack_bundle.sh SRC_LEAN_DIR OUT.tar.zst      (SRC_LEAN_DIR = programme/lean-mathlib on the dev machine)
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; SRC=$1; OUT=$2
sed 's#\.#/#g; s#$#.lean#' "$ROOT/data/modules_in_bundle.txt" > "$ROOT/out/bundle.files"
(cd "$SRC" && shasum -a 256 -c "$ROOT/data/bundle.sha256" > "$ROOT/out/bundle.check" 2>&1) && echo "source tree matches data/bundle.sha256"
tar -cf - -C "$SRC" -T "$ROOT/out/bundle.files" | zstd -19 --long=27 -T0 -o "$OUT"
shasum -a 256 "$OUT"
