#!/bin/bash
# Fetch the shard-source bundle (release asset, produced by scripts/pack_bundle.sh) and unpack it into lean/.
# usage: fetch_bundle.sh [MODULELIST]    (MODULELIST: unpack only these modules; default all)
# The tag is BUNDLE_TAG (PLACEHOLDER until the data release exists). Nothing in the bundle is trusted: every file used
# is checked against data/bundle.sha256 (committed) before it is compiled (job.sh) and again in final.sh.
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
TAG=${BUNDLE_TAG:-bundle-v1}; ASSET=sixspeed-shards-v1.tar.zst
mkdir -p out/bundle
[ -s out/bundle/$ASSET ] || gh release download "$TAG" -p "$ASSET" -D out/bundle --repo "${GITHUB_REPOSITORY:?}"
want=out/bundle/want.txt
if [ -n "$1" ]; then sed 's#\.#/#g; s#^#LRSpectrumFull/#; s#^LRSpectrumFull/LRSpectrumFull/#LRSpectrumFull/#; s#$#.lean#' "$1" | sort -u > $want; fi
if [ -n "$1" ]; then zstd -dc out/bundle/$ASSET | tar -xf - -C lean -T $want 2>/dev/null || zstd -dc out/bundle/$ASSET | tar -xf - -C lean; else zstd -dc out/bundle/$ASSET | tar -xf - -C lean; fi
echo "bundle unpacked: $(find lean/LRSpectrumFull/Sext6/Gen6/Shards -name 'R*.lean' | wc -l) shard sources"
