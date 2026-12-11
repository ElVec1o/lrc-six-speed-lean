#!/bin/bash
# Prepare a GitHub runner: disk space, swap, Lean toolchain (elan), and for mode `full` the prebuilt Mathlib.
# usage: setup.sh [full|core]
#   core = base / chunk jobs: the units and their 7 core modules need no Mathlib, so only the toolchain is installed.
#   full = theory and final jobs: `lake exe cache get` (prebuilt Mathlib oleans of the pinned revision).
set -eo pipefail
MODE=${1:-core}
sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL /usr/local/share/boost
sudo fallocate -l 8G /swap_ci && sudo chmod 600 /swap_ci && sudo mkswap /swap_ci >/dev/null && sudo swapon /swap_ci
command -v zstd >/dev/null || { sudo apt-get update -qq && sudo apt-get install -y -qq zstd; }
[ -x /usr/bin/time ] || { sudo apt-get update -qq && sudo apt-get install -y -qq time; }
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
export PATH="$HOME/.elan/bin:$PATH"
cd lean
test ! -e .lake/build/lib/lean/LRSpectrumFull          # none of our compiled files may exist before the build
if [ "$MODE" = full ]; then
  lake exe cache get
  test ! -e .lake/build/lib/lean/LRSpectrumFull
else
  elan toolchain install "$(cat lean-toolchain)"
fi
lean --version; nproc; free -g; df -h .
