#!/bin/sh
set -eu
cd "$(dirname "$0")"
export ELAN_HOME="$PWD/.elan"
export PATH="$ELAN_HOME/bin:$PATH"
if ! command -v elan >/dev/null; then
  installer=$(mktemp)
  trap 'rm -f "$installer"' EXIT
  curl -fsSL https://elan.lean-lang.org/elan-init.sh -o "$installer"
  sh "$installer" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$(cat lean-toolchain)"
[ -f lake-manifest.json ] || lake update
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
