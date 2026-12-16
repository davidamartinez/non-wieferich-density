#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
if [ -d .elan ]; then
  export ELAN_HOME="$PWD/.elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
export LEAN_NUM_THREADS=1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake env sh -ec '
out="$1"
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
lean -R Period -o "$out/Period.olean" Period/Period.lean
for m in Radical Bounds Construction OrderBound Ratio; do
  lean -R Gap -o "$out/$m.olean" "Gap/$m.lean"
done
for m in Period Radical Bounds Construction OrderBound Ratio; do
  leanchecker -v "$m"
  echo "Replayed $m"
done
' sh "$out"
