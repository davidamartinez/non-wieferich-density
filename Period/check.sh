#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export ELAN_HOME="$PWD/.elan" LEAN_NUM_THREADS=2
export PATH="$ELAN_HOME/bin:$PATH"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake env lean -R Period -o "$out/Period.olean" Period/Period.lean
lake env sh -ec 'export LEAN_PATH="$1:$LEAN_PATH"; lean Period/RankLink.lean' sh "$out"
