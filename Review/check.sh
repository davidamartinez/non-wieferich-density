#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export ELAN_HOME="$PWD/.elan" LEAN_NUM_THREADS=1
export PATH="$ELAN_HOME/bin:$PATH"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir "$out/Review"
lake env lean -o "$out/Review/Claim.olean" Review/Claim.lean
lake env sh -ec 'export LEAN_PATH="$1:$LEAN_PATH"; lean Review/Match.lean' sh "$out"
