#!/bin/sh
set -eu
cd "$(dirname "$0")"
export ELAN_HOME="$PWD/.elan" LEAN_NUM_THREADS=1
export PATH="$ELAN_HOME/bin:$PATH"
lean --version
lake build Check ExactRank Discount
lake env lean Discount.lean
