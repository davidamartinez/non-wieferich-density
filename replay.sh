#!/bin/sh
set -eu
cd "$(dirname "$0")"
export ELAN_HOME="$PWD/.elan" LEAN_NUM_THREADS=1
export PATH="$ELAN_HOME/bin:$PATH"
# Lean 4.36 schedules different arguments as tasks. Use one process per module
# to keep the number of large imported environments in memory small.
lake env sh -ec '
for mod in SquareAudit PoleAudit FermatInput Shift Entries Reduction FourBlocks FullRank Integral DetBound FiniteBound Anchor Ramps Size Weights Combine Density Check Converse ExactRank Discount; do
  leanchecker -v "$mod"
  echo "Passed $mod"
done'
