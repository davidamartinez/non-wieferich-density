#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
c++ -std=c++17 -O3 audit.cpp -o "$tmp/reduce"
python3 audit.py > "$tmp/matrices"
"$tmp/reduce" < "$tmp/matrices" > "$tmp/ranks.txt"
diff -u ranks.txt "$tmp/ranks.txt"
python3 identity_test.py > "$tmp/identities"
diff -u identity_test.log "$tmp/identities"
c++ -std=c++17 -O3 full_blocks.cpp -o "$tmp/full"
"$tmp/full" > "$tmp/blocks"
diff -u full_blocks.log "$tmp/blocks"
echo "All three numerical checks reproduced."
