#!/bin/sh
# Does the program at this address run the code the proofs are about? Compares what runs on chain with
# build/lean_drop.so, which `make` builds from this commit only once every proof has passed Lean's
# checks: the build's bytes, then only zeros (a program's account can be larger than its code).
#   scripts/onchain.sh <PROGRAM> [URL]      (SOLANA=path/to/solana if it is not on PATH)
set -eu
P=${1:?usage: scripts/onchain.sh <PROGRAM> [URL]}
URL=${2:-mainnet-beta}
sha() { if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -c1-64; }
[ -f build/lean_drop.so ] || { echo "build/lean_drop.so is missing: run make first"; exit 1; }
D=$(mktemp)
trap 'rm -f "$D"' EXIT
"${SOLANA:-solana}" program dump "$P" "$D" --url "$URL" >/dev/null
n=$(wc -c < build/lean_drop.so | tr -d ' ')
built=$(sha < build/lean_drop.so)
chain=$(head -c "$n" "$D" | sha)
rest=$(tail -c +"$((n + 1))" "$D" | tr -d '\000' | wc -c | tr -d ' ')
echo "built from this commit: $built ($n bytes)"
echo "running on chain:       $chain"
if [ "$built" = "$chain" ] && [ "$rest" -eq 0 ]; then
  echo "the same program: the theorems in this commit are about the code at $P"
else
  echo "a different program from this commit's build"
  exit 1
fi
