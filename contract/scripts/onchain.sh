#!/bin/sh
# Does the program at this address run the code the proofs are about, and can it be replaced?
#
# Compares what runs on chain with build/lean_drop.so, which `make` builds from this commit only once
# every proof has passed Lean's checks: the build's bytes, then only zeros (a program's account can be
# larger than its code). Then says who, if anyone, can put another program at that address: a program
# deployed in the usual way has an upgrade authority, and whoever holds that key can replace it, so that
# the bytes compared here are only what runs there now.
#
#   scripts/onchain.sh <PROGRAM> [URL] [final]   (SOLANA=path/to/solana if it is not on PATH)
#
# With `final`, it also fails unless the program has no upgrade authority.
set -eu
P=${1:?usage: scripts/onchain.sh <PROGRAM> [URL] [final]}
URL=${2:-mainnet-beta}
FINAL=${3:-}
SOLANA=${SOLANA:-solana}
sha() { if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -c1-64; }
[ -f build/lean_drop.so ] || { echo "build/lean_drop.so is missing: run make first"; exit 1; }
D=$(mktemp)
trap 'rm -f "$D"' EXIT
"$SOLANA" program dump "$P" "$D" --url "$URL" >/dev/null
n=$(wc -c < build/lean_drop.so | tr -d ' ')
built=$(sha < build/lean_drop.so)
chain=$(head -c "$n" "$D" | sha)
rest=$(tail -c +"$((n + 1))" "$D" | tr -d '\000' | wc -c | tr -d ' ')
echo "built from this commit: $built ($n bytes)"
echo "running on chain:       $chain"
if [ "$built" = "$chain" ] && [ "$rest" -eq 0 ]; then
  echo "the same program: the theorems in this commit are about the code at $P"
  # the same check by someone else's tool: `solana-verify get-program-hash` prints this for the address
  echo "as solana-verify gives it: $(python3 "$(dirname "$0")/program-hash.py" "$D")"
else
  echo "a different program from this commit's build"
  exit 1
fi
authority=$(python3 "$(dirname "$0")/authority.py" "$P" "$URL") || authority=
case "$authority" in
  none)
    echo "upgrade authority:      none: no one can put another program at this address" ;;
  "")
    echo "upgrade authority:      could not be read"
    [ -z "$FINAL" ] || exit 1 ;;
  *)
    echo "upgrade authority:      $authority"
    echo "  whoever holds that key can replace this program with another, at any time. What was compared"
    echo "  above is what runs there now. (solana program set-upgrade-authority $P --final removes it.)"
    [ -z "$FINAL" ] || { echo "not final"; exit 1; } ;;
esac
