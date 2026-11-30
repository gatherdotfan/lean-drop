#!/usr/bin/env python3
"""The hash of a program file as `solana-verify` and the explorers give it.

    scripts/program-hash.py build/lean_drop.so

That is the SHA-256 of the file without the zero bytes at its end: a program's account on chain can be
larger than its code, and the rest is zeros, so a hash taken that way is the same for the file and for
the account. `solana-verify get-program-hash -u <url> <address>` prints it for a deployed program, and
`solana-verify get-executable-hash <file>` for a file.
"""
import hashlib
import sys

if len(sys.argv) != 2:
    sys.exit(__doc__)
with open(sys.argv[1], "rb") as f:
    data = f.read()
print(hashlib.sha256(data.rstrip(b"\0")).hexdigest())
