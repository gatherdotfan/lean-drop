#!/usr/bin/env python3
"""A drop's allowlist: the root to open the drop with, and each wallet's proof to claim with.

    scripts/allowlist.py wallets.txt                    the root
    scripts/allowlist.py wallets.txt --wallet ADDRESS   that wallet's proof and its claim's data
    scripts/allowlist.py wallets.txt --json proofs.json every wallet's, in one file

wallets.txt has one address to a line (base58, as wallets show them); empty lines and lines that begin
with # are passed over. The order of the lines matters: the same wallets in another order are another
tree with another root.

The tree is the one LeanDrop/Program.lean climbs (`allowRule`, `merkleUp`):

    a wallet's leaf   SHA-256 of a zero byte and the wallet's 32-byte address
    above two hashes  SHA-256 of a one byte, the left hash and the right hash
    the leaves        the wallets' in the list's order, filled up to a power of two with 32 zero bytes

A wallet's path is its place in the list, counted from 0: bit i says whether, i levels up, it is the
right one of the two. Its proof is, at each level, the hash beside its own. A claim's data on a drop
with an allowlist is the byte 1, the path as 4 bytes (lowest first), and the proof's hashes.

Before it prints anything this climbs every wallet's proof the way the program does and checks that
it arrives at the root. Needs nothing but Python 3.
"""
import hashlib
import json
import sys

ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
MAX_PROOF = 32  # the longest proof a claim may carry (maxProof in the program)


def b58decode(s):
    n = 0
    for ch in s:
        if ch not in ALPHABET:
            raise ValueError(f"{ch!r} is not a base58 character")
        n = n * 58 + ALPHABET.index(ch)
    zeros = len(s) - len(s.lstrip("1"))
    return bytes(zeros) + n.to_bytes((n.bit_length() + 7) // 8, "big")


def b58encode(b):
    n = int.from_bytes(b, "big")
    out = ""
    while n:
        n, r = divmod(n, 58)
        out = ALPHABET[r] + out
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + out


def leaf(wallet):
    return hashlib.sha256(b"\x00" + wallet).digest()


def node(left, right):
    return hashlib.sha256(b"\x01" + left + right).digest()


def tree(wallets):
    """Every level, the leaves first and the root's last."""
    level = [leaf(w) for w in wallets]
    size = 1
    while size < len(level):
        size *= 2
    level += [bytes(32)] * (size - len(level))
    levels = [level]
    while len(level) > 1:
        level = [node(level[i], level[i + 1]) for i in range(0, len(level), 2)]
        levels.append(level)
    return levels


def proof(levels, at):
    return [levels[i][(at >> i) ^ 1] for i in range(len(levels) - 1)]


def climb(wallet, path, hashes):
    """What the program does with a claim's proof: up from the wallet's leaf."""
    cur = leaf(wallet)
    for h in hashes:
        cur = node(cur, h) if path & 1 == 0 else node(h, cur)
        path >>= 1
    return cur


def claim_data(path, hashes):
    return b"\x01" + path.to_bytes(4, "little") + b"".join(hashes)


def read_list(path):
    wallets, seen = [], {}
    with open(path) as f:
        for number, line in enumerate(f, 1):
            text = line.strip()
            if not text or text.startswith("#"):
                continue
            try:
                key = b58decode(text)
            except ValueError as e:
                sys.exit(f"{path}:{number}: {e}")
            if len(key) != 32:
                sys.exit(f"{path}:{number}: {text} is {len(key)} bytes, and an address is 32")
            if key in seen:
                sys.exit(f"{path}:{number}: {text} is already on line {seen[key]}")
            seen[key] = number
            wallets.append(key)
    if not wallets:
        sys.exit(f"{path}: no wallets. A drop with no allowlist is opened with a root of 32 zero bytes.")
    return wallets


def entry(wallets, levels, at):
    hashes = proof(levels, at)
    return {
        "wallet": b58encode(wallets[at]),
        "path": at,
        "proof": [h.hex() for h in hashes],
        "claim_data": claim_data(at, hashes).hex(),
    }


def main(argv):
    if len(argv) < 2 or argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    wallets = read_list(argv[1])
    levels = tree(wallets)
    root = levels[-1][0]
    depth = len(levels) - 1
    if depth > MAX_PROOF:
        sys.exit(f"{len(wallets)} wallets make proofs of {depth} hashes, and a claim carries at most {MAX_PROOF}")
    for at, w in enumerate(wallets):
        if climb(w, at, proof(levels, at)) != root:
            sys.exit(f"the proof of wallet {at} does not arrive at the root: this is a fault in this script")
    rest = argv[2:]
    if not rest:
        print(f"wallets {len(wallets)}")
        print(f"proof_hashes {depth}")
        print(f"root {root.hex()}")
        print(f"root_base58 {b58encode(root)}")
    elif rest[0] == "--wallet" and len(rest) == 2:
        try:
            key = b58decode(rest[1])
        except ValueError as e:
            sys.exit(f"{rest[1]}: {e}")
        if key not in wallets:
            sys.exit(f"{rest[1]} is not in {argv[1]}")
        e = entry(wallets, levels, wallets.index(key))
        print(f"root {root.hex()}")
        print(f"wallet {e['wallet']}")
        print(f"path {e['path']}")
        for h in e["proof"]:
            print(f"proof {h}")
        print(f"claim_data {e['claim_data']}")
    elif rest[0] == "--json" and len(rest) == 2:
        out = {
            "root": root.hex(),
            "root_base58": b58encode(root),
            "wallets": [entry(wallets, levels, at) for at in range(len(wallets))],
        }
        with open(rest[1], "w") as f:
            json.dump(out, f, indent=1)
            f.write("\n")
        print(f"root {root.hex()}")
        print(f"{len(wallets)} wallets' proofs written to {rest[1]}")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv)
