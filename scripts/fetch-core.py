#!/usr/bin/env python3
"""Fetches Metaplex Core as it is on mainnet, for the tests: the same bytes `solana program dump` writes.

    scripts/fetch-core.py tests/fixtures/mpl_core.so [RPC URL …]

An upgradeable program is two accounts: the program's, which names its data account, and that one, which
holds 45 bytes of header and then the code. Needs nothing but Python: no Solana CLI.
"""
import base64, hashlib, json, sys, urllib.request

CORE = "CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d"
RPCS = ["https://api.mainnet-beta.solana.com", "https://solana-rpc.publicnode.com"]
ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def base58(b):
    n = int.from_bytes(b, "big")
    s = ""
    while n:
        n, r = divmod(n, 58)
        s = ALPHABET[r] + s
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + s


def account(rpc, address):
    body = {"jsonrpc": "2.0", "id": 1, "method": "getAccountInfo", "params": [address, {"encoding": "base64"}]}
    request = urllib.request.Request(rpc, json.dumps(body).encode(), {"Content-Type": "application/json", "User-Agent": "lean-drop-tests"})
    with urllib.request.urlopen(request, timeout=60) as response:
        value = json.load(response)["result"]["value"]
    return base64.b64decode(value["data"][0])


def fetch(rpc):
    program = account(rpc, CORE)
    if len(program) != 36 or program[:4] != b"\x02\0\0\0":
        raise ValueError("not an upgradeable program's account")
    data = account(rpc, base58(program[4:36]))
    if data[:4] != b"\x03\0\0\0" or data[45:49] != b"\x7fELF":
        raise ValueError("not a program's data account")
    return data[45:]


def main():
    out = sys.argv[1]
    errors = []
    for rpc in sys.argv[2:] or RPCS:
        try:
            code = fetch(rpc)
        except Exception as e:  # try the next node
            errors.append(f"{rpc}: {e}")
            continue
        with open(out, "wb") as f:
            f.write(code)
        print(f"{out}: {len(code)} bytes from {rpc}, sha256 {hashlib.sha256(code).hexdigest()}")
        return
    sys.exit("Metaplex Core could not be fetched:\n  " + "\n  ".join(errors))


if __name__ == "__main__":
    main()
