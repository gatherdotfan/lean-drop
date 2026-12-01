#!/usr/bin/env python3
"""Who can replace a deployed program: prints its upgrade authority, or `none`.

    scripts/authority.py <PROGRAM> [URL]

An upgradeable program is two accounts: the program's, which names its data account, and that one, whose
first 45 bytes are a header: what it is (3: a program's data), the slot it was last deployed in, and
whether it has an upgrade authority and, if so, which. Read over RPC, with nothing but Python, because
`solana program show` wants a wallet configured even to read. URL is an RPC URL or one of the Solana
CLI's names for one (mainnet-beta, devnet, testnet, localhost).
"""
import base64, json, sys, urllib.request

ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
NAMES = {
    "mainnet-beta": "https://api.mainnet-beta.solana.com", "m": "https://api.mainnet-beta.solana.com",
    "devnet": "https://api.devnet.solana.com", "d": "https://api.devnet.solana.com",
    "testnet": "https://api.testnet.solana.com", "t": "https://api.testnet.solana.com",
    "localhost": "http://127.0.0.1:8899", "l": "http://127.0.0.1:8899",
}


def base58(b):
    n = int.from_bytes(b, "big")
    s = ""
    while n:
        n, r = divmod(n, 58)
        s = ALPHABET[r] + s
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + s


def account(rpc, address):
    body = {"jsonrpc": "2.0", "id": 1, "method": "getAccountInfo",
            "params": [address, {"encoding": "base64", "commitment": "confirmed",
                                 "dataSlice": {"offset": 0, "length": 45}}]}
    request = urllib.request.Request(rpc, json.dumps(body).encode(), {"Content-Type": "application/json", "User-Agent": "lean-drop"})
    with urllib.request.urlopen(request, timeout=60) as response:
        value = json.load(response)["result"]["value"]
    if value is None:
        sys.exit(f"{address}: no such account")
    return base64.b64decode(value["data"][0])


def main():
    program = sys.argv[1]
    rpc = sys.argv[2] if len(sys.argv) > 2 else "mainnet-beta"
    rpc = NAMES.get(rpc, rpc)
    head = account(rpc, program)
    if len(head) != 36 or head[:4] != b"\x02\0\0\0":
        sys.exit(f"{program}: not an upgradeable program's account")
    data = account(rpc, base58(head[4:36]))
    if len(data) != 45 or data[:4] != b"\x03\0\0\0":
        sys.exit(f"{program}: its data account is not a program's data")
    print(base58(data[13:45]) if data[12] == 1 else "none")


if __name__ == "__main__":
    main()
