#!/usr/bin/env python3
"""Do the tests run under the runtime features mainnet has on?

    cargo run --release --manifest-path tests/Cargo.toml -- features | scripts/features.py [RPC URL]

Solana changes how programs run by activating features, each an account on chain. The tests run the
program under a list of them (`mainnet_features` in tests/src/main.rs): LiteSVM's own list, made on a
date, and those added by hand since. This reads the features the tests know of and which they have on
(from the test program, on standard input), asks a mainnet RPC node which of them are activated, and
fails if mainnet has one on that the tests do not: a result under rules mainnet no longer uses.

It can only ask about features this version of Agave's crates knows. One newer than those is not seen
until the crates are updated.
"""
import base64, json, sys, urllib.request

RPC = "https://api.mainnet-beta.solana.com"
FEATURE_PROGRAM = "Feature111111111111111111111111111111111111"


def activated(rpc, addresses):
    """Of `addresses`, those that are activated features: accounts of the feature program whose data
    says so (a 1, then the slot)."""
    on = {}
    for i in range(0, len(addresses), 100):
        some = addresses[i:i + 100]
        body = {"jsonrpc": "2.0", "id": 1, "method": "getMultipleAccounts", "params": [some, {"encoding": "base64"}]}
        request = urllib.request.Request(rpc, json.dumps(body).encode(), {"Content-Type": "application/json", "User-Agent": "lean-drop-tests"})
        with urllib.request.urlopen(request, timeout=60) as response:
            values = json.load(response)["result"]["value"]
        for address, value in zip(some, values):
            if value and value["owner"] == FEATURE_PROGRAM:
                data = base64.b64decode(value["data"][0])
                if len(data) >= 9 and data[0] == 1:
                    on[address] = int.from_bytes(data[1:9], "little")
    return on


def main():
    rpc = sys.argv[1] if len(sys.argv) > 1 else RPC
    tests, names = {}, {}
    for line in sys.stdin:
        address, flag, name = line.rstrip("\n").split(" ", 2)
        tests[address] = flag == "1"
        names[address] = name
    if not tests:
        sys.exit("no features on standard input: pipe `cargo run ... -- features` into this")
    mainnet = activated(rpc, sorted(tests))
    missing = sorted((slot, a) for a, slot in mainnet.items() if not tests[a])
    ahead = sorted(a for a, on in tests.items() if on and a not in mainnet)
    print(f"{len(tests)} features known; mainnet has {len(mainnet)} of them on, the tests {sum(tests.values())}")
    for a in ahead:
        print(f"  on in the tests, not on mainnet: {a}  {names[a]}")
    for slot, a in missing:
        print(f"  ON MAINNET, NOT IN THE TESTS (since slot {slot}): {a}  {names[a]}")
    if missing:
        sys.exit("the tests do not run under mainnet's features: add those to SINCE_LITESVM in tests/src/main.rs")
    print("the tests have on every feature mainnet does")


if __name__ == "__main__":
    main()
