#!/usr/bin/env python3
"""Checks that the program keeps to what lean-svm compiles faithfully.

    scripts/audit.py [LeanDrop/Program.lean]

lean-svm compiles a small part of Lean, and two things outside that part it has compiled wrongly without
saying so, so that the program on chain would not be the program the proofs are about:

* A value that is one thing or another with something inside it (an `Option`, an `Except`, a sum, an
  inductive type of one's own) handed on through a branch. lean-svm at the commit this repository pinned
  at first kept only which of the things it was and lost what was inside. The commit pinned now refuses
  to compile it; this check says so sooner and plainly.
* Arithmetic on `Nat`. Lean's `Nat` has no largest number; lean-svm compiles its addition and
  multiplication to 64-bit ones that wrap around. A theorem about `Nat` code would not be about the
  compiled program. lean-svm still does this.

So the program is written with `UInt64` and its like and with `SolanaM` results, and this fails if it is
not. Comments are not looked at. `x.toNat`, which only the proofs of termination use, is not `Nat`
arithmetic and is allowed.
"""
import re
import sys

RULES = [
    (re.compile(r"\b(Option|Except|Sum|some|none|inductive)\b"),
     "a value that is one thing or another with something inside it: lean-svm cannot hand one on through a branch"),
    (re.compile(r"(?<![A-Za-z0-9_.])Nat\b"),
     "Nat: lean-svm compiles its arithmetic to 64-bit arithmetic that wraps around"),
]


def without_comments(source):
    """The source with comments blanked out, line for line. Lean's block comments nest."""
    out = []
    depth = 0
    i = 0
    while i < len(source):
        two = source[i:i + 2]
        if two == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif two == "-/" and depth > 0:
            depth -= 1
            out.append("  ")
            i += 2
        elif depth == 0 and two == "--":
            end = source.find("\n", i)
            end = len(source) if end < 0 else end
            out.append(" " * (end - i))
            i = end
        else:
            out.append(source[i] if depth == 0 or source[i] == "\n" else " ")
            i += 1
    return "".join(out)


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "LeanDrop/Program.lean"
    found = 0
    for number, line in enumerate(without_comments(open(path).read()).split("\n"), 1):
        for pattern, why in RULES:
            for match in pattern.finditer(line):
                print(f"{path}:{number}: `{match.group(0)}`: {why}")
                found += 1
    if found:
        sys.exit(1)
    print(f"{path}: nothing lean-svm is known to compile wrongly")


if __name__ == "__main__":
    main()
