#!/usr/bin/env python3
"""Fails unless every theorem `scripts/Axioms.lean` prints rests on Lean's three axioms at most.

    scripts/axioms.py build/axioms.txt

The three are `propext`, `Quot.sound` and `Classical.choice`. Anything else would be an axiom of our
own, a `sorry` (`sorryAx`), a `native_decide` (`Lean.ofReduceBool`, `Lean.trustCompiler`) or a solver's
certificate (`…_native.bv_decide.ax_…`), each of which is something Lean's kernel did not check.
"""
import re
import sys

STANDARD = {"propext", "Quot.sound", "Classical.choice"}

if len(sys.argv) != 2:
    sys.exit(__doc__)
with open(sys.argv[1]) as f:
    text = f.read()
if "error" in text:
    sys.exit("scripts/Axioms.lean did not run cleanly: see its output above")
entries = re.findall(r"'(.+?)' (does not depend on any axioms|depends on axioms: \[(.*?)\])", text, re.S)
if not entries:
    sys.exit("no theorems in the output: has scripts/Axioms.lean changed?")
beyond = []
for name, _, axioms in entries:
    extra = {a.strip() for a in axioms.replace("\n", " ").split(",") if a.strip()} - STANDARD
    if extra:
        beyond.append(f"{name}: {', '.join(sorted(extra))}")
if beyond:
    print("these rest on more than propext, Quot.sound and Classical.choice:")
    for line in beyond:
        print("  " + line)
    sys.exit(1)
print(f"{len(entries)} theorems, none resting on more than propext, Quot.sound and Classical.choice")
