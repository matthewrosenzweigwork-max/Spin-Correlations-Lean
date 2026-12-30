#!/usr/bin/env python3
"""Checks that every theorem in scripts/theorems.json and in the comparator configurations depends only on
the three standard axioms. Needs a build of SpinCorrelations and SpinCorrelationsComparator."""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
groups = [(["SpinCorrelations"], [r["name"] for r in json.loads((LEAN / "scripts/theorems.json").read_text(encoding="utf-8"))])]
for config in sorted((LEAN / "SpinCorrelationsComparator").glob("*/comparator.json")):
    data = json.loads(config.read_text(encoding="utf-8"))
    groups.append(([data["solution_module"]], data["theorem_names"]))
bad, names_seen = 0, set()
for modules, names in groups:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8") as probe:
        probe.write("".join(f"import {m}\n" for m in modules) + "".join(f"#print axioms {n}\n" for n in names))
        probe.flush()
        run = subprocess.run(["lake", "env", "lean", probe.name], cwd=LEAN, capture_output=True, text=True)
    output = " ".join(run.stdout.split())
    for name in names:
        names_seen.add(name)
        match = re.search(rf"'{re.escape(name)}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
        axioms = set(filter(None, (match.group(1) or "").split(", "))) if match else None
        if axioms is None or not axioms <= STANDARD:
            bad += 1
            print("FAIL", name, axioms)
    if run.returncode:
        bad += 1
        print("FAIL", run.stdout[-2000:], run.stderr[-2000:])
print(f"check-axioms: {'FAIL' if bad else 'PASS'} ({len(names_seen)} theorems, {sum(len(n) for _, n in groups)} checks)")
sys.exit(1 if bad else 0)
