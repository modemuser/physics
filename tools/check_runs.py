#!/usr/bin/env python3
"""Gate 8: a run calls the package; the physics lives in src/python/physics/.

From run 2263 on (decided 11 Dec), every script in a run folder sims/runNNNN/:
  1. imports the package (`import physics` or `from physics ...`);
  2. stays short: at most MAX_LINES lines of code (blank lines and comment lines not counted).
A computation a run needs goes into the package first, typed and with a test; the run only calls it, prints and writes
its outputs. Runs before 2263 are history and are not checked.
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIRST = 2263
MAX_LINES = 80
IMPORTS = re.compile(r"^\s*(import physics\b|from physics(\.| )\S*\s*import\b)", re.M)


def code_lines(text: str) -> int:
    return sum(1 for line in text.splitlines() if line.strip() and not line.strip().startswith("#"))


def main() -> int:
    problems: list[str] = []
    checked = 0
    for folder in sorted(glob.glob(os.path.join(ROOT, "sims", "run*"))):
        m = re.fullmatch(r"run(\d+)", os.path.basename(folder))
        if not m or int(m.group(1)) < FIRST:
            continue
        for path in sorted(glob.glob(os.path.join(folder, "*.py"))):
            checked += 1
            rel = os.path.relpath(path, ROOT)
            with open(path, encoding="utf-8") as fh:
                text = fh.read()
            if not IMPORTS.search(text):
                problems.append(f"{rel}: does not import the package physics")
            n = code_lines(text)
            if n > MAX_LINES:
                problems.append(f"{rel}: {n} lines of code (at most {MAX_LINES}); move the computation into src/python/physics/")
    for p in problems:
        print("  " + p)
    print(f"Run scripts from run {FIRST} on: {checked} checked, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
