"""The alphabet (physics.math.alphabet, 14 Dec): the four durations live in one place, and the package writes them by name.

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the machine, the
modem or the observer stand in tests/machine/test_alphabet_machine.py, tests/modem/test_alphabet_modem.py and
tests/observer/test_alphabet_observer.py; here stays what is math alone.
"""
from __future__ import annotations

import ast
import os
import sys

from physics.math import alphabet as A
from physics.tests.targets import run_module


SLOW: list[str] = []


# file:line of an integer literal 30 or 120 in the package that is not the day or the year, each with its reason; since
# 15 Dec (physics.math.counts) such a line carries its reason in a '# number: <reason>' marker instead (tests/test_numbers.py,
# test_module_code_types_no_named_count), so the list is empty and only shrinks
ALLOWED: dict[str, str] = {}


def bare_days_and_years() -> list[str]:
    """file and line text (not its number, so edits elsewhere keep the key) of every integer literal 30 or 120 in the package outside the tests, the sheet, config and the
    alphabet."""
    root = os.path.dirname(os.path.dirname(os.path.abspath(A.__file__)))
    skip = {os.path.join(root, f) for f in ("observer/sheets/cheatsheet.py", "config.py", "math/alphabet.py")}
    out = []
    for d, dns, fs in os.walk(root):
        dns[:] = [x for x in dns if x not in ("tests", "__pycache__")]
        for f in sorted(fs):
            p = os.path.join(d, f)
            if not f.endswith(".py") or p in skip:
                continue
            for n in ast.walk(ast.parse(open(p).read())):
                if isinstance(n, ast.Constant) and type(n.value) is int and n.value in (30, 120):
                    line = open(p).read().split("\n")[n.lineno - 1].strip()
                    if "# number:" in line and line.split("# number:", 1)[1].strip():
                        continue                                    # a 30 or 120 of another meaning, said on its line
                    out.append(f"{os.path.relpath(p, root)}: {line}")
    return sorted(set(out))


def test_no_bare_day_or_year() -> None:
    """A 30 or 120 in the package is written ℸ or ℶ by name (physics.math.counts, physics.math.alphabet); what remains is a
    number of another meaning, with its reason in a '# number:' marker on its line (or listed in ALLOWED)."""
    found = bare_days_and_years()
    assert set(found) <= set(ALLOWED), sorted(set(found) - set(ALLOWED))
    assert set(ALLOWED) <= set(found), sorted(set(ALLOWED) - set(found))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
