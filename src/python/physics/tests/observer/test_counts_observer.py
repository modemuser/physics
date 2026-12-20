"""The counts (physics.math.counts, 15 Dec): the whole numbers of the structure, each computed from E8's own objects and
never typed, and every other home of them reading this one.

The observer's part of tests/math/test_counts.py (18 Dec: math reads nothing of physics, and a test that reads the
observer stands under tests/observer); the math stays in tests/math/test_counts.py."""
from __future__ import annotations

import ast
import os
import sys

from physics.tests.targets import run_module


_PKG = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def test_the_links_are_e12s_null_links_and_space_is_three() -> None:
    """LINKS = YEAR/DAY: E12's null links; SPACE = LINKS - 1: E12's complement of E8 has signature (SPACE, 1). Target,
    observed: three directions of space (the storey n = 12, where the complement's signature is (3, 1))."""
    from physics.math import counts as C
    from physics.observer import spacetime
    n = C.RANK + C.LINKS
    assert len(spacetime.null_links(n)) == C.LINKS
    assert spacetime.signature(n) == (C.SPACE, 1)
    assert C.SPACE == 3 and n == 12


def _reads_counts(path: str, name: str) -> bool:
    """The module imports `name` from physics.math.counts, or imports physics.math.counts and its one module-level assignment to
    `name` holds no literal."""
    tree = ast.parse(open(os.path.join(_PKG, path)).read())
    if any(isinstance(n, ast.ImportFrom) and n.module == "physics.math.counts" and any(a.name == name and a.asname is None
                                                                                 for a in n.names) for n in tree.body):
        return True
    imports = any((isinstance(n, ast.ImportFrom) and (n.module == "physics.math.counts"
                                                      or (n.module == "physics.math" and any(a.name == "counts" for a in n.names))))
                  or (isinstance(n, ast.Import) and any(a.name == "physics.math.counts" for a in n.names)) for n in tree.body)
    values = [n.value for n in tree.body if isinstance(n, (ast.Assign, ast.AnnAssign)) and n.value is not None
              and any(isinstance(t, ast.Name) and t.id == name
                      for t in (n.targets if isinstance(n, ast.Assign) else [n.target]))]
    return imports and len(values) == 1 and not any(isinstance(x, ast.Constant) for x in ast.walk(values[0]))


def test_the_homes_of_the_day_and_the_pair_read_counts() -> None:
    """alphabet.DALETH, tick.DAY, modem.demodulation.durations.DAY, modem.modulation.windows.DAY, observer.nuclei.chart_shake.DAY and
    observer.particles.koide_table.PAIR read counts by import (no literal on their line), and are equal to it."""
    from physics.math import alphabet, counts as C
    from physics.machine import tick
    from physics.modem.demodulation import durations
    from physics.modem.modulation import windows
    from physics.observer.nuclei import chart_shake
    from physics.observer.particles import koide_table
    assert alphabet.DALETH == tick.DAY == durations.DAY == windows.DAY == chart_shake.DAY == C.DAY
    assert koide_table.PAIR == C.PAIR
    for path, name in (("math/alphabet.py", "DALETH"), ("machine/tick.py", "DAY"), ("modem/demodulation/durations.py", "DAY"),
                       ("modem/modulation/windows.py", "DAY"), ("observer/nuclei/chart_shake.py", "DAY"),
                       ("observer/particles/koide_table.py", "PAIR")):
        assert _reads_counts(path, name), path


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
