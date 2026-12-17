"""Where each number is first built, from the bottom: whole numbers and E8's reflections (run 2556).

The observer's part of tests/math/e8/test_first_numbers.py (18 Dec: math reads nothing of physics, and a test that reads
the observer stands under tests/observer); the math stays in tests/math/e8/test_first_numbers.py."""
from __future__ import annotations

import sys

from physics.math.e8 import first_numbers as F
from physics.tests.targets import run_module


def test_sqrt3_is_born_at_e6_with_each_storey_alone() -> None:
    """The rule: a number is born at the storey that first builds it, each storey read alone (its own clocks and
    diagram). sqrt3 is born at E6, its clock of twelve, 2 cos(2 pi/12); E5's clock of eight and diagram (2 cos(pi/8))
    do not hold it. With the parts counted (the sub-storeys), E5 holds it already as i times E3's sqrt-3: that count
    is kept beside the rule, not as the birth (CRY-NEW-351, CRY-NEW-369). The cheat sheet's numbers row, the big sheet's births and its audit read the one rule."""
    from physics.observer.sheets import cheatsheet as C
    from physics.observer.sheets import machine_sheet as M
    from physics.observer.sheets import unskew as U
    assert F.birth(3) == 6 and F.with_parts(3) == 5 and F.own_conductor(5) % F.conductor(3) != 0
    assert all(3 not in F.S.real_quadratics(n) for n in range(1, 6)) and 3 in F.S.real_quadratics(6)
    assert F.NUMBERS["sqrt3"][0] == "E6"
    row = C.NUMBERS[r"$\sqrt3$"]
    assert next(k for k, (cell, _) in row.items() if cell != C.NA) == "E6"
    assert M.birth(r"\sqrt3") == 6 and U.first_storey(3) == 6


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
