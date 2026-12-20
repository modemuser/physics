"""The machine's quadratic irrationals on the Markov ladder (run 2549): Lagrange values from periodic continued
fractions, exact in the quadratic field."""
from __future__ import annotations

import sympy as sp

from physics.math import markov as K


def test_continued_fractions_are_periodic_and_exact() -> None:
    """phi = [1; 1, 1, ...], sqrt2 = [1; 2, 2, ...], sqrt3 = [1; 1, 2, ...]; the periodic value comes back exactly."""
    assert K.continued_fraction(sp.GoldenRatio) == ([1], [1])
    assert K.continued_fraction(sp.sqrt(2)) == ([1], [2])
    assert K.continued_fraction(sp.sqrt(3)) == ([1], [1, 2])
    for x in (sp.sqrt(15) / 27, sp.sqrt(6), (1 + sp.sqrt(5)) / 2):
        assert sp.simplify(K.value(*K.continued_fraction(x)) - x) == 0


def test_the_markov_ladder() -> None:
    """Markov numbers 1, 2, 5, 13, 29, 34, ...; the ladder sqrt(9 m^2 - 4)/m = sqrt5, sqrt8, sqrt221/5, ... below 3,
    and the Lagrange values of phi and sqrt2 are its first two steps."""
    assert K.markov_numbers(6) == [1, 2, 5, 13, 29, 34]
    ladder = K.ladder(4)
    assert ladder[:3] == [sp.sqrt(5), sp.sqrt(8), sp.sqrt(221) / 5]
    assert K.lagrange(sp.GoldenRatio) == sp.sqrt(5) and K.lagrange(sp.sqrt(2)) == sp.sqrt(8)
    assert K.lagrange(K.value([], [2, 2, 1, 1])) == sp.sqrt(221) / 5 and K.step(sp.sqrt(221) / 5) == 3


def test_the_machines_numbers_on_the_ladder() -> None:
    """Only phi (step 1) and sqrt2 (step 2) sit on the ladder; sqrt3 (a body on a link), sqrt5, sqrt6 and the
    rapidities' sqrt15 numbers have Lagrange values above 3."""
    steps = {name: K.step(K.lagrange(x)) for name, (x, _) in K.MACHINE.items()}
    assert {n for n, s in steps.items() if s is not None} == {"phi", "sqrt2"}, steps
    assert steps["phi"] == 1 and steps["sqrt2"] == 2
    assert K.lagrange(sp.sqrt(3)) == 2 * sp.sqrt(3)
    assert all(K.lagrange(x) > 3 for n, (x, _) in K.MACHINE.items() if n not in ("phi", "sqrt2"))


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
