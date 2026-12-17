"""Where the universe's 1920 comes from (run 2762): the structural counts that are 1920, and the target that the
universe's count N alpha_G^2 is one of them for a reason, not read from Planck's H0 (config universe_combinations,
put in by run 2532, CRY-NEW-352).

Facts (guards, maths of the package's own objects):
  |W(E5)| = |W(D5)| = 2^4 5! = 16 x |W(E4)| = 16 beth;
  E12's light roots +-(n_j + e), n_j the four null links, e the 240 roots of E8: 1920 = 2 (n - 8) 240 at n = 12, all
  of norm 2; 480 (n - 8) at E_n;
  <w^15, H^6> (the tick's clock of two, the hub-less turn's clock of five) has order 1920 and is the reflection group
  of a D5 inside E8: its 40-root orbit is a D5, it fixes the A3 beside it, and its orbits on the 240 are those of the
  parabolic W(E5);
  E8's own Coxeter element (eight reflections) cuts the 1920 light roots into 64 free rings of 30: 1920 = 4^3 daleth;
  the tick itself (nine reflections) does not (its rings on the 240 are 2 to 30 long).
None of the three groups of order 1920 acts on the light roots with one orbit: they turn E8's part only, so their
orbits on the 1920 are copies of their orbits on the 240, at most 40 long. The three 1920s share a number; no action
found makes them one count.

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the machine or the
observer stand in tests/machine/test_universe_count_machine.py and tests/observer/test_universe_count_observer.py; here
stays what is math alone.
"""
from __future__ import annotations

import math
import sys
from itertools import product

from physics.math import alphabet, cube, e8
from physics.tests.targets import run_module


def _parabolic_d5() -> list:
    return e8.parabolic_group(range(1, 6))


def test_the_weyl_group_of_e5_is_1920() -> None:
    """|W(E5)| = |W(D5)| = 2^4 5! = 1920, the first five nodes (D5) generating it; by orbit and stabiliser
    |W(E5)| = 16 |W(E4)|, the sixteen the orbit of the fifth fundamental weight, |W(E4)| = 5! = beth: 1920 = 4^2 beth."""
    assert e8.weyl_order(5) == 1920 == 2 ** 4 * math.factorial(5) == len(_parabolic_d5())
    assert e8.storey_orbit_sizes()[5] == 16 == 4 ** 2 and e8.weyl_order(4) == alphabet.BETH == 120
    assert e8.weyl_order(5) == 4 ** 2 * alphabet.BETH == 4 ** 3 * alphabet.DALETH


def _d5_orbit(node: int) -> list[tuple[int, ...]]:
    """The W(E5) orbit of the fundamental weight of `node` (1..5), in Dynkin labels, by the five reflections."""
    C = e8.CARTAN[:5, :5]
    start = tuple(1 if i == node - 1 else 0 for i in range(5))
    seen, frontier = {start}, [start]
    while frontier:
        nxt = []
        for lam in frontier:
            for k in range(5):
                mu = tuple(lam[j] - lam[k] * int(C[k, j]) for j in range(5))
                if mu not in seen:
                    seen.add(mu)
                    nxt.append(mu)
        frontier = nxt
    return sorted(seen)


def test_the_sixteen_of_w_e5_are_the_hypercubes_corners() -> None:
    """The 16 in |W(E5)| = 16 |W(E4)| is the orbit of omega_5, a spinor of D5: in the orthonormal frame of the vector
    weights (the orbit of omega_1, ten vectors +-eps_i) its members are (+-1/2)^5 with an even count of minus signs,
    so the first four signs fix the fifth, and dropping it maps the sixteen one to one onto the corners (+-1)^4 of the
    package's hypercube over its four units (cube.UNITS). A reading of the 16 (the owner's guide, 1920 = 16 beth = the
    hypercube's corners x a year); no step derives the Hubble sphere's count from it."""
    Ci = e8.exact_inverse(e8.CARTAN[:5, :5].tolist())
    dot = lambda a, b: sum(a[i] * Ci[i][j] * b[j] for i in range(5) for j in range(5))
    vec = _d5_orbit(1)
    assert len(vec) == 10 and all(tuple(-x for x in v) in vec for v in vec)
    eps = sorted({max(v, tuple(-x for x in v)) for v in vec})
    assert [[dot(a, b) for b in eps] for a in eps] == [[int(i == j) for j in range(5)] for i in range(5)]
    spin = _d5_orbit(5)
    assert len(spin) == 16 == e8.storey_orbit_sizes()[5] == e8.weyl_order(5) // e8.weyl_order(4)
    signs = [tuple(int(2 * dot(s, e)) for e in eps) for s in spin]
    assert all(set(map(abs, t)) == {1} for t in signs) and len({math.prod(t) for t in signs}) == 1
    corners = {t[:4] for t in signs}
    assert len(corners) == 16 and corners == set(product((-1, 1), repeat=len(cube.UNITS)))
    assert len(corners) * alphabet.BETH == 1920


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
