"""Where the universe's 1920 comes from (run 2762): the structural counts that are 1920, and the target that the
universe's count N alpha_G^2 is one of them for a reason, not read from Planck's H0 (config universe_combinations,
put in by run 2532, CRY-NEW-352).

The machine's part of tests/math/test_universe_count.py (18 Dec: math reads nothing of physics, and a test that reads
the machine stands under tests/machine); the math stays in tests/math/test_universe_count.py."""
from __future__ import annotations

import sys
from collections import Counter

import numpy as np

from physics.math import e8
from physics.math.e8 import ROOTS, act, icosian
from physics.machine.tick import tick_matrix
from physics.tests.targets import run_module
from physics.tests.math.test_universe_count import _parabolic_d5


def _closure(gens) -> list:
    return e8.generated_group(gens)


def _root_orbits(G) -> list[frozenset]:
    seen: set = set()
    out = []
    for r in ROOTS:
        if r not in seen:
            o = frozenset(act(M, r) for M in G)
            seen |= o
            out.append(o)
    return out


def _mixed_clocks() -> list:
    W, H = tick_matrix(), icosian.hubless_turn()
    return _closure([np.linalg.matrix_power(W, 15), np.linalg.matrix_power(H, 6)])


def _orbit_profile(G) -> list[tuple[int, int]]:
    return sorted(Counter(len(o) for o in _root_orbits(G)).items())


def test_the_mixed_clock_group_is_a_d5_reflection_group() -> None:
    """<w^15, H^6> has order 1920; its orbit of 40 roots is a D5 (closed, 40 roots, its reflections generate the whole
    group); it fixes a rank-3 space holding 12 roots (an A3); its orbits on the 240 are those of the parabolic W(E5):
    40 once, 16 eight times, 10 six times, 1 twelve times."""
    G = _mixed_clocks()
    assert len(G) == 1920
    profile = [(1, 12), (10, 6), (16, 8), (40, 1)]
    assert _orbit_profile(G) == _orbit_profile(_parabolic_d5()) == profile
    big = next(o for o in _root_orbits(G) if len(o) == 40)
    refl = [np.eye(8, dtype=np.int64) - np.outer(np.array(r), np.array(r) @ e8.CARTAN) for r in big]
    assert {M.tobytes() for M in _closure(refl)} == {M.tobytes() for M in G}
    fixed = 8 - np.linalg.matrix_rank(np.vstack([M - e8.I8 for M in G]).astype(float))
    assert fixed == 3 and sum(1 for o in _root_orbits(G) if len(o) == 1) == 12


def test_neither_group_of_1920_has_one_orbit_on_the_light_roots() -> None:
    """Both groups of order 1920 turn E8's part only (the links are orthogonal to E8): their orbits on the 1920 light
    roots are eight copies of their orbits on the 240, the longest 40. A count of the same size, not one orbit."""
    for G in (_parabolic_d5(), _mixed_clocks()):
        assert max(len(o) for o in _root_orbits(G)) == 40


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
