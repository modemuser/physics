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
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from itertools import product
from fractions import Fraction

import numpy as np

from physics import config
from physics.math import alphabet, counts, cube, e8
from physics.math.e8 import ROOTS, act, icosian
from physics.machine.tick import tick_matrix
from physics.observer import spacetime
from physics.observer.spacetime import higher
from physics.tests.targets import expected_failure, run_module

N = 12


def _closure(gens) -> list:
    seen = {e8.I8.tobytes(): e8.I8}
    frontier = [e8.I8]
    while frontier:
        nxt = []
        for M in frontier:
            for g in gens:
                P = g @ M
                if P.tobytes() not in seen:
                    seen[P.tobytes()] = P
                    nxt.append(P)
        frontier = nxt
    return list(seen.values())


def _root_orbits(G) -> list[frozenset]:
    seen: set = set()
    out = []
    for r in ROOTS:
        if r not in seen:
            o = frozenset(act(M, r) for M in G)
            seen |= o
            out.append(o)
    return out


def _light_roots(n: int = N) -> set[tuple[int, ...]]:
    """+-(n_j + e): the null links of E_n plus a root of E8 (CRY-576's steps at n = 12)."""
    out: set[tuple[int, ...]] = set()
    for link in spacetime.null_links(n):
        for e in ROOTS:
            v = tuple(a + b for a, b in zip(link, tuple(e) + (0,) * (n - 8)))
            out |= {v, tuple(-x for x in v)}
    return out


def _parabolic_d5() -> list:
    return _closure([e8.S[k] for k in range(1, 6)])


def _mixed_clocks() -> list:
    W, H = tick_matrix(), icosian.hubless_turn()
    return _closure([np.linalg.matrix_power(W, 15), np.linalg.matrix_power(H, 6)])


def _orbit_profile(G) -> list[tuple[int, int]]:
    return sorted(Counter(len(o) for o in _root_orbits(G)).items())


def test_the_weyl_group_of_e5_is_1920() -> None:
    """|W(E5)| = |W(D5)| = 2^4 5! = 1920, the first five nodes (D5) generating it; by orbit and stabiliser
    |W(E5)| = 16 |W(E4)|, the sixteen the orbit of the fifth fundamental weight, |W(E4)| = 5! = beth: 1920 = 4^2 beth."""
    assert e8.weyl_order(5) == 1920 == 2 ** 4 * math.factorial(5) == len(_parabolic_d5())
    assert e8.storey_orbit_sizes()[5] == 16 == 4 ** 2 and e8.weyl_order(4) == alphabet.BETH == 120
    assert e8.weyl_order(5) == 4 ** 2 * alphabet.BETH == 4 ** 3 * alphabet.DALETH


def test_e12_has_1920_light_roots() -> None:
    """The four null links n_j (Gram I - J) plus E8's 240 roots, both signs: 1920 vectors, all of norm 2 in E12's form
    (real roots whose spacetime part is null); at E_n the same set has 480 (n - 8) members, so 1920 needs n = 12."""
    L = _light_roots()
    assert len(L) == 1920 == 2 * higher.link_count(N) * counts.ROOT_COUNT
    assert {spacetime.form(N, v, v) for v in L} == {Fraction(2)}
    assert [len(_light_roots(n)) for n in (10, 11, 12, 13)] == [480 * (n - 8) for n in (10, 11, 12, 13)]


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


def test_no_group_of_1920_has_one_orbit_on_the_light_roots() -> None:
    """Both groups of order 1920 turn E8's part only (the links are orthogonal to E8): their orbits on the 1920 light
    roots are eight copies of their orbits on the 240, the longest 40. A count of the same size, not one orbit."""
    for G in (_parabolic_d5(), _mixed_clocks()):
        assert max(len(o) for o in _root_orbits(G)) == 40


def test_e8s_coxeter_element_cuts_the_light_roots_into_64_days() -> None:
    """E8's own Coxeter element (eight reflections, order 30) has 8 free rings of 30 on the 240 roots, so 2 x 4 x 8 = 64
    free rings of a day on the 1920 light roots: 1920 = 4^3 daleth, the 64 being the sign, the link and E8's ring
    (not one 4 per direction of space). The tick (nine reflections) is not free: rings of 2 to 30."""
    c8 = e8.word((1, 2, 3, 4, 5, 6, 7, 8))
    assert Counter(len(o) for o in e8.orbits(c8)) == {alphabet.DALETH: 8}
    assert 2 * higher.link_count(N) * 8 == 64 == 4 ** 3 and 64 * alphabet.DALETH == 1920
    assert Counter(len(o) for o in e8.orbits(tick_matrix())) == {15: 6, 5: 6, 10: 4, 30: 2, 6: 2, 3: 2, 2: 1}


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
    package's hypercube over its four units (cube.UNITS). A reading of the 16 (Tom's guide, 1920 = 16 beth = the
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


@expected_failure("no step forces it (run 2762): |W(D5)|, E12's 1920 light roots and <w^15, H^6> are 1920, the third "
                  "a D5 reflection group, but no action ties any of them to the Hubble sphere's count; best lead: the "
                  "light roots, 2 (n - 8) 240, one proton mass per light root times Dirac's count")
def test_target_the_universe_count_is_a_count_of_the_structure() -> None:
    """Target: the universe's count N alpha_G^2 (N = c^3/(2 G H m_p), the Hubble sphere's mass in proton masses) is a
    count of the structure, not read from Planck's H0: produced by a package function of E8 and E12, and no longer held
    in config as a put-in."""
    from physics.observer import cosmos
    assert cosmos.universe_combinations_from_structure() == config.get("universe_combinations")
    assert config.setting("universe_combinations").kind != "put in"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
