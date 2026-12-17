"""Where the universe's 1920 comes from (run 2762): the structural counts that are 1920, and the target that the
universe's count N alpha_G^2 is one of them for a reason, not read from Planck's H0 (config universe_combinations,
put in by run 2532, CRY-NEW-352).

The observer's part of tests/math/test_universe_count.py (18 Dec: math reads nothing of physics, and a test that reads
the observer stands under tests/observer); the math stays in tests/math/test_universe_count.py."""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics import config
from physics.math import alphabet, counts, e8
from physics.math.e8 import ROOTS
from physics.machine.tick import tick_matrix
from physics.observer import spacetime
from physics.observer.spacetime import higher
from physics.tests.targets import expected_failure, run_module


N = 12


def _light_roots(n: int = N) -> set[tuple[int, ...]]:
    """+-(n_j + e): the null links of E_n plus a root of E8 (CRY-576's steps at n = 12)."""
    out: set[tuple[int, ...]] = set()
    for link in spacetime.null_links(n):
        for e in ROOTS:
            v = tuple(a + b for a, b in zip(link, tuple(e) + (0,) * (n - 8)))
            out |= {v, tuple(-x for x in v)}
    return out


def test_e12_has_1920_light_roots() -> None:
    """The four null links n_j (Gram I - J) plus E8's 240 roots, both signs: 1920 vectors, all of norm 2 in E12's form
    (real roots whose spacetime part is null); at E_n the same set has 480 (n - 8) members, so 1920 needs n = 12."""
    L = _light_roots()
    assert len(L) == 1920 == 2 * higher.link_count(N) * counts.ROOT_COUNT
    assert {spacetime.form(N, v, v) for v in L} == {Fraction(2)}
    assert [len(_light_roots(n)) for n in (10, 11, 12, 13)] == [480 * (n - 8) for n in (10, 11, 12, 13)]


def test_e8s_coxeter_element_cuts_the_light_roots_into_64_days() -> None:
    """E8's own Coxeter element (eight reflections, order 30) has 8 free rings of 30 on the 240 roots, so 2 x 4 x 8 = 64
    free rings of a day on the 1920 light roots: 1920 = 4^3 daleth, the 64 being the sign, the link and E8's ring
    (not one 4 per direction of space). The tick (nine reflections) is not free: rings of 2 to 30."""
    c8 = e8.word((1, 2, 3, 4, 5, 6, 7, 8))
    assert Counter(len(o) for o in e8.orbits(c8)) == {alphabet.DALETH: 8}
    assert 2 * higher.link_count(N) * 8 == 64 == 4 ** 3 and 64 * alphabet.DALETH == 1920
    assert Counter(len(o) for o in e8.orbits(tick_matrix())) == {15: 6, 5: 6, 10: 4, 30: 2, 6: 2, 3: 2, 2: 1}


@expected_failure("no step forces it (run 2762): |W(D5)|, E12's 1920 light roots and <w^15, H^6> are 1920, the third "
                  "a D5 reflection group, but no action ties any of them to the Hubble sphere's count; best lead: the "
                  "light roots, 2 (n - 8) 240, one proton mass per light root times Dirac's count")
def test_target_the_universe_count_is_a_count_of_the_structure() -> None:
    """Target: the universe's count N alpha_G^2 (N = c^3/(2 G H m_p), the Hubble sphere's mass in proton masses) is a
    count of the structure, not read from Planck's H0: produced by a package function of E8 and E12, and no longer held
    in config as a put-in or an ansatz (since 16 Dec the 1920 is an ansatz: built from E8 as |W(E5)|, but chosen)."""
    from physics.observer import cosmos
    assert cosmos.universe_combinations_from_structure() == config.get("universe_combinations")
    assert config.setting("universe_combinations").kind not in ("put in", "ansatz")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
