"""The sum over histories of physics.modem.screen.feynman, and what its matrix power collapses (the Feynman diagrams
page, site/feynman.html, leads with these three facts).

A line is a root that ticks, E_a -> eta(a) E_(wa) (the signed tick S); after a tick it may meet a standing root h with
<a, h> = -1 and turn into a + h with the sign c_h eps(a, h) (the corner table C). The line here is the left-handed
charged lepton L(-1); the standing roots are the neutral L and Lbar of the mass tests (masses.standing_higgs).

1. Feynman's sum over paths is a product of one-step kernels (Feynman, Rev. Mod. Phys. 20, 367 (1948); Feynman and
   Hibbs, Quantum Mechanics and Path Integrals (1965), the transfer-matrix form): the signed sum over every history
   of N ticks from a to b is the entry <b| ((1 + g C) S)^N |a>, order by order in g.
2. The cost collapses: the histories of a day multiply by a factor of tens with each order, the matrix power's work
   grows by one fixed step an order.
3. The signs cancel: of the histories that come back to the start, the signed sum keeps none at order two, about one
   in fifty at order four and about one in fifty thousand at order six; odd orders never come back.

Run: python -m physics.tests.modem.screen.test_feynman
"""
from __future__ import annotations

import sys

import numpy as np

from physics.machine.tick import DAY
from physics.math import kind as P
from physics.math.counts import HOUR
from physics.math.e8 import INDEX, ROOTS
from physics.modem.screen import feynman as F
from physics.observer.particles import masses as MS
from physics.tests.targets import run_module


def _start():
    """The left-handed charged lepton: the first root named L with charge -1 (the page's line)."""
    return next(p.root for p in P.all_particles() if p.name == "L" and p.charge == -1)


def _walked(n_ticks: int, k_max: int) -> tuple[np.ndarray, np.ndarray]:
    """Signed sums and counts per (order, end root), from the histories walked one by one."""
    a = np.zeros((k_max + 1, len(ROOTS)), dtype=np.int64)
    n = np.zeros_like(a)
    for k, sign, steps in F.histories_one_by_one(_start(), MS.standing_higgs(), n_ticks, k_max):
        a[k, steps[-1][0]] += sign
        n[k, steps[-1][0]] += 1
    return a, n


def test_feynmans_sum_over_histories_is_the_matrix_power() -> None:
    """Target (Feynman 1948; Feynman and Hibbs 1965): the sum over paths is the product of one-tick kernels. Every
    history walked one by one, an hour at orders 0 to 3 (21,031 histories) and a day at orders 0 to 2 (14,131), sums,
    for every order and every end root, to the matrix power's entry; counted without signs, to the unsigned power's.
    The whole series is the power of one tick's matrix: sum_k g^k A_k(a -> b; N) = <b| ((1 + g C) S)^N |a>."""
    start, H = _start(), MS.standing_higgs()
    M, Mu = F.standing_corners(H), F.corner_matrix(H, signed=False)
    for n_ticks, k_max, total in ((HOUR, 3, 21_031), (DAY, 2, 14_131)):
        a, n = _walked(n_ticks, k_max)
        assert int(n.sum()) == total
        assert np.array_equal(a, F.histories(start, M, n_ticks, k_max)[n_ticks])
        assert np.array_equal(n, F.histories(start, Mu, n_ticks, k_max, lifted=False)[n_ticks])
    S = F.tick()
    for g in (1, 2, -3):                                 # exact integers: the series closes at k = N
        v = np.zeros(len(ROOTS), dtype=object)
        v[INDEX[start]] = 1
        for _ in range(HOUR):
            v = S.astype(object) @ v
            v = v + g * (M.astype(object) @ v)
        A = F.histories(start, M, HOUR, HOUR)[HOUR]
        assert list(v) == [sum(int(A[k, b]) * g ** k for k in range(HOUR + 1)) for b in range(len(ROOTS))]


def test_the_matrix_power_collapses_the_cost() -> None:
    """The histories of a day with k corners, k = 0..6: 1; 150; 13,980; 652,960; 28,264,880; 734,653,920;
    19,636,425,536 (an hour: 1; 50; 1,460; 19,520; 219,360; 1,314,240; 7,076,992), each order more than twenty times
    the last. The matrix power sums them with N (k + 1) (240 + nnz(C)) multiply-adds through order k: 40,800 an order
    over a day (nnz(C) = 1,120), 285,600 through order six."""
    c = F.collapse(_start(), MS.standing_higgs(), DAY, 6)
    assert c.histories == (1, 150, 13_980, 652_960, 28_264_880, 734_653_920, 19_636_425_536)
    assert F.collapse(_start(), MS.standing_higgs(), HOUR, 6).histories == (
        1, 50, 1_460, 19_520, 219_360, 1_314_240, 7_076_992)
    assert all(b > 20 * a for a, b in zip(c.histories, c.histories[1:]))
    assert int(np.count_nonzero(F.standing_corners(MS.standing_higgs()))) == 1_120
    assert c.multiply_adds == tuple(40_800 * (k + 1) for k in range(7))
    assert c.multiply_adds[6] == 285_600
    assert c.histories[6] // c.multiply_adds[6] == 68_754   # histories per multiply-add at order six


def test_the_signs_cancel() -> None:
    """Of the histories of a day that come back to the start (1; 0; 1,050; 0; 1,001,840; 0; 532,035,868) the signed sum
    keeps 1; 0; 0; 0; 20,020; 0; 10,556: none at order two (525 plus, 525 minus), one in fifty at order four, one in
    about fifty thousand at order six; odd orders never come back, signed or not."""
    c = F.collapse(_start(), MS.standing_higgs(), DAY, 6)
    assert c.returning == (1, 0, 1_050, 0, 1_001_840, 0, 532_035_868)
    assert c.signed == (1, 0, 0, 0, 20_020, 0, 10_556)
    assert all(c.returning[k] == 0 and c.signed[k] == 0 for k in (1, 3, 5))
    assert c.returning[4] == 50 * c.signed[4] + 840
    assert c.returning[6] // c.signed[6] == 50_401
    signs = [s for k, s, steps in F.histories_one_by_one(_start(), MS.standing_higgs(), DAY, 2)
             if k == 2 and ROOTS[steps[-1][0]] == _start()]
    assert (signs.count(1), signs.count(-1)) == (525, 525)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
