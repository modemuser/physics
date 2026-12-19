"""The sum over histories of physics.modem.screen.feynman, and what its matrix power collapses (the Feynman diagrams
page, site/feynman.html, leads with these three facts).

A line is a root that ticks, E_a -> eta(a) E_(wa) (the signed tick S); after a tick it may meet a standing root h with
<a, h> = -1 and turn into a + h with the sign c_h eps(a, h) (the corner table C). Two lines: the electron's first
right root e with the photon's twelve roots as corners (the anomalous moment's line, observer.particles.anomalous_moment;
two corners are one loop, alpha), and the left-handed charged lepton L(-1) with the neutral L and Lbar of the mass
tests (masses.standing_higgs; the page's drawn diagrams).

1. Feynman's sum over paths is a product of one-step kernels (Feynman, Rev. Mod. Phys. 20, 367 (1948); Feynman and
   Hibbs, Quantum Mechanics and Path Integrals (1965), the transfer-matrix form): the signed sum over every history
   of N ticks from a to b is the entry <b| ((1 + g C) S)^N |a>, order by order in g.
2. The cost collapses: the histories of a day multiply by a factor of tens with each order, the matrix power's work
   grows by one fixed step an order.
Beside them, the growth of QED's own work per loop order (the published diagram counts of the electron's anomalous
moment, physics.data.published) against the package's two growth laws.

3. The signs cancel: of the histories that come back to the start, the signed sum keeps none at order two, about one
   in fifty at order four and about one in fifty thousand at order six; odd orders never come back.

Run: python -m physics.tests.modem.screen.test_feynman
"""
from __future__ import annotations

import math
import sys

import numpy as np

from physics.data import published

from physics.machine.tick import DAY
from physics.math import kind as P
from physics.math.counts import HOUR
from physics.math.e8 import INDEX, ROOTS
from physics.modem.screen import feynman as F
from physics.observer import dictionary
from physics.observer.particles import anomalous_moment as A
from physics.observer.particles import masses as MS
from physics.tests.targets import run_module


def _start():
    """The left-handed charged lepton: the first root named L with charge -1 (the drawn diagrams' line)."""
    return next(p.root for p in P.all_particles() if dictionary.name(p) == "L" and p.charge == -1)


def _higgs() -> dict:
    return F.standing_amplitudes(MS.standing_higgs(), DAY, 6)


def _photon() -> dict:
    return {h: 1 for h in A.photon_roots()}


def _lines():
    """(start, amplitudes): the electron with the photon's corners, the L(-1) with the standing doublet's."""
    return ((A.lines()["e"][0], _photon()), (_start(), _higgs()))


def _walked(start, amplitudes, n_ticks: int, k_max: int) -> tuple[np.ndarray, np.ndarray]:
    """Signed sums and counts per (order, end root), from the histories walked one by one."""
    a = np.zeros((k_max + 1, len(ROOTS)), dtype=np.int64)
    n = np.zeros_like(a)
    for k, sign, steps in F.histories_one_by_one(start, amplitudes, n_ticks, k_max):
        a[k, steps[-1][0]] += sign
        n[k, steps[-1][0]] += 1
    return a, n


def test_feynmans_sum_over_histories_is_the_matrix_power() -> None:
    """Target (Feynman 1948; Feynman and Hibbs 1965): the sum over paths is the product of one-step kernels. On both
    lines every history walked one by one (the electron: 4,241 over an hour at orders 0 to 3 and 3,601 over a day at
    orders 0 to 2; the L(-1): 21,031 and 14,131) sums, for every order and every end root, to the matrix power's entry;
    counted without signs, to the unsigned power's. The whole series is the power of one tick's matrix:
    sum_k g^k A_k(a -> b; N) = <b| ((1 + g C) S)^N |a>."""
    S = F.tick()
    for (start, amp), totals in zip(_lines(), ((4_241, 3_601), (21_031, 14_131))):
        M = F.corner_matrix_with(amp)
        Mu = F.corner_matrix_with({h: 1 for h in amp}, signed=False)
        for (n_ticks, k_max), total in zip(((HOUR, 3), (DAY, 2)), totals):
            a, n = _walked(start, amp, n_ticks, k_max)
            assert int(n.sum()) == total
            assert np.array_equal(a, F.histories(start, M, n_ticks, k_max)[n_ticks])
            assert np.array_equal(n, F.histories(start, Mu, n_ticks, k_max, lifted=False)[n_ticks])
        A_ = F.histories(start, M, HOUR, HOUR)[HOUR]
        for g in (1, 2, -3):                             # exact integers: the series closes at k = N
            v = np.zeros(len(ROOTS), dtype=object)
            v[INDEX[start]] = 1
            for _ in range(HOUR):
                v = S.astype(object) @ v
                v = v + g * (M.astype(object) @ v)
            assert list(v) == [sum(int(A_[k, b]) * g ** k for k in range(HOUR + 1)) for b in range(len(ROOTS))]
    assert np.array_equal(F.corner_matrix_with(_photon()), A.photon_corners())
    assert np.array_equal(F.corner_matrix_with(_higgs()), F.standing_corners(MS.standing_higgs()))


def test_the_matrix_power_collapses_the_cost() -> None:
    """The electron's histories over a day with k corners, k = 0..6 (tree, one loop at k = 2, two at 4, three at 6):
    1; 120; 3,480; 129,920; 1,753,920; 36,481,536; 304,012,800 (anomalous_moment.history_counts counts the same); the
    L(-1)'s: 1; 150; 13,980; 652,960; 28,264,880; 734,653,920; 19,636,425,536 (an hour: 1; 50; 1,460; 19,520; 219,360;
    1,314,240; 7,076,992). The matrix power sums them with N (k + 1) (240 + nnz(C)) multiply-adds through order k:
    over a day 27,360 an order on the electron (nnz(C) = 672), 40,800 on the L(-1) (nnz(C) = 1,120)."""
    e, L = (F.collapse(start, amp, DAY, 6) for start, amp in _lines())
    assert e.histories == (1, 120, 3_480, 129_920, 1_753_920, 36_481_536, 304_012_800)
    assert list(e.histories) == A.history_counts(A.lines()["e"][0], DAY, 6)[1]
    assert L.histories == (1, 150, 13_980, 652_960, 28_264_880, 734_653_920, 19_636_425_536)
    assert F.collapse(_start(), _higgs(), HOUR, 6).histories == (1, 50, 1_460, 19_520, 219_360, 1_314_240, 7_076_992)
    assert int(np.count_nonzero(A.photon_corners())) == 672
    assert int(np.count_nonzero(F.standing_corners(MS.standing_higgs()))) == 1_120
    assert e.multiply_adds == tuple(27_360 * (k + 1) for k in range(7))
    assert L.multiply_adds == tuple(40_800 * (k + 1) for k in range(7))
    assert e.histories[6] // e.multiply_adds[6] == 1_587     # single histories per multiply-add at three loops
    assert L.histories[6] // L.multiply_adds[6] == 68_754
    assert [b // a for a, b in zip(e.histories[::2], e.histories[2::2])] == [3_480, 504, 173]   # a loop more
    assert all(b > 20 * a for a, b in zip(L.histories, L.histories[1:]))


def test_the_signs_cancel() -> None:
    """Of the electron's histories that come back to it over a day (1; 0; 1,740; 0; 548,100; 0; 66,502,800) the signed
    sum keeps 1; 0; 60; 0; 1,458; 0; 18,554: one in 29 at one loop, one in about 376 at two, one in about 3,584 at three.
    On the L(-1) (1; 0; 1,050; 0; 1,001,840; 0; 532,035,868) it keeps 1; 0; 0; 0; 20,020; 0; 10,556: none at order two
    (525 plus, 525 minus), one in fifty at order four, one in about fifty thousand at order six. Odd orders never come
    back, signed or not."""
    e, L = (F.collapse(start, amp, DAY, 6) for start, amp in _lines())
    assert e.returning == (1, 0, 1_740, 0, 548_100, 0, 66_502_800)
    assert list(e.returning) == A.history_counts(A.lines()["e"][0], DAY, 6)[0]
    assert e.signed == (1, 0, 60, 0, 1_458, 0, 18_554)
    assert [e.returning[k] // e.signed[k] for k in (2, 4, 6)] == [29, 375, 3_584]
    assert L.returning == (1, 0, 1_050, 0, 1_001_840, 0, 532_035_868)
    assert L.signed == (1, 0, 0, 0, 20_020, 0, 10_556)
    assert L.returning[4] == 50 * L.signed[4] + 840
    assert L.returning[6] // L.signed[6] == 50_401
    for c in (e, L):
        assert all(c.returning[k] == 0 and c.signed[k] == 0 for k in (1, 3, 5))
    signs = [s for k, s, steps in F.histories_one_by_one(_start(), _higgs(), DAY, 2)
             if k == 2 and ROOTS[steps[-1][0]] == _start()]
    assert (signs.count(1), signs.count(-1)) == (525, 525)


def qed_diagrams() -> list[int]:
    """QED's vertex diagrams of the electron's anomalous moment at 1 to 5 loops, as published (physics.data.published)."""
    return [int(published.value(f"qed_ae_diagrams_loops_{n}")) for n in range(1, 6)]


def test_the_electrons_histories_are_a_binomial_times_its_corners() -> None:
    """The package's two growth laws, pinned on its own counts. On the electron's line the e root, once ticked, meets 4
    of the photon's roots and the root it turns into meets 2, on every tick, so the histories with k corners in N ticks
    are exactly C(N, k) 4^ceil(k/2) 2^floor(k/2), about C(N, k) (2 sqrt 2)^k: exponential in k while k << N (an hour,
    a day and two days, k = 0..10). On the L(-1) no root meets more than 10 standing roots: at most C(N, k) 10^k. The
    matrix power's work is N (k + 1) (240 + nnz C): linear in the order and in the window."""
    e, amp = _lines()[0]
    M, perm = F.corner_matrix_with(amp), F.tick_perm()
    first = int(np.count_nonzero(M[:, perm[INDEX[e]]]))
    turned = {int(np.count_nonzero(M[:, perm[j]])) for j in np.flatnonzero(M[:, perm[INDEX[e]]])}
    assert (first, turned) == (4, {2})
    for n in (HOUR, DAY, 2 * DAY):
        c = F.collapse(e, amp, n, 10)
        assert c.histories == tuple(math.comb(n, k) * first ** ((k + 1) // 2) * 2 ** (k // 2) for k in range(11))
        assert c.multiply_adds == tuple(n * (k + 1) * (len(ROOTS) + int(np.count_nonzero(M))) for k in range(11))
    L = F.collapse(_start(), _higgs(), DAY, 6)
    c_max = int(np.count_nonzero(F.corner_matrix_with(_higgs()), axis=0).max())
    assert c_max == 10 and all(h <= math.comb(DAY, k) * c_max ** k for k, h in enumerate(L.histories))
    assert F.collapse(e, amp, 2 * DAY, 6).multiply_adds == tuple(2 * m for m in F.collapse(e, amp, DAY, 6).multiply_adds)


def test_qeds_diagrams_grow_factorially_and_the_histories_by_a_falling_factor() -> None:
    """QED's diagrams for the electron's moment, 1, 7, 72, 891, 12,672 at 1 to 5 loops (Schwinger 1948; Petermann,
    Sommerfield 1957; Laporta, Remiddi 1996; Laporta 2017; Aoyama, Hayakawa, Kinoshita, Nio 2012), grow by a factor that
    itself grows with each loop (7, 10, 12, 14: factorial growth, Dyson 1952), each diagram a multi-loop integral. The
    electron's histories over a day grow by a factor that falls with each loop (3,480, 504, 173, 78, 41), each history
    an integer, and the work by one fixed step. Different objects: what is shared is the order in the coupling, two
    corners a loop."""
    q = qed_diagrams()
    assert q == [1, 7, 72, 891, 12_672]
    qr = [b / a for a, b in zip(q, q[1:])]
    assert all(y > x for x, y in zip(qr, qr[1:])) and [int(r) for r in qr] == [7, 10, 12, 14]
    c = F.collapse(_lines()[0][0], _photon(), DAY, 10)
    loops = c.histories[::2]
    hr = [b // a for a, b in zip(loops, loops[1:])]
    assert hr == [3_480, 504, 173, 78, 41] and all(y < x for x, y in zip(hr, hr[1:]))
    assert len({b - a for a, b in zip(c.multiply_adds, c.multiply_adds[1:])}) == 1


def test_the_ticks_permutation_and_the_day_vector_are_made_once_for_each_tick() -> None:
    """Shaken (18 Dec): the tick's permutation of the 240 roots and the day vector b = sum_t w^-t theta are properties of
    the tick; they were made again at every call (12 000 permutations for one steady part, 220 000 day vectors for one
    count of meetings). Each is made once for a tick, cannot be written to, and follows the tick: under the other tick
    element (config tick_element) both are that element's, and the nine reflections' again afterwards."""
    from physics import config
    from physics.machine import tick
    from physics.math.e8 import THETA, act, inner, word
    from physics.modem import day_sums
    perm, b = F.tick_perm(), day_sums.day_vector()
    assert F.tick_perm() is perm and day_sums.day_vector() is b
    assert not perm.flags.writeable
    w = tick.tick_matrix()
    assert [int(k) for k in perm] == [INDEX[act(w, r)] for r in ROOTS]
    assert all(day_sums.day_sum(r) == sum(inner(act(np.linalg.matrix_power(w, t), r), THETA) for t in range(DAY))
               for r in ROOTS[:12])
    with config.override(tick_element="eight reflections"):
        w8 = tick.tick_matrix()
        assert not np.array_equal(w8, w)
        assert [int(k) for k in F.tick_perm()] == [INDEX[act(w8, r)] for r in ROOTS]
        winv = word(tuple(reversed(tick.applied())))
        x, b8 = np.array(THETA, dtype=np.int64), np.zeros(len(THETA), dtype=np.int64)
        for _ in range(DAY):
            b8, x = b8 + x, winv @ x
        assert day_sums.day_vector() == tuple(int(v) for v in b8) != b
    assert F.tick_perm() is perm and day_sums.day_vector() is b


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
