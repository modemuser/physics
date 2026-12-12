"""Tests for physics.particles.masses (run 2311): the day's masses on the ring of five."""
from __future__ import annotations

import math
from collections import Counter

import numpy as np

from physics import particles as P
from physics.e8 import ROOTS
from physics.particles import feynman as F, masses as MS

PHI = (1 + math.sqrt(5)) / 2


def test_the_tick_moves_the_ring_by_one_and_keeps_names() -> None:
    sh = [MS.ring_shift(r) for r in ROOTS]
    assert Counter(s[1] for s in sh if s) == {1: 220}
    assert all(s[0] == P.particle(r).name for r, s in zip(ROOTS, sh) if s)


def test_electron_masses_are_the_ring_modes() -> None:
    """m^2 = 9 * {2 (k = 0), 15 + 4 phi (|k| = 1), 19 - 4 phi (|k| = 2)}; five L(-1) without a partner, one per mode."""
    M = F.corner_matrix(MS.standing_higgs(), True)
    D = MS.day(M)
    e = MS.select(lambda p: p.name == "e")
    L = MS.select(lambda p: p.name == "L" and p.charge == -1)
    ms = MS.masses_by_mode(D, e, L)
    want = {0: 18.0, 1: 9 * (15 + 4 * PHI), -1: 9 * (15 + 4 * PHI), 2: 9 * (19 - 4 * PHI), -2: 9 * (19 - 4 * PHI)}
    massive = [m for m in ms if m.m > 1e-9]
    assert sorted(m.k_left for m in massive) == [-2, -1, 0, 1, 2]
    assert all(abs(m.m ** 2 - want[m.k_left]) < 1e-8 for m in massive)
    assert sorted(m.k_left for m in ms if m.m <= 1e-9) == [-2, -1, 0, 1, 2]


def test_only_the_five_carrier_mixes_the_ring_modes() -> None:
    M = F.corner_matrix(MS.standing_higgs(), True)
    e = MS.select(lambda p: p.name == "e")
    L = MS.select(lambda p: p.name == "L" and p.charge == -1)
    for d in (1, 2, 3):
        MS.masses_by_mode(MS.day(M, 0.0, d), e, L)          # raises if the modes mix
    try:
        MS.masses_by_mode(MS.day(M, 0.0, 5), e, L)
        raise AssertionError("the five-carrier should mix the ring modes")
    except ValueError:
        pass



def test_the_tick_lifted_to_the_signs() -> None:
    """Run 2313: sigma(E_a) = eta(a) E_(Wa) is an automorphism (checked on every pair inside tick_signs); two classes:
    order 30 and order 60 with S^30 = (-1)^f (the weak doublets come back with a minus sign); S carries the corners,
    S M_h S^-1 = eta(h) M_(Wh); only the order-30 lift carries amplitudes on the standing roots."""
    from ..machine import tick
    S30, S60 = F.signed_tick(30), F.signed_tick(60)
    assert np.array_equal(np.linalg.matrix_power(S30, 30), np.eye(240, dtype=np.int64))
    d = np.diag(np.linalg.matrix_power(S60, 30))
    assert not np.array_equal(np.linalg.matrix_power(S60, 30), np.eye(240, dtype=np.int64))
    assert all(int(x) == (-1) ** (tick.day_sum(r) % 2) for x, r in zip(d, ROOTS))
    perm, eta = F.tick_perm(), F.tick_signs(30)
    from ..e8 import INDEX
    for h in ROOTS[::17]:
        Mh, Mw = F.corner_matrix([h]), F.corner_matrix([ROOTS[perm[INDEX[h]]]])
        assert np.array_equal(S30 @ Mh @ S30.T, eta[INDEX[h]] * Mw)
    H = MS.standing_higgs()
    assert len(F.standing_amplitudes(H, 30, 6)) == 20
    try:
        F.standing_amplitudes(H, 60, 6)
        raise AssertionError("the order-60 lift should not carry the standing roots")
    except ValueError:
        pass


def test_lifted_masses_closed_form_and_su5_relation() -> None:
    """Run 2313, the lifted tick and the carried amplitudes: electron by ring mode m = 15 sqrt10 (k = 0),
    15 tan(pi/5) (|k| = 1), 15 tan(2 pi/5) (|k| = 2); the down quark's masses are the electron's, once per colour
    (minimal SU(5): m_d = m_e); the up quark has the same |k| = 1, 2 masses and a massless k = 0 mode."""
    from fractions import Fraction as Fr
    S = F.signed_tick(30)
    c = F.standing_amplitudes(MS.standing_higgs(), 30, 6)
    D = MS.day(F.corner_matrix_with(c), tick=S)
    e = MS.select(lambda p: p.name == "e")
    L = MS.select(lambda p: p.name == "L" and p.charge == -1)
    want = {0: 15 * math.sqrt(10), 1: 15 * math.tan(math.pi / 5), 2: 15 * math.tan(2 * math.pi / 5)}
    ms = [m for m in MS.masses_by_mode(D, e, L, tick=S) if m.m > 1e-9]
    assert sorted(m.k_left for m in ms) == [-2, -1, 0, 1, 2]
    assert all(abs(m.m - want[abs(m.k_left)]) < 1e-9 for m in ms)
    sv = lambda R, C: np.sort(np.linalg.svd(MS.block(D, MS.select(R), MS.select(C)), compute_uv=False))
    me = sv(lambda p: p.name == "e", lambda p: p.name == "L" and p.charge == -1)
    md = sv(lambda p: p.name == "d", lambda p: p.name == "Q" and p.charge == Fr(-1, 3))
    mu = sv(lambda p: p.name == "u", lambda p: p.name == "Q" and p.charge == Fr(2, 3))
    assert np.allclose(md, np.sort(np.repeat(me, 3)))
    assert np.allclose(mu[:3], 0) and np.allclose(mu[3:], np.sort(np.repeat(me[me < 47], 3)))

if __name__ == "__main__":
    for n in ("test_the_tick_moves_the_ring_by_one_and_keeps_names", "test_electron_masses_are_the_ring_modes",
              "test_only_the_five_carrier_mixes_the_ring_modes", "test_the_tick_lifted_to_the_signs",
              "test_lifted_masses_closed_form_and_su5_relation"):
        globals()[n](); print("ok", n)
