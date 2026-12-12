"""Tests for physics.membrane: the tick's steady part and three sub-screens (run 2297).
Run: .venv/bin/python -m physics.tests.test_membrane
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from .. import feynman, membrane
from ..e8 import ROOTS
from ..labels import tick_frame_label
from ..tick import day_sum, rings

SLOW: list[str] = ["test_carrier_days_add_up", "test_observer_limits", "test_focus_limits"]


def test_ramanujan_sums() -> None:
    assert [membrane.ramanujan(3, t) for t in range(6)] == [2, -1, -1, 2, -1, -1]
    assert [membrane.ramanujan(5, t) for t in range(6)] == [4, -1, -1, -1, -1, 4]
    assert all(sum(membrane.ramanujan(d, t) for d in membrane.DIVISORS_30) == (30 if t % 30 == 0 else 0) for t in range(60))


def test_ranks() -> None:
    assert [membrane.rank(d) for d in membrane.CARRIERS] == [1, 1, 2, 4]


def test_brightness_adds_to_two_and_steady_is_day_sum() -> None:
    for a in ROOTS:
        b = membrane.brightness(a)
        assert sum(b.values()) == 2
        assert b[1] == Fraction(day_sum(a) ** 2, 30)


def test_period_is_ring_length() -> None:
    length = {r: len(ring) for ring in rings() for r in ring}
    assert all(membrane.period(a) == length[a] for a in ROOTS)


def test_carrier_days_add_up() -> None:
    vac = [r for r in ROOTS if tick_frame_label(r).kind in ("L", "Lbar") and tick_frame_label(r).charge == 0]
    M = feynman.corner_matrix(vac, True)
    perm = feynman.tick_perm()
    total = sum((membrane.carrier_day(M, perm, d) for d in membrane.DIVISORS_30), np.zeros_like(M))
    assert np.array_equal(total, 30 * M)



def test_fisheye_rest_and_edge() -> None:
    a = next(r for r in ROOTS if membrane.brightness(r)[5] == 0)
    assert membrane.fisheye(a, 5) == 4


def test_observer_limits() -> None:
    vac = [r for r in ROOTS if tick_frame_label(r).kind in ("L", "Lbar") and tick_frame_label(r).charge == 0]
    corners = {h: feynman.corner_matrix([h], True) for h in vac}
    perm = feynman.tick_perm()
    M = sum((m for m in corners.values()), np.zeros((240, 240), dtype=np.int64))
    assert np.allclose(membrane.observed_day(corners, perm, lambda h, p: 1.0), 30 * M)
    D1 = membrane.carrier_day(M, perm, 1)
    assert np.allclose(membrane.observed_day(corners, perm, lambda h, p: 0.0), D1)
    assert np.allclose(membrane._carrier_day_float(M.astype(float), perm, 5), membrane.carrier_day(M, perm, 5))



def test_lowest_harmonics_are_twice_the_carrier() -> None:
    assert {d: membrane.lowest_harmonic(d) for d in (2, 3, 5)} == {2: 2, 3: 6, 5: 10}


def test_focus_limits() -> None:
    vac = [r for r in ROOTS if tick_frame_label(r).kind in ("L", "Lbar") and tick_frame_label(r).charge == 0]
    M = feynman.corner_matrix(vac, True)
    perm = feynman.tick_perm()
    days = {d: membrane.carrier_day(M, perm, d) for d in membrane.DIVISORS_30}
    m = {2: 2, 3: 6, 5: 10}
    assert np.allclose(membrane.focused_day(days, 0.0, m), 30 * M)
    assert np.allclose(membrane.focused_day(days, 40.0, m), days[1])



def test_observer_depth_is_a_given_setting() -> None:
    from .. import config
    s = config.setting("observer_depth")
    assert s.kind == "given" and abs(1 / np.cosh(s.value) ** 2 - 8 / 9) < 1e-12


def test_light_state_exact_and_tools() -> None:
    from fractions import Fraction as Fr
    from ..labels import old_label as O
    from ..hinge import from_counts, alpha_omega_from_u, clock, ruler
    vac = [r for r in ROOTS if O(r).kind == "Higgs_10_6" and O(r).charge == 0]
    left = [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == "e" and O(r).generation == g]
    right = [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == "-e^c" and O(r).generation == -g]
    M = feynman.corner_matrix(vac, True); perm = feynman.tick_perm()
    from ..e8 import INDEX
    ri, ci = [INDEX[b] for b in right], [INDEX[a] for a in left]
    days = {d: membrane.carrier_day(M, perm, d)[np.ix_(ri, ci)] for d in membrane.DIVISORS_30}
    v, w, c2 = membrane.light_state(days[1], days[2])
    assert c2 == membrane.LIGHT_MASS_C2 == Fr(242, 5)
    assert v[0] == 0 and v[2] == 0 and v[1] == -v[3]            # copies 2 and 4 crosswise
    for y in (8.0, 10.0):                                        # the full focus agrees to first order
        s = membrane.observer_masses(days, y)[-1]
        assert abs(s / membrane.light_mass(float(np.tanh(y))) - 1) < 1e-3
    for u in (Fr(1, 3), Fr(3, 5), Fr(99, 101)):                  # interval = 4 alpha omega = N psi^2
        a, o = alpha_omega_from_u(u)
        assert 1 - u * u == 4 * a * o == clock(u) * ruler(u)
        assert membrane.light_mass_squared_from_shares(a, o) == c2 * (1 - u * u) ** 2
    assert abs(membrane.light_mass_from_counts(1, 2) - membrane.light_mass(Fr(1, 3))) < 1e-12


if __name__ == "__main__":
    for name, f in list(globals().items()):
        if name.startswith("test_") and callable(f):
            f()
            print("ok", name)
