"""Tests for physics.modem.modulation: the tick's steady part and three sub-screens (run 2297).
Run: .venv/bin/python -m physics.tests.test_modem
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from physics.particles import feynman
from physics.modem import lens, modulation
from physics import particles
from physics.e8 import ROOTS
from physics.machine.tick import day_sum, rings

SLOW: list[str] = ["test_carrier_days_add_up", "test_observer_limits", "test_focus_limits"]


def test_ramanujan_sums() -> None:
    assert [modulation.ramanujan(3, t) for t in range(6)] == [2, -1, -1, 2, -1, -1]
    assert [modulation.ramanujan(5, t) for t in range(6)] == [4, -1, -1, -1, -1, 4]
    assert all(sum(modulation.ramanujan(d, t) for d in modulation.DIVISORS_30) == (30 if t % 30 == 0 else 0) for t in range(60))


def test_ranks() -> None:
    assert [modulation.rank(d) for d in modulation.CARRIERS] == [1, 1, 2, 4]


def test_brightness_adds_to_two_and_steady_is_day_sum() -> None:
    for a in ROOTS:
        b = modulation.brightness(a)
        assert sum(b.values()) == 2
        assert b[1] == Fraction(day_sum(a) ** 2, 30)


def test_period_is_ring_length() -> None:
    length = {r: len(ring) for ring in rings() for r in ring}
    assert all(modulation.period(a) == length[a] for a in ROOTS)


def test_carrier_days_add_up() -> None:
    standing = [p.root for p in particles.all_particles() if p.name in ("L", "Lbar") and p.charge == 0]
    M = feynman.corner_matrix(standing, True)
    perm = feynman.tick_perm()
    total = sum((modulation.carrier_day(M, perm, d) for d in modulation.DIVISORS_30), np.zeros_like(M))
    assert np.array_equal(total, 30 * M)



def test_fisheye_rest_and_edge() -> None:
    a = next(r for r in ROOTS if modulation.brightness(r)[5] == 0)
    assert lens.fisheye(a, 5) == 4


def test_observer_limits() -> None:
    standing = [p.root for p in particles.all_particles() if p.name in ("L", "Lbar") and p.charge == 0]
    corners = {h: feynman.corner_matrix([h], True) for h in standing}
    perm = feynman.tick_perm()
    M = sum((m for m in corners.values()), np.zeros((240, 240), dtype=np.int64))
    assert np.allclose(lens.observed_day(corners, perm, lambda h, p: 1.0), 30 * M)
    D1 = modulation.carrier_day(M, perm, 1)
    assert np.allclose(lens.observed_day(corners, perm, lambda h, p: 0.0), D1)
    assert np.allclose(modulation.carrier_day_float(M.astype(float), perm, 5), modulation.carrier_day(M, perm, 5))



def test_lowest_harmonics_are_twice_the_carrier() -> None:
    assert {d: modulation.lowest_harmonic(d) for d in (2, 3, 5)} == {2: 2, 3: 6, 5: 10}


def test_focus_limits() -> None:
    standing = [p.root for p in particles.all_particles() if p.name in ("L", "Lbar") and p.charge == 0]
    M = feynman.corner_matrix(standing, True)
    perm = feynman.tick_perm()
    days = {d: modulation.carrier_day(M, perm, d) for d in modulation.DIVISORS_30}
    m = {2: 2, 3: 6, 5: 10}
    assert np.allclose(lens.focused_day(days, 0.0, m), 30 * M)
    assert np.allclose(lens.focused_day(days, 40.0, m), days[1])



def test_observer_depth_is_a_given_setting() -> None:
    from physics import config
    s = config.setting("observer_depth")
    assert s.kind == "given" and abs(1 / np.cosh(s.value) ** 2 - 8 / 9) < 1e-12


def test_interval_law_tools() -> None:
    from fractions import Fraction as Fr
    from physics.modem.projection import alpha_omega_from_u, clock, ruler
    c2 = Fr(7, 3)                                                # any c: the law, not a constant
    for u in (Fr(1, 3), Fr(3, 5), Fr(99, 101)):                  # interval = 4 alpha omega = N psi^2
        a, o = alpha_omega_from_u(u)
        assert 1 - u * u == 4 * a * o == clock(u) * ruler(u)
        assert lens.light_mass_squared_from_shares(a, o, c2) == c2 * (1 - u * u) ** 2
    assert abs(lens.light_mass_from_counts(1, 2, c2) - lens.light_mass(Fr(1, 3), c2)) < 1e-12


def test_zero_modes_in_the_one_label_set() -> None:
    """Run 2310: the charge -1 leptons (10 L + 5 e), standing roots the neutral L/Lbar and the ring roots: one zero mode of the
    day, and no carrier lifts it (massless at every depth)."""
    from physics import particles as P
    from physics.e8 import INDEX
    ps = P.all_particles()
    standing = [p.root for p in ps if (p.name in ("L", "Lbar") and p.charge == 0) or p.name == "ring"]
    S = [INDEX[p.root] for p in ps if (p.name == "L" and p.charge == -1) or p.name == "e"]
    M = feynman.corner_matrix(standing, True); perm = feynman.tick_perm()
    z = lens.zero_modes({d: modulation.carrier_day(M, perm, d)[np.ix_(S, S)] for d in (1, 2, 3, 5)})
    assert (z["rank"], z["left"], z["right"]) == (14, 1, 1)
    assert all(np.allclose(s, 0) for s in z["lift"].values())


def test_the_nexus_puts_the_light_electron_where_one_looks() -> None:
    """Run 2312: the fish-eye centred on an aim; aimed at a neutral L (places {a, b}) the two lightest electron states
    sit on a and b; with unsigned corners the masses do not depend on which ring place is looked at (W^6 aims agree)."""
    from ..e8 import INDEX
    from ..particles import masses as MS
    from ..modem import lens as LN
    H = MS.standing_higgs()
    assert LN.fisheye_at(H[0], 5, H[0]) == 4 and LN.fisheye_at(H[0], 5, None) == LN.fisheye(H[0], 5)
    perm = feynman.tick_perm()
    e = MS.select(lambda p: p.name == "e")
    L = MS.select(lambda p: p.name == "L" and p.charge == -1)
    place = [p.places[0] for p in e]
    signed = {h: feynman.corner_matrix([h], True).astype(float) for h in H}
    for h0 in [h for h in H if particles.particle(h).name == "L"][:2]:
        U, s, _ = np.linalg.svd(MS.block(LN.observed_day(signed, perm, LN.aimed(h0, (5,))), e, L))
        assert {place[int(np.argmax(abs(U[:, i])))] for i in (3, 4)} == set(particles.particle(h0).places)
    plain = {h: feynman.corner_matrix([h], False).astype(float) for h in H}
    W6 = np.linalg.matrix_power(MS._w(), 6)
    h0 = H[0]
    h1 = ROOTS[int(np.argmax(W6[:, INDEX[h0]]))]
    m0, m1 = (np.linalg.svd(MS.block(LN.observed_day(plain, perm, LN.aimed(h, (5,))), e, L), compute_uv=False) for h in (h0, h1))
    assert np.allclose(m0, m1)


def test_the_nexus_with_the_lifted_tick() -> None:
    """Run 2313: with the tick lifted to the signs and the amplitudes it carries, aims one ring step apart give the
    same masses with signed corners, and aimed at a neutral L the two lightest electron states sit on the aimed places."""
    from ..e8 import INDEX
    from ..particles import masses as MS
    from ..modem import lens as LN
    S = feynman.signed_tick(30)
    H = MS.standing_higgs()
    c = feynman.standing_amplitudes(H, 30, 6)
    corners = {h: (c[h] * feynman.corner_matrix([h], True)).astype(float) for h in H}
    e = MS.select(lambda p: p.name == "e")
    L = MS.select(lambda p: p.name == "L" and p.charge == -1)
    place = [p.places[0] for p in e]
    h0 = [h for h in H if particles.particle(h).name == "L"][0]
    h1 = ROOTS[int(np.flatnonzero(np.linalg.matrix_power(S, 6)[:, INDEX[h0]])[0])]
    out = []
    for h in (h0, h1):
        U, s, _ = np.linalg.svd(MS.block(LN.observed_day(corners, S, LN.aimed(h, (5,))), e, L))
        out.append(s)
        assert {place[int(np.argmax(abs(U[:, i])))] for i in (3, 4)} == set(particles.particle(h).places)
    assert np.allclose(out[0], out[1])

if __name__ == "__main__":
    for name, f in list(globals().items()):
        if name.startswith("test_") and callable(f):
            f()
            print("ok", name)
