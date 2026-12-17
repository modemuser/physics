"""Tests for physics.observer.particles.masses (run 2311): the day's masses on the ring of five."""
from __future__ import annotations

import math
from collections import Counter

import numpy as np

from physics.math import alphabet, kind as P
from physics.math.e8 import INDEX, ROOTS
from physics.modem.screen import feynman as F
from physics.observer.particles import masses as MS
from physics.observer import dictionary

PHI = (1 + math.sqrt(5)) / 2


def test_the_tick_moves_the_ring_by_one_and_keeps_names() -> None:
    sh = [MS.ring_shift(r) for r in ROOTS]
    assert Counter(s[1] for s in sh if s) == {1: 220}
    assert all(s[0] == dictionary.name(P.particle(r)) for r, s in zip(ROOTS, sh) if s)


def test_electron_masses_are_the_ring_modes() -> None:
    """Runs 2311, 2314: the day's masses carry the ring mode k exactly; the five L(-1) without a partner are one per
    mode. Under the lifted tick the day on this table is 15 times the bare corners (singular values sqrt10,
    tan(2pi/5), tan(pi/5)); the unlifted tick gave m^2/9 = 2, 15 + 4 phi, 19 - 4 phi (run 2311)."""
    M = MS.standing_higgs_corners()
    D = MS.day(M)
    e = MS.select(lambda p: dictionary.name(p) == "e")
    L = MS.select(lambda p: dictionary.name(p) == "L" and p.charge == -1)
    ms = MS.masses_by_mode(D, e, L)
    assert sorted(m.k_left for m in ms if m.m > 1e-9) == [-2, -1, 0, 1, 2]
    assert sorted(m.k_left for m in ms if m.m <= 1e-9) == [-2, -1, 0, 1, 2]
    assert np.allclose(MS.block(D, e, L), 15 * MS.block(M.astype(complex), e, L))


def test_every_carrier_keeps_the_ring_modes_and_the_lens_only_scales() -> None:
    """Run 2314: with the lifted tick and the amplitudes it carries, the corners commute with S^6, so every carrier
    keeps the ring modes (under the unlifted tick the five-carrier mixed them, run 2311), and the lens at any depth
    multiplies the electron's masses by one factor: only the aim (the nexus) picks a direction."""
    from physics.modem.projection import lens as LN
    M = MS.standing_higgs_corners()
    e = MS.select(lambda p: dictionary.name(p) == "e")
    L = MS.select(lambda p: dictionary.name(p) == "L" and p.charge == -1)
    days = {d: MS.day(M, 0.0, d).real for d in (1, 2, 3, 5, 6, 10, 15, 30)}
    for d in (1, 2, 3, 5):
        MS.masses_by_mode(days[d], e, L)                     # raises if the modes mix
    base = np.linalg.svd(MS.block(days[1], e, L), compute_uv=False)
    for y in (0.2, math.log(2) / 2, 1.0):
        Dy = sum(np.prod([LN.focus_weight(p, y) for p in LN.primes_of(d)]) * days[d] for d in days)
        s = np.linalg.svd(MS.block(Dy, e, L), compute_uv=False)
        assert np.allclose(s / s[0], base / base[0])


def test_the_tick_lifted_to_the_signs() -> None:
    """Run 2313: sigma(E_a) = eta(a) E_(wa) is an automorphism (checked on every pair inside tick_signs); two classes:
    order 30 and order 60 with S^30 = (-1)^f (the weak doublets come back with a minus sign); S carries the corners,
    S M_h S^-1 = eta(h) M_(wh); only the order-30 lift carries amplitudes on the standing roots."""
    from physics.machine import tick
    from physics.modem import day_sums
    S30, S60 = F.signed_tick(30), F.signed_tick(60)
    assert np.array_equal(np.linalg.matrix_power(S30, 30), np.eye(240, dtype=np.int64))
    d = np.diag(np.linalg.matrix_power(S60, 30))
    assert not np.array_equal(np.linalg.matrix_power(S60, 30), np.eye(240, dtype=np.int64))
    assert all(int(x) == (-1) ** (day_sums.day_sum(r) % 2) for x, r in zip(d, ROOTS))
    perm, eta = F.tick_perm(), F.tick_signs(30)
    from physics.math.e8 import INDEX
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
    S = F.tick()
    D = MS.day(MS.standing_higgs_corners())
    e = MS.select(lambda p: dictionary.name(p) == "e")
    L = MS.select(lambda p: dictionary.name(p) == "L" and p.charge == -1)
    T = alphabet.turn()                                  # pi/5 a tenth of the turn, 2 pi/5 a fifth
    want = {0: 15 * math.sqrt(10), 1: 15 * math.tan(T / 10), 2: 15 * math.tan(T / 5)}
    ms = [m for m in MS.masses_by_mode(D, e, L, tick=S) if m.m > 1e-9]
    assert sorted(m.k_left for m in ms) == [-2, -1, 0, 1, 2]
    assert all(abs(m.m - want[abs(m.k_left)]) < 1e-9 for m in ms)
    sv = lambda R, C: np.sort(np.linalg.svd(MS.block(D, MS.select(R), MS.select(C)), compute_uv=False))
    me = sv(lambda p: dictionary.name(p) == "e", lambda p: dictionary.name(p) == "L" and p.charge == -1)
    md = sv(lambda p: dictionary.name(p) == "d", lambda p: dictionary.name(p) == "Q" and p.charge == Fr(-1, 3))
    mu = sv(lambda p: dictionary.name(p) == "u", lambda p: dictionary.name(p) == "Q" and p.charge == Fr(2, 3))
    assert np.allclose(md, np.sort(np.repeat(me, 3)))
    assert np.allclose(mu[:3], 0) and np.allclose(mu[3:], np.sort(np.repeat(me[me < 47], 3)))


def test_two_standing_doublets() -> None:
    """Run 2315: the Q = 0 colourless roots fall into 8 orbits of the lifted tick's S^6 (2 neutral L, 2 neutral Lbar,
    4 ring). A neutral L orbit standing alone gives the electron and the down quark their masses (full rank) and the up
    quark none; a neutral Lbar orbit alone gives the up quark masses (rank 12 of 15) and the electron and down none: two
    Higgs doublets, H_d and H_u. Each stands still alone (no two of its roots add to a root); an L and an Lbar orbit
    together add to ring roots only. Ring roots alone give the electron no mass (they only hop families)."""
    from fractions import Fraction as Fr
    ps = P.all_particles()
    rootset = set(ROOTS)
    add = lambda a, b: tuple(x + y for x, y in zip(a, b))
    O = {n: F.standing_orbits([p.root for p in ps if dictionary.name(p) == n and p.charge == 0]) for n in ("L", "Lbar", "ring")}
    assert [len(O[n]) for n in ("L", "Lbar", "ring")] == [2, 2, 4] and all(len(o) == 5 for v in O.values() for o in v)
    sel = MS.select
    e, Lm = sel(lambda p: dictionary.name(p) == "e"), sel(lambda p: dictionary.name(p) == "L" and p.charge == -1)
    d, Qd = sel(lambda p: dictionary.name(p) == "d"), sel(lambda p: dictionary.name(p) == "Q" and p.charge == Fr(-1, 3))
    u, Qu = sel(lambda p: dictionary.name(p) == "u"), sel(lambda p: dictionary.name(p) == "Q" and p.charge == Fr(2, 3))
    rank = lambda D, R, C: int((np.linalg.svd(MS.block(D, R, C), compute_uv=False) > 1e-8).sum())
    for n, want in (("L", (5, 15, 0)), ("Lbar", (0, 0, 12))):
        U = O[n][0]
        assert not any(add(a, b) in rootset for a in U for b in U)
        D = MS.day(F.standing_corners(U)).real
        assert (rank(D, e, Lm), rank(D, d, Qd), rank(D, u, Qu)) == want
    sums = {dictionary.name(P.particle(add(a, b))) for a in O["L"][0] for b in O["Lbar"][0] + O["Lbar"][1] if add(a, b) in rootset}
    assert sums == {"ring"}
    assert rank(MS.day(F.standing_corners(O["ring"][0])).real, e, Lm) == 0


def test_one_doublet_gives_every_mass() -> None:
    """Run 2316: the neutral L (both orbits, amplitudes carried by the lifted tick) standing alone gives every mass,
    read in both directions of a block: e and d forward (L + Q(-1/3)-type meetings), u and the neutrino's Dirac pairing
    with the ring reversed (u + L = Q(2/3)), as the Standard Model's H and its conjugate H~. The neutral Lbar (the
    negatives) gives the same masses with the directions swapped. Together the standing vector is still in the signed
    count (M v = 0: [v, v] = 0) though not in the unsigned one. Up: 15 tan(2pi/5) x6, 15 tan(pi/5) x6, 0 x3.
    Neutrino (Dirac, ring x L(0)) extremes: 15 (2 +- sqrt2)."""
    from fractions import Fraction as Fr
    ps = P.all_particles()
    L = [h for o in F.standing_orbits([p.root for p in ps if dictionary.name(p) == "L" and p.charge == 0]) for h in o]
    Lb = [tuple(-x for x in h) for h in L]
    assert {dictionary.name(P.particle(h)) for h in Lb} == {"Lbar"}
    sel = MS.select
    u, Qu = sel(lambda p: dictionary.name(p) == "u"), sel(lambda p: dictionary.name(p) == "Q" and p.charge == Fr(2, 3))
    e, Lm = sel(lambda p: dictionary.name(p) == "e"), sel(lambda p: dictionary.name(p) == "L" and p.charge == -1)
    ring, L0 = sel(lambda p: dictionary.name(p) == "ring"), sel(lambda p: dictionary.name(p) == "L" and p.charge == 0)
    sv = lambda D, R, C: np.sort(np.linalg.svd(MS.block(D, R, C), compute_uv=False))
    Dd, Du = MS.day(F.standing_corners(L)).real, MS.day(F.standing_corners(Lb)).real
    up = sv(Dd, Qu, u)
    T = alphabet.turn()
    want = np.sort([15 * math.tan(T / 5)] * 6 + [15 * math.tan(T / 10)] * 6 + [0.0] * 3)
    assert np.allclose(up, want) and np.allclose(sv(Du, u, Qu), want)
    assert np.allclose(sv(Dd, u, Qu), 0) and np.allclose(sv(Du, Qu, u), 0)
    assert np.allclose(sv(Dd, e, Lm), sv(Du, Lm, e))
    nu = sv(Dd, L0, ring)
    assert np.isclose(nu[-1], 15 * (2 + math.sqrt(2))) and np.isclose(nu[0], 15 * (2 - math.sqrt(2)))
    c = F.standing_amplitudes(L + Lb, 30, 6)
    v = np.zeros(240)
    for h, a in c.items():
        v[INDEX[h]] = a
    assert np.allclose(F.corner_matrix_with(c, True) @ v, 0)
    assert np.abs(F.corner_matrix_with({h: 1 for h in c}, False) @ np.abs(v)).sum() > 0


def test_the_ring_gives_the_neutral_sector_a_seesaw() -> None:
    """Run 2317: with the doublet standing and one ring orbit at weight G, the neutral table (L(0) + ring, 30) keeps
    8 light states (2 massless, 6 falling exactly as 1/G: the type-I seesaw shape), because the ring orbit's day has an
    8-dimensional kernel there; on the charged tables it has none (every charged state grows with G unless the ring's
    same-name blocks on charged fields are read as family hops, not masses)."""
    from fractions import Fraction as Fr
    ps = P.all_particles()
    R = F.standing_orbits([p.root for p in ps if dictionary.name(p) == "ring"])
    DH = MS.day(F.standing_corners(MS.standing_higgs())).real
    DR = MS.day(F.standing_corners(R[0])).real
    sel = MS.select
    T = list(sel(lambda p: dictionary.name(p) == "L" and p.charge == 0)) + list(sel(lambda p: dictionary.name(p) == "ring"))
    assert len(T) - np.linalg.matrix_rank(MS.block(DR, T, T), 1e-8) == 8
    s1, s2 = (np.sort(np.linalg.svd(MS.block(DH + G * DR, T, T), compute_uv=False))[:8] for G in (100, 1000))
    assert np.allclose(s1[:2], 0) and np.allclose(s2[:2], 0)
    assert np.allclose(s1[2:] / s2[2:], 10, rtol=1e-3)
    for C in ([*sel(lambda p: dictionary.name(p) == "e"), *sel(lambda p: dictionary.name(p) == "L" and p.charge == -1)],
              [*sel(lambda p: dictionary.name(p) == "u"), *sel(lambda p: dictionary.name(p) == "Q" and p.charge == Fr(2, 3))]):
        assert np.linalg.matrix_rank(MS.block(DR, C, C), 1e-8) == len(C)


def test_masses_read_by_the_hand() -> None:
    """Run 2318: read by masses.is_mass, the standing doublet gives only masses and a ring orbit on charged fields
    only hops, so the charged masses do not depend on the ring's weight G; on the neutral table the ring gives a
    Majorana mass and the light states fall as 1/G (type I seesaw), except a pair at 15 (2 - sqrt2) that keeps its
    Dirac mass."""
    from fractions import Fraction as Fr
    ps = P.all_particles()
    R = F.standing_orbits([p.root for p in ps if dictionary.name(p) == "ring"])
    DH = MS.day(F.standing_corners(MS.standing_higgs())).real
    DR = MS.day(F.standing_corners(R[0])).real
    sel = MS.select
    charged = [*sel(lambda p: dictionary.name(p) == "e"), *sel(lambda p: dictionary.name(p) == "L" and p.charge == -1)]
    assert np.allclose(MS.split(DH, charged)[1], 0) and np.allclose(MS.split(DR, charged)[0], 0)
    sv = lambda D, T: np.sort(np.linalg.svd(MS.split(D, T)[0], compute_uv=False))
    assert np.allclose(sv(DH, charged), sv(DH + 1000 * DR, charged))
    T = [*sel(lambda p: dictionary.name(p) == "L" and p.charge == 0), *sel(lambda p: dictionary.name(p) == "ring")]
    a, b = sv(DH + 100 * DR, T), sv(DH + 1000 * DR, T)
    assert np.allclose(a[:2], 0) and np.allclose(a[2:6] / b[2:6], 10, rtol=1e-3)
    assert np.allclose(b[6:8], 15 * (2 - math.sqrt(2)))


def test_doublets_both_directions_and_signed_stillness() -> None:
    """Run 2316 (out.txt): H_d (both L orbits) stands still in the signed count and the unsigned one; e and d read
    forward with masses 47.4342, 46.1653 (x2), 10.8981 (x2), u only reversed (46.1653 x6, 10.8981 x6, 0 x3), the
    neutrino's Dirac pairing only reversed (51.2132 ... 8.7868). H_u gives the same with the directions swapped. Both
    together stand still in the signed count (0) and not in the unsigned (120); then every direction has masses."""
    H = MS.standing_doublets()
    assert set(H) == {"H_d", "H_u"} and all(len(v) == 10 for v in H.values())
    T = MS.mass_tables()
    e, Lm = T["e|L"]; d, Qd = T["d|Qd"]; u, Qu = T["u|Qu"]; ring, L0 = T["ring|L0"]
    lep = [47.4342, 46.1653, 46.1653, 10.8981, 10.8981]
    up = [46.1653] * 6 + [10.8981] * 6 + [0.0] * 3
    nu = [51.2132, 47.0197, 47.0197, 40.112, 40.112, 38.6702, 38.6702, 9.2086, 9.2086, 8.7868]
    zero = lambda n: [0.0] * n
    close = lambda a, b: np.allclose(np.round(a, 4), b, atol=1e-4)
    Dd, Du = MS.standing_day(H["H_d"]), MS.standing_day(H["H_u"])
    assert close(MS.dirac_masses(Dd, e, Lm), lep) and close(MS.dirac_masses(Dd, e, Lm, reverse=True), zero(5))
    assert close(MS.dirac_masses(Dd, d, Qd)[[0, 1, 2, 3, 9]], [47.4342] * 3 + [46.1653, 10.8981])
    assert close(MS.dirac_masses(Dd, d, Qd, reverse=True), zero(15)) and close(MS.dirac_masses(Dd, u, Qu), zero(15))
    assert close(MS.dirac_masses(Dd, u, Qu, reverse=True), up)
    assert close(MS.dirac_masses(Dd, ring, L0), zero(10)) and close(MS.dirac_masses(Dd, ring, L0, reverse=True), nu)
    assert close(MS.dirac_masses(Du, e, Lm), zero(5)) and close(MS.dirac_masses(Du, e, Lm, reverse=True), lep)
    assert close(MS.dirac_masses(Du, u, Qu), up) and close(MS.dirac_masses(Du, ring, L0), nu)
    for U, signed_zero, unsigned in ((H["H_d"], 0, 0), (H["H_u"], 0, 0), (H["H_d"] + H["H_u"], 0, 120)):
        c = F.standing_amplitudes(U, 30, 6)
        v, vu = np.zeros(240), np.zeros(240)
        for h, a in c.items():
            v[INDEX[h]], vu[INDEX[h]] = a, 1
        assert np.abs(F.corner_matrix_with(c, True) @ v).sum() == signed_zero
        assert np.abs(F.corner_matrix_with({h: 1 for h in U}, False) @ vu).sum() == unsigned
    Dn = MS.day(np.linalg.matrix_power(F.standing_corners(H["H_d"]).astype(float), 2)).real
    assert np.abs(MS.block(Dn, u, Qu)).max() == 0 and np.abs(MS.block(Dn, Qu, u)).max() == 0


def test_seesaw_construction_reproduces_run_2317() -> None:
    """Run 2317 (out.txt): the doublet alone has |nu x N| = 116 and nothing on nu x nu or N x N; one ring orbit adds
    |nu x nu| 116.2, |N x N| 164.3 and no nu x N. The neutral table's smallest singular values at G = 1, 10, 100, 1000 are
    [0, 0, 4.46411, 6.08305, ...] and then the same /G (0.57096, 0.05729, 0.00573 for the first light state); the
    kernel of the ring orbit's day is 8 on the neutral table and 0 on every charged one (the check)."""
    assert MS.seesaw_kernel() == 8
    T = MS.seesaw_table()
    assert len(T) == 30  # 10 neutral L and 20 ring
    nu, N = T[:10], T[10:]
    DH = MS.standing_day(MS.standing_higgs()); DR = MS.standing_day(MS.ring_orbits()[0])
    nrm = lambda D, A, B: float(np.linalg.norm(MS.block(D, A, B)))
    assert [f"{nrm(DH, *x):.3g}" for x in ((nu, nu), (N, N), (nu, N), (N, nu))] == ["0", "0", "116", "116"]  # as printed
    assert np.allclose([nrm(DR, nu, nu), nrm(DR, N, N), nrm(DR, nu, N), nrm(DR, N, nu)], [116.2, 164.3, 0, 0], atol=0.05)
    assert np.allclose(MS.seesaw_spectrum(1)[:5], [0, 0, 4.46411, 6.08305, 6.08305], atol=1e-5)
    for G, third in ((10, 0.57096), (100, 0.05729), (1000, 0.00573)):
        s = MS.seesaw_spectrum(G)
        assert np.allclose(s[:2], 0, atol=1e-8) and abs(s[2] - third) < 6e-6 and (s < 0.5 * G).sum() == 8
    assert np.isclose(MS.seesaw_spectrum(1000)[-1], 57063.5, atol=0.1)
    from fractions import Fraction as Fr
    for names in (("e", -1), ("d", Fr(-1, 3)), ("u", Fr(2, 3))):
        R, C = MS.mass_tables()[{"e": "e|L", "d": "d|Qd", "u": "u|Qu"}[names[0]]]
        Tc = list(R) + list(C)
        assert np.linalg.matrix_rank(MS.block(DR, Tc, Tc), 1e-8) == len(Tc)
        assert (MS.seesaw_spectrum(1000, table=Tc) < 500).sum() == 0
    ch = [*MS.mass_tables()["e|L"][0], *MS.mass_tables()["e|L"][1]]
    assert np.allclose(MS.seesaw_spectrum(100, table=ch, by_hand=True), MS.seesaw_spectrum(1000, table=ch, by_hand=True))


def test_standing_orbits() -> None:
    """Run 2315 (out.txt): the 40 Q = 0 colourless roots (10 L, 10 Lbar, 20 ring) fall into 8 S^6 orbits of five, in the
    order Lbar, Lbar, ring x4, L, L; the orbits of the full tick are 10 long for L and Lbar (so S^6 splits them) and
    5 for the ring, and 4 full-tick orbits lie inside the 40. The orbits are disjoint, cover the roots, and are closed
    under S^6."""
    ps = P.all_particles()
    neutral = [p.root for p in ps if p.charge == 0 and dictionary.name(p) in ("L", "Lbar", "ring")]
    assert len(neutral) == 40
    O6 = F.standing_orbits(neutral)
    assert [(dictionary.name(P.particle(o[0])), len(o)) for o in O6] == [("Lbar", 5)] * 2 + [("ring", 5)] * 4 + [("L", 5)] * 2
    assert sorted(h for o in O6 for h in o) == sorted(neutral)
    full = F.standing_orbits(neutral, power=1)
    assert sorted(len(o) for o in full) == [5] * 4 + [10] * 4
    assert sum(set(o) <= set(neutral) for o in full) == 4
    perm = F.tick_perm()
    p6 = np.arange(240)
    for _ in range(6):
        p6 = perm[p6]
    assert all(ROOTS[int(p6[INDEX[h]])] in o for o in O6 for h in o)


def test_the_standing_doublet_leaves_photon_and_gluons_massless() -> None:
    """Run 2320: every standing root of the doublet has Q = 0 and no colour, so the photon direction and all gluon
    roots are untouched (massless: unbroken colour and charge); the W roots are moved (massive)."""
    from physics.math.e8 import ROOTS
    rootset = set(ROOTS)
    H = MS.standing_higgs()
    assert all(P.particle(h).charge == 0 and P.particle(h).colour in ((0, 0, 0), (1, 1, 1), (-1, -1, -1)) for h in H)
    add = lambda a, b: tuple(x + y for x, y in zip(a, b))
    moved = lambda n: {p.root for p in P.all_particles() if dictionary.name(p) == n and any(add(p.root, h) in rootset for h in H)}
    assert moved("gluon") == set() and len(moved("W")) == 2

if __name__ == "__main__":
    for n in ("test_the_tick_moves_the_ring_by_one_and_keeps_names", "test_electron_masses_are_the_ring_modes",
              "test_every_carrier_keeps_the_ring_modes_and_the_lens_only_scales", "test_the_tick_lifted_to_the_signs",
              "test_lifted_masses_closed_form_and_su5_relation", "test_two_standing_doublets", "test_one_doublet_gives_every_mass", "test_the_ring_gives_the_neutral_sector_a_seesaw", "test_masses_read_by_the_hand",
              "test_doublets_both_directions_and_signed_stillness", "test_seesaw_construction_reproduces_run_2317", "test_standing_orbits",
              "test_the_standing_doublet_leaves_photon_and_gluons_massless"):
        globals()[n](); print("ok", n)
