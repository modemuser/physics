"""The atom is not one root (run 2454; one holon holds a nucleon or a deuteron, nothing larger). A proton and an electron are roots (observer.nuclei.seesaws); hydrogen is their
sum when their slots share one index (ONE-212). Laws are tests."""
from __future__ import annotations

import sys
from collections import Counter

from physics.observer import si
from physics.data import codata
from physics.math import alphabet
from physics.math.e8 import Root
from physics.modem.screen import reflect as F
from physics.observer.nuclei import seesaws as S
from physics.tests.targets import expected_failure, run_module
from physics.modem.projection.reading_point import reading_point
from physics.observer import dictionary

SLOTS = S.all_slots()
PAIRS = [(k, l) for k in SLOTS for l in SLOTS if len(k & l) == 1]


def energy(a) -> int:
    return sum(F.sides(Root(a)))


def test_p_plus_e_summed_into_one_root_loses_18() -> None:
    """For every proton and electron whose slots share one index, the sum p + e is a ring root with E = 12 < 15 + 15:
    summed into one root they would lose 18 of 30, where hydrogen loses alpha^2 m_e / 2. So hydrogen is not this root."""
    seen = Counter()
    for k, l in PAIRS:
        p, e = S.proton(k), S.electron(l)
        h = Root(tuple(x + y for x, y in zip(p, e)))
        B = energy(p) + energy(e) - energy(h)
        assert B > 0, (k, l, energy(p), energy(e), energy(h))
        seen[(energy(p), energy(e), energy(h))] += 1
    assert seen == Counter({(15, 15, 12): 60})


def test_fuse_meeting_merges_twelve_pairs_with_energy_unaccounted() -> None:
    """Result (run 2454, complete over all 60 pairs in PAIRS sharing one slot index): sent to one point under the
    'fuse' meeting, 12 of 60 proton-electron pairs merge into one place holding p + e at tick 1, leaving 18 per pair
    (216 total) unaccounted for with no light emitted. With the one-light and two-light exclusions below, hydrogen is
    not one fused root: it is two places that stay two. (NIST's hydrogen binding is test_target_hydrogens_ionization_energy_is_nists.)"""
    from physics.modem.screen import chronons as chronons
    from physics.modem.screen import places as PL
    fused = lost = 0
    for k, l in PAIRS:
        m = PL.Places(chronons.Chronons(meeting="fuse"))
        m.add([S.proton(k)], tag="p")
        m.add([S.electron(l)], tag="e")
        m.step(1)
        if len(m.live) == 1:
            fused += 1
            p, e = S.proton(k), S.electron(l)
            h = Root(tuple(x + y for x, y in zip(p, e)))
            lost += energy(p) + energy(e) - energy(h)
            assert all(ev[1] == "fuse" for ev in m.chronons.events)
    assert fused == 12 and lost == 12 * 18


def test_light_in_opposite_pairs_cannot_carry_the_binding() -> None:
    """Holds: a pair a, -a carries 2 E(a), one of 12, 24, 28, 30, 38, 40, 60; no sum of these is 18. So hydrogen cannot
    form with p + e kept as its root and the binding sent off as pairs: the light must take part of the root."""
    from physics.math.e8 import ROOTS
    pair = sorted({2 * energy(a) for a in ROOTS})
    assert pair == [12, 24, 28, 30, 38, 40, 60]
    reach = {0}
    for _ in range(3):
        reach |= {r + q for r in reach for q in pair if r + q <= 18}
    assert 18 not in reach


def test_p_plus_e_to_hydrogen_and_one_light() -> None:
    """The textbook shape p + e -> H + light, in the holon: for each of the 60 pairs, the roots c (the light) with
    p + e - c a root (the hydrogen) and E(p) + E(e) = E(p + e - c) + E(c). Counted by what the light and the hydrogen are."""
    from physics.math import kind as P
    from physics.math.e8 import INDEX, ROOTS
    ways = Counter()
    per_pair = Counter()
    for k, l in PAIRS:
        p, e = S.proton(k), S.electron(l)
        s = tuple(x + y for x, y in zip(p, e))
        n = 0
        for c in ROOTS:
            h = tuple(x - y for x, y in zip(s, c))
            if h in INDEX and energy(h) + energy(c) == energy(p) + energy(e):
                ways[(dictionary.name(P.particle(Root(c))), energy(c), dictionary.name(P.particle(Root(h))), energy(h))] += 1
                n += 1
        per_pair[n] += 1
    assert per_pair == Counter({12: 60})
    assert ways == Counter({("L", 15, "Lbar", 15): 360, ("Lbar", 15, "L", 15): 360})   # a re-split, never a capture


def test_the_18_cannot_leave_as_two_lights() -> None:
    """Holds: p + e -> H + two lights, H a ring root (E = 12), the lights c1, c2 roots with c1 + c2 = p + e - H and
    E(c1) + E(c2) = 18: in none of the 60 pairs. With the one-light and the pair tests: the 18 lost by summing p and e
    into one root cannot leave as light in whole chronons (up to two). The atom is not one root: it is two holons held
    together (things sheet, atom x holons)."""
    from physics.math import kind as P
    from physics.math.e8 import INDEX, ROOTS
    rings = [h for h in ROOTS if dictionary.name(P.particle(Root(h))) == "ring"]
    ways, per_pair = Counter(), Counter()
    for k, l in PAIRS:
        p, e = S.proton(k), S.electron(l)
        s = tuple(x + y for x, y in zip(p, e))
        n = 0
        for h in rings:
            rest = tuple(x - y for x, y in zip(s, h))
            for c1 in ROOTS:
                c2 = tuple(x - y for x, y in zip(rest, c1))
                if c2 in INDEX and c1 < c2 and energy(c1) + energy(c2) == 18:
                    n1, n2 = sorted((dictionary.name(P.particle(Root(c1))), dictionary.name(P.particle(Root(c2)))))
                    ways[(n1, n2, tuple(sorted((energy(c1), energy(c2)))))] += 1
                    n += 1
        per_pair[n] += 1
    assert per_pair == Counter({0: 60}) and not ways


def test_p_minus_e_is_never_a_root() -> None:
    """Holds: the difference p - e is a root for none of the 100 proton and electron slot pairs (0, 1 or 2 shared
    indices: 30, 60, 10). With the sum's tests: hydrogen is not one root, either way."""
    from physics.math.e8 import INDEX
    seen = Counter()
    for k in SLOTS:
        for l in SLOTS:
            p, e = S.proton(k), S.electron(l)
            d = tuple(x - y for x, y in zip(p, e))
            seen[(len(k & l), d in INDEX, energy(d) if d in INDEX else None)] += 1
    assert seen == Counter({(0, False, None): 30, (1, False, None): 60, (2, False, None): 10})


def test_hydrogen_as_four_holons_the_two_seesaws_sum_to_nothing() -> None:
    """Run 2455. Hydrogen as four holons: p(k), e(l) and the other seesaw, n(l), nu(k). Since e = -p, nu = -n and
    w = n - p is one root for every slot, p(k) + e(l) + n(l) + nu(k) = w - w = 0. Of all 10^4 slot quartets 310 sum to
    zero: these 100 (k = j, l = m), 90 that are two zeros (p + e on one slot, n + nu on one slot), and 120 more where two
    pairs of proton roots share a sum, p(k) + p(m) = p(l) + p(j). Under the tick every one of the 210 with k != l
    is (p, e, n, nu) on even ticks and (n, nu, p, e) on odd: the two seesaws stand in opposition, one pair hydrogen
    while the other is neutron and neutrino. All four carry E = 15: the quartet weighs 60 with root sum zero, and its
    two sides balance, at rest."""
    import numpy as np
    from physics.machine import tick
    w = tick.tick_matrix()
    zero = [(k, l, m, j) for k in SLOTS for l in SLOTS for m in SLOTS for j in SLOTS
            if not any(S.proton(k) + S.electron(l) + S.neutron(m) + S.neutrino(j))]
    assert Counter((k == j, l == m, k == l) for k, l, m, j in zero) == Counter(
        {(True, True, False): 90, (True, True, True): 10, (False, False, True): 90, (False, False, False): 120})
    for k, l, m, j in zero:
        if not (k == j and l == m) and k != l:
            assert S.proton(k) + S.proton(m) == S.proton(l) + S.proton(j)
    role = {}
    for k in SLOTS:
        for name, f in (("p", S.proton), ("n", S.neutron), ("e", S.electron), ("nu", S.neutrino)):
            role[tuple(f(k))] = name
    for k, l, m, j in zero:
        if k == l:
            continue
        q = [np.array(f(x)) for f, x in ((S.proton, k), (S.electron, l), (S.neutron, m), (S.neutrino, j))]
        for t in range(30):
            wt = np.linalg.matrix_power(w, t)
            got = tuple(role.get(tuple(int(x) for x in wt @ v)) for v in q)
            assert got == (("p", "e", "n", "nu") if t % 2 == 0 else ("n", "nu", "p", "e"))
    for f in (S.proton, S.electron, S.neutron, S.neutrino):
        assert {energy(f(k)) for k in SLOTS} == {15}
    for k in SLOTS:
        for l in SLOTS:
            if k != l:
                four = (S.proton(k), S.electron(l), S.neutron(l), S.neutrino(k))
                odd, even = (sum(x) for x in zip(*(F.sides(Root(a)) for a in four)))
                assert odd == even == 30


def test_hydrogen_weighs_its_proton_seesaw_not_the_mean_of_both() -> None:
    """Run 2455, against measurement (data.pdg, the PDG table: m_p, m_n, m_e; the neutrino's mass, below
    1e-6 MeV, taken as 0; data.nist: H I ionization energy). In the holon all four roots weigh 15, so the mean of the
    two seesaws, (E(p) + E(e) + E(n) + E(nu)) / 2 = 30, equals E(p) + E(e): there the mean and the sum cannot be told
    apart. On the screen they can. The mean would put hydrogen (m_n - m_p - m_e) / 2 = 0.391 MeV above p + e; measured
    hydrogen sits alpha^2 mu / 2 = 13.6 eV below it. So hydrogen weighs its proton seesaw: a mix (1 - x)(p + e) + x (n + nu)
    would need x = -B / (m_n - m_p - m_e) = -1.74e-5, a negative weight, i.e. no mix.
    tolerance: 0.001 eV covers the Dirac O(alpha^4) binding (+1.8e-4 eV) and Lamb shift (-3.4e-5 eV) omitted from Bohr's alpha^2 mu / 2."""
    from physics.data import nist as A, pdg as M
    assert sum(energy(f(SLOTS[0])) for f in (S.proton, S.electron, S.neutron, S.neutrino)) / 2 == 30
    m_p, m_n, m_e, m_nu = M.mass("S016").value, M.mass("S017").value, M.mass("S003").value, 0.0
    alpha = codata.value("fine-structure constant")[0]
    B = alpha ** 2 / 2 * m_e / (1 + m_e / m_p)
    assert abs(si.convert(B, "MeV", "eV") - A.ionization_energies(0)[1][1].x) < 0.001
    m_H = m_p + m_e - B
    mean = (m_p + m_e + m_n + m_nu) / 2
    assert abs((mean - (m_p + m_e)) - 0.39117) < 1e-5 and mean - m_H > 25000 * B
    x = (m_H - (m_p + m_e)) / ((m_n + m_nu) - (m_p + m_e))
    assert -1.75e-5 < x < -1.73e-5


def _held(roots_at: list, years: int = 2) -> tuple[bool, int, int, bool]:
    """Places at the given points under overlapping blocks of level 1 held by the bond: (one body at every tick,
    the widest spread on any link, the number of meetings, every place back where it started)."""
    from physics.modem.screen import places as PL
    m = PL.Places(blocks="overlap", level=1)
    for r, at, tag in roots_at:
        m.add([r], at=at, tag=tag)
    one, far = True, 0
    for _ in range(120 * years):
        m.step(1)
        one = one and len(m.bodies()) == 1
        live = m.live
        if len(live) > 1:
            for d in range(4):
                lo = hi = live[0].c[d]
                for p in live[1:]:
                    v = p.c[d]
                    if v < lo:
                        lo = v
                    elif v > hi:
                        hi = v
                if hi - lo > far:
                    far = hi - lo
    home = all(tuple(p.c) == tuple(at) for p, (_, at, _) in zip(m.places, roots_at))
    return one, far, len(m.chronons.events), home


def test_the_four_holons_hold_as_one_body_at_rest() -> None:
    """Run 2456. The four holons p(k), e(l), n(l), nu(k) as four places one step apart, under blocks held by the
    bond (p + nu = -w and e + n = w are roots on every slot, the two pairs sum to zero), for two years: one body at
    every tick in all 90 placements, never more than one step apart, no meeting. Hydrogen as two places p(k), e(l)
    holds only where the slots share one index (60); on the 30 disjoint placements the two part, 13 or 14 steps in
    two years. The neutron and the neutrino hold hydrogen where the proton and the electron alone would part. Every
    held body is back where it started: at rest."""
    four, two = Counter(), Counter()
    for k in SLOTS:
        for l in SLOTS:
            if k == l:
                continue
            four[(len(k & l),) + _held([(S.proton(k), (0, 0, 0, 0), "p"), (S.electron(l), (1, 0, 0, 0), "e"),
                                        (S.neutron(l), (0, 1, 0, 0), "n"), (S.neutrino(k), (1, 1, 0, 0), "nu")])] += 1
            two[(len(k & l),) + _held([(S.proton(k), (0, 0, 0, 0), "p"), (S.electron(l), (1, 0, 0, 0), "e")])] += 1
    assert four == Counter({(1, True, 1, 0, True): 60, (0, True, 1, 0, True): 30})
    assert two == Counter({(1, True, 1, 0, True): 60, (0, False, 14, 0, False): 24, (0, False, 13, 0, False): 6})


def test_the_four_holons_through_the_projection() -> None:
    """Run 2457. The projection reads a body by its summed sides (E_e, E_o): B = E_e + E_o, Bu = E_e - E_o,
    m^2 = B^2 - (Bu)^2. On every slot p and e have sides (6, 9), n and nu (9, 6): the seesaws mirror each other's sides.
    Hydrogen as the pair p, e moves, u = -1/5 (depth tanh y = -1/5, y = ln(2/3)/2), with m^2 = 864 = (6 sqrt6 + 6 sqrt6)^2:
    the pair weighs exactly its two rest masses. The pair n, nu moves the other way, u = +1/5. The four are at rest,
    u = 0, m = 60, more than their four rest masses 24 sqrt6 = 58.79 by the factor 1/sqrt(1 - u^2) = 5/(2 sqrt6): the
    two pairs' opposite motion, in all 90 placements."""
    import math
    for f, want in ((S.proton, (6, 9)), (S.electron, (6, 9)), (S.neutron, (9, 6)), (S.neutrino, (9, 6))):
        assert {F.sides(Root(f(k))) for k in SLOTS} == {want}
    bodies = Counter()
    for k in SLOTS:
        for l in SLOTS:
            if k == l:
                continue
            for name, roots in (("H", (S.proton(k), S.electron(l))), ("n nu", (S.neutron(l), S.neutrino(k))),
                                ("four", (S.proton(k), S.electron(l), S.neutron(l), S.neutrino(k)))):
                ev, od = (sum(x) for x in zip(*(F.sides(Root(a)) for a in roots)))
                bodies[(name, ev + od, ev - od, (ev + od) ** 2 - (ev - od) ** 2)] += 1
    assert bodies == Counter({("H", 30, -6, 864): 90, ("n nu", 30, 6, 864): 90, ("four", 60, 0, 3600): 90})
    rest = math.sqrt(4 * 6 * 9)
    assert abs(math.sqrt(864) - 2 * rest) < 1e-12
    assert abs(60 / (4 * rest) - 1 / math.sqrt(1 - (1 / 5) ** 2)) < 1e-12


def test_hydrogen_levels_are_the_electron_through_the_lens_at_bohr_speed() -> None:
    """Run 2458. Dirac's exact Coulomb levels (observer.quantum.spin.dirac_level) are the electron's mass read through the
    modem's projection: E_{n kappa} = m sqrt(N psi^2) = m sqrt(1 - u^2) = m cos theta = m sech y, at the speed
    u = sin theta = tanh y = alpha / sqrt(n_r^2 + 2 n_r gamma + kappa^2) (modem.projection.lens.level_speed); on the circular
    levels u = alpha / n, Bohr's speed. With the reduced mass and alpha put in, the ground binding
    mu (1 - sech y), tanh y = alpha, is 13.598468 eV (a fact of the package; Dirac has no Lamb shift; NIST's energy is
    the target at the end of this module)."""
    import math
    from physics import config
    from physics.modem.projection import lens
    from physics.modem import projection
    from physics.data import pdg as M
    from physics.observer.quantum import spin
    alpha = config.get("alpha_em")
    for n in range(1, 7):
        for j2 in range(1, 2 * n, 2):
            j = j2 / 2
            u = lens.level_speed(n, j, alpha)
            assert abs(1 + spin.dirac_level(n, j, alpha) - math.sqrt(float(projection.interval(u)))) < 1e-14
            if j == n - 0.5:
                assert abs(u - alpha / n) < 1e-16
    m_e, m_p = (si.convert(M.mass(i).value, "MeV", "eV") for i in ("S003", "S016"))
    mu = m_e * m_p / (m_e + m_p)
    y = math.atanh(lens.level_speed(1, 0.5, alpha))
    assert y == math.atanh(alpha)
    assert abs(lens.seen_binding(mu, y) - 13.598468) < 1e-6, lens.seen_binding(mu, y)


def test_bohr_is_the_slow_limit_of_the_lens() -> None:
    """Run 2458. The lens's binding m (1 - sech y) at tanh y = u is m (u^2/2 + u^4/8 + ...): at u = alpha, Bohr's
    (1/2) mu alpha^2 = 13.6 eV, the electron's kinetic energy at Bohr's speed (the virial theorem's binding), with the
    next term mu alpha^4 / 8."""
    import math
    from physics import config
    from physics.modem.projection import lens
    from physics.data import pdg as M
    alpha = config.get("alpha_em")
    m_e, m_p = (si.convert(M.mass(i).value, "MeV", "eV") for i in ("S003", "S016"))
    mu = m_e * m_p / (m_e + m_p)
    B = lens.seen_binding(mu, math.atanh(alpha))
    bohr = mu * alpha ** 2 / 2
    assert abs(bohr - 13.5983) < 1e-3
    assert abs((B - bohr) / (mu * alpha ** 4 / 8) - 1) < 1e-4


HYDROGEN_LIKE = (("H I", 1, 0), ("D I", 1, 1), ("He II", 2, 2), ("Li III", 3, 4))


def lens_levels(spectrum: str, Z: int, N: int) -> list[tuple[str, str, float, float]]:
    """(configuration, J, NIST level, lens level) in cm^-1 above the ground, for every level of a hydrogen-like
    spectrum that NIST names by n and l."""
    import math
    import re
    from physics import config
    from physics.data import nist as A
    from physics.modem.projection import lens
    from physics.data import iaea as NM
    from physics.data import pdg as M
    m_e, m_p, m_n = (M.mass(i).value for i in ("S003", "S016", "S017"))
    nucleus = m_p if N == 0 else Z * m_p + N * m_n - NM.binding(Z, N)
    mu = si.convert(m_e * nucleus / (m_e + nucleus), "MeV", "eV")
    per_cm = si.convert(1, "eV", "cm^-1")                                     # eV -> cm^-1, exact SI
    za = Z * config.get("alpha_em")
    from physics.observer.atoms.transitions import lens_binding                       # mu (1 - sech y), digits kept (run 2709)
    ground = lens_binding(mu, lens.level_speed(1, 0.5, za))
    out = []
    for r in A.nist_levels(spectrum):
        m = re.fullmatch(r"(\d+)[spdfghik]", r["config"])
        if not m or not r["J"] or math.isnan(r["level"].x):
            continue
        n, j = int(m.group(1)), float(sum(__import__("fractions").Fraction(x) for x in [r["J"]]))
        lev = (ground - lens_binding(mu, lens.level_speed(n, j, za))) * per_cm
        out.append((r["config"], r["J"], r["level"].x, lev))
    return out


def test_every_hydrogen_like_level_is_the_lens_plus_the_lamb_shift() -> None:
    """Run 2458, part 2. Every level NIST ASD (physics.data.nist: H I, D I, He II, Li III) gives (66, 66, 127, 127 levels
    named by n, l) against the lens (Dirac's levels through the projection, the nucleus's reduced mass, Z alpha put in).
    Measured from the ground, every other level lies below the lens by L(nl) - L(1s) (the lens has no Lamb shift, which
    lifts 1s the most): all 382 below; the s levels follow L(1s)(1/n^3 - 1) to half a per cent (n = 2..6); the largest
    gap L grows with Z as the Lamb shift does: He II 13.2 and Li III 58.7 times H I (Z^4 = 16, 81 softened by the
    logarithm); H I's L is the 1s Lamb shift found from the ionization energy (8.15 GHz) to a per cent.
    tolerance: 0.006 allows 1/n^3 vs n-dependence of ln k0(ns) (2.98 at 1s to ~2.73 at 6s); (13, 13.5) and (58, 59.5) bracket Z^4 ln((Z alpha)^-2) scaling against NIST; 0.01 covers O(alpha^2) and 1/n^3 residuals between E(1s) - E(2p) and L(1s)."""
    import math
    from physics import config
    from physics.data import nist as A
    from physics.modem.projection import lens
    from physics.data import pdg as M
    gap = {}
    for spectrum, Z, N in HYDROGEN_LIKE:
        rows = [r for r in lens_levels(spectrum, Z, N) if r[0] != "1s"]
        assert len(rows) == {"H I": 66, "D I": 66, "He II": 127, "Li III": 127}[spectrum] - 1
        res = {(c, J): nist - lev for c, J, nist, lev in rows}
        assert all(v < 0 for v in res.values()), spectrum
        L = -min(res.values())
        gap[spectrum] = L
        for (c, J), v in res.items():
            if c.endswith("s") and int(c[:-1]) <= 6:
                assert abs(v / L - (1 / int(c[:-1]) ** 3 - 1)) < 0.006, (spectrum, c, v / L)
    assert 13 < gap["He II"] / gap["H I"] < 13.5 and 58 < gap["Li III"] / gap["H I"] < 59.5
    m_e, m_p = (si.convert(M.mass(i).value, "MeV", "eV") for i in ("S003", "S016"))
    mu = m_e * m_p / (m_e + m_p)
    per_cm = si.convert(1, "eV", "cm^-1")
    lamb_1s = (lens.seen_binding(mu, math.atanh(config.get("alpha_em"))) - A.ionization_energies(0)[1][1].x) * per_cm
    assert abs(gap["H I"] / lamb_1s - 1) < 0.01


def test_on_shell_screening_from_the_hinge_sets_185_gev_for_hydrogens_alpha() -> None:
    """Run 2459 (ONE-325): the holon's coupling 1/128 (projection.fine_structure at the hinge u = -1/4), carried
    down to zero energy by one-loop on-shell screening (modem.translation.screening.alpha_at_zero) with the charged
    pairs (e, mu, tau, top from PDG; five light quarks at m_N/3 with weight 11/3, ONE-162), gives
    1/alpha(0) = 136.064 at M_Z, 136.943 at m_t, and reaches alpha_em (hydrogen's binding through the lens) at
    E_m = 185.0 GeV = 1.072 m_t = 2.029 M_Z. (The target 1/alpha(0) = 137.036 from the hinge without a fitted scale is
    covered by test_screening_targets and test_reading_point.)"""
    import math
    from physics.modem.projection import lens
    from physics.modem import projection
    from physics.modem.translation import screening as SC
    from physics.data import pdg as M
    inv128 = 1 / float(projection.fine_structure(reading_point()))
    assert inv128 == 128
    m = {k: si.convert(M.mass(i).value, "MeV", "GeV")
         for k, i in (("e", "S003"), ("mu", "S004"), ("tau", "S035"), ("t", "Q007"), ("p", "S016"), ("n", "S017"))}
    pairs = [(m["e"], 1.0), (m["mu"], 1.0), (m["tau"], 1.0), (m["t"], 4 / 3), ((m["p"] + m["n"]) / 6, 11 / 3)]
    from physics import config
    MZ = si.convert(M.mass("S044").value, "MeV", "GeV")
    assert abs(1 / SC.alpha_at_zero(inv128, MZ, pairs) - 136.064) < 1e-3
    assert abs(1 / SC.alpha_at_zero(inv128, m["t"], pairs) - 136.943) < 1e-3
    E_m = SC.energy_for_alpha_at_zero(config.get("alpha_em"), inv128, pairs, 10.0, 10000.0)
    assert abs(E_m - 184.99) < 0.01 and abs(E_m / m["t"] - 1.0717) < 1e-4 and abs(E_m / MZ - 2.0286) < 1e-4
    m_e, m_p = (si.convert(M.mass(i).value, "MeV", "eV") for i in ("S003", "S016"))
    mu = m_e * m_p / (m_e + m_p)
    a0 = SC.alpha_at_zero(inv128, E_m, pairs)
    assert abs(lens.seen_binding(mu, math.atanh(a0)) - lens.seen_binding(mu, math.atanh(config.get("alpha_em")))) < 1e-9


def test_the_lamb_shift_beyond_the_lens_at_leading_order() -> None:
    """Run 2467. The lens is Dirac's levels, whole for one electron and a point charge (a series in alpha^2); NIST's 1s
    lies above it by the Lamb shift, which carries ln alpha and so is no term of that series. Leading order,
    dE = 4 alpha (Z alpha)^4 mu^3/(3 pi n^3 m^2) [ln (Z alpha)^-2 - ln k0 + 5/6 - 1/5]: the electron meeting its own
    light (Bethe's logarithm ln k0, computed by observer.atoms.lamb.bethe_log_1s from hydrogen's own levels: 2.98387, Bethe's
    2.98413; 5/6 put in) and the screening pairs (-1/5, from the slope at zero of the same screening that runs 1/128
    to 1/137). Leading order gives 3.3559e-5 eV (a fact of the package; that it closes NIST's residual, the measured
    1s above the lens, is the target at the end of this module)."""
    from physics import config
    from physics.observer.atoms import lamb
    from physics.modem.translation import screening as SC
    from physics.data import pdg as M
    # the screening's slope at zero: Delta alpha = alpha s/(15 pi m^2), so the pairs' share of the bracket is -1/5
    alpha = config.get("alpha_em")
    assert abs(lamb.screening_slope(alpha) - 1 / 15) < 1e-8
    assert abs(lamb.screening_share(alpha) + 0.2) < 1e-6
    # Bethe's logarithm of 1s from hydrogen's own levels
    lnk0 = lamb.bethe_log_1s()
    assert abs(lnk0 - 2.984) < 0.001
    # the 1s Lamb shift at leading order
    m_e, m_p = (si.convert(M.mass(i).value, "MeV", "eV") for i in ("S003", "S016"))
    mu = m_e * m_p / (m_e + m_p)
    L = lamb.lamb_shift_s(1, 1, alpha, m_e, mu)
    assert abs(L - 3.35587e-5) < 1e-10, L
    assert abs(lnk0 - 2.98387) < 1e-5


def test_bethes_logarithm_of_published_levels_from_hydrogens_own_levels() -> None:
    """Run 2703. Bethe's logarithm for eight published (n, l) levels up to 4f, from hydrogen's own levels
    (observer.atoms.lamb.bethe_log; the levels below and beside n are taken out of the resolvent and added one by one,
    the rest by Dalgarno and Lewis's resolvent): ln k0(n, l) = (n^3/2) sum_m |p_nm|^2 (E_m - E_n) ln(|E_m - E_n|/Ry).
    Against physics.data.bethe_logs (Jentschura & Mohr 2005, PRA 72, 012110; CODATA 2022 Table V) within 1e-6 (actual max
    residual 8.7e-7 at 4s).
    tolerance: 1e-6 covers the Dalgarno-Lewis resolvent basis truncation and numerical quadrature in lamb.bethe_log (actual max residual 8.7e-7 at 4s)."""
    from physics.data import bethe_logs
    from physics.observer.atoms import lamb
    for n, l in bethe_logs.keys():
        v = bethe_logs.value(n, l)
        assert abs(lamb.bethe_log(n, l) - v) < 1e-6, (n, l, lamb.bethe_log(n, l), v)


def _lamb_cm():
    from physics import config
    from physics.observer.atoms import lamb
    from physics.data import pdg as M
    alpha = config.get("alpha_em")
    m_e, m_p = (si.convert(M.mass(i).value, "MeV", "eV") for i in ("S003", "S016"))
    mu = m_e * m_p / (m_e + m_p)
    per_cm = si.convert(1, "eV", "cm^-1")
    return alpha, m_e, mu, per_cm


def test_the_lamb_shift_of_every_level_at_leading_order() -> None:
    """Run 2703. The leading Lamb shift of a level (n, l, j), in units of a = alpha (Z alpha)^4 mu^3/(pi n^3 m^2):
    s levels a (4/3)[ln (Z alpha)^-2 - ln k0(n, 0) + 5/6 - 1/5]; others a [-(4/3) ln k0(n, l) - 1/(2 kappa (2l + 1))],
    the electron's anomalous moment turning the spin-orbit term (kappa = l for j = l - 1/2, -(l + 1) for j = l + 1/2).
    The classic shift 2s - 2p_1/2 comes within one per cent of NIST's (the next orders are not in); for all l > 0
    up to n = 4, j = l - 1/2 falls and j = l + 1/2 rises; s levels fall off as 1/n^3 to the change of ln k0."""
    from physics.observer.atoms import lamb
    from physics.data import nist as A
    alpha, m_e, mu, per_cm = _lamb_cm()
    L = lambda n, l, j: lamb.lamb_shift(n, l, j, 1, alpha, m_e, mu) * per_cm
    assert abs(L(1, 0, 0.5) / (lamb.lamb_shift_s(1, 1, alpha, m_e, mu) * per_cm) - 1) < 1e-4
    nist = A.level("H I", "2s", "1/2").x - A.level("H I", "2p", "1/2").x
    ours = L(2, 0, 0.5) - L(2, 1, 0.5)
    assert abs(ours / nist - 1) < 0.01, (ours, nist)
    for n in range(1, 5):
        assert L(n, 0, 0.5) > 0
        for l in range(1, n):
            assert L(n, l, l - 0.5) < 0 < L(n, l, l + 0.5), (n, l)
    for n in range(2, 6):
        assert abs(L(n, 0, 0.5) * n ** 3 / L(1, 0, 0.5) - 1) < 0.05


def test_each_nucleus_brings_its_own_size() -> None:
    """Runs 2703, 2709. The size term reads the nucleus's own rms charge radius (CODATA 2022): the proton's for hydrogen
    (1s: 1.1 MHz, ~4.6e-9 eV), the deuteron's for deuterium, (2/3)(Z alpha)^4 mu^3 r_N^2/n^3; other levels vanish at this
    order; the default is the proton. At deuterium's 1S the deuteron's 2.128 fm lifts by 6.4 times the proton's 1.1 MHz
    ((r_d/r_p)^2 with the reduced masses).
    tolerance: [4.5e-9, 4.65e-9] eV brackets CODATA 2022 r_p = 0.84075(64) fm; 1e-12 verifies exact 1/n^3 formula."""
    from physics.observer.atoms import lamb, transitions as X
    alpha, m_e, mu, per_cm = _lamb_cm()
    s1 = lamb.finite_size(1, 0, 1, alpha, mu)
    assert 4.5e-9 < s1 < 4.65e-9, s1
    r = {x: codata.value(f"{x} rms charge radius")[0] / si.hbar_c("eV", "m") for x in ("proton", "deuteron")}
    mu_d = X.reduced_mass("D")
    for nucleus, m_r in (("proton", mu), ("deuteron", mu_d)):
        for n in (1, 2, 3):
            want = (2 / 3) * alpha ** 4 * m_r ** 3 * r[nucleus] ** 2 / n ** 3
            assert abs(lamb.finite_size(n, 0, 1, alpha, m_r, nucleus=nucleus) / want - 1) < 1e-12, (nucleus, n)
        assert lamb.finite_size(2, 1, 1, alpha, m_r, nucleus=nucleus) == 0
    assert lamb.finite_size(1, 0, 1, alpha, mu) == lamb.finite_size(1, 0, 1, alpha, mu, nucleus="proton")
    assert 6.3 < lamb.finite_size(1, 0, 1, alpha, mu_d, nucleus="deuteron") / lamb.finite_size(1, 0, 1, alpha, mu) < 6.5
    # the transitions read the deuteron's for deuterium
    size = lambda iso: X.level_energy("1S1/2", iso, lambda n, l, j, i: lamb.finite_size(
        n, l, 1, X.alpha(), X.reduced_mass(i), nucleus=X.NUCLEUS[i]))
    assert X.NUCLEUS == {"H": "proton", "D": "deuteron"}
    assert 6.3 < size("D") / size("H") < 6.5


def _khz(x_ev: float) -> float:
    return x_ev / codata.value("Planck constant in eV/Hz")[0] / 1e3


def test_the_nucleus_recoil_on_p_levels_codata_2022_eq_30() -> None:
    """Run 2709. CODATA 2022 (Mohr, Newell, Taylor, Tiesinga, Rev. Mod. Phys. 97, 025002, 2025) eq. (30): beyond
    Barker and Glover the level of hydrogen carries (1 - d_l0)/(kappa (2l + 1)) (Z alpha)^4 m_r^3/(2 n^3 m_N^2);
    eq. (31), deuterium (a spin-one nucleus), the same on every l, 1/(kappa (2l + 1)). Borrowed
    (observer.atoms.lamb_orders.nucleus_recoil). Hydrogen: 2P1/2 +2.16 kHz, 2P3/2 -1.08 kHz, 0 on s; deuterium: 1S -13.0 kHz,
    2S an eighth of it."""
    from physics.observer.atoms import lamb_orders as Q, transitions as X
    alpha, m_e, mu, per_cm = _lamb_cm()
    big = m_e * mu / (m_e - mu)
    p12 = _khz(Q.nucleus_recoil(2, 1, 0.5, 1, alpha, m_e, mu, big, "proton"))
    p32 = _khz(Q.nucleus_recoil(2, 1, 1.5, 1, alpha, m_e, mu, big, "proton"))
    assert 2.15 < p12 < 2.17, p12
    assert abs(p32 / p12 + 0.5) < 1e-12
    assert Q.nucleus_recoil(1, 0, 0.5, 1, alpha, m_e, mu, big, "proton") == 0
    mu_d = X.reduced_mass("D")
    m_d = X.nucleus_mass("D")
    d1 = _khz(Q.nucleus_recoil(1, 0, 0.5, 1, alpha, m_e, mu_d, m_d, "deuteron"))
    assert -13.1 < d1 < -12.9, d1
    assert abs(_khz(Q.nucleus_recoil(2, 0, 0.5, 1, alpha, m_e, mu_d, m_d, "deuteron")) * 8 / d1 - 1) < 1e-12


def test_the_deuterons_polarizability_codata_2022_eq_55() -> None:
    """Run 2709. CODATA 2022 (Mohr, Newell, Taylor, Tiesinga, Rev. Mod. Phys. 97, 025002, 2025) eqs. (53), (55)
    (in the parametrization of Yerokhin et al. 2019, as CODATA cites it): the deuteron's two-photon polarizability lowers
    an s level by E_pol/h = -21.78(22) d_l0/n^3 kHz; borrowed (observer.atoms.lamb_orders.polarizability). Nothing on l > 0,
    and nothing for the proton (its alpha^5 nuclear term, eq. (51), the Friar radius, is about 0.1 kHz at 1S and not in
    the package).
    tolerance: 1e-8 kHz covers the 10-digit cutoff in CODATA's Planck constant in eV/Hz (2.2e-10 relative * 21.78 ~ 4.9e-9); 1e-12 checks floating-point 1/n^3 scaling."""
    from physics.data import published
    from physics.observer.atoms import lamb_orders as Q
    d1 = _khz(Q.polarizability(1, 0, "deuteron"))
    assert abs(d1 - published.value("codata22_deuteron_pol_1s")) < 1e-8, d1
    assert abs(_khz(Q.polarizability(2, 0, "deuteron")) * 8 / d1 - 1) < 1e-12
    assert Q.polarizability(2, 1, "deuteron") == 0 and Q.polarizability(1, 0, "proton") == 0


def test_the_two_body_recoil_beyond_the_reduced_mass() -> None:
    """Run 2703. The reduced mass in the lens is not the whole recoil: two bodies of masses m and M bound by Dirac's
    levels f = sech y carry, at order (Z alpha)^4 m^2/M, E = mu (f - 1) - mu^2 (f - 1)^2/(2(m + M)) (Barker and Glover
    1955; observer.atoms.lamb.recoil). It deepens 1s by 23.8 MHz, 7.9e-4 cm^-1, and fades as 1/n^4."""
    from physics.observer.atoms import lamb
    alpha, m_e, mu, per_cm = _lamb_cm()
    big = m_e * mu / (m_e - mu)                                              # the proton, from m and mu
    r1 = lamb.recoil(1, 0.5, alpha, m_e + big, mu) * per_cm
    assert -8.0e-4 < r1 < -7.9e-4, r1
    assert abs(lamb.recoil(2, 0.5, alpha, m_e + big, mu) * per_cm * 16 / r1 - 1) < 0.01


def test_the_lamb_shifts_next_order_on_the_s_levels() -> None:
    """Run 2703. The next order of the Lamb shift, alpha (Z alpha)^5 m (mu/m)^3/n^3 times 4(1 + 11/128 - ln2/2) + 5/48
    (the electron's own light, Karplus, Klein and Schwinger 1951 and Baranger, Bethe and Feynman 1953; the screening
    pairs, Baranger, Dyson and Salpeter 1952; put in, config lamb_next_order) on s levels only: 57.0 MHz at 1s,
    1.90e-3 cm^-1, the 0.7 per cent leading order leaves."""
    from physics.observer.atoms import lamb
    alpha, m_e, mu, per_cm = _lamb_cm()
    n1 = lamb.next_order(1, 0, 1, alpha, m_e, mu) * per_cm
    assert 1.89e-3 < n1 < 1.91e-3, n1
    assert lamb.next_order(2, 1, 1, alpha, m_e, mu) == 0


def _mhz(x_ev: float) -> float:
    return x_ev / codata.value("Planck constant in eV/Hz")[0] / 1e6


def test_the_leading_order_carries_the_reduced_mass_in_its_logarithm() -> None:
    """Run 2704. CODATA 2010 (Mohr, Taylor and Newell, Rev. Mod. Phys. 84, 1527, 2012, sec. IV.A.1.d): the leading
    Lamb shift's logarithm reads (m/mu)(Z alpha)^-2, not (Z alpha)^-2, and the anomalous moment's term on l > 0
    carries (mu/m)^2, not (mu/m)^3 (Sapirstein and Yennie 1990). At 1s the logarithm's argument adds
    (4/3) alpha (Z alpha)^4 (mu^3/m^2)/pi ln(m/mu) = +0.59 MHz; at 2p_1/2 the moment's factor shifts 2p_1/2 by -9.2 kHz
    (lifting 2s - 2p_1/2 by 9.2 kHz)."""
    import math
    from physics import config
    from physics.observer.atoms import lamb
    alpha, m_e, mu, per_cm = _lamb_cm()
    d1 = _mhz(lamb.lamb_shift(1, 0, 0.5, 1, alpha, m_e, mu)
              - lamb.lamb_shift_s(1, 1, alpha, m_e, mu, ln_k0=lamb.bethe_log(1, 0)))
    assert 0.585 < d1 < 0.595, d1
    with config.override(lamb_anomalous_moment=0.0):
        no_mom = lamb.lamb_shift(2, 1, 0.5, 1, alpha, m_e, mu)
    mom = lamb.lamb_shift(2, 1, 0.5, 1, alpha, m_e, mu) - no_mom
    want_mom = alpha * (1 * alpha) ** 4 * (mu ** 2 / m_e) / (alphabet.half_turn() * 2 ** 3) * (-1 / (2 * 1 * 3))
    assert abs(_khz(mom - want_mom)) < 1e-6, (_khz(mom), _khz(want_mom))
    assert abs(_khz(mom - want_mom * (mu / m_e)) + 9.219) < 0.01  # distinguishes (mu/m)^2 from (mu/m)^3 by -9.219 kHz


def test_the_two_loop_lamb_shift_from_kallen_sabry_the_slope_and_the_moment() -> None:
    """Run 2704. Two loops, (alpha/pi)^2 (Z alpha)^4 (mu^3/m^2)/n^3 B40 (Appelquist and Brodsky 1970; CODATA 2010
    eq. 54): on s levels B40 = 4 S2 + a2 - 82/81 = 0.538 941, the two-loop slope of the charge form factor
    S2 = -4819/5184 - (49/72) zeta(2) + 3 zeta(2) ln2 - (3/4) zeta(3) (Barbieri, Mignaco and Remiddi 1972), the two-loop
    anomalous moment a2 = 197/144 + zeta(2)/2 - 3 zeta(2) ln2 + (3/4) zeta(3) = -0.328 479 (Petermann, Sommerfield
    1957), the screening pairs at two loops -82/81 (Kallen and Sabry 1955); on l > 0 the moment alone,
    -a2/(kappa (2l + 1)) (with (mu/m)^2). The next order B50 = -21.554 47 on s levels (Pachucki 1994; Eides and
    Shelyuto 1995). At 1s: B40 +1.02 MHz, B50 -0.30 MHz.
    tolerance: 1e-14 checks exact evaluation of the analytical closed forms; [1.015, 1.025] and [-0.300, -0.296] MHz bracket the 1s summary pins."""
    import math
    from scipy.special import zeta
    from physics.observer.atoms import lamb_orders as Q
    alpha, m_e, mu, per_cm = _lamb_cm()
    z2, z3, ln2 = float(zeta(2)), float(zeta(3)), math.log(2)
    s2 = -4819 / 5184 - (49 / 72) * z2 + 3 * z2 * ln2 - (3 / 4) * z3
    a2 = 197 / 144 + z2 / 2 - 3 * z2 * ln2 + (3 / 4) * z3
    b40_s = 4 * s2 - 82 / 81 + a2
    assert abs(Q.b40(0, 0.5) - b40_s) < 1e-14, Q.b40(0, 0.5)
    assert abs(Q.b40(1, 0.5) + a2 / 3) < 1e-14 and abs(Q.b40(1, 1.5) - a2 / 6) < 1e-14
    # Published decimals (Petermann & Sommerfield 1957; Appelquist & Brodsky 1970; CODATA 2010 eq. 54)
    assert abs(Q.b40(0, 0.5) - 0.538941) < 1e-6, Q.b40(0, 0.5)
    assert abs(Q.b40(1, 0.5) - 0.328479 / 3) < 1e-6 and abs(Q.b40(1, 1.5) + 0.328479 / 6) < 1e-6
    lead = _mhz(Q.two_loop(1, 0, 0.5, 1, alpha, m_e, mu, orders=(4,)))
    assert 1.015 < lead < 1.025, lead
    b50 = _mhz(Q.two_loop(1, 0, 0.5, 1, alpha, m_e, mu, orders=(5,)))
    assert -0.300 < b50 < -0.296, b50
    assert abs(Q.two_loop(2, 0, 0.5, 1, alpha, m_e, mu, orders=(4, 5)) * 8
               / Q.two_loop(1, 0, 0.5, 1, alpha, m_e, mu, orders=(4, 5)) - 1) < 1e-12


def test_the_one_loop_lamb_shift_at_alpha_z_alpha_six() -> None:
    """Run 2704. The order alpha (Z alpha)^6 (CODATA 2010, Mohr, Taylor & Newell 2012, arXiv:1203.5425, Sec. IV.A.1.d-e,
    eqs. 36-38, 45-49; eq. 38 is a five-line block defining A41, A40, A50, A62, A61 together, with the tag (38) printed
    on the middle A50 line, citing Erickson & Yennie 1965): the electron's own light
    (alpha/pi)(Z alpha)^6 (mu^3/m^2)/n^3 [A62 L^2 + A61 L + G_SE], L = ln (m/mu)(Z alpha)^-2, A62 = -1 on s levels,
    A61 = 4(1 + ... + 1/n) + (28/3) ln2 - 4 ln n - 601/180 - 77/(45 n^2) on s levels (5.419374 at 1s, 5.930118 at 2s),
    G_SE from Table VI (-30.290 240 at 1s; Jentschura, Mohr and Soff 1999); the screening pairs V61 L + G_VP with
    V61 = -2/15 and G_VP from Table VIII, and Wichmann and Kroll's 19/45 - pi^2/27. At 1s: -3.20 MHz from the electron's
    own light, -0.08 MHz from the pairs; on d levels A61 alone. The muon's pairs, -(4/15)(m/m_mu)^2 at (Z alpha)^4: -5 kHz at 1s.
    tolerance: 1e-14 checks exact evaluation of CODATA 2010 eq. (38); 1e-6 checks rounded 6-decimal values of eq. (38); MHz/kHz intervals bracket the one-loop summary pins."""
    import math
    from physics.observer.atoms import lamb_orders as Q
    alpha, m_e, mu, per_cm = _lamb_cm()
    a61_s = lambda n: 4 * sum(1 / k for k in range(1, n + 1)) + (28 / 3) * math.log(2) - 4 * math.log(n) - 601 / 180 - 77 / (45 * n ** 2)
    assert abs(Q.a61(1, 0, 0.5) - a61_s(1)) < 1e-14 and abs(Q.a61(2, 0, 0.5) - a61_s(2)) < 1e-14
    # Numerical evaluation of CODATA 2010 eq. (38) A61 (five-line block A41..A61, tag (38) on the A50 line)
    assert abs(Q.a61(1, 0, 0.5) - 5.419374) < 1e-6 and abs(Q.a61(2, 0, 0.5) - 5.930118) < 1e-6
    se = _mhz(Q.one_loop_six(1, 0, 0.5, 1, alpha, m_e, mu, parts=("self",)))
    assert -3.22 < se < -3.18, se
    vp = _mhz(Q.one_loop_six(1, 0, 0.5, 1, alpha, m_e, mu, parts=("pairs",)))
    assert -0.085 < vp < -0.078, vp
    mu_pairs = _mhz(Q.muon_pairs(1, 0, 1, alpha, m_e, mu)) * 1e3
    assert -5.2 < mu_pairs < -4.9, mu_pairs
    assert 0 < _mhz(Q.one_loop_six(3, 2, 2.5, 1, alpha, m_e, mu)) * 1e3 < 0.2      # A61 alone on 3d: 0.16 kHz


def test_salpeters_recoil() -> None:
    """Run 2704. The recoil beyond Barker and Glover at (Z alpha)^5 m^2/M (Salpeter 1952; CODATA 2010 eq. 28):
    (mu^3/(m^2 M)) (Z alpha)^5/(pi n^3) [(1/3) d_l0 ln (Z alpha)^-2 - (8/3) ln k0 - (1/9) d_l0 - (7/3) a_n
    - 2 d_l0 (M^2 ln(m/mu) - m^2 ln(M/mu))/(M^2 - m^2)], a_n of eq. 29; at 1s +2.41 MHz, at 2s +0.34 MHz. The next
    order (Z alpha)^6 m^2/M with D60 = 4 ln2 - 7/2 on s (Pachucki and Grotch 1995): -7 kHz at 1s; the radiative recoil
    alpha (Z alpha)^5 m^2/M [6 zeta(3) - 2 pi^2 ln2 + 35 pi^2/36 - 448/27 + (2/3) pi Z alpha ln^2 (Z alpha)^-2]
    (eq. 79): -12.3 kHz at 1s."""
    from physics.observer.atoms import lamb_orders as Q
    alpha, m_e, mu, per_cm = _lamb_cm()
    big = m_e * mu / (m_e - mu)
    s1 = _mhz(Q.salpeter(1, 0, 1, alpha, m_e, mu, big))
    assert 2.40 < s1 < 2.42, s1
    s2 = _mhz(Q.salpeter(2, 0, 1, alpha, m_e, mu, big))
    assert 0.33 < s2 < 0.35, s2
    d60 = _mhz(Q.recoil_six(1, 0, 0.5, 1, alpha, m_e, mu, big)) * 1e3
    assert -7.6 < d60 < -7.2, d60
    rr = _mhz(Q.radiative_recoil(1, 0, 1, alpha, m_e, mu, big)) * 1e3
    assert -12.6 < rr < -12.1, rr


def test_the_scale_two_ways() -> None:
    """Run 2704. Hydrogen's scale is alpha^2 m_e/2: (A, the default) formed from the measured alpha and m_e, or (B)
    CODATA's Rydberg constant read as one measured input (config hydrogen_scale). CODATA 2022's R_inf is fitted
    chiefly from hydrogen and deuterium spectroscopy, so (B) is partly circular against NIST's hydrogen table. The two
    differ by 5.6e-12: the digits of alpha and m_e (their uncertainties 1.6e-10 and 3.1e-10 are wider still)."""
    from physics import config
    from physics.observer.atoms import lamb
    alpha, m_e, mu, per_cm = _lamb_cm()
    assert lamb.rydberg_scale(alpha, m_e) == 1
    with config.override(hydrogen_scale="Rydberg constant"):
        s = lamb.rydberg_scale(alpha, m_e)
    assert 4e-12 < s - 1 < 7e-12, s - 1


def _hydrogen_levels_against_nist() -> str:
    """today's count: the package's hydrogen levels (observer.atoms.lamb.level_shift on the lens) within NIST's error"""
    try:
        from physics.observer import scoreboard as board
        rows = [r for r in board.nist_hydrogen_rows(with_lamb=True) if r.sigma is not None]
    except (ImportError, AttributeError, TypeError) as e:
        return f"no corrected levels yet ({e})"
    worst = max(rows, key=lambda r: abs(r.sigma))
    within = sum(abs(r.sigma) <= 1 for r in rows)
    limit = next(r for r in rows if r.key[1] == "Limit")
    return (f"{within} of {len(rows)} within NIST's error; largest pull {worst.sigma:.3g} ({worst.name}); the limit "
            f"lies {limit.ours - limit.measured:.2g} cm^-1 off. Run 2704: with two loops, alpha (Z alpha)^6 and "
            f"Salpeter's recoil in, what stops it is the inputs and the table, not a term: NIST's 2s (1e-9 cm^-1, the "
            f"measured 1S-2S) is 90 times finer than R_inf's own uncertainty on it (9e-8 cm^-1); NIST's finest rows "
            f"(5f to 6h, the limit) imply R_inf 2.7e-11 above CODATA 2022's and r_p = 0.867 fm (an older adjustment); "
            f"the n = 3 and n = 6 rows and 5d sit off together, s, p and d alike (+2.1e-5, +5.5e-6, +5e-5 cm^-1)")


@expected_failure(_hydrogen_levels_against_nist)
def test_target_every_hydrogen_level_is_nists_within_its_error() -> None:
    """Target (NIST ASD, H I): every hydrogen level NIST names by n, l and j, and the ionization limit (66 rows), from
    the package (the lens, the recoil, the Lamb shift to two loops and alpha (Z alpha)^6, Salpeter's recoil, the
    proton's size) within NIST's stated uncertainty."""
    from physics.observer import scoreboard as board
    rows = [r for r in board.nist_hydrogen_rows(with_lamb=True) if r.sigma is not None]
    assert len(rows) == 66
    assert all(abs(r.sigma) <= 1 for r in rows), [(r.name, r.sigma) for r in rows if abs(r.sigma) > 1]


# ---------------------------------------------------------------------------------------------------- the targets

def _hydrogen() -> tuple[float, float, float, float]:
    """(the lens's 1s binding, what the lens leaves out of 1s (observer.atoms.lamb.level_shift: the recoil, the Lamb shift to
    two loops and alpha (Z alpha)^6, Salpeter's recoil, the proton's size), NIST's ionization energy, its uncertainty)
    in eV"""
    from physics import config
    from physics.observer.atoms import lamb
    from physics.observer.atoms.transitions import lens_binding                       # mu (1 - sech y), digits kept (run 2709)
    from physics.data import nist as A
    from physics.modem.projection import lens
    from physics.data import pdg as M
    alpha = config.get("alpha_em")
    m_e, m_p = (si.convert(M.mass(i).value, "MeV", "eV") for i in ("S003", "S016"))
    mu = m_e * m_p / (m_e + m_p)
    nist = A.ionization_energies(0)[1][1]
    return (lens_binding(mu, lens.level_speed(1, 0.5, alpha)), lamb.level_shift(1, 0, 0.5, 1, alpha, m_e, mu), nist.x,
            nist.s)


def _hydrogen_today() -> str:
    B, L, nist, s = _hydrogen()
    return (f"the lens lies {B - nist:.4e} eV above NIST's {nist} +- {s:.1g} (the Lamb shift); with the recoil, the "
            f"Lamb shift to two loops and alpha (Z alpha)^6, Salpeter's recoil and the proton's size ({L:.4e} eV) the "
            f"package lies {B - L - nist:.2e} eV off, {abs(B - L - nist) / s:.0f} of NIST's errors: the scale (alpha "
            f"and m_e give R_inf 5.6e-12 low) and NIST's table resting on an older R_inf and r_p (runs 2703, 2704)")


@expected_failure(_hydrogen_today)
def test_target_hydrogens_ionization_energy_is_nists() -> None:
    """Target (NIST ASD): hydrogen's first ionization energy from the package, the lens's 1s binding less what the
    lens leaves out of 1s (observer.atoms.lamb.level_shift), is NIST's within its uncertainty."""
    B, L, nist, s = _hydrogen()
    assert abs(B - L - nist) <= s, (B - L, nist)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
