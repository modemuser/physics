"""The ring's scale, a vacuum without lepton number, one doublet, the Goldstones (run 2752).

Run 2744 (test_ring_heavy, CRY-NEW-539) found the tick's orbit vacuum (a neutral Higgs root carried by w^6 through five
roots, ring parts summing to zero) with rho = 1 exactly and the whole Cartan of E8, the ring's four directions at the
weak scale; the ring's own orbit (an A4, SU(5)') makes the ring heavy at a scale u it does not read, with
rho - 1 -> 4 v^2/u^2 when one Higgs root mixes the Z with the ring. The targets, each a test with its source (written
first, seen red; tests/targets.py marks what is not reached):

1. PDG S056: no extra neutral gauge boson below the Z' limits (Z_eta > 3.9 TeV the weakest, Z'_SSM > 5.15 TeV the
   strongest): the ring's scale u/v read from the structure (the stack's levels at E9, the stretch of E_n, the hinge,
   the Coxeter orders, the meetings of the hinge's couplings), every candidate tested, with every ring mass above.
2. RPP 2024 eq. 10.87a: rho_0 = 1.00031(19) with that scale (within two standard deviations).
3. The vacuum keeps lepton number (the Standard Model's L; no neutrinoless double beta decay seen, PDG).
4. One Higgs doublet (the PDG's one H, 25): the vacuum is one doublet's neutral member (the Higgs basis, Georgi and
   Nanopoulos 1979).
5. Goldstone 1961 and Higgs 1964: with the ring gauged whole (its 20 roots and its four Cartan directions, SU(5)'), every
   broken generator's Goldstone is eaten (massive fields = broken generators), and no extra neutral gauge boson stays
   massless (S056).

The machine (physics.modem.translation.condensate) names nothing; the names are the dictionary's.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np

from physics.math import alphabet, e8
from physics.observer import dictionary
from physics.math.counts import DAY, YEAR
from physics.data import pdg
from physics.math.e8 import Root
from physics.tests.modem.translation.test_ring_heavy import ACROSS, ALIKE, _candidates, _neutral_higgs, _plane, _rho, _ring_pairs, \
    _tick_vacua, _whole_cartan, _z_prime_floor
from physics.tests.targets import expected_failure, run_module

F = Fraction


def _C():
    from physics.modem.translation import condensate as C
    return C


def _mz2() -> Fraction:
    """m_Z^2 of one neutral Higgs root with |v|^2 = 1, the plane's massive direction"""
    (m,) = {m for v in _neutral_higgs() for m, _ in _C().neutral_masses({v: F(1)}, _plane(), _plane()) if m}
    return m                                               # the same for each of the six roots


def _ring_over_z(u2: float) -> float:
    """the ring's lightest Cartan mass^2 over m_Z^2 with the ring's orbit at u^2 = u2 (v^2 = 1)"""
    return float(_C().lightest_ring_mass(u2)) / float(_mz2())


def _one_doublet_rho(u2, q: int) -> float:
    """rho with one Higgs root (|v|^2 = 1) and an orbit of the ring at total weight u2, the whole Cartan gauge, for
    the pairs (root, orbit) of mixing q (ALIKE = 4: both sides or both diagonals of the pentagon; ACROSS = 2): one
    value for all twelve pairs of a kind"""
    (r,) = {_rho(_C().with_ring({v: F(1)}, u2, o), _whole_cartan()) for v, o, qq in _ring_pairs() if qq == q}
    return float(r)


def _rho_lead(u2, q: int) -> float:
    """rho = 1 + q v^2/u^2 to leading order (condensate.ring_mixing, exact q), one Higgs root and an orbit of the ring"""
    return 1 + q / float(u2)


def _passes(u_over_v: float) -> bool:
    """the Z' floor and rho_0 within 2 sigma, one Higgs root and the ring at u/v (rho to leading order in v^2/u^2),
    for a root and an orbit alike (q = 4) and across (q = 2): both"""
    m = pdg.review("rho_0")
    u2 = u_over_v ** 2
    return _ring_over_z(u2) > _z_prime_floor() ** 2 and all(abs(_rho_lead(u2, q) - m.value) < 2 * m.error_positive
                                                            for q in (ALIKE, ACROSS))


# ---------------------------------------------------------------- 1, 2. the scale, candidate by candidate

def test_the_frame_scale_puts_the_ring_above_the_z_prime_limits() -> None:
    """PDG S056 (Z_eta > 3.9 TeV, ..., Z'_SSM > 5.15 TeV): the ring condensed one level up the stack, u/v = a frame
    (YEAR = 120, the squared marks of E9), puts the ring's lightest boson above the strongest of the four limits"""
    lims = [pdg.limit(k) for k in ("S056Z1C", "S056ZCH", "S056ZPS", "S056ZET")]
    top = max(m.value for m in lims) / (pdg.mass("S044").value / 1000)
    assert _ring_over_z(YEAR ** 2) > top ** 2


def test_the_frame_scale_keeps_rho_within_the_pdg() -> None:
    """RPP 2024 eq. 10.87a, rho_0 = 1.00031(19): one Higgs root (one doublet) and an orbit of the ring at u/v = YEAR
    give rho = 1 + q v^2/u^2 to leading order, within two standard deviations for both: rho - 1 = 1/3600 with the
    root and the orbit alike (q = 4: 0.2 sigma below), 1/7200 across (q = 2: 0.9 sigma below)"""
    m = pdg.review("rho_0")
    for q, lead, sigmas in ((ALIKE, F(1, 3600), 0.2), (ACROSS, F(1, 7200), 0.9)):
        r = _one_doublet_rho(YEAR ** 2, q)
        assert F(q, YEAR ** 2) == lead and r > 1 and abs(r - m.value) < 2 * m.error_positive
        assert round((m.value - 1 - float(lead)) / m.error_positive, 1) == sigmas


def test_rho_to_leading_order_is_the_schur_complement() -> None:
    """the Z's mass with the ring heavy falls to |p|^2/(1 + q/u^2) (Schur complement, Sherman and Morrison 1950): the
    eigenvalues give rho - 1 = q/u^2 to O(u^-4) at u/v = YEAR, for each of the 24 pairs of a Higgs root and a ring
    orbit: q = 4 alike, q = 2 across (test_ring_heavy.test_the_ring_mixing_is_four_alike_and_two_across)"""
    C = _C()
    u2 = YEAR ** 2
    pairs = _ring_pairs()
    assert len(pairs) == 24 and all(C.ring_mixing(v, o) == q for v, o, q in pairs)
    assert sorted(q for _v, _o, q in pairs) == [ACROSS] * 12 + [ALIKE] * 12
    for v, o, q in pairs:
        assert abs(float(_rho(C.with_ring({v: F(1)}, u2, o), _whole_cartan())) - _rho_lead(u2, q)) < 100 / u2 ** 2


@expected_failure(lambda: f"u/v = DAY = {DAY}: the ring's lightest boson at {math.sqrt(_ring_over_z(DAY ** 2)):.1f} "
                  f"m_Z against the floor {_z_prime_floor():.1f} m_Z")
def test_the_day_scale_puts_the_ring_above_the_floor() -> None:
    """PDG S056 and rho_0: the ring condensed one day up, u/v = 30"""
    assert _passes(DAY)


@expected_failure(lambda: f"u/v = YEAR/DAY = {YEAR // DAY}: the ring at {math.sqrt(_ring_over_z((YEAR / DAY) ** 2)):.2f}"
                  f" m_Z against {_z_prime_floor():.1f} m_Z")
def test_frame_over_day_puts_the_ring_above_the_floor() -> None:
    """PDG S056 and rho_0: u/v = a frame over a day = 4"""
    assert _passes(YEAR / DAY)


@expected_failure(lambda: f"u^2/v^2 = YEAR = {YEAR}: the ring at {math.sqrt(_ring_over_z(YEAR)):.2f} m_Z, rho - 1 = "
                  f"{_one_doublet_rho(YEAR, ALIKE) - 1:.4f} (alike), {_one_doublet_rho(YEAR, ACROSS) - 1:.4f} (across)")
def test_the_frame_as_u_squared_puts_the_ring_above_the_floor() -> None:
    """PDG S056 and rho_0: the frame read as u^2/v^2 = 120"""
    assert _passes(math.sqrt(YEAR))


@expected_failure(lambda: "the hinge's 1/sin^2 = 64/15 (or its square root): the ring at "
                  f"{math.sqrt(_ring_over_z(64 / 15)):.2f} m_Z")
def test_the_hinge_puts_the_ring_above_the_floor() -> None:
    """PDG S056 and rho_0: the ring's scale from the hinge's angle, u/v = 64/15 or u^2/v^2 = 64/15"""
    from physics.modem.translation import unification as U
    x = 1 / float(U.hinge_weak_angle())
    assert _passes(x) or _passes(math.sqrt(x))


@expected_failure(lambda: "the stretches of E_n (n = 10..13 and the limit, 1.18 to 1.32) are of order one: the ring at "
                  "most " + f"{math.sqrt(_ring_over_z(1.3247 ** 2)):.2f} m_Z")
def test_the_stretch_puts_the_ring_above_the_floor() -> None:
    """PDG S056 and rho_0: u/v = lambda_n, the stretch (Salem number) of E_n's Coxeter element, n = 10..13, or its
    limit (the plastic number)"""
    from physics.math.e8 import series as S
    cands = [S.stretch_exact(n) for n in range(10, 14)] + [S.stretch_limit()]
    assert any(_passes(x) for x in cands)


@expected_failure(lambda: f"phi per level clears the floor from phi^{_first_phi_level()} on, but no level is read: "
                  "one level of the stack (phi) puts the ring at "
                  f"{math.sqrt(_ring_over_z(alphabet.phi() ** 2)):.2f} m_Z")
def test_phi_per_level_puts_the_ring_above_the_floor() -> None:
    """PDG S056 and rho_0: one level up the stack, u/v = phi"""
    assert _passes(alphabet.phi())


def _first_phi_level() -> int:
    return next(k for k in range(1, 40) if _passes(alphabet.phi() ** k))


@expected_failure("E9's Coxeter element has infinite order (affine), E8's 30: their ratio is no number, and the ring "
                  "read as infinitely heavy is decoupled, not scaled")
def test_the_coxeter_ratio_puts_the_ring_above_the_floor() -> None:
    """PDG S056 and rho_0: u/v = the ratio of E9's and E8's Coxeter orders"""
    from physics.math.e8 import series as S
    h9, h8 = S.coxeter_order(9), S.coxeter_order(8)
    assert h9 is not None and _passes(h9 / h8)


def test_the_meetings_put_the_ring_above_the_floor_and_keep_rho() -> None:
    """PDG S056 and rho_0: the ring's lightest boson at a meeting of the hinge's couplings, M/M_Z = e^(2 pi t)
    (t = 432/109, 488/111, 120/23, modem.translation.unification.meeting): above the floor, rho - 1 = q v^2/u^2 (q = 4 or 2) negligible"""
    from physics.modem.translation import unification as U
    for i, j in ((1, 2), (1, 3), (2, 3)):
        ratio = math.exp(alphabet.turn() * float(U.meeting(i, j).turns))
        u2 = ratio ** 2 / _ring_over_z(1)
        assert _ring_over_z(u2) > _z_prime_floor() ** 2
        m = pdg.review("rho_0")
        assert all(abs(_rho_lead(u2, q) - m.value) < 2 * m.error_positive for q in (ALIKE, ACROSS))


@expected_failure(lambda: "two readings pass, the frame (u/v = 120) and the meetings of the hinge's couplings "
                  "(m/m_Z = 6.5e10 to 1.7e14), and the frame passes as u/v but not as u^2/v^2: the structure does "
                  "not force one")
def test_the_structure_forces_one_scale() -> None:
    """the ring's scale read, not chosen: exactly one structural candidate meets S056 and rho_0"""
    from physics.modem.translation import unification as U
    meet = [math.exp(alphabet.turn() * float(U.meeting(i, j).turns)) / math.sqrt(_ring_over_z(1))
            for i, j in ((1, 2), (1, 3), (2, 3))]
    cands = [DAY, YEAR, YEAR / DAY, math.sqrt(YEAR), alphabet.phi()] + meet
    assert sum(1 for x in cands if _passes(x)) == 1


# ---------------------------------------------------------------- 3. lepton number

def _orbits6() -> list[list[Root]]:
    return _C().orbits(_candidates(), 6)


@expected_failure(lambda: "the 20 neutral doublet-shaped roots fall into " + str(len(_orbits6())) + " orbits of w^6, "
                  "each holding " + ", ".join(str(sum(1 for r in o if dictionary.lepton_number(r))) for o in _orbits6())
                  + " lepton-shaped roots: a 5-cycle of places carries a pair through each place twice, so every orbit "
                  "meets k0 twice")
def test_some_tick_orbit_carries_no_lepton_number() -> None:
    """the Standard Model's L kept by the vacuum: an orbit of w^6 among the neutral colourless doublet roots (ring
    parts summing to zero) whose roots all have L = 0"""
    assert any(all(dictionary.lepton_number(r) == 0 for r in o) for o in _orbits6())


@expected_failure("the Z-ring block of a root v is p_v r_v^T, the same for v and -v; the six Higgs-shaped roots' ring "
                  "parts all have a positive product with their mean, so no weights >= 0 on the twelve Higgs-shaped "
                  "roots (and their opposites) make it vanish")
def test_a_vacuum_of_higgs_shaped_roots_does_not_mix_the_z_with_the_ring() -> None:
    """rho = 1 with the whole Cartan and L kept: non-negative weights on the Higgs-shaped roots (L = 0, both signs)
    with zero Z-ring mixing"""
    C = _C()
    higgs = [r for r in _candidates() if dictionary.lepton_number(r) == 0]
    p = C.plane_part(higgs[0])
    eff = [C.ring_part(r) if C.plane_part(r) == p else tuple(-x for x in C.ring_part(r)) for r in higgs]
    mean = tuple(sum(x) for x in zip(*eff))
    assert not all(dictionary._form(e, mean) > 0 for e in eff)


def test_b_minus_l_is_unseen_by_every_root_that_keeps_b_and_l() -> None:
    """the textbook's B - L (Marshak and Mohapatra 1980): its Cartan direction h has <h, v> = B - L = 0 on every root
    with B = L = 0, and lies outside the span of the photon and the two neutral gluons: a vacuum keeping B and L leaves
    it massless whenever the whole Cartan is gauge"""
    C = _C()
    h = dictionary.direction(dictionary.b_minus_l)
    keep = [r for r in e8.ROOTS if dictionary.baryon_number(r) == 0 and dictionary.lepton_number(r) == 0]
    assert keep and all(dictionary._form(h, r) == 0 for r in keep)
    n = dictionary.neutral()
    assert C.rank_of([n["photon"], n["neutral gluon 3"], n["neutral gluon 8"], h]) == 4


@expected_failure(lambda: "a vacuum keeping L (every root L = 0, and B = 0) leaves B - L unseen: "
                  + str(_l_kept_massless()) + " massless Cartan directions, the photon, two gluons and B - L: L kept "
                  "and every other neutral direction heavy exclude each other")
def test_a_heavy_ring_keeps_lepton_number() -> None:
    """the Standard Model's L kept and PDG S056: the vacuum of every L = 0 colourless doublet root and every L = 0 ring
    root leaves only the photon and the two neutral gluons massless with the whole Cartan"""
    assert _l_kept_massless() == 3


def _l_kept_massless() -> int:
    C = _C()
    vac = {r: F(1) for r in _candidates() + list(C.ring_roots()) if dictionary.lepton_number(r) == 0}
    return len(C.unseen_by(vac, _whole_cartan()))


def test_the_rings_lepton_number() -> None:
    """the ring's 20 roots: the 8 joining k0 to a family place carry L = +-1 (their X), the 12 of the families' SU(4)
    L = 0; every orbit of the tick on the ring holds two with L != 0, of opposite signs"""
    C = _C()
    ring = C.ring_roots()
    assert sorted(abs(dictionary.lepton_number(r)) for r in ring) == [0] * 12 + [1] * 8
    for o in C.orbits(ring, 1):
        ls = [dictionary.lepton_number(r) for r in o if dictionary.lepton_number(r)]
        assert len(o) == 5 and sorted(ls) == [-1, 1]


# ---------------------------------------------------------------- 4. one doublet

def test_the_five_roots_are_one_doublet_at_five_places() -> None:
    """w^6 fixes every root and Cartan direction of the Standard Model's gauge algebra (periods 1, 2, 3), so it commutes
    with the gauge group: the orbit's five roots are one doublet carried to five pairs of ring places, each place
    twice, with one plane part (one T3, one Y)"""
    from physics.math import kind as particles
    C = _C()
    assert C.fixes(6, C.gauge_roots())
    for vac in _tick_vacua():
        assert len({C.plane_part(r) for r in vac}) == 1
        places = [p for r in vac for p in particles.particle(r, dictionary.reflection_order()).places]
        assert len({tuple(sorted(particles.particle(r, dictionary.reflection_order()).places)) for r in vac}) == 5
        assert sorted(places.count(k) for k in set(places)) == [2] * 5


def test_the_orbit_vacuum_is_one_doublets_neutral_member() -> None:
    """Georgi and Nanopoulos 1979 (the Higgs basis): the vacuum Phi = sum_k E_(v_k) of the five roots is one SU(2)
    doublet's member: one W root lowers it to zero, the other raises it to a charged state that it raises no further"""
    C = _C()
    w = [r for r in C.gauge_roots() if C.piece_norm(r, 2) == 2]
    assert len(w) == 2
    for vac in _tick_vacua():
        phi = {r: F(1) for r in vac}
        ups = [C.raised(phi, a) for a in w]
        assert sorted(bool(u) for u in ups) == [False, True]
        (a, up), = [(a, u) for a, u in zip(w, ups) if u]
        assert not C.raised(up, a)
        assert {dictionary.reading(r).charge for r in up} == {dictionary.reading(next(iter(phi))).charge + dictionary.reading(a).charge}


# ---------------------------------------------------------------- 5. the ring gauged whole: Goldstones

def _ring_gauged():
    C = _C()
    return list(C.gauge_roots()) + list(C.ring_roots()), _whole_cartan()


def test_every_broken_ring_generator_is_eaten() -> None:
    """Higgs 1964, Kibble 1967: with SU(5)' gauged whole beside the Standard Model, the massive vector fields are as many
    as the generators the vacuum breaks (the rank of T -> [T, Phi]): every Goldstone is eaten, none left"""
    C = _C()
    roots, cartan = _ring_gauged()
    for higgs, o in _whole_vacua():
        vac = C.with_ring(higgs, YEAR ** 2, o)
        assert C.massive_count(vac, roots, cartan) == C.broken_count(vac, roots, cartan)


def test_the_ring_gauged_whole_leaves_no_extra_massless_boson() -> None:
    """PDG S056 (no extra massless neutral gauge boson): with SU(5)' gauged whole and the tick's vacuum (the Higgs orbit
    and the ring's orbit at u/v = YEAR), the massless gauge fields are the eight gluons and the photon."""
    assert _massless_whole() == {9}
    C = _C()
    roots, cartan = _ring_gauged()
    n_dict = dictionary.neutral()
    gluons = [r for r in roots if dictionary.name(r) == "gluon"]
    non_gluons = [r for r in roots if dictionary.name(r) != "gluon"]
    for h in _tick_vacua():
        for o in C.ring_orbits():
            vac = C.with_ring(h, YEAR ** 2, o)
            ub = C.unseen_by(vac, cartan)
            assert len(ub) == 3 and C.rank_of(ub + [n_dict["photon"], n_dict["neutral gluon 3"], n_dict["neutral gluon 8"]]) == 3
            assert C.mass_spectrum_of(vac, gluons, ()) == {F(0): 6}
            assert F(0) not in C.mass_spectrum_of(vac, non_gluons, ())


def test_the_rings_orbit_alone_leaves_four_ring_directions_unbroken() -> None:
    """Kostant 1959: an orbit of the tick on the ring's roots, equal weights, is a cyclic element of SU(5)': its compact
    centralizer in SU(5)' has dimension 4 (beside the twelve of the Standard Model, untouched): 24 - 4 = 20 broken"""
    C = _C()
    roots, cartan = _ring_gauged()
    for o in C.ring_orbits():
        spec = C.mass_spectrum_of({s: F(1, 5) for s in o}, roots, cartan)
        assert spec[F(0)] == 12 + 4


@expected_failure(lambda: "the four directions every ring vacuum the tick keeps leaves unbroken (a polynomial in one "
                  "cyclic element) take masses from the weak vacuum alone, whatever u: with the tick's vacuum at "
                  + _extra_light_said(_tick_vacua()) + " m_Z^2, with one Higgs root at "
                  + _extra_light_said([{v: F(1)} for v in sorted(_neutral_higgs())]) + " m_Z^2")
def test_the_ring_gauged_whole_puts_every_extra_boson_above_the_floor() -> None:
    """PDG S056: with SU(5)' gauged whole and the ring's orbit at u/v = YEAR, every massive gauge field other than the
    W and the Z is above the Z' floor, for the tick's Higgs orbit and for one Higgs root"""
    for higgs, o in _whole_vacua():
        assert min(_extra_light(higgs, o)) > _z_prime_floor() ** 2


def _whole_vacua() -> list[tuple[dict, tuple]]:
    """every Higgs vacuum here (the tick's two orbits, and each of the six roots alone) with every orbit of the ring"""
    higgs = _tick_vacua() + [{v: F(1)} for v in sorted(_neutral_higgs())]
    return [(h, o) for h in higgs for o in _C().ring_orbits()]


def _extra_light_said(higgs: list[dict]) -> str:
    """the extra light fields' masses over m_Z^2 for these Higgs vacua with every orbit of the ring, each distinct list once"""
    seen = sorted({tuple(round(x, 3) for x in _extra_light(h, o)) for h in higgs for o in _C().ring_orbits()})
    return " or ".join(", ".join(f"{x:.3f}" for x in t) for t in seen)


def _extra_light(higgs: dict, ring) -> list[float]:
    """the massive fields of the weak scale (below 10, the ring's own at u^2 (3 - phi)/5 and above) other than the W (1/2)
    and the Z (the heaviest of them), over m_Z^2"""
    C = _C()
    roots, cartan = _ring_gauged()
    spec = C.mass_spectrum_of(C.with_ring(higgs, YEAR ** 2, ring), roots, cartan)
    light = sorted(float(m) for m, k in spec.items() for _ in range(k) if m and float(m) < 10)
    light.remove(0.5)
    light.remove(0.5)
    z = max(light)
    return [x / z for x in light if x != z]


def _rho_whole(higgs: dict, ring) -> float:
    """rho with SU(5)' gauged whole and the given orbit of the ring at u/v = YEAR: m_W^2/(m_Z^2 cos^2), the Z the most plane-like
    massive field"""
    C = _C()
    roots, cartan = _ring_gauged()
    ev, V = np.linalg.eigh(C.mass_matrix_of(C.with_ring(higgs, YEAR ** 2, ring), roots, cartan))
    k = max((k for k in range(len(ev)) if ev[k] > 1e-9), key=lambda k: V[0, k] ** 2 + V[1, k] ** 2)
    return float(C.charged_mass(C.with_ring(higgs, YEAR ** 2, ring), C.gauge_roots())) / (ev[k] * float(1 - dictionary.weinberg_angle()))


def test_one_doublet_keeps_rho_with_the_ring_gauged_whole() -> None:
    """RPP 2024 eq. 10.87a, rho_0 = 1.00031(19): one Higgs root and the ring's orbit at u/v = YEAR, SU(5)' gauged whole:
    the Z mixes with nothing new, rho = 1 + q/YEAR^2 to leading order, q = 4 alike and q = 2 across, for all 24 pairs"""
    m = pdg.review("rho_0")
    for v, o, q in _ring_pairs():
        r = _rho_whole({v: F(1)}, o)
        assert abs(r - _rho_lead(YEAR ** 2, q)) < 1e-6 and abs(r - m.value) < 2 * m.error_positive


@expected_failure(lambda: f"with SU(5)' gauged whole the tick's Higgs orbit mixes the Z with the four light ring "
                  "fields: rho = " + ", ".join(sorted({f"{_rho_whole(h, o):.4f}" for h in _tick_vacua()
                                                         for o in _C().ring_orbits()})))
def test_the_tick_vacuum_keeps_rho_with_the_ring_gauged_whole() -> None:
    """RPP 2024 eq. 10.87a, rho_0 = 1.00031(19): the tick's Higgs orbit and the ring's orbit at u/v = YEAR, SU(5)' gauged
    whole, within two standard deviations"""
    m = pdg.review("rho_0")
    assert all(abs(_rho_whole(h, o) - m.value) < 2 * m.error_positive for h in _tick_vacua() for o in _C().ring_orbits())


@expected_failure(lambda: "every vacuum the tick keeps on the ring (a weight on each of its four orbits) is a "
                  "polynomial in one cyclic element: unbroken ring directions " + str(_ring_unbroken_by_kept()))
def test_some_ring_vacuum_the_tick_keeps_breaks_su5_prime_whole() -> None:
    """PDG S056: a ring vacuum kept by the tick (constant weight on each orbit of w, weights 1 or 2 on any non-empty set
    of the four orbits) breaks every ring generator: no ring direction unbroken"""
    assert min(_ring_unbroken_by_kept()) == 0


def _ring_unbroken_by_kept() -> list[int]:
    import itertools
    C = _C()
    roots, cartan = _ring_gauged()
    os_ = C.orbits(C.ring_roots(), 1)
    out = set()
    for ws in itertools.product((0, 1, 2), repeat=len(os_)):
        if any(ws):
            vac = {s: F(w) for o, w in zip(os_, ws) if w for s in o}
            out.add(C.mass_spectrum_of(vac, roots, cartan).get(F(0), 0) - 12)
    return sorted(out)


def _massless_whole() -> set[int]:
    C = _C()
    roots, cartan = _ring_gauged()
    return {C.mass_spectrum_of(C.with_ring(h, YEAR ** 2, o), roots, cartan).get(F(0), 0)
            for h in _tick_vacua() for o in C.ring_orbits()}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
