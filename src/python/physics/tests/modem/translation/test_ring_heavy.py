"""The photon pure (run 2744): what makes the ring's Cartan directions heavy, or not gauge at all.

Run 2742 (test_condensate) found light as the Cartan direction a condensed neutral Higgs root does not see, with rho = 1
on the Standard Model's four Cartan directions; with all eight of E8's, rho = 2/5 (the root has 6/5 of its |v|^2 = 2
on the tick's ring, ker Phi_5(w)). The targets, each a test with its source (written first, seen red;
tests/targets.py marks what is not reached):

1. rho_0 = 1 at tree level (Veltman 1977; the PDG's global fit rho_0 = 1.00031(19), RPP 2024 eq. 10.87a) with the
   whole Cartan of E8 light or heavy as the structure says.
2. e+ e- -> neutral bosons: only the photon and the Z below the PDG's Z' limits (S056: Z'_SSM > 5.15 TeV, Z_chi
   > 4.8 TeV, Z_psi > 4.56 TeV, Z_eta > 3.9 TeV): a heavy scale for every other neutral direction; and heavy Z' raise
   rho_0 above 1 through mixing (RPP 2024, sec. 10.7).
3. One Higgs doublet (the PDG's one H, 25); the vacuum carries no lepton number (the Standard Model's L is kept).
4. The photon massless and coupling as Q with the whole Cartan.
5. Q kept at every vertex with the vacuum; C (the conjugate vacuum) the same masses; CPT on any new rule: a particle
   and its antiparticle carry the same energy (the CPT theorem; PDG m(e+) = m(e-)).

The candidates, all tested (none chosen by taste): (a) a second condensate on the ring's own roots; (b) the ring's
directions as the generations' (global, not gauge); (c) the vacuum as an orbit of the tick; (d) E8 > SU(5) x SU(5)'
(Slansky 1981) and where the tick puts the ring; (e) the ring as the four links' (a body's year: four days, one on each
link), its four directions the 4-momentum of what moves, not gauge fields.

The machine (physics.modem.translation.condensate) names nothing; the names are the dictionary's.
"""
from __future__ import annotations

import sys
from fractions import Fraction

import numpy as np

from physics.observer import dictionary
from physics.math import e8
from physics.math.counts import DAY, LINKS, YEAR
from physics.data import pdg, pdg_mc
from physics.math.e8 import Root
from physics.tests.targets import expected_failure, run_module

F = Fraction
Z_PRIME = ("S056Z1C", "S056ZCH", "S056ZPS", "S056ZET")   # the PDG's Z' mass limits: SSM, chi, psi, eta


def _C():
    from physics.modem.translation import condensate as C
    return C


def _neutral_higgs() -> list[Root]:
    return [r for r in dictionary.higgs_roots() if dictionary.reading(r).charge == 0]


SIDES, DIAGONALS = F(1, 3), F(-4, 3)      # condensate.ring_turn of a neutral Higgs root: its two ring places are neighbours
STEP_ONE, STEP_TWO = F(-1), F(0)          # (a side of the pentagon) or not (a diagonal); of a ring orbit: its roots join
ALIKE, ACROSS = 4, 2                      # neighbouring places or not. q (condensate.ring_mixing): 4 alike, 2 across


def _alike(v: Root, orbit) -> bool:
    """a Higgs root on a side with an orbit of sides, or on a diagonal with an orbit of diagonals"""
    C = _C()
    return (C.ring_turn(v), C.ring_turn(orbit[0])) in ((SIDES, STEP_ONE), (DIAGONALS, STEP_TWO))


def _ring_pairs() -> list[tuple[Root, tuple[Root, ...], int]]:
    """all 6 x 4 pairs (a neutral Higgs root, an orbit of the tick on the ring's roots) with the q the rule gives: no
    root and no orbit is picked (18 Dec; the single root min(...) of run 2796 and condensate's first orbit are gone)"""
    return [(v, o, ALIKE if _alike(v, o) else ACROSS) for v in sorted(_neutral_higgs()) for o in _C().ring_orbits()]


def _tick_vacua() -> list[dict]:
    """(c): the vacua the tick's ring step keeps: a neutral Higgs root's orbit under w^6 (period 5 on the ring, the
    identity on periods 1, 2, 3), equal weights. The six candidates lie on two orbits, the pentagon's five sides and
    its five diagonals: two vacua, and every test here holds for both"""
    C = _C()
    out: dict[frozenset, dict] = {}
    for v in sorted(_neutral_higgs()):
        vac = C.orbit_condensate(v, 6)
        out.setdefault(frozenset(vac), vac)
    assert len(out) == 2 and {C.ring_turn(r) for vac in out.values() for r in vac} == {SIDES, DIAGONALS}
    return list(out.values())


def _plane():
    return _C().carrier_space(1) + _C().carrier_space(2)


def _whole_cartan():
    return _C().gauge_cartan() + _C().carrier_space(5)


def _rho(cond, cartan) -> Fraction:
    s = _C().neutral_masses(cond, cartan, _plane())
    mz2 = max((m for m, plane in s if m), key=lambda m: dict((x, y) for x, y in s)[m])    # the most plane-like
    mw2 = _C().charged_mass(cond, _C().gauge_roots())
    return mw2 / (mz2 * (1 - dictionary.weinberg_angle()))


def _z_prime_floor() -> float:
    """the weakest of the PDG's Z' limits over m_Z (GeV over GeV)"""
    lims = [pdg.limit(k) for k in Z_PRIME]
    assert all(m.unit == "GeV" and m.is_limit for m in lims)
    return min(m.value for m in lims) / (pdg.mass("S044").value / 1000)


# ---------------------------------------------------------------- 1. rho = 1 with the whole Cartan

def test_rho_is_one_with_the_whole_cartan() -> None:
    """Veltman 1977, RPP 2024 eq. 10.87a (rho_0 = 1.00031(19)): with all eight Cartan directions of E8 as gauge fields
    and the tick's vacuum, rho = m_W^2/(m_Z^2 cos^2 theta_W) = 1, the Z alone in the plane of W3 and B"""
    m = pdg.review("rho_0")
    for vac in _tick_vacua():
        r = _rho(vac, _whole_cartan())
        assert r == 1 and abs(float(r) - m.value) < 3 * m.error_positive


def test_the_tick_vacuum_does_not_mix_the_z_with_the_ring() -> None:
    """the plane-ring block of the Cartan mass matrix, p (sum_i |c_i|^2 r_i)^T, vanishes for the orbit: its ring
    parts sum to zero (1 + w + w^2 + w^3 + w^4 = 0 on ker Phi_5)"""
    C = _C()
    for cond in _tick_vacua():
        assert len(cond) == 5
        assert C.ring_sum(cond) == tuple(F(0) for _ in range(8))
        assert C.mixing(cond, _plane(), C.carrier_space(5)) == [[0] * 4, [0] * 4]


# ---------------------------------------------------------------- 2. no extra neutral boson below the Z' limits

@expected_failure(lambda: "the tick's vacuum leaves the ring's four directions at the weak scale: m^2/m_Z^2 = "
                  + "; ".join(", ".join(f"{x:.4f}" for x in _ring_over_z(v)) for v in _tick_vacua()) + f" against the PDG's floor ({_z_prime_floor():.1f})^2")
def test_the_tick_vacuum_puts_the_ring_above_the_z_prime_limits() -> None:
    """PDG S056: no extra neutral gauge boson below the Z' limits (3.9 to 5.15 TeV): with the whole Cartan gauge and the
    tick's vacuum, every massive neutral direction other than the Z is above (limit/m_Z)^2 m_Z^2"""
    assert min(min(_ring_over_z(vac)) for vac in _tick_vacua()) > _z_prime_floor() ** 2


def _ring_over_z(vac: dict) -> list[float]:
    s = _C().neutral_masses(vac, _whole_cartan(), _plane())
    (mz2,) = [m for m, plane in s if m and plane]
    return sorted(float(m / mz2) for m, plane in s if m and not plane)


@expected_failure("the ring's own condensate (a) is not forced in scale: the structure reads no ratio of its size to "
                  "the weak one, so the PDG's floor on the Z' (3.9 TeV, about 43 m_Z) is not reached by a reading")
def test_the_structure_gives_the_rings_scale_above_the_z_prime_limits() -> None:
    """PDG S056: the ring's condensate u against the weak one v: u/v from the structure, with every ring mass above
    the Z' floor"""
    ratio = _C().ring_scale()
    assert ratio ** 2 * min(_C().ring_unit_masses()) > _z_prime_floor() ** 2


def test_a_heavy_ring_raises_rho_above_one_through_mixing() -> None:
    """RPP 2024 sec. 10.7: heavy Z' bosons decrease m_Z through mixing and lead to rho_0 > 1, rho_0 -> 1 as they grow
    heavy: one Higgs root (its ring part mixes the Z) with an orbit of the ring condensed at scale u^2 = lambda, for
    every one of the six roots with every one of the four orbits"""
    for v, o, _q in _ring_pairs():
        rhos = []
        for lam in (1, 10, 100, 1000):
            cond = {v: F(1)} | {s: F(lam) for s in o}
            rhos.append(_rho(cond, _whole_cartan()))
        assert all(r > 1 for r in rhos) and rhos == sorted(rhos, reverse=True) and rhos[-1] - 1 < F(1, 100)


# ---------------------------------------------------------------- (a) the ring's own roots

def test_the_ring_holds_twenty_roots_an_a4() -> None:
    """Slansky 1981 (E8 > SU(5) x SU(5)): the roots in ker Phi_5(w) are 20, closed under the sums that are roots (an A4,
    SU(5)'); the roots orthogonal to the ring are another 20; the other 200 are the (5, 10bar) + (5bar, 10) + (10, 5) +
    (10bar, 5bar)"""
    C = _C()
    ring = C.ring_roots()
    assert len(ring) == 20
    ring_set = set(ring)
    assert all(Root(tuple(x + y for x, y in zip(a, b))) in ring_set for a in ring for b in ring
               if dictionary._form(a, b) == -1)
    other = [r for r in e8.ROOTS if C.piece_norm(r, 5) == 0]
    assert len(other) == 20 and set(C.gauge_roots()) <= set(other)
    assert sorted({C.piece_norm(r, 5) for r in e8.ROOTS if r not in ring_set and r not in set(other)}) == [F(4, 5), F(6, 5)]


def test_a_ring_condensate_leaves_the_standard_model_whole() -> None:
    """a condensate on the ring's own roots (one orbit of the tick) gives no mass to the twelve generators of periods
    2 and 3 with the Cartan of periods 1, 2, 3, and gives all four ring directions a mass; the ring's 20 roots are four
    orbits of five, and every orbit gives the same masses (the choice is not a put-in)"""
    C = _C()
    orbits = C.ring_orbits()
    assert len(orbits) == 4 and sorted(r for o in orbits for r in o) == sorted(C.ring_roots())
    for o in orbits:
        assert C.mass_spectrum_of({s: F(1) for s in o}, C.gauge_roots(), C.gauge_cartan()) == {F(0): 12}
        assert tuple(C.ring_masses(o)) == C.ring_unit_masses()                         # every orbit the same masses
    assert all(m > 0 for m in C.ring_unit_masses())


# ---------------------------------------------------------------- (b) the ring as the generations'

def test_the_rings_charges_are_the_places() -> None:
    """Slansky 1981 (248 of E8 > SU(5) x SU(5)'): the 200 roots with parts on both sides carry 30 ring parts (the
    weights of the 5, 5bar, 10 and 10bar of SU(5)'), ten of them on ten roots each (a 10 or 10bar of SU(5)), twenty on
    five (a 5 or 5bar); every root of one class sits on one set of ring places (reading A): the ring's charges are the
    places, family numbers and SO(10)'s X, not new forces of the plane"""
    from physics.math import kind as particles
    C = _C()
    ring, other = set(C.ring_roots()), {r for r in e8.ROOTS if C.piece_norm(r, 5) == 0}
    classes: dict = {}
    for r in e8.ROOTS:
        if r not in ring and r not in other:
            classes.setdefault(C.ring_part(r), []).append(r)
    assert len(classes) == 30
    assert sorted(len(v) for v in classes.values()) == [5] * 20 + [10] * 10
    for rs in classes.values():
        assert len({tuple(sorted(particles.particle(r, dictionary.reflection_order()).places)) for r in rs}) == 1


@expected_failure("every colourless neutral doublet root has 6/5 of |v|^2 = 2 on the ring: a vacuum of one breaks the "
                  "ring's charges, and if they are global, not gauge, each broken one leaves a massless Goldstone boson")
def test_some_vacuum_root_is_unseen_by_the_ring() -> None:
    """Goldstone 1961: a broken global charge leaves a massless scalar; the PDG lists none coupling to matter. Reading
    the ring as global charges (b) needs a vacuum root with no ring part"""
    C = _C()
    assert any(C.piece_norm(r, 5) == 0 for r in _candidates())


def _candidates() -> list[Root]:
    C = _C()
    A = dictionary.neutral()["photon"]
    out = []
    for r in e8.ROOTS:
        if C.piece_norm(r, 3) == 0 and C.piece_norm(r, 1) and C.piece_norm(r, 2):
            hs = C.unseen(r, _plane())
            if len(hs) == 1 and dictionary.parallel(hs[0], A):
                out.append(r)
    return out


# ---------------------------------------------------------------- (c) the vacuum as the tick's orbit

def test_the_six_higgs_roots_share_one_x_part() -> None:
    """no condensate of the six Higgs-shaped roots alone has zero ring part: their ring parts all lie on one side of
    their mean (each has a positive product with it), so no weights >= 0 cancel them; the orbit's cancellation needs
    lepton-shaped roots"""
    C = _C()
    parts = [C.ring_part(r) for r in _neutral_higgs()]
    mean = tuple(sum(x) for x in zip(*parts))
    assert all(dictionary._form(p, mean) > 0 for p in parts)          # all on one side: no weights >= 0 sum them to zero


@expected_failure(lambda: "the tick's vacuum holds " + " and ".join(str(n) for n in _lepton_shaped()) + " lepton-shaped "
                  "roots (L on a pair with k0; on the pentagon's sides and on its diagonals) beside the Higgs-shaped: "
                  "it carries lepton number")
def test_the_tick_vacuum_carries_no_lepton_number() -> None:
    """the Standard Model keeps L (no neutrinoless double beta decay seen, PDG): every root of the vacuum has L = 0"""
    assert set(_lepton_shaped()) == {0}


def _lepton_shaped() -> list[int]:
    """the roots with L != 0 in each of the tick's two vacua"""
    return [sum(1 for r in vac if dictionary.lepton_number(r) != 0) for vac in _tick_vacua()]


@expected_failure(lambda: f"the tick's vacuum is an orbit of {len(_tick_vacua()[0])} roots on {len(_tick_vacua()[0])} "
                  "pairs of ring places (the pentagon's sides, or its diagonals), not one doublet")
def test_the_tick_vacuum_is_one_doublet() -> None:
    """the PDG's one H (25): the vacuum is one doublet's neutral member"""
    assert [s.mcid for s in pdg_mc.states() if s.name == "H"] == [25]
    assert all(len(vac) == 1 for vac in _tick_vacua())


# ---------------------------------------------------------------- 4. the photon with the whole Cartan

def test_the_photon_stays_massless_and_couples_as_q_with_the_whole_cartan() -> None:
    """Weinberg 1967: with the whole Cartan and the tick's vacuum the massless neutral directions are the photon, the
    two neutral gluons and nothing else; the photon is A = W3 + B (charges Q), the gluons massless (eight)"""
    C = _C()
    n = dictionary.neutral()
    for cond in _tick_vacua():
        unseen = C.unseen_by(cond, _whole_cartan())
        assert len(unseen) == 3
        plane_unseen = C.unseen_by(cond, _plane())
        assert len(plane_unseen) == 1 and dictionary.parallel(plane_unseen[0], n["photon"])
        spec = C.mass_spectrum_of(cond, C.gauge_roots(), _whole_cartan())
        assert spec[F(0)] == 9 and spec[F(1, 2)] == 2


# ---------------------------------------------------------------- 5. Q kept, C, CPT

def test_charge_is_kept_by_the_tick_vacuum_and_c_gives_the_same_masses() -> None:
    """[E_v, E_a] keeps Q for every root v of the vacuum; the conjugate vacuum (every v to -v) gives the same spectrum"""
    from physics.math.e8 import bracket
    C = _C()
    for cond in _tick_vacua():
        for v in cond:
            assert dictionary.reading(v).charge == 0
            for a in e8.ROOTS:
                if bracket.bracket_of_roots(v, a) is not None:
                    assert dictionary.reading(Root(tuple(x + y for x, y in zip(a, v)))).charge == dictionary.reading(a).charge
        conj = {Root(tuple(-x for x in v)): c for v, c in cond.items()}
        assert C.mass_spectrum_of(conj, C.gauge_roots(), _whole_cartan()) == \
               C.mass_spectrum_of(cond, C.gauge_roots(), _whole_cartan())


# ---------------------------------------------------------------- (d) the breaking chain

@expected_failure(lambda: "the carriers tau_j - tau_k that run 1804 carries onto E12's steps n_a - n_b are roots "
                  "with parts on every clock: squared parts on periods (1, 2, 3, 5) = " + "; ".join(
                      "(" + ", ".join(str(x) for x in p) + ")" for p in sorted(set(_carrier_parts())))
                  + ": the steps of space come from the copies (reading B), not from the tick's ring")
def test_the_carriers_that_are_e12s_steps_lie_in_the_ring() -> None:
    """(d, e) E8 > SO(10) x SU(4) (Slansky 1981): the four families' carriers tau_j - tau_k, which one Weyl element of
    E12 carries onto the twelve steps between E12's four null links (run 1804, observer.spacetime.modem_links), lie in the
    tick's ring: the links' steps would be the ring's directions"""
    assert all(p[:3] == (0, 0, 0) for p in _carrier_parts())


def _carrier_parts() -> list[tuple]:
    from physics.observer.spacetime import modem_links as ML
    C = _C()
    t = ML._TAU8
    diffs = [tuple(F(a) - F(b) for a, b in zip(t[j], t[k])) for j in range(1, 5) for k in range(1, 5) if j < k]
    return [tuple(C.piece_norm(d, p) for p in (1, 2, 3, 5)) for d in diffs]


@expected_failure(lambda: "the ring's form is positive definite (signature " + str(_ring_signature())
                  + "): no linear reading of its four directions carries the Minkowski form of a 4-momentum")
def test_the_rings_form_is_the_minkowski_form_of_a_four_momentum() -> None:
    """(e) Minkowski 1908: a 4-momentum's invariant m^2 = E^2 - |p|^2 has signature (1, 3) (E12's four links: the form
    eta = 1 - J, modem.translation.momentum.ETA); read as the links', the ring's own form must have it"""
    from physics.modem.translation import momentum as Mo
    eta = np.linalg.eigvalsh(Mo.ETA.astype(float))
    assert sorted(int(np.sign(x)) for x in eta) == sorted(_ring_signature_list())


def _ring_signature_list() -> list[int]:
    C = _C()
    ring = C.carrier_space(5)
    G = np.array([[float(dictionary._form(a, b)) for b in ring] for a in ring])
    return [int(np.sign(x)) for x in np.linalg.eigvalsh(G)]


def _ring_signature() -> tuple[int, int]:
    s = _ring_signature_list()
    return (s.count(1), s.count(-1))


# ---------------------------------------------------------------- (e) the ring as the four links

def test_the_rank_splits_four_and_four_the_ring_one_galois_orbit_of_order_links() -> None:
    """the Standard Model's Cartan rank 4 is the tick's periods 1, 2, 3 (B, W3, the two neutral gluons); the other four
    are the ring, whose eigenvalues zeta^k (k = 1..4) are one orbit of Gal(Q(zeta_5)/Q), cyclic of order 4 = LINKS =
    YEAR/DAY: a body's year, one day on each link"""
    C = _C()
    n = dictionary.neutral()
    sm = C.gauge_cartan()
    assert len(sm) == 4 and len(C.carrier_space(5)) == 4 == LINKS == YEAR // DAY
    for k in ("W3", "B", "neutral gluon 3", "neutral gluon 8"):
        assert C.piece_norm(n[k], 5) == 0
    assert C.galois_orbit(5) == (1, 2, 3, 4)


@expected_failure(lambda: "the modem's move over a year, link_map(YEAR), has rank " + str(_ring_rank_year())
                  + " on the ring (it reads only the day sum): no window of the default order reads the ring alone "
                  "as the four links' move")
def test_the_year_reads_the_ring_as_the_four_links_move() -> None:
    """(e2) the ring's four directions are the four links': over a year (one day on each link) the move c = M a reads a
    root's ring part injectively (rank 4 on ker Phi_5) and nothing of periods 2 and 3 (the charges move nobody)"""
    from physics.modem.demodulation import durations as Du
    M = Du.link_map(YEAR).astype(float)
    C = _C()
    on = lambda d: np.linalg.matrix_rank(M @ np.array([[float(x) for x in h] for h in C.carrier_space(d)]).T)
    assert on(5) == 4 and on(2) == 0 and on(3) == 0


def _ring_rank_year() -> int:
    from physics.modem.demodulation import durations as Du
    M = Du.link_map(YEAR).astype(float)
    return int(np.linalg.matrix_rank(M @ np.array([[float(x) for x in h] for h in _C().carrier_space(5)]).T))


@expected_failure("a linear reading of the ring as (E, p) negates the energy under a -> -a (C, and CP), so a particle "
                  "and its antiparticle would carry opposite energies; the ring's share of the modem's energy move "
                  "(sum g^2, 6 |P_5 a|^2 a day) is C-even but quadratic, not a 4-vector")
def test_a_linear_ring_momentum_gives_particle_and_antiparticle_one_energy() -> None:
    """(e4) CPT (Lueders 1954, Pauli 1955; PDG m(e+) = m(e-)): read the ring part as the four links' move, E the links'
    common part; E(a) = E(-a) > 0 for every root with a ring part"""
    C = _C()
    for a in e8.ROOTS:
        if C.piece_norm(a, 5):
            E = sum(C.ring_part(a))
            assert E > 0 and E == sum(C.ring_part(Root(tuple(-x for x in a))))


def test_the_modems_energy_move_gives_the_ring_its_share_c_even() -> None:
    """the modem's energy move over a day, sum_t g_t(a)^2 with g_t = <w^(t+1) a, theta>, is the same for a and -a
    (C-even) and holds 6 |P_5 a|^2 from the ring"""
    from physics.machine import tick
    C = _C()
    w = np.array(tick.tick_matrix(), dtype=np.int64)
    row = np.array(e8.THETA, dtype=np.int64) @ np.array(e8.CARTAN, dtype=np.int64)
    for a in e8.ROOTS[:40]:
        x = np.array(a, dtype=np.int64)
        g2 = sum(int(row @ np.linalg.matrix_power(w, t + 1) @ x) ** 2 for t in range(DAY))
        g2m = sum(int(row @ np.linalg.matrix_power(w, t + 1) @ -x) ** 2 for t in range(DAY))
        assert g2 == g2m
        assert C.clock_energy(a)[5] == 6 * C.piece_norm(a, 5)


@expected_failure(lambda: "e+ e- with the ring read as the links' (e): the electron's ring remainder (6/5 left, 4/5 "
                  "right) is carried off only if the ring is the pair's momentum, which today's modem does not read "
                  f"(rank {_ring_rank_year()} on the ring over a year)")
def test_with_the_ring_as_momentum_e_plus_e_minus_meet_in_the_photon_and_the_z_only() -> None:
    """(e3) PDG: e+ e- annihilate through the photon and the Z only; with the gauge Cartan of periods 1, 2, 3 (rho = 1,
    run 2742) and the ring read as momentum, the ring part of H_a is the pair's energy-momentum carried off"""
    assert _ring_rank_year() == 4


# ---------------------------------------------------------------- which neutral Higgs root: all alike (run 2796)

def test_every_neutral_higgs_root_is_alike_for_the_vacuum() -> None:
    """Run 2796: the vacuum is built on one neutral Higgs root, and no result here may hang on which (on the order of
    a list): every candidate has the same parts on the tick's four carrier spaces, |P_d v|^2 = 3/10, 1/2, 0, 6/5
    (d = 1, 2, 3, 5), reads (Y, T3, Q) = (1/2, -1/2, 0), and gives the same rho, the same neutral masses and the
    neutral masses, with the tick's vacuum and with the one root alone. Not alike: the mixing q with ONE orbit of the
    ring (condensate.ring_mixing): each of the ring's four orbits gives q = 4 on three candidates and q = 2 on the
    other three (the whole table and its rule: test_the_ring_mixing_is_four_alike_and_two_across), so a result that
    uses one root with one ring orbit is stated for both"""
    C, cands = _C(), _neutral_higgs()
    assert len(cands) == 6                                 # one per pair of ring places that leaves out k0
    assert {tuple(C.piece_norm(v, d) for d in (1, 2, 3, 5)) for v in cands} == {(F(3, 10), F(1, 2), F(0), F(6, 5))}
    assert {(x.hypercharge, x.weak_isospin, x.charge) for x in map(dictionary.reading, cands)} == {(F(1, 2), F(-1, 2), F(0))}
    for o in C.ring_orbits():
        assert sorted(C.ring_mixing(v, o) for v in cands) == [2, 2, 2, 4, 4, 4]
    for vac_of in (lambda v: C.orbit_condensate(v, 6), lambda v: {v: F(1)}):
        assert len({_rho(vac_of(v), _whole_cartan()) for v in cands}) == 1
        # the masses, each massive direction with its share in the plane (a massless direction's share is the basis's)
        assert len({tuple(sorted((round(float(m), 9), round(pl, 9) if m else -1.0)
                                 for m, pl in C.neutral_masses(vac_of(v), _whole_cartan(), _plane()))) for v in cands}) == 1


# ---------------------------------------------------------------- which root with which orbit: the whole table (18 Dec)

def _q_closed(d: int, k: int) -> F:
    """q(d, k) = sum_(j=1..4) (1 + cos(2 pi j d/5))/(1 - cos(2 pi j k/5)), exact in Q(sqrt 5): d the distance round the
    ring of five between the Higgs root's two places, k the step of the orbit's roots. cos(2 pi/5) = (phi - 1)/2,
    cos(4 pi/5) = -phi/2; a + b sqrt 5 as a pair of fractions"""
    cos = {0: (F(1), F(0)), 1: (F(-1, 4), F(1, 4)), 2: (F(-1, 4), F(-1, 4))}       # cos(2 pi m/5), m = 0, 1, 2
    def c(m: int) -> tuple[F, F]:
        m %= 5
        return cos[min(m, 5 - m)]
    tot = [F(0), F(0)]
    for j in range(1, 5):
        (a, b), (e, f) = c(j * d), c(j * k)
        num, den = (1 + a, b), (1 - e, -f)
        n = den[0] ** 2 - 5 * den[1] ** 2                                         # 1/(x + y sqrt 5) = (x - y sqrt 5)/n
        tot[0] += (num[0] * den[0] - 5 * num[1] * den[1]) / n
        tot[1] += (num[1] * den[0] - num[0] * den[1]) / n
    assert tot[1] == 0
    return tot[0]


def test_the_ring_mixing_is_four_alike_and_two_across() -> None:
    """The whole table, six neutral Higgs roots by the four orbits of the tick on the ring's roots (Sherman and Morrison
    1950 for the Schur complement; the ring is an A4 on five places the tick carries round, Slansky 1981):

        q(v, orbit) = b^T R^-1 b = 4  when the root and the orbit are alike,  2  when they lie across,

    alike: the root's two ring places are neighbours (a side of the pentagon, ring_turn = 1/3) and the orbit's roots
    join neighbours (ring_turn = -1), or both are diagonals (ring_turn = -4/3 and 0). Three roots are sides, three
    diagonals; two orbits step by one place (one the negatives of the other), two by two. The reason, on the two
    planes the tick turns the ring by 2 pi/5 and 4 pi/5: R of an orbit of step k has the eigenvalues
    (2 - 2 cos(2 pi j k/5))/5 and the root at distance d the weights (2 + 2 cos(2 pi j d/5))/5, so

        q(d, k) = sum_(j=1..4) (1 + cos(2 pi j d/5))/(1 - cos(2 pi j k/5)) = 4 (d = +-k mod 5), 2 (otherwise),

    with q_alike + q_across = 6 = 5 |P_5 v|^2. Nothing here selects a side over a diagonal: every number downstream
    is stated for both"""
    C = _C()
    cands, orbits = sorted(_neutral_higgs()), C.ring_orbits()
    assert len(cands) == 6 and len(orbits) == 4 and all(len(o) == 5 for o in orbits)
    assert sorted(C.ring_turn(v) for v in cands) == [DIAGONALS] * 3 + [SIDES] * 3
    assert sorted(C.ring_turn(o[0]) for o in orbits) == [STEP_ONE] * 2 + [STEP_TWO] * 2
    assert all({C.ring_turn(s) for s in o} == {C.ring_turn(o[0])} for o in orbits)
    neg = lambda o: {Root(tuple(-x for x in s)) for s in o}
    assert all(sum(neg(a) == set(b) and C.ring_turn(a[0]) == C.ring_turn(b[0]) for b in orbits) == 1 for a in orbits)
    table = {(v, o): C.ring_mixing(v, o) for v in cands for o in orbits}
    assert all(table[v, o] == q for v, o, q in _ring_pairs())                       # the rule, on all 24
    assert sorted(table.values()) == [ACROSS] * 12 + [ALIKE] * 12
    assert (_q_closed(1, 1), _q_closed(2, 2), _q_closed(1, 2), _q_closed(2, 1)) == (4, 4, 2, 2)
    assert all(_q_closed(d, k) == _q_closed(5 - d, k) == _q_closed(d, 5 - k) for d in (1, 2) for k in (1, 2))
    assert ALIKE + ACROSS == 5 * C.piece_norm(cands[0], 5) == 6


def test_no_ring_function_picks_an_orbit() -> None:
    """condensate takes the ring's orbit as an argument: ring_mixing and with_ring have no default orbit, and the
    first orbit in e8.ROOTS order (ring_condensate, 16 Dec) is gone"""
    import inspect
    C = _C()
    assert not hasattr(C, "ring_condensate")
    for f in (C.ring_mixing, C.with_ring):
        assert inspect.signature(f).parameters["ring"].default is inspect.Parameter.empty


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
