"""The thirtieth of the neutrino mixing read as one tick of the day, not as a symmetry (run 2590; physics.observer.particles.pmns_tick).

(a) the charged-lepton table tick by tick and the powers of the tick that keep the families; (b) the charged leptons
and the neutrinos read at ticks s apart, s = 0 .. DAY - 1, with three neutrino tables; (c) the tick's spectrum on the
lepton and quark roots as energies per tick; (d) the exchange on the neutrino tables at every offset. Measured values
only through data.pdg."""
from __future__ import annotations

import sys
from fractions import Fraction

import numpy as np

from physics.math.alphabet import DALETH as DAY
from physics.observer.particles import masses as Ms
from physics.observer.particles import mixing as X
from physics.observer.particles import pmns_guesses as G
from physics.observer.particles import pmns_tick as K
from physics.observer.particles import pmns_turn as T
from physics.tests.targets import expected_failure, run_module

N = len(X.FAMILIES)
TURN = Fraction(1, DAY)
HALF = Fraction(1, 2)
TWO_SIGMA = 2
SEEN: dict = {}


# -- (a) the charged-lepton table tick by tick --------------------------------------------------------------------------

def test_signed_permutation_conjugation_matches_matrix_product() -> None:
    """S is a signed permutation of the 240 roots, so S^-t M S^t equals exact signed-permutation indexing."""
    M = Ms.standing_higgs_corners().astype(float)
    w = Ms._w()
    for t in (0, 1, 2, 5, 13):
        ref = np.linalg.matrix_power(w.T, t) @ M @ np.linalg.matrix_power(w, t)
        assert np.allclose(K._conjugate_by_tick(M, t), ref, atol=1e-14, rtol=1e-14), t


def test_the_charged_lepton_table_alternates_its_doublet_component_and_its_sign() -> None:
    """M_e(t) = (-1)^t M_e(0) in the aligned doublet basis: at even ticks the e meet L(-1), at odd ticks L(0) (one tick
    turns the charged doublet into the neutrino doublet); the table never meets both components at one tick."""
    M0 = K.lepton_tick_table(0)[1]
    assert np.abs(M0).max() > 0
    for t in range(DAY):
        comp, M = K.lepton_tick_table(t)
        assert comp == K.COMPONENTS[t % 2]
        assert np.allclose(M, (-1) ** t * M0)
    assert K.tick_signs() == tuple((-1) ** t for t in range(DAY))


def test_the_mass_bases_of_neighbouring_ticks_coincide() -> None:
    """M_e(t)^T M_e(t) is the same at every tick, and the cycle basis F of run 2586 diagonalises it: the relative
    rotation U_e(t)^dagger U_e(t + 1) is the identity in F (no angle, no plane, no phase)."""
    for t in range(DAY):
        assert K.square_drift(t) < K.ZERO_TOL
        R = K.relative_rotation(t)
        assert np.allclose(R, np.eye(N))


def test_the_powers_of_the_tick_that_keep_the_families_act_as_signs() -> None:
    """S^t keeps the three families' e (up to sign) only for t = 0 mod RING; S^RING acts on them as -1; on the
    families' doublets S^t (t = 0 mod RING) maps family j to family j, exchanging the charged and neutral components
    at odd t, with one sign for all three families in the aligned basis: every family-keeping power is +-1."""
    keep_e = K.family_keeping_powers("e")
    assert sorted(keep_e) == list(range(0, DAY, Ms.RING))
    for t, (perm, signs) in keep_e.items():
        assert perm == tuple(range(N))
        assert len(set(signs)) == 1
    assert set(keep_e[Ms.RING][1]) == {-1}
    keep_L = K.family_keeping_powers("L")
    assert sorted(keep_L) == list(range(0, DAY, Ms.RING))
    for t, (perm, signs) in keep_L.items():
        assert perm == tuple(range(N))
        assert len(set(signs)) == 1


# -- (c) the tick's spectrum --------------------------------------------------------------------------------------------

def test_the_tick_has_no_thirtieth_on_the_leptons() -> None:
    """The lifted tick's eigen-angles on the lepton roots (e, L, ring) are multiples of 1/10 (signed cycles: e one of 5
    with sign product -1, L two of 10, ring four of 5, all +1); on e the odd tenths; 1/DAY is not one of them and no
    difference between an e angle and a neutral angle (L, ring) is 1/DAY: no difference of tenths is a thirtieth."""
    tenth = Fraction(1, 2 * Ms.RING)
    for name in K.LEPTON_NAMES:
        sp = K.tick_spectrum(name)
        SEEN[f"spectrum {name}"] = sorted(set(sp))
        assert all((a / tenth).denominator == 1 for a in sp)
        assert TURN not in sp
    assert set(K.tick_spectrum("e")) == {Fraction(2 * k + 1, 2 * Ms.RING) for k in range(Ms.RING)}
    diffs = K.mismatches("e", "L") | K.mismatches("e", "ring")
    assert TURN not in diffs and (1 - TURN) not in diffs


def test_the_thirtieth_is_on_the_quarks() -> None:
    """On the doublet quarks Q (one signed cycle of DAY, product +1) and the d (two of DAY/2, product -1) 1/DAY is an
    eigen-angle; on the u (one of DAY/2, product +1) the angles are fifteenths and 1/DAY is not: the thirtieth needs the
    colour's third and the weak half together, which the leptons lack."""
    has = {name: TURN in K.tick_spectrum(name) for name in K.QUARK_NAMES}
    SEEN["1/DAY in the quark spectra"] = has
    assert has == {"Q": True, "u": False, "d": True}


# -- (b) the two tables read ticks apart --------------------------------------------------------------------------------

def test_the_neutrino_dirac_table_alternates_like_the_charged_one() -> None:
    """ring|L on the families: L(0) at even ticks, L(-1) at odd, +- the even table."""
    N0 = K.neutrino_tick_table(0)[1]
    for t in range(DAY):
        comp, M = K.neutrino_tick_table(t)
        assert comp == K.COMPONENTS[(t + 1) % 2]
        assert np.allclose(M, N0) or np.allclose(M, -N0)


def test_offsets_do_not_move_the_dirac_and_type_one_mixing() -> None:
    """(b1), (b2): |U(s)|^2 is the same at every offset s and for the e read at t = 0 or 1; (b2) equals run 2586's
    type-I matrix of orbit 0 against the cycle basis."""
    for kind in ("dirac", "type one"):
        A0 = np.abs(K.pmns(kind, 0)) ** 2
        for s in range(DAY):
            assert np.allclose(np.abs(K.pmns(kind, s)) ** 2, A0)
            assert np.allclose(np.abs(K.pmns(kind, s, t=1)) ** 2, A0)
    row = np.abs(K.pmns("type one", 0)[0]) ** 2
    assert np.allclose(row, T.type_one(0)["e_row"])


def test_the_ring_at_one_tick_does_not_move_the_mixing() -> None:
    """(b3), (b4): the tick keeps each of the ring's four orbits (it is their own S^6 orbit), and the ring's table at one
    tick, at the neutrino's tick or s ticks after the doublet's meeting, gives |U(s)|^2 independent of s: period one."""
    assert K.ring_orbit_cycle() == tuple(range(X.ring_orbit_count()))
    for kind in K.KINDS:
        SEEN[f"period {kind}"] = K.offset_period(kind)
        assert K.offset_period(kind) == 1


def test_the_offsets_give_these_theta13() -> None:
    """At every offset, in both row orders and both mass orderings (120 readings a table), sin^2 theta13 is 1/6 for the
    Dirac table and takes only two values, 0.0377 and 0.3925, for the other three (a fact of the package; that an
    offset gives the three measured angles is the target below)."""
    for kind in K.KINDS:
        rows = K.scan(kind)
        SEEN[f"best {kind}"] = min((r["chi2"], r["s"]) for r in rows)
        assert len(rows) == 4 * DAY
        s13 = sorted({round(r["s13"], 4) for r in rows})
        assert s13 == ([round(1 / 6, 4)] if kind == "dirac" else [0.0377, 0.3925]), (kind, s13)


def _offsets_today() -> str:
    parts = []
    for kind in K.KINDS:
        rows = K.scan(kind)
        chi2, s = min((r["chi2"], r["s"]) for r in rows)
        parts.append(f"{kind}: best chi^2 {chi2:.0f} (offset {s}), theta13 at least "
                     f"{min(abs(r['pulls']['s13']) for r in rows):.0f} sigma off")
    return "no offset puts the three angles within 2 sigma of the PDG's; " + "; ".join(parts)


@expected_failure(_offsets_today)
def test_target_an_offset_gives_the_three_measured_angles() -> None:
    """Target (PDG, data.pdg.pmns): at some offset s one of the four neutrino tables gives sin^2 of the three
    mixing angles within 2 sigma of the measured."""
    assert any(K.forced_offsets(kind, TWO_SIGMA) for kind in K.KINDS)


def test_real_neutrino_tables_give_a_maximal_theta23_and_a_quarter_turn_phase() -> None:
    """Every neutrino table here is real and the cycle modes k = +-1 are complex conjugates: |U_mu i| = |U_tau i|
    exactly, so sin^2 theta23 = 1/2 and delta = pi/2 or 3pi/2 at every offset and in every variant with J != 0."""
    for kind in K.KINDS:
        for s in range(DAY):
            assert K.mu_tau_gap(kind, s) < K.ZERO_TOL
        for r in K.scan(kind):
            assert abs(r["s23"] - HALF) < K.ZERO_TOL
            if abs(r["J"]) > K.ZERO_TOL:
                assert min(abs(r["delta"] - HALF), abs(r["delta"] - 3 * HALF)) < K.ZERO_TOL
    SEEN["dirac |U|^2"] = np.round(np.abs(K.pmns("dirac", 0)) ** 2, 6).tolist()
    SEEN["type one |U|^2"] = np.round(np.abs(K.pmns("type one", 0)) ** 2, 6).tolist()


def test_the_dirac_neutrino_table_is_an_open_chain() -> None:
    """One tick's ring|L block on the families: H = M^T M = 6 - 2 A, A the open chain 1 - 2 - 3 (no 1 - 3 link); masses^2
    6 - 2 sqrt2, 6, 6 + 2 sqrt2; against the cycle basis |U|^2 = ((1/6, 2/3, 1/6), (5/12, 1/6, 5/12), (5/12, 1/6, 5/12))."""
    H = K.neutrino_square("dirac", 0)
    chain = np.diag(np.ones(N - 1), 1) + np.diag(np.ones(N - 1), -1)
    assert np.allclose(np.abs(H), 6 * np.eye(N) + 2 * chain)
    m, _ = K.neutrino_basis("dirac", 0)
    assert np.allclose(m ** 2, [6 - 2 * np.sqrt(2), 6, 6 + 2 * np.sqrt(2)])
    want = np.array([[2, 8, 2], [5, 2, 5], [5, 2, 5]]) / 12
    assert np.allclose(np.abs(K.pmns("dirac", 0)) ** 2, want)


def test_offset_one_gives_no_thirtieth() -> None:
    """The rotation between the readings at offsets 0 and 1, U(0)^dagger U(1), has no eigen-angle 1/DAY for any kind."""
    for kind in K.KINDS:
        sp = K.offset_one_turns(kind)
        assert all(abs(float(a) - float(TURN)) > 10 ** -6 for a in sp)


# -- (d) the exchange ---------------------------------------------------------------------------------------------------

def test_no_offset_keeps_the_exchange() -> None:
    """|E H E - H|/|H| of every neutrino table at every offset stays above 0.3: the Klein split stays put in."""
    for kind in K.KINDS:
        res = [K.exchange_residual(kind, s) for s in range(DAY)]
        SEEN[f"exchange {kind}"] = (min(res), max(res))
        assert min(res) > 0.3


def main() -> int:
    rc = run_module(globals())
    for k, v in SEEN.items():
        print(k, ":", v)
    return rc


if __name__ == "__main__":
    sys.exit(main())
