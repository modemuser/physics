"""The neutrino mixing guess of run 2584 turned into a construction, one round (run 2586; physics.observer.particles.pmns_turn).

(1) tribimaximal from the structure: the bare charged-lepton table has the family cycle as a symmetry and its massless
state is the symmetric mode; against the Klein split of the ring's reflection the mismatch is TBM, the zero on the
electron row. The package's own type-I neutrino table gives no such basis. (2) No operator that keeps the family roots
turns them by a thirtieth of a turn; the Coxeter element's plane as a guide. (3) The guess at its fixed construction:
angles, phase, J, the untouched row, both orderings; the same turn on the down quarks; theta_12 + theta_turn. (4) The
splitting ratio of the package's light neutral tables. Measured values only through data.pdg."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.math.alphabet import DALETH as DAY
from physics.observer.particles import masses as Ms
from physics.data import pdg as M
from physics.observer.particles import mixing as X
from physics.observer.particles import pmns_guesses as G
from physics.observer.particles import pmns_turn as T

N = len(X.FAMILIES)
HALF = Fraction(1, 2)
PULLS_SEEN: dict = {}
COXETER_STEPS_SEEN: dict = {}


# -- (1) tribimaximal from the structure --------------------------------------------------------------------------------

def test_the_bare_charged_lepton_square_is_a_signed_circulant() -> None:
    """M_e^T M_e = ENTRY^2 D (N 1 - J) D with D = diag(1, -1, -1), N = 3 families, J the all-ones table: masses
    (0, ENTRY sqrt N, ENTRY sqrt N); the massless state is the symmetric mode D (1, 1, 1)/sqrt N, the electron."""
    D = T.alignment()
    assert np.array_equal(np.diag(D), [1, -1, -1])
    H = T.lepton_square()
    assert np.allclose(H, D @ T.circulant_law() @ D, atol=1e-12)
    m, U = X.left_basis(T.lepton_table())
    assert math.isclose(m[0], 0, abs_tol=1e-6)          # sqrt of a rounding-level eigenvalue
    assert np.allclose(m[1:], X.ENTRY * math.sqrt(N))
    e = T.fourier_basis()[:, 0]
    assert np.allclose(H @ e, 0, atol=1e-9)
    assert np.allclose(np.abs(e) ** 2, 1 / N)                # the electron is trimaximal on the places


def test_the_family_cycle_and_the_ring_reflection_are_symmetries_of_it() -> None:
    """The signed cycle C = D S D (S: place j -> j + 1 among the families) and the signed exchange E = D P D (P the
    ring's reflection j -> 4 - j, which keeps {1, 2, 3}: the one mixing.kept_reflection finds) both commute with the
    bare square; E C E = C^-1, so they generate one S3; the cycle's eigenbasis is the Fourier basis, the electron its
    k = 0 mode, mu and tau its k = +-1 modes, degenerate in the bare table."""
    H, C, E = T.lepton_square(), T.cycle(), T.exchange()
    assert T.reflection_image() == X.kept_reflection()
    assert np.allclose(C @ H, H @ C) and np.allclose(E @ H, H @ E)
    assert np.allclose(E @ C @ E, np.linalg.inv(C))
    assert np.allclose(np.linalg.matrix_power(C, N), np.eye(N))
    F = T.fourier_basis()
    assert np.allclose(F.conj().T @ F, np.eye(N))
    w = np.exp(-1j * alphabet.turn() / N)
    for k in range(N):
        assert np.allclose(C @ F[:, k], w ** k * F[:, k])


def test_tribimaximal_is_the_cycle_against_the_klein_split_with_the_zero_on_the_electron() -> None:
    """The Klein basis of the exchange (D(e1 + e3)/sqrt2, D e2, D(e1 - e3)/sqrt2: its even plane split at the fixed
    place) against the cycle's Fourier basis: |U|^2 = ((2/3, 1/3, 0), (1/6, 1/3, 1/2), (1/6, 1/3, 1/2)) exactly, the
    zero on the electron's row (here the massless, symmetric mode is the electron; in the old labels of CRY-997 the
    symmetric mode was the heaviest, the wrong row). The same moduli as the package's real TBM."""
    K = T.klein_basis()
    E = T.exchange()
    assert np.allclose(K.T @ K, np.eye(N))
    assert np.allclose(np.diag(K.T @ E @ K), [1, 1, -1])
    U = T.structural_tbm()
    tbm = np.array([[2 / 3, 1 / 3, 0], [1 / 6, 1 / 3, 1 / 2], [1 / 6, 1 / 3, 1 / 2]])
    assert np.allclose(np.abs(U) ** 2, tbm, atol=1e-12)
    assert np.allclose(np.abs(G.left_matrices()["TBM"]) ** 2, tbm, atol=1e-12)
    # the other splits of the even plane: the split along the symmetric mode gives theta12 = 0 (no mixing of the e)
    assert math.isclose(T.even_split_s12(0), 1 / N, abs_tol=1e-12)
    assert math.isclose(min(T.even_split_s12(a) for a in np.linspace(0, alphabet.half_turn(), 181)), 0, abs_tol=1e-3)


def test_the_package_own_type_one_neutrino_table_is_not_tribimaximal() -> None:
    """The light neutral table of type I (mixing.neutrino_matrix, the ring orbit standing at large weight) in each of
    the four ring orbits, against the electron mode: no orbit keeps the exchange, none is near TBM; theta13 large."""
    rows = [T.type_one(o) for o in range(X.ring_orbit_count())]
    assert len(rows) == Ms.RING - 1
    for r in rows:
        assert r["exchange_residual"] > 0.1
    s13 = [r["s13"] for r in rows]
    assert sum(x > 0.1 for x in s13) >= 2, s13
    assert all(abs(G.pull("s13", x)) > 3 for x in s13)
    assert all(abs(r["e_row"].sum() - 1) < 1e-9 for r in rows)


# -- (2) the turn of a thirtieth ----------------------------------------------------------------------------------------

def test_no_operator_keeping_the_family_roots_turns_them_by_a_thirtieth() -> None:
    """An element of W(E8) that maps the three family roots to themselves up to sign acts on them as a signed
    permutation; the 48 signed permutations of three have eigen-angles in multiples of 1/4 and 1/6 of a turn, never
    1/DAY. The ring's Weyl group (S5, 120 elements from the ring roots' reflections) keeps the family doublets L(-1) in
    6 elements and the charged singlets e in 12, each acting as a permutation: S3 on the families."""
    turns = T.signed_permutation_turns()
    assert Fraction(1, DAY) not in turns
    assert all((4 * t).denominator == 1 or (6 * t).denominator == 1 for t in turns)
    assert len(T.ring_weyl_group()) == math.factorial(Ms.RING)
    kL, ke = T.family_keepers("L"), T.family_keepers("e")
    assert len(kL) == math.factorial(N) and len(ke) == 2 * math.factorial(N)
    assert {p for p, s in kL} == {p for p, s in ke} == set(T.permutations_of_three())
    assert all(set(s) == {1} for _p, s in kL + ke)


def test_the_coxeter_plane_as_a_guide() -> None:
    """E8's 128 Coxeter elements: each turns its plane by 1/DAY (exponent 1) and every root's projection sits at a
    multiple of 1/(2 DAY) of a turn. The steps between the three families' charged leptons there: 16 distinct triples,
    8 Coxeter elements each; a step of one thirtieth between two families in 1/8 of them (the doublets L(-1): 41
    triples, 1/32); never all three at consecutive thirtieths (1/30, 1/30, 1/15). A guide: an angle between
    projections is not an operator on the families."""
    cs = T.coxeter_elements()
    assert len(cs) == 2 ** (len(X.FAMILIES) + Ms.RING - 1)            # 2^7, the orientations of the tree
    steps = T.coxeter_family_steps("e")
    assert sum(steps.values()) == len(cs)
    assert len(steps) == 16 and set(steps.values()) == {8}
    for kind in ("e", "L"):
        for key in T.coxeter_family_steps(kind):
            assert all((2 * DAY * s).denominator == 1 for s in key)
    COXETER_STEPS_SEEN.update(steps)                      # printed by main()
    one = Fraction(1, DAY)
    assert T.coxeter_share_with_step(one, "e") == Fraction(1, 8)
    assert T.coxeter_share_with_step(one, "L") == Fraction(1, 32)
    assert all(key != (one, one, 2 * one) for kind in ("e", "L") for key in T.coxeter_family_steps(kind))


# -- (3) the guess at its fixed construction ----------------------------------------------------------------------------

def test_the_guess_is_the_electron_turned_toward_a_cycle_mode() -> None:
    """U = SWAP R_12(1/DAY, -1/5)^dagger U_TBM (run 2584) equals, angle for angle and phase for phase, the structural
    TBM with the electron mode turned by 1/DAY toward the cycle's k = -1 mode at the phase 1/3 - 1/5 = 2/15 of a turn,
    rows (e, k = +1, k = -1): the clock of five's phase in the real TBM convention is that phase plus the cycle's third
    in the cycle's own convention. Flipping the sign of a TBM row moves the phase by a half: -1/5 and 3/10 are one
    construction, so the phase is fixed only modulo 1/2 even among real forms."""
    g, s = G.angles(T.guess_matrix()), G.angles(T.structural_guess())
    for k in ("s12", "s23", "s13"):
        assert math.isclose(g[k], s[k], abs_tol=1e-12)
    assert abs(G._wrap(g["delta"] - s["delta"])) < 1e-12
    assert T.rephasing_offset() == Fraction(1, N)
    assert T.structural_phase() == Fraction(1, N) - Fraction(1, Ms.RING) == Fraction(2, 15)
    flipped = G.angles(T.guess_matrix(psi=-Fraction(1, Ms.RING) + HALF, flip_mu=True))
    for k in ("s12", "s23", "s13"):
        assert math.isclose(flipped[k], g[k], abs_tol=1e-12)
    assert abs(G._wrap(flipped["delta"] - g["delta"])) < 1e-12


def test_the_angles_phase_and_jarlskog() -> None:
    """sin^2 theta13 = sin^2(2 pi/DAY)/2, sin^2 theta23 = 1/(2 cos^2 theta13), sin^2 theta12 = 0.2979,
    delta = 1.563 pi, J = -0.0322; pulls against the normal and the inverted ordering."""
    a = G.angles(T.guess_matrix())
    t = math.sin(alphabet.turn() / DAY) ** 2
    assert math.isclose(a["s13"], t / 2, rel_tol=1e-12)
    assert math.isclose(a["s23"], 1 / (2 * (1 - a["s13"])), rel_tol=1e-12)
    assert abs(a["s12"] - 0.2979) < 1e-4 and abs(a["delta"] - 1.5632) < 1e-4
    assert abs(G.jarlskog(T.guess_matrix()) + 0.03224) < 1e-5
    pn, pi_ = T.pulls("normal"), T.pulls("inverted")
    assert max(abs(pn[q]) for q in ("s12", "s13", "s23")) < 2 and 1.5 < pn["delta"] < 2
    assert abs(pi_["s23"]) < 1 and abs(pi_["s13"]) < 1
    PULLS_SEEN.update({"normal": pn, "inverted": pi_})


def test_the_row_the_turn_leaves_is_one_sixth_one_third_one_half() -> None:
    """The mu row is untouched: |U_mu i|^2 = (1/6, 1/3, 1/2) exactly (rephasing-invariant, free of Majorana phases).
    Its sum rule: cos delta = (1/6 - s12^2 c23^2 - c12^2 s23^2 s13^2)/(2 s12 c12 s23 c23 s13), with the MEASURED
    angles: delta at 1.5 to 1.6 pi or its mirror, independent of the guess's own theta12."""
    U = T.guess_matrix()
    assert np.allclose(np.abs(U[1]) ** 2, [1 / (2 * N), 1 / N, 1 / 2], atol=1e-12)
    a = G.angles(U)
    assert math.isclose(math.cos(alphabet.half_turn() * a["delta"]), T.sum_rule_cos_delta(a["s12"], a["s23"], a["s13"]),
                        abs_tol=1e-9)
    d, err = T.sum_rule_delta("normal")
    assert 1.4 < d < 1.7 and err < 0.3
    PULLS_SEEN["sum rule"] = {"delta": d, "error": err}


def test_the_choices_and_which_the_data_made() -> None:
    """Of the construction's binary choices, two were made by the data: the phase's sign (the other gives delta =
    0.437 pi, beyond 4 sigma) and the row order (s23 = 0.489 against 0.511, the other row as mu). Both signs and both
    orders give the same theta13 and |theta12| pair."""
    rows = T.choices()
    assert len(rows) == 4
    best = min(rows, key=lambda r: r["chi2_4"])
    assert best["sign"] == -1 and best["swap"]
    other_sign = [r for r in rows if r["sign"] == 1 and r["swap"]][0]
    assert abs(other_sign["delta"] - 0.4368) < 1e-3 and abs(G.pull("delta", other_sign["delta"])) > 4
    assert all(math.isclose(r["s13"], best["s13"], rel_tol=1e-12) for r in rows)


def test_the_same_turn_on_the_down_quarks() -> None:
    """V = R_12(1/DAY, psi) (the bare V is 1 + 2x2; the up side unturned): |V_us| = sin(2 pi/DAY) = 0.2079, about
    -25 sigma from the fit; |V_ub| = |V_cb| = 0; J = 0 for every psi (one turn's phase is rephased away)."""
    for psi in (Fraction(0), Fraction(1, Ms.RING), -Fraction(1, Ms.RING)):
        V = T.quark_turn(psi)
        assert math.isclose(abs(V[0, 1]), math.sin(alphabet.turn() / DAY), rel_tol=1e-12)
        assert abs(X.jarlskog(V)) < 1e-15
    p = X.pulls(T.quark_turn(Fraction(0)))
    assert -30 < p[0, 1] < -20
    PULLS_SEEN["V_us"] = float(p[0, 1])


def test_theta12_plus_the_turn_against_a_quarter_turn() -> None:
    """theta_12 of the construction plus the turn 2 pi/DAY lies within a tenth of a degree of pi/4; the measured
    theta_12 + theta_C (theta_C = arcsin |V_us| of the fit) is 1.6 degrees above it."""
    c, m = T.complementarity()
    eighth = alphabet.turn() / 8                         # pi/4, an eighth of the turn
    assert abs(c - eighth) < math.radians(0.1)
    assert math.radians(1) < m - eighth < math.radians(2.5)
    PULLS_SEEN["complementarity"] = {"construction": math.degrees(c), "measured": math.degrees(m)}


# -- (4) the splitting ratio --------------------------------------------------------------------------------------------

def test_the_splitting_ratio_of_the_package_light_tables() -> None:
    """The construction fixes no neutrino masses (the Klein basis leaves its three eigenvalues free). The package's own
    light neutral tables give dm2_21/dm2_32 from 0.31 to 3.4 by orbit, none within 3 sigma of the measured 0.031."""
    rs = [T.type_one(o)["ratio"] for o in range(X.ring_orbit_count())]
    assert all(0.1 < r < 5 for r in rs), rs              # 0.69, 1.12, 3.45, 0.31 by orbit
    assert all(abs(G.pull("ratio", r)) > 3 for r in rs)
    PULLS_SEEN["ratios"] = rs


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    print("pulls:", PULLS_SEEN)
    print("coxeter steps (e):", COXETER_STEPS_SEEN)
    print("type one:", [(o, T.type_one(o)["s13"], T.type_one(o)["s12"]) for o in range(X.ring_orbit_count())])
    return 0


if __name__ == "__main__":
    sys.exit(main())
