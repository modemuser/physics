"""The mixing matrices from the package's own Dirac tables (run 2581; physics.particles.mixing).

The construction was fixed and written here before any comparison with the CKM: the day of the standing neutral L and
Lbar (the day of particles.hand_pairing), its Dirac tables u|Q(2/3), d|Q(-1/3), e|L(-1); a family is a ring place in
the package's convention C1 (k0 = 0 set aside, generations j = 1, 2, 3: Q(j), u(j), e(j) at j, d and L on {j, k0}) or
a ring mode (masses.masses_by_mode); M = U_R Sigma U_L^dagger with rows the right-handed roots, V = U_L,u^dagger
U_L,d with the masses ascending; the doublet's two charges aligned by the weak lowering root. Where a sector's masses
are degenerate V is fixed only blockwise; the block weights sum_(i in a, j in b) |V_ij|^2 are what is compared.
Exploring: a match is a guide; misses stay as tests that state the miss."""
from __future__ import annotations

import math
import sys

import numpy as np

from physics import alphabet
from physics.particles import mixing as X

ROOT3 = math.sqrt(3)
ROOT2 = math.sqrt(2)


# ------------------------------------------------------------------------------------------------ (1) the construction

def test_family_matrices_have_a_zero_diagonal_and_entries_fifteen() -> None:
    """Places, families (1, 2, 3), every colour: up and down are 15 times a sign matrix with a zero diagonal (a
    family's two hands are never joined by the day, run 2576); the three colours agree once the doublet is aligned."""
    for sector in ("up", "down"):
        Ms = [X.family_matrix(sector, colour=c) for c in range(3)]
        for M in Ms:
            assert M.shape == (3, 3)
            assert np.allclose(np.diag(M), 0)
            off = M[~np.eye(3, dtype=bool)]
            assert np.allclose(np.abs(off), X.ENTRY)
        for M in Ms[1:]:
            assert np.allclose(X.singular_values(M), X.singular_values(Ms[0]))


def test_bare_spectra_are_degenerate() -> None:
    """Both sectors: singular values 15 (0, sqrt3, sqrt3) on (1, 2, 3); on all four families 15 (sqrt2 - 1) and
    15 (sqrt2 + 1), each twice. A degenerate pair leaves V undefined inside it."""
    for sector in ("up", "down"):
        s = X.singular_values(X.family_matrix(sector))
        assert np.allclose(s, X.ENTRY * np.array([0, ROOT3, ROOT3]))
        s4 = X.singular_values(X.family_matrix(sector, families=(1, 2, 3, 4)))
        assert np.allclose(s4, X.ENTRY * np.array([ROOT2 - 1, ROOT2 - 1, ROOT2 + 1, ROOT2 + 1]))


def test_bare_massless_states_overlap_a_third() -> None:
    """The one state each sector singles out (the massless one) overlaps |<0_u|0_d>|^2 = 1/9 on (1, 2, 3) and 1 on
    (1, 2, 4): the block weights of V are [[1/9, 8/9], [8/9, 10/9]] and [[1, 0], [0, 2]]."""
    w = X.block_weights(X.family_matrix("up"), X.family_matrix("down"))
    assert np.allclose(w, [[1 / 9, 8 / 9], [8 / 9, 2 - 8 / 9]])
    fam = (1, 2, 4)
    w = X.block_weights(X.family_matrix("up", families=fam), X.family_matrix("down", families=fam))
    assert np.allclose(w, [[1, 0], [0, 2]])


def test_modes_commute_and_v_is_one_mode_by_mode() -> None:
    """Modes: both tables are diagonal in the ring-mode basis of the shared doublets (CRY-837's rule on the ring of
    five): on all five places with every right-handed root, M_u^dagger M_u and M_d^dagger M_d commute; on the three
    families they do not (k0 and the triple break the cycle)."""
    assert X.modes_commute() < 10 ** -12
    assert X.commutator_norm(*X.try_matrices("bare")) > 0.1


# ------------------------------------------------------------------------------------------------ (2) the tries

def test_tries_fixed_before_the_comparison() -> None:
    """The tries, written into the module before any CKM value was read (run 2581's lab notes, T1 to T6)."""
    assert X.TRIES == ("bare", "partners", "turn", "chronon", "X", "gluon", "X ordered")


def test_every_even_tick_carries_the_same_table() -> None:
    """Why the day cannot rotate a family table: on every sector's table each even tick of the day carries the same
    Dirac block and each odd tick none (the day is fifteen copies of one table)."""
    for sector in ("up", "down", "leptons"):
        assert X.tick_profile(sector) == [1, 0] * (X.DAY // 2)


def test_the_observers_turn_only_scales() -> None:
    """T2: the day at the leptons' angle delta = 2/9 is one complex number times the bare tables, c(delta) = mean of
    e^(i delta t) over the even ticks, |c| = 0.0577: the shape, the degeneracy and the block weights are the bare ones."""
    (delta,) = X.HP.rule_delta("leptons")
    c = X.turn_factor(float(delta))
    assert math.isclose(abs(c), 0.05764, abs_tol=10 ** -4)
    Mu, Md = X.try_matrices("turn")
    Bu, Bd = X.try_matrices("bare")
    assert np.allclose(Mu, c * Bu) and np.allclose(Md, c * Bd)
    assert np.allclose(X.try_result("turn")["weights"], X.try_result("bare")["weights"])


def test_the_chronons_turn_empties_every_table() -> None:
    """T3: at delta = 2 pi f / DAY with the joined pairs' chronon f (up -5, down +1, leptons +9) the even ticks' phases
    sum to zero (15 does not divide f): every Dirac table vanishes."""
    T = alphabet.turn()
    for sector, f in (("up", -5), ("down", 1), ("leptons", 9)):
        assert {x[2] for x in X.HP.chronon_numerator(sector)} == {f}
        assert abs(X.turn_factor(T * f / X.DAY)) < 10 ** -12
    Mu, Md = X.try_matrices("chronon")
    assert np.allclose(Mu, 0) and np.allclose(Md, 0)


def test_x_and_gluon_never_reach_a_dirac_table_at_second_order() -> None:
    """T4 to T6: one X meeting and one Higgs meeting in a day change the charge by the X's (4/3 or 1/3), one gluon
    meeting changes the colour: the families' Dirac blocks of D_H D_S + D_S D_H, ordered or not, are zero, and the
    tries give the bare result."""
    for name in ("X", "gluon"):
        for sector in ("up", "down"):
            for ordered in (False, True):
                assert np.allclose(X.second_order_block(name, sector, ordered), 0)
    for t in ("X", "gluon", "X ordered"):
        assert np.allclose(X.try_result(t)["weights"], X.try_result("bare")["weights"])


def test_partners_split_the_pairs_and_keep_a_shared_state() -> None:
    """T1: the left-handed square over every right-handed root of the table, on the families (1, 2, 3):
        M_u^dagger M_u / 225: (x - 3)(x^2 - 9x + 2),   M_d^dagger M_d / 225: (x - 3)(x^2 - 15x + 52);
    no degeneracy; the state (1, 0, -1)/sqrt2 is shared (both squares are kept by the swap of families 1 and 3), so V
    has an exact 1 and a 2 x 2 rotation with sin^2 = 0.11678; real, J = 0."""
    r = X.try_result("partners")
    assert r["defined"]
    u2, d2 = sorted(r["masses_up"] ** 2 / X.ENTRY ** 2), sorted(r["masses_down"] ** 2 / X.ENTRY ** 2)
    assert np.allclose(u2, sorted([3, (9 - math.sqrt(73)) / 2, (9 + math.sqrt(73)) / 2]))
    assert np.allclose(d2, sorted([3, (15 - math.sqrt(17)) / 2, (15 + math.sqrt(17)) / 2]))
    V2 = np.abs(r["V"]) ** 2
    assert np.allclose(V2, [[0, 0.88322, 0.11678], [1, 0, 0], [0, 0.11678, 0.88322]], atol=10 ** -5)
    assert abs(r["J"]) < 10 ** -12



def test_every_triple_keeps_a_reflection_so_v_is_one_plus_two() -> None:
    """Why the partners' V has an exact 1: the whole tables are kept by the ring's reflections as well as its step
    (up to one sign a family, the same for up and down); every three of the five places are kept by exactly one
    reflection, so up and down share its odd state. All ten triples give the same |V|^2 up to the labelling of the
    levels (consecutive triples one pattern, the others its permutation); the day is real, so J = 0 always."""
    import itertools
    patterns = set()
    for fam in itertools.combinations(range(5), 3):
        assert X.kept_reflection(fam) is not None
        r = X.try_result("partners", fam)
        V2 = np.abs(r["V"]) ** 2
        assert np.isclose(V2.max(), 1) and abs(r["J"]) < 10 ** -12
        patterns.add(tuple(sorted(np.round(V2.ravel(), 4))))
    assert len(patterns) == 1


# ------------------------------------------------------------------------------------------------ against the CKM

def test_the_ckm_is_missed() -> None:
    """Every try against the 2024 fit. Full V only for the partners: 0 of 9 magnitudes within 3 errors on either
    triple; lambda = |V_us| = 0.940 on (1, 2, 3) and 0 on (1, 2, 4) against 0.22501; J = 0 against 3.12e-5. The
    degenerate tries (bare, turn, X, gluon, X ordered) fix only |V_ud|^2 against the heavy pairs: 1/9 on (1, 2, 3),
    1 on (1, 2, 4), against 0.94936; the chronon's try has no masses."""
    meas = X.measured_wolfenstein()
    assert math.isclose(meas["lambda"], 0.22501) and math.isclose(meas["J"], 3.12e-5)
    for fam, lam in (((1, 2, 3), 0.93980), ((1, 2, 4), 0.0)):
        r = X.try_result("partners", fam)
        assert X.hits(r["V"]) == 0
        assert math.isclose(X.wolfenstein(r["V"])["lambda"], lam, abs_tol=10 ** -4)
        assert abs(X.wolfenstein(r["V"])["J"]) < 10 ** -12
    for fam, vud2 in (((1, 2, 3), 1 / 9), ((1, 2, 4), 1.0)):
        for t in ("bare", "turn", "X", "gluon", "X ordered"):
            r = X.try_result(t, fam)
            assert not r["defined"] and math.isclose(r["weights"][0, 0], vud2, abs_tol=10 ** -9)
            assert r["levels_up"] == r["levels_down"] == [[0], [1, 2]]
        m = X.measured_block_weights([[0], [1, 2]], [[0], [1, 2]])
        assert math.isclose(m[0, 0], 0.94936, abs_tol=10 ** -5)
        val, err = X.ckm_measured()
        assert abs(math.sqrt(vud2) - val[0, 0]) / err[0, 0] > 150
    r = X.try_result("chronon")
    assert np.allclose(r["masses_up"], 0) and np.allclose(r["masses_down"], 0)


# ------------------------------------------------------------------------------------------------ (3) the leptons

def test_measured_pmns_matrix_is_unitary() -> None:
    U = X.measured_pmns_matrix()
    assert np.allclose(U.conj().T @ U, np.eye(3))
    a = X.pmns_angles(U)
    m = X.measured_pmns()
    assert all(math.isclose(a[k], m[k]) for k in a)


def test_charged_leptons_and_neutrinos() -> None:
    """The charged leptons' own table is the quarks' shape (15 (0, sqrt3, sqrt3)); with every e as a partner
    15 (sqrt2 - 1, sqrt3, sqrt2 + 1). The light neutral table of type I (each of the four ring orbits standing) is not
    degenerate: its splitting ratio (m2^2 - m1^2)/(m3^2 - m2^2) takes the four values 0.308, 0.686, 1.119, 3.445 over
    the orbits and the two triples, against 0.0311 measured."""
    assert np.allclose(X.singular_values(X.family_matrix("leptons")), X.ENTRY * np.array([0, ROOT3, ROOT3]))
    assert np.allclose(X.singular_values(X.family_matrix("leptons", partners="all")),
                       X.ENTRY * np.array([ROOT2 - 1, ROOT3, ROOT2 + 1]))
    ratios = set()
    for fam in ((1, 2, 3), (1, 2, 4)):
        for orbit in range(X.ring_orbit_count()):
            r = X.pmns_result(fam, orbit)
            assert len(r["levels_nu"]) == 3
            ratios.add(round(r["splitting_ratio"], 3))
    assert ratios == {0.308, 0.686, 1.119, 3.445}
    assert math.isclose(X.measured_pmns()["splitting_ratio"], 0.0311, abs_tol=10 ** -4)


def test_the_pmns_is_missed() -> None:
    """The full PMNS needs the partners' charged leptons (the families' own are degenerate): over the two triples and
    the four ring orbits (8 constructions, 24 angles) no sin^2 lies within 3 errors of the measured; the closest is
    sin^2 theta_23 = 0.418 at 5.9 errors (triple (1, 2, 3), orbit 3). The families' own e (degenerate) fixes only the
    weight of the massless e on each neutrino: orbit 0, (1, 2, 3): 0.038, 0.570, 0.392 against 0.678, 0.300, 0.022."""
    best = math.inf
    for fam in ((1, 2, 3), (1, 2, 4)):
        for orbit in range(X.ring_orbit_count()):
            r = X.pmns_result(fam, orbit, partners="all")
            assert r["defined"]
            p = X.pmns_pulls(r["U"])
            assert all(abs(v) > 3 for v in p.values())
            best = min(best, min(abs(v) for v in p.values()))
    assert math.isclose(best, 5.9, abs_tol=0.1)
    r = X.pmns_result()
    assert np.allclose(r["weights"][0], [0.0377, 0.5698, 0.3925], atol=10 ** -4)
    assert np.allclose(X.measured_pmns_block_weights(r["levels_e"], r["levels_nu"])[0], [0.6780, 0.3003, 0.0217],
                       atol=10 ** -4)


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
