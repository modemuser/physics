"""What breaks both the even-tick repetition and the ring's reflection (run 2585; physics.observer.particles.mixing_broken).

The constructions were fixed here and in the run's lab notes before any comparison with the CKM: (a) carriers, up and
down on their own carriers, and the doublet read as one object; (c) the odd ticks' crossed tables; (b) phases of the
thirds on the doublet (a character of the roots; the hand's phase by family, a guess); (d) the day's histories with
three corners in time order, the corners of a standing set (H, H + X, H + gluon, H + X + gluon) at their own amplitude,
each turned by e^(i delta t), delta 0 or the thirds' 2/9. Exploring: a match is a guide; a target the package does not reach is a test that states it, marked an expected
failure (rule 14)."""
from __future__ import annotations

import math
import sys

import numpy as np

from physics.modem.screen import feynman
from physics.observer.particles import masses as Ms
from physics.observer.particles import mixing as X
from physics.observer.particles import mixing_broken as B
from physics.tests.targets import expected_failure, run_module

TRIPLES = ((1, 2, 3), (1, 2, 4))
SIGMA = {"up": 1, "down": -1}


# ------------------------------------------------------------------------------------------------ (c) the odd ticks

def test_odd_ticks_carry_the_crossed_tables() -> None:
    """Even ticks carry the own-charge block (u|Q(2/3), d|Q(-1/3)) and no crossed one, odd ticks the crossed block
    (u|Q(-1/3), d|Q(2/3)) and no own one: a tick swaps weak isospin."""
    for sector in ("up", "down"):
        assert B.half_profile(sector) == [(1, 0), (0, 1)] * (X.DAY // 2)


def test_the_crossed_table_is_the_own_table_up_to_one_sign_a_sector() -> None:
    """With the doublet aligned by the weak lowering root, the odd ticks' table is +1 (up) or -1 (down) times the even
    ticks' table, on every triple, colour and set of partners (all five places with every right-handed root): reading the odd ticks gives the bare V."""
    for sector in ("up", "down"):
        assert B.odd_sign(sector) == SIGMA[sector]
        for fam in TRIPLES + ((1, 2, 3, 4), tuple(range(Ms.RING))):
            for colour in X.COLOURS:
                for partners in (("families", "all") if 0 not in fam else ("all",)):
                    own, crossed = B.half_tables(sector, fam, colour, partners)
                    assert np.abs(own).max() > 0
                    assert np.allclose(crossed, SIGMA[sector] * own)


# ------------------------------------------------------------------------------------------------ (a) the carriers

def test_a_carrier_only_scales_a_table() -> None:
    """The own table on carrier d is sum_(t even) c_d(t) times the plain day's table / (DAY/2): DAY/2 for d = 1, 2,
    zero for d = 3, 5. Up and down on any carriers: the bare V or no table."""
    half = X.DAY // 2
    assert B.carrier_factors() == {1: half, 2: half, 3: 0, 5: 0}
    for d, f in B.carrier_factors().items():
        for sector in ("up", "down"):
            M = B.carrier_table(sector, d)
            assert np.allclose(M, f / half * X.family_matrix(sector))


def test_the_doublet_object_puts_up_on_the_steady_carrier_and_down_on_the_carrier_of_two() -> None:
    """The doublet read as one object q_j = E_(Q_u) + s_j E_(Q_d): on the steady carrier the up table is twice the bare
    and the down table zero; on the carrier of two the reverse."""
    up1, down1 = B.doublet_object_tables(1)
    up2, down2 = B.doublet_object_tables(2)
    assert np.allclose(up1, 2 * X.family_matrix("up")) and np.allclose(down1, 0)
    assert np.allclose(up2, 0) and np.allclose(np.abs(down2), 2 * np.abs(X.family_matrix("down")))


# ------------------------------------------------------------------------------------------------ (b) the thirds

def test_a_character_phase_moves_v_by_one_phase() -> None:
    """e^(2 pi i <a, w_k>/3) on the doublet roots, for each of the eight fundamental weights: the relative phase of
    up and down is the same for every family (the doublet's two charges differ by the W root), so the block weights and
    |V| do not move."""
    for k in range(len(B.ROOTS[0])):
        rel = B.character_relative_phases(k)
        assert np.allclose(rel, rel[0])
        Mu, Md = B.character_tables(k)
        assert np.allclose(X.block_weights(Mu, Md), X.block_weights(*X.try_matrices("bare")))


def test_the_constructions_are_fixed_before_the_comparison() -> None:
    """(d): 4 standing sets x 3 readings x 2 turns x 2 triples x 2 sets of partners = 96; (b2): 2 signs x 2 triples."""
    assert B.STANDING_SETS == (("H",), ("H", "X"), ("H", "gluon"), ("H", "X", "gluon"))
    assert B.READINGS == ("three", "one and three", "day")
    assert B.turns()[0] == 0 and math.isclose(B.turns()[1], 2 / 9)
    assert len(B.history_keys()) == 96
    assert len(B.hand_keys()) == 4


# ------------------------------------------------------------------------------------------------ (d) third order

def test_histories_match_feynman() -> None:
    """The three-corner term of the day is feynman.histories' amplitude with three corners after DAY ticks."""
    C = Ms.standing_higgs_corners()
    A3 = B.history_matrix(("H",), "three", 0.0).real
    for col in (0, 77, 150):
        start = B.ROOTS[col]
        amp = feynman.histories(start, C, X.DAY, 3)[X.DAY, 3]
        assert np.allclose(A3[:, col], amp)


def test_two_meetings_of_one_kind_never_reach_a_dirac_table() -> None:
    """Second order, two meetings of one kind (H H, X X, gluon gluon), time-ordered: zero on every family block."""
    for name in ("H", "X", "gluon"):
        A2 = B.two_corner_matrix(name)
        for sector in ("up", "down"):
            own, crossed = B.half_tables(sector, X.FAMILIES, 0, "all", A2)
            assert np.allclose(own, 0) and np.allclose(crossed, 0)


def test_three_corners_break_the_repetition() -> None:
    """The three-corner table is not a multiple of the bare table (the even-tick repetition is broken) for every
    standing set, in both sectors."""
    for S in B.STANDING_SETS:
        for sector in ("up", "down"):
            assert B.repetition_residual(S, sector) > 10 ** -2


def test_a_real_day_has_no_cp_phase() -> None:
    """At the turn 0 every table is real: J = 0 wherever V is defined."""
    for key in B.history_keys():
        if key[2] == 0:
            r = B.history_result(*key)
            assert r["J"] is None or abs(r["J"]) < X.ZERO_TOL


# ------------------------------------------------------------------------------------------------ what was found
# (the tests below state the values found after the constructions above were fixed)

def _x_day(key) -> bool:
    return key[1] == "day" and "X" in key[0]


def test_the_up_table_keeps_a_massless_state_and_a_pair() -> None:
    """On the families' own singlets the up table has singular values (0, x, x) in every construction of (d) but the
    whole day with the X standing: three corners keep the up sector's degeneracy (on (1, 2, 3) the table is
    antisymmetric in its two family indices, so its singular values pair)."""
    for key in B.history_keys():
        if key[4] != "families":
            continue
        Mu, _ = B.history_tables(*key)
        s = X.singular_values(Mu) / X.singular_values(Mu)[-1]
        paired = s[0] < X.DEGENERATE_TOL and abs(s[1] - s[2]) < X.DEGENERATE_TOL
        assert paired != _x_day(key), key
        if key[3] == (1, 2, 3) and not _x_day(key):
            assert np.allclose(Mu, -Mu.T, atol=X.DEGENERATE_TOL * np.abs(Mu).max())


def test_the_reflection_survives_all_but_the_x_day() -> None:
    """With every singlet as a partner V has an exact 1 (the ring's reflection keeps a shared state) in every
    construction but the whole day with the X at the turn 2/9; there V is full and still J = 0."""
    for key in B.history_keys():
        if key[4] != "all":
            continue
        r = B.history_result(*key)
        assert r["defined"]
        assert r["shared"] == (not (_x_day(key) and key[2] > 0)), key
        assert abs(r["J"]) < X.ZERO_TOL ** (1 / 2)


def test_a_cp_phase_from_the_day_with_the_x() -> None:
    """J != 0 in exactly four constructions of (d): the whole day with the X standing (with or without the gluon), at
    the thirds' turn 2/9, on the families' own singlets. And in the hand's guess on (1, 2, 4) (on (1, 2, 3) J = 0)."""
    found = {}
    for kind, key, r in B.all_results():
        if r["defined"] and abs(r["J"]) > X.ZERO_TOL ** (1 / 2):
            found[(kind, key)] = r["J"]
    want = {(("H", "X"), (1, 2, 3)): -0.02252, (("H", "X"), (1, 2, 4)): 0.04038,
            (("H", "X", "gluon"), (1, 2, 3)): -0.004063, (("H", "X", "gluon"), (1, 2, 4)): 0.007019}
    delta = B.turns()[1]
    for (S, fam), J in want.items():
        assert math.isclose(found.pop(("history", (S, "day", delta, fam, "families"))), J, rel_tol=10 ** -3)
    assert math.isclose(found.pop(("hand", (1, (1, 2, 4)))), 0.05531, rel_tol=10 ** -3)
    assert math.isclose(found.pop(("hand", (-1, (1, 2, 4)))), -0.05531, rel_tol=10 ** -3)
    assert not found


def test_the_constructions_give_these_numbers() -> None:
    """The 100 constructions of (d) and (b2), 60 with a full V (a fact of the package; that one is the CKM is the target
    below): the whole day with H + X at the turn 0 on (1, 2, 3) has |V_us| = 0.2376; every J is 0 or of size 0.004 to
    0.055."""
    res = B.all_results()
    full = [x for x in res if x[2]["defined"]]
    assert (len(res), len(full)) == (100, 60)
    r = B.history_result(("H", "X"), "day", 0.0, (1, 2, 3), "families")
    assert r["defined"] and math.isclose(abs(r["V"][0, 1]), 0.2376, abs_tol=10 ** -4)
    assert all(abs(r["J"]) < X.ZERO_TOL ** (1 / 2) or 0.004 < abs(r["J"]) < 0.056 for _, _, r in full)


def _ckm_today() -> str:
    full = [x for x in B.all_results() if x[2]["defined"]]
    c, w = B.lambda_window(1)
    best = min(full, key=lambda x: abs(abs(x[2]["V"][0, 1]) - c))
    vus = abs(best[2]["V"][0, 1])
    J = X.measured_wolfenstein()["J"]
    big = [abs(r["J"]) for _, _, r in full if abs(r["J"]) > X.ZERO_TOL ** (1 / 2)]
    return (f"{len(full)} constructions with a full V: {B.lambda_hits(full, 2)} lambda within 2 errors (by chance "
            f"{B.chance_of_lambda(len(full), 2):.2f}); the closest |V_us| {vus:.4f} ({best[1]}), {abs(vus - c) / w:.0f} "
            f"errors from the fit's {c}; {sum(X.hits(r['V']) for _, _, r in full)} of {9 * len(full)} magnitudes within "
            f"3 errors; |J| 0 or {min(big):.3f} to {max(big):.3f} against {J:.3g}")


@expected_failure(_ckm_today)
def test_target_a_construction_that_breaks_the_reflection_gives_the_pdgs_ckm() -> None:
    """Target (PDG 2024 fit, data.pdg.ckm_review): one of the constructions of (d) and (b2) gives a full V
    whose nine magnitudes lie within three errors of the fit's."""
    assert any(r["defined"] and X.hits(r["V"]) == 9 for _, _, r in B.all_results())


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
