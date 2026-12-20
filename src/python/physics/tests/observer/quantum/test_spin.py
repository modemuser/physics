"""Tests for physics.observer.quantum.spin (small-m fine-structure limit and quarter-turn spinor sign)."""

from __future__ import annotations

import math
import sys

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

from physics import config
from physics.math import alphabet
from physics.observer.quantum import spin
from physics.tests.targets import run_module

SLOW: list[str] = []


def test_dirac_and_brown_ravenhall_reference() -> None:
    """Exact Dirac Coulomb formula and continuum no-pair Brown-Ravenhall levels match known limits."""
    sp3 = spin.dirac_2p_split(0.3, mass=1.0)
    assert sp3 > 0.0
    assert abs(spin.dirac_level(2, 1.5, 0.3) - spin.dirac_level(2, 0.5, 0.3) - sp3) < 1e-15

    br = spin.brown_ravenhall_levels(0.2, mass=1.0)
    assert 1.0 < br["ratio_dirac"] < 1.01
    assert br["s_p_gap_frac"] < 0.0
    assert br["e_1s"] < br["e_2s"] < 0.0


def test_ONE_033_quarter_turn_sign_and_eigenvalues() -> None:
    """C4y uniquely commutes with walk steps; R_hop^4 = -1 (spinor) while D_8^4 = D_16^4 = +1 (with S8)."""
    aud = spin.quarter_turn_audit()
    assert aud["commuting_axis_walk"] == "C4y"

    scans = aud["axis_min_singular_values"]
    for op in ("hop8", "V_L", "W16"):
        assert scans[op]["C4y"] < 1e-12
        assert scans[op]["C4x"] > 1.0
        assert scans[op]["C4z"] > 1.0

    hop = aud["hop8_without_S8"]
    assert hop["comm_err"] < 1e-12
    assert hop["R4_sign"] == -1
    assert hop["R4_plus_I_err"] < 1e-12
    assert hop["eigenphases_over_pi"] == [-0.75, -0.75, -0.25, -0.25, 0.25, 0.25, 0.75, 0.75]

    vl = aud["V_L_with_S8"]
    assert vl["comm_err"] < 1e-12
    assert vl["R4_sign"] == +1
    assert vl["R4_minus_I_err"] < 1e-12
    assert vl["eigenphases_over_pi"] == [-0.5, -0.5, 0.0, 0.0, 0.5, 0.5, 1.0, 1.0]

    w16 = aud["W16_walk"]
    assert w16["comm_err_cplx"] < 1e-12
    assert w16["comm_err_real"] < 1e-12
    assert w16["real_to_cplx_equiv_err"] < 1e-12
    assert w16["R4_sign"] == +1
    assert w16["R4_minus_I_err"] < 1e-12

    ctrl = aud["dirac_control_C4z"]
    assert ctrl["exact_comm_err"] < 1e-12
    assert ctrl["R4_sign"] == -1
    assert ctrl["R4_plus_I_err"] < 1e-12
    assert ctrl["eigenphases_over_pi"] == [-0.25, -0.25, 0.25, 0.25]

    assert aud["v_R_fourth_plus_I_err"] < 1e-12
    assert "law_pauli_antisymmetry" in aud["records_affected_if_shown"]


def test_ONE_032_small_m_fine_structure_and_way_s() -> None:
    """Target: Dirac's 2p_3/2 - 2p_1/2 split, reached by the walk as the mass angle closes (walk/Dirac follows sec^2 m
    down to 1). The sweep of run 2265 on a small grid: way V walk/Dirac drops toward 1 from m = pi/4 to m = 0.2, each
    box 22 Bohr radii wide; way S flips the sign."""
    p_pi4, p_020 = spin.run_fine_structure_sweep((0.3,), (alphabet.turn() / 8, 0.2), n_max=10, box_mult=22.0)  # pi/4, an eighth turn
    assert (p_pi4.L, p_020.L) == (74, 362), (p_pi4.L, p_020.L)
    (p_ways,) = spin.run_fine_structure_sweep((0.3,), (0.3,), n_max=10, box_mult=22.0, way="S")

    assert 1.9 < p_pi4.ratio_walk_dirac < 2.1, (p_pi4, p_020, p_ways)  # tolerance: ±0.1 around sec^2(pi/4) = 2.0 covers finite n_max=10, L=74 ball cutoff (actual 1.979)
    assert 0.95 < p_020.ratio_walk_dirac < 1.10, (p_pi4, p_020, p_ways)  # tolerance: [0.95, 1.10] around sec^2(0.2) = 1.041 covers finite n_max=10, L=362 ball/box cutoff (actual 1.007)
    assert p_020.ratio_walk_dirac < p_pi4.ratio_walk_dirac, (p_pi4, p_020, p_ways)
    assert abs(p_020.ratio_times_cos2 - 1.0) < 0.05, (p_pi4, p_020, p_ways)  # tolerance: 0.05 covers finite n_max=10, L=362 ball/box cutoff (-3.3%) and no-pair Brown-Ravenhall O(alpha^2) shift
    assert p_pi4.j2_2p12 < 1.5 < p_pi4.j2_2p32, (p_pi4, p_020, p_ways)  # tolerance: 1.5 threshold separates j=1/2 (<J^2>=0.65 vs 3/4) from j=3/2 (2.98 vs 15/4) under ball boundary

    assert p_ways.ratio_walk_dirac < 0.0, (p_pi4, p_020, p_ways)
    assert p_ways.j2_2p12 < 1.5 < p_ways.j2_2p32, (p_pi4, p_020, p_ways)


def test_diracs_2p_split_is_reached_by_the_dirac_control_in_the_walks_ball() -> None:
    """Target: Dirac's 2p_3/2 - 2p_1/2 split. The 4-component Dirac control, in the same momentum ball and the same
    spherical-cutoff kernel as the walk (run 2265's control B, ONE-032), reaches it to a few per cent, so the ball and
    the kernel do not make the walk's sec^2 m."""
    ctrl = spin.solve_control_fine_structure(0.3, 0.2, 362, n_max=10)
    assert abs(ctrl["ratio_ctrl_dirac"] - 1.0) < 0.05, ctrl["ratio_ctrl_dirac"]  # tolerance: 5% covers finite n_max=10 momentum-ball and R=L/2 spherical-cutoff kernel residual (+1.45%)
    assert ctrl["e_1s"] < ctrl["e_2p12"] < ctrl["e_2p32"] < 0.0


def test_every_mirror_sector_puts_the_2p_pair_in_diracs_order() -> None:
    """Target: Dirac's order of the 2p pair, 2p_1/2 (J^2 = 3/4) below 2p_3/2 (J^2 = 15/4). Solved in each of the eight
    mirror sectors (run 2265's sector check, ONE-032) on the n_max = 10 ball, every odd sector keeps Dirac's order
    with <J^2> ~ 0.59..0.66 for 2p_1/2 and ~ 2.94..3.01 for 2p_3/2 (reduced from 3/4 and 15/4 by the ball boundary),
    and every even sector has e_1s < e_2s."""
    m = alphabet.turn() / 8
    alpha, L, n_max = 0.3, 74, 10
    pt = spin.solve_walk_fine_structure(alpha, m, L, n_max=n_max, way="V", all_sectors=True)
    assert pt.e_2p12 < pt.e_2p32 and pt.j2_2p12 < 1.5 < pt.j2_2p32 and pt.e_1s < pt.e_2s

    ball = spin._ball(alpha, m, L, n_max, "sph")
    rng = np.random.default_rng(7)
    for sx in (1, -1):
        for sy in (1, -1):
            for sz in (1, -1):
                blocks, dim, mv = spin._sector(ball, sx, sy, sz, "V")
                v0 = spin._start_vector(ball, blocks, dim, rng)
                op = LinearOperator((dim, dim), matvec=mv, dtype=np.complex128)
                if sx * sy * sz == 1:
                    ev = np.sort(eigsh(op, k=2, which="SA", tol=1e-5, v0=v0)[0])
                    assert ev[0] < ev[1] < 0.0, (sx, sy, sz, ev)
                else:
                    ev, evec = eigsh(op, k=3, which="SA", tol=1e-5, v0=v0)
                    order = np.argsort(ev)
                    ev, evec = ev[order], evec[:, order]
                    j2 = spin._j2_for_odd_modes(ball.ctx, blocks, ball.o3, ball.q_oct, sx, sy, sz, evec, n_max, L, ball.q_cut)
                    assert ev[0] < ev[1] <= ev[2] + 1e-6, (sx, sy, sz, ev)
                    assert 0.5 < j2[0] < 1.0, (sx, sy, sz, j2)
                    assert 2.5 < j2[1] < 4.0 and 2.5 < j2[2] < 4.0, (sx, sy, sz, j2)


def test_the_1s_alone_in_its_mirror_sector_is_the_full_solves_1s() -> None:
    """Run 2593. The three mirrors commute with the walk and the kernel, and their product is inversion,
    s_x s_y s_z = (-1)^l: the sector (+,+,+) holds one copy of the 1s as its lowest root. Solved there alone, with the
    free walk's resolvent (T + E_b)^-1 as LOBPCG's preconditioner, E_1s is the full two-sector solve's, in way V and way S."""
    for alpha, m, L, way in ((0.3, alphabet.turn() / 8, 74, "V"), (0.3, 0.3, 238, "S")):
        fast = spin.solve_walk_1s(alpha, m, L, n_max=8, way=way)
        full = spin.solve_walk_fine_structure(alpha, m, L, n_max=8, way=way, all_sectors=False).e_1s
        assert abs(fast / full - 1.0) < 1e-9, (way, fast, full)


def test_borrowed_laws_registered() -> None:
    """spin.BORROWED_LAWS matches config's borrowed/found usage registry and reflects the solver's actual dependencies."""
    expected = {
        s.name
        for s in config.SETTINGS.values()
        if s.kind in ("borrowed", "found")
        and any(ref.rsplit(".", 1)[0] == "observer.quantum.spin" for ref in s.used_by)
    }
    assert set(spin.BORROWED_LAWS) == expected == {
        "law_coulomb_1_over_r",
        "law_electric_charges",
        "law_the_thread",
    }
    for law in spin.BORROWED_LAWS:
        assert config.setting(law).kind in ("borrowed", "found")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
