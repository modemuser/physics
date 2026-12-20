"""Tests for physics.modem.screen ("the modem's screen", runs 2246-2254).  Run: .venv/bin/python -m physics.tests.modem.screen.test_screen

Verifies every exact rational/integer identity and sqrt(5) eigenspace relation:
  - Projectors P1, P2, P3, P5, K = (2(w + w^-1) + I)P5, K^2 = 5 P5, P5+, P5-
  - Sigma = I + w + w^-1 unimodular on A4 with eigenvalue phi
  - Lambda = w^2 + w^-2 - I = Sigma^2 - 2 Sigma - 2 I, integer, det 4, SNF (1,1,1,1,1,1,2,2)
  - Covariance of E8 ball under round = {4, 4, 4} and under pi5 = {1, 1, 4}
  - Nine-cell under pi5: 5 points, 5 regular tetrahedra, 36 edges onto 12 space steps, 80 signed triangles onto single null links, 20 movers to 0
  - Four corners of the nine-cell A3 tetrahedron in 4 distinct classes of E8 / Lambda E8 = Z/2 x Z/2
  - Exact Pisano periods 3, 8, 6, 20, 24, 16, 12, 60 for N = 2, 3, 4, 5, 6, 7, 8, 10
  - Cut-and-project 10-fold symmetry and Sigma scaling by phi on V_(5,1)
  - Two-way modem split/lift bijection on all 240 roots and E8 ball |x|^2 <= 8
  - Fibre counting, five chi (1 point, 5 phases), and 20 neutrino singlets (all phase)
  - Odd half D = w - w^-1 (2i sin theta) and invariance of Sigma/Lambda/projectors under w -> w^-1
"""
from __future__ import annotations

import collections
import itertools
import math
from fractions import Fraction
from typing import Any, Callable, Sequence

import numpy as np
from numpy.typing import NDArray

from physics import config
from physics.math import e8
from physics.math import kind as particles
from physics.modem import screen
from physics.machine import tick
from physics.math.e8 import turns
from physics.modem import day_sums
from physics.observer import dictionary

SLOW: list[str] = []


def _mat_mul_f(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    m, k_len, n = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(k_len)), Fraction(0)) for j in range(n)] for i in range(m)]


def _allclose(a: Any, b: Any, atol: float = 1e-12) -> bool:
    aa = np.asarray(a, dtype=np.float64)
    bb = np.asarray(b, dtype=np.float64)
    return bool((np.abs(aa - bb) <= atol).all())


def test_ONE_004_projectors_and_K_squared():
    """K = (2(w + w^-1) + I)P5 satisfies K^2 = 5 P5 in exact rationals; P1..P5 partition I and P5+- split V5."""
    p1, p2, p3, p5 = screen.P1(), screen.P2(), screen.P3(), screen.P5()
    pv4 = screen.PV4()
    C8 = [[Fraction(int(e8.CARTAN[i, j])) for j in range(8)] for i in range(8)]

    for i in range(8):
        for j in range(8):
            assert p1[i][j] + p2[i][j] + p3[i][j] == pv4[i][j]
            assert pv4[i][j] + p5[i][j] == Fraction(1 if i == j else 0)

    for Pi in (p1, p2, p3, p5):
        Pi2 = _mat_mul_f(Pi, Pi)
        assert all(Pi2[i][j] == Pi[i][j] for i in range(8) for j in range(8))
        PiT_C = _mat_mul_f([[Pi[j][i] for j in range(8)] for i in range(8)], C8)
        C_Pi = _mat_mul_f(C8, Pi)
        assert PiT_C == C_Pi

    assert screen.check_K_squared()
    K = screen.K_operator()
    K2 = _mat_mul_f(K, K)
    assert all(K2[i][j] == 5 * p5[i][j] for i in range(8) for j in range(8))

    P5p, P5m = screen.P5_planes()
    P5_np = np.array([[float(x) for x in row] for row in p5], dtype=np.float64)
    assert _allclose(P5p + P5m, P5_np, atol=1e-13)
    assert _allclose(P5p @ P5p, P5p, atol=1e-13)
    assert _allclose(P5m @ P5m, P5m, atol=1e-13)
    assert _allclose(P5p @ P5m, 0.0, atol=1e-13)
    assert round(float(P5p.diagonal().sum())) == 2
    assert round(float(P5m.diagonal().sum())) == 2


def test_ONE_004_sigma_unimodular_and_eigenvalue_phi():
    """Sigma = I + w + w^-1 is unimodular (det 1) on A4 with eigenvalues phi, phi, -1/phi, -1/phi."""
    S_a4 = screen.sigma_on_a4()
    assert len(S_a4) == 4 and len(S_a4[0]) == 4
    assert screen.matrix_det(S_a4) == Fraction(1)

    # S_a4^2 - S_a4 - I == 0 on A4
    S_f = [[Fraction(x) for x in r] for r in S_a4]
    S2_f = _mat_mul_f(S_f, S_f)
    for i in range(4):
        for j in range(4):
            assert S2_f[i][j] - S_f[i][j] - Fraction(1 if i == j else 0) == 0

    evals = sorted(float(x.real) for x in np.linalg.eigvals(np.array(S_a4, dtype=np.float64)))
    phi = screen.PHI
    expected = sorted([-1.0 / phi, -1.0 / phi, phi, phi])
    assert all(abs(a - b) < 1e-12 for a, b in zip(evals, expected))

    parts = screen.eigenvalues_on_parts()
    assert parts["b"]["sigma"] == Fraction(3)
    assert parts["u2"]["sigma"] == Fraction(-1)
    assert parts["V3"]["sigma"] == Fraction(0)
    assert abs(parts["V(5,1)"]["sigma"] - phi) < 1e-14
    assert abs(parts["V(5,2)"]["sigma"] + 1.0 / phi) < 1e-14


def test_ONE_005_lambda_integer_det4_snf_and_eigenvalues():
    """Lambda = w^2 + w^-2 - I = Sigma^2 - 2 Sigma - 2 I is integer with det 4 and SNF (1,1,1,1,1,1,2,2)."""
    Lam = screen.lambda_matrix()
    Sig = screen.sigma_matrix()
    # Check Lambda == Sigma^2 - 2*Sigma - 2*I
    Sig_f = [[Fraction(x) for x in r] for r in Sig]
    Sig2 = _mat_mul_f(Sig_f, Sig_f)
    for i in range(8):
        for j in range(8):
            expected = Sig2[i][j] - 2 * Sig_f[i][j] - Fraction(2 if i == j else 0)
            assert Fraction(Lam[i][j]) == expected

    assert screen.matrix_det(Lam) == Fraction(4)
    assert screen.smith_normal_form(Lam) == (1, 1, 1, 1, 1, 1, 2, 2)

    parts = screen.eigenvalues_on_parts()
    phi = screen.PHI
    assert parts["b"]["lambda"] == Fraction(1)
    assert parts["u2"]["lambda"] == Fraction(1)
    assert parts["V3"]["lambda"] == Fraction(-2)
    assert abs(parts["V(5,1)"]["lambda"] + phi * phi) < 1e-14
    assert abs(parts["V(5,2)"]["lambda"] + 1.0 / (phi * phi)) < 1e-14

    assert screen.smith_normal_form(screen.A_ROUND) == (1, 1, 2, 2)
    assert screen.matrix_det(screen.A_ROUND) == Fraction(4)


def test_ONE_005_covariance_round_444_and_pi5_114():
    """Frame (T) covariance of E8 ball is 4 I_3 ({4,4,4}) under round and diag/matrix with eigenvalues {1,1,4} under pi5."""
    cov_round = screen.covariance_matrix(screen.round_matrix())
    assert cov_round == (
        (Fraction(4), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(4), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(4)),
    )

    cov_pi5 = screen.covariance_matrix(screen.pi5_matrix())
    assert cov_pi5 == (
        (Fraction(2), Fraction(1), Fraction(-1)),
        (Fraction(1), Fraction(2), Fraction(-1)),
        (Fraction(-1), Fraction(-1), Fraction(2)),
    )
    evals = sorted(float(x) for x in np.linalg.eigvalsh(np.array([[float(v) for v in r] for r in cov_pi5])))
    assert all(abs(a - b) < 1e-12 for a, b in zip(evals, [1.0, 1.0, 4.0]))


def test_ONE_001_nine_cell_under_pi5():
    """Nine-cell S_a under pi5: 5 points, 5 regular tetrahedra, 36 edges -> 12 space steps, 80 signed triangles -> null links, 20 movers -> 0."""
    chi = screen.five_chi()
    assert len(chi) == 5
    b = tuple(int(x) for x in day_sums.day_vector())
    assert tuple(sum(chi[a][k] for a in range(5)) for k in range(8)) == tuple(-x for x in b)
    assert screen.is_cell(chi)

    S_a, S_b = screen.nine_cells()
    assert len(S_a) == 9 and len(S_b) == 9
    assert screen.is_cell(S_a) and screen.is_cell(S_b)
    # No 10th point exists in E8 forming a 10-cell around origin
    for r in e8.ROOTS:
        if r not in S_a:
            assert not screen.is_cell(list(S_a) + [r])

    # Tick swaps S_a <-> S_b
    w = tick.tick_matrix()
    def step(v: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(int(x) for x in (w @ np.array(v, dtype=np.int64)))
    assert {step(p) for p in S_a} == set(S_b)
    assert {step(p) for p in S_b} == set(S_a)

    # All 240 roots = 72 edges U 168 signed triangles of S_a
    edges = screen.nine_cell_edges(S_a)
    tris = screen.nine_cell_triangles(S_a)
    assert len(edges) == 72 and len(tris) == 168
    assert set(edges) | set(tris) == set(e8.ROOTS)

    # Under pi5: 5 distinct 4D/3D points
    imgs = [screen.pi5(p) for p in S_a]
    assert len(set(imgs)) == 5
    sp3 = [screen.space_tau(m) for m in imgs]
    assert len(set(sp3)) == 5

    # 5 regular tetrahedra in 3D tau-space among the C(9,4)=126 four-holon subsimplices
    reg_tets = 0
    for quad in itertools.combinations(range(9), 4):
        pts3 = [sp3[q] for q in quad]
        dists = {
            sum((pts3[a][k] - pts3[b_][k]) ** 2 for k in range(3))
            for a, b_ in itertools.combinations(range(4), 2)
        }
        if len(dists) == 1 and next(iter(dists)) != Fraction(0):
            reg_tets += 1
    assert reg_tets == 5

    # 36 edges onto the 12 A3 space steps (n_i - n_j, i != j)
    a3_steps = {tuple(screen.LINKS[i][k] - screen.LINKS[j][k] for k in range(4)) for i in range(4) for j in range(4) if i != j}
    assert len(a3_steps) == 12
    mapped_edges = [screen.pi5(e) for e in edges]
    edge_a3 = [m for m in mapped_edges if m in a3_steps]
    assert len(edge_a3) == 36
    assert set(edge_a3) == a3_steps

    # 80 of the 168 signed triangles onto single null links (+- n_i)
    null_single = {tuple(s * x for x in lk) for lk in screen.LINKS for s in (1, -1)}
    tri_single = [screen.pi5(t) for t in tris if screen.pi5(t) in null_single]
    assert len(tri_single) == 80

    # 20 movers (V_5 roots) map to 0 under pi5 (and under round)
    mv = screen.movers()
    assert len(mv) == 20
    assert all(screen.pi5(r) == (0, 0, 0, 0) for r in mv)
    assert all(screen.round_map(r) == (0, 0, 0, 0) for r in mv)
    # And zero among non-movers maps to 0 under pi5
    non_mv = [r for r in e8.ROOTS if r not in set(mv)]
    assert all(screen.pi5(r) != (0, 0, 0, 0) for r in non_mv)


def test_ONE_012_tetrahedron_corners_four_classes():
    """Tetrahedron corners (h1, a1, a2, a3) lie in all 4 distinct cosets of E8 / Lambda E8 = Z/2 x Z/2."""
    corners = screen.tetrahedron_corners()
    assert len(corners) == 4
    cosets = [screen.round_coset(v) for v in corners]
    assert set(cosets) == {(0, 0), (1, 0), (0, 1), (1, 1)}

    # Also verify directly via Lambda^-1 integer membership that the 4 corners are pairwise inequivalent mod Lambda E8
    Lam_inv = e8.exact_inverse(screen.lambda_matrix())
    for i in range(4):
        for j in range(i + 1, 4):
            diff = [Fraction(corners[i][k] - corners[j][k]) for k in range(8)]
            pre = screen.mat_vec(Lam_inv, diff)
            assert any(x.denominator != 1 for x in pre)


def test_ONE_004_pisano_periods():
    """Exact Pisano periods of Sigma_A4 on (1/N)A4 / A4 for N = 2..8, 10."""
    expected = {
        2: 3,
        3: 8,
        4: 6,
        5: 20,
        6: 24,
        7: 16,
        8: 12,
        10: 60,
    }
    for n, period in expected.items():
        assert screen.pisano_period(n) == period


def test_cut_and_project_reads_the_ledger_window_and_radius():
    """The defaults are the ledger's cut_and_project_window and cut_and_project_radius; changing either changes the point set."""
    w = float(config.get("cut_and_project_window"))
    r = float(config.get("cut_and_project_radius"))
    default = screen.cut_and_project(only_a4=True)["xy"]
    explicit = screen.cut_and_project(window=w, radius=r, only_a4=True)["xy"]
    assert default.shape == explicit.shape and np.allclose(default, explicit)
    with config.override(cut_and_project_radius=r / 2.0):
        smaller = screen.cut_and_project(only_a4=True)["xy"]
    assert len(smaller) < len(default)


def test_ONE_004_cut_and_project_and_inflation():
    """Cut-and-project on the 72-degree screen V_(5,1) is 10-fold symmetric and inflated by phi under Sigma."""
    qc = screen.cut_and_project(window=config.get("cut_and_project_window"), radius=4.0, only_a4=True)
    xy = qc["xy"]
    assert len(xy) > 20

    # 36-degree rotation preserves the A4 cut-and-project point set
    ang = math.radians(36.0)
    R36 = np.array([[math.cos(ang), -math.sin(ang)], [math.sin(ang), math.cos(ang)]], dtype=np.float64)
    xy_arr: NDArray[np.float64] = qc["xy"]
    rot = xy_arr @ R36.T
    diff_rot = rot[:, None, :] - xy_arr[None, :, :]
    d2: NDArray[np.float64] = (diff_rot * diff_rot).sum(axis=2)
    max_err = float(np.sqrt(d2.min(axis=1)).max())
    assert max_err < 1e-11

    # Applying Sigma to each point scales V_(5,1) by +phi and V_(5,2) by -1/phi
    e8_pts: NDArray[np.int64] = qc["e8_coords"]
    S8 = np.array(screen.sigma_matrix(), dtype=np.int64)
    img_e8 = e8_pts @ S8.T
    xy_sig = np.array([screen.project_screen(v) for v in img_e8], dtype=np.float64)
    assert _allclose(xy_sig, screen.PHI * xy_arr, atol=1e-11)


def test_the_full_cut_holds_the_a4_cut_and_its_cosets_mirror():
    """Cut and project of all of E8 (not only A4 = E8 cap V_5) on the 72-degree screen [ONE-004]: the points of glue
    class 0 are the A4 cut, and inversion x -> -x sends class 1 onto class 4."""
    full = screen.cut_and_project(window=1.0, radius=2.0)
    a4 = screen.cut_and_project(window=1.0, radius=2.0, only_a4=True)
    xy, cos = full["xy"], full["coset"]

    def pts(a: NDArray[np.float64]) -> list[tuple[float, ...]]:
        return sorted(tuple(x) for x in np.round(a, 9).tolist())
    assert pts(xy[cos == 0]) == pts(a4["xy"])
    assert (cos == 1).sum() > 0 and pts(xy[cos == 1]) == pts(-xy[cos == 4])
    assert full["e8_coords"].shape == (len(xy), 8)
    assert len(screen.cut_and_project(window=0.01, radius=2.0)["xy"]) == 1          # a tiny window keeps the origin


def test_the_exact_maps_take_fractions_as_they_take_whole_numbers():
    """Pi_5, round, the link form, the own time and the day's windows are linear (the form quadratic): on half a root
    the exact Fraction paths give half (a quarter) of the integer paths. Edge cases: the period of Sigma mod 1 is 1, the
    Smith form of no rows is empty, a float radius counts the coset ball as the exact one does [ONE-004, ONE-015]."""
    for r in e8.ROOTS[:12]:
        h = [Fraction(x, 2) for x in r]
        assert screen.pi5(h) == tuple(Fraction(x, 2) for x in screen.pi5(r))
        assert screen.round_map(h) == tuple(Fraction(x, 2) for x in screen.round_map(r))
        m = screen.pi5(r)
        hm = [Fraction(x, 2) for x in m]
        assert screen.minkowski_norm(hm) == Fraction(screen.minkowski_norm(m), 4)
        assert screen.own_time(hm) == Fraction(screen.own_time(m), 2)
    r = e8.ROOTS[5]
    half = screen.window_day([Fraction(x, 2) for x in r])
    assert half == tuple(tuple(Fraction(b, 2) for b in row) for row in screen.window_day(r))
    assert screen.pisano_period(1) == 1 and screen.smith_normal_form([]) == ()
    assert screen.a4_coset_ball_count(1, 2.0) == screen.a4_coset_ball_count(1, 2) > 0


def test_split_lift_is_linear_bijection_on_e8_basis():
    """split and lift are Z-linear homomorphisms on E8 = Z^8: verifying lift(*split(e_i)) == e_i and glue equality
    on the 8 standard basis vectors proves bijection on all of E8, and E8's theta series gives shell counts."""
    assert screen.split_lift_basis_check() is True
    # Verify linearity on sample root pairs
    for a, b in ((e8.ROOTS[0], e8.ROOTS[1]), (e8.ROOTS[5], e8.ROOTS[12]), (e8.ROOTS[10], e8.ROOTS[200])):
        s_ab = tuple(x + y for x, y in zip(a, b))
        ma, sa, _ = screen.split(a)
        mb, sb, _ = screen.split(b)
        m_ab, s_ab_out, _ = screen.split(s_ab)
        assert m_ab == tuple(x + y for x, y in zip(ma, mb))
        assert s_ab_out == tuple(x + y for x, y in zip(sa, sb))
    # Theta series E_4(q) = 1 + 240 sum sigma_3(k) q^(2k) matches explicit small ball e8_ball(4)
    small = screen.e8_ball(4)
    shells_small = collections.Counter(e8.inner(x, x) for x in small)
    assert dict(sorted(shells_small.items())) == {2 * k: screen.e8_shell_count(k) for k in range(3)}


def test_ONE_015_two_way_modem_bijection_and_glue():
    """split/lift is a bijection on E8 (all 240 roots, linear basis check on I_8 covering all of E8, explicit
    ball |x|^2 <= 4, and E8 theta-series shell counts for |x|^2 <= 8) with m fixing the Z/5 glue class of s."""
    # All 240 roots
    for r in e8.ROOTS:
        m, s, c = screen.split(r)
        assert screen.lift(m, s, c) == r
        assert screen.glue_class_m(m) == screen.glue_class_s(s)

    # Full Z^8 bijection proved by linearity on the 8 simple-root generators; exact shell counts from theta series E_4
    assert screen.split_lift_basis_check() is True
    assert {2 * k: screen.e8_shell_count(k) for k in range(5)} == {0: 1, 2: 240, 4: 2160, 6: 6720, 8: 17520}
    assert sum(screen.e8_shell_count(k) for k in range(5)) == 26641

    # Explicit E8 ball |x|^2 <= 4 (2,401 points, exact shells {0: 1, 2: 240, 4: 2160})
    ball = screen.e8_ball(4)
    assert len(ball) == 2401
    shells = collections.Counter(e8.inner(x, x) for x in ball)
    assert dict(sorted(shells.items())) == {0: 1, 2: 240, 4: 2160}

    seen_triples: set[tuple[Any, ...]] = set()
    for x in ball:
        triple = screen.split(x)
        seen_triples.add(triple)
        assert screen.lift(*triple) == x
    assert len(seen_triples) == len(ball)

    # Glue constraint test: pick one representative m per glue class k = 0..4;
    # every s in A4 + k g_A4 lifts cleanly, while any s in A4 + k' g_A4 (k' != k) raises ValueError.
    m_by_k: dict[int, tuple[int, int, int, int]] = {}
    for r in e8.ROOTS:
        m, _, _ = screen.split(r)
        k = screen.glue_class_m(m)
        if k not in m_by_k:
            m_by_k[k] = m
        if len(m_by_k) == 5:
            break
    assert set(m_by_k.keys()) == {0, 1, 2, 3, 4}

    s_balls = {k: screen.a4_coset_ball_vectors(k, 4) for k in range(5)}
    for k, m in m_by_k.items():
        c = ((m[0] - m[2]) % 2, (m[1] - m[2]) % 2)
        for s in s_balls[k]:
            x = screen.lift(m, s, c)
            assert screen.split(x) == (m, s, c)
        for k_other in range(5):
            if k_other == k:
                continue
            try:
                screen.lift(m, s_balls[k_other][0], c)
                raise AssertionError("Expected ValueError on mismatched glue class")
            except ValueError:
                pass
        wrong_c = (1 - c[0], c[1])
        try:
            screen.lift(m, s_balls[k][0], wrong_c)
            raise AssertionError("Expected ValueError on mismatched lens coset")
        except ValueError:
            pass


def test_ONE_015_fibres_five_chi_and_neutrino_singlets():
    """Fibre sizes grow as A4, match five chi (1 point, 5 phases) and 20 neutrino singlets (all phase)."""
    fc2 = screen.fibre_counts(2)
    assert len(fc2) == 51
    assert dict(sorted(collections.Counter(fc2.values()).items())) == {1: 20, 5: 20, 10: 10, 21: 1}

    fc8 = screen.fibre_counts(8)
    assert len(fc8) == 721
    assert dict(sorted(collections.Counter(fc8.values()).items())) == {
        1: 60, 5: 70, 10: 160, 21: 60, 35: 180, 51: 30,
        65: 50, 95: 60, 111: 20, 130: 10, 145: 20, 171: 1,
    }

    # Fibre over m = (0,0,0,0) grows exactly as A4 ball counts
    origin_growth = [len(screen.fibre_of((0, 0, 0, 0), r2)) for r2 in (0, 2, 4, 6, 8)]
    a4_growth = [screen.a4_coset_ball_count(0, r2) for r2 in (0, 2, 4, 6, 8)]
    assert origin_growth == a4_growth == [1, 21, 51, 111, 171]

    # Every fibre in |x|^2 <= 8 matches the exact shifted-A4 ball count for its remaining norm^2
    for m, cnt in fc8.items():
        rem = Fraction(8) - screen.norm2_exact(screen.v4_from_m(m))
        assert cnt == screen.a4_coset_ball_count(screen.glue_class_m(m), rem)

    # Five chi: one spacetime point (-1,-1,-1,0), five distinct screen phases
    chi = screen.five_chi()
    chi_splits = [screen.split(r) for r in chi]
    assert {m for m, _, _ in chi_splits} == {(-1, -1, -1, 0)}
    assert len({s for _, s, _ in chi_splits}) == 5
    assert set(screen.fibre_of((-1, -1, -1, 0), 2)) == set(chi)

    # the 20 ring roots (particles): all 20 have m = 0 and full phase s = r
    nu_singlets = [r for r in e8.ROOTS if dictionary.name(particles.particle(r)) == "ring"]
    assert len(nu_singlets) == 20
    assert set(nu_singlets) == set(screen.movers())
    for r in nu_singlets:
        m, s, c = screen.split(r)
        assert m == (0, 0, 0, 0) and c == (0, 0)
        assert tuple(int(v.numerator) for v in s) == r
    assert set(screen.fibre_of((0, 0, 0, 0), 2)) == {(0,) * 8} | set(nu_singlets)

    # Phase window heat reading sanity check
    pw = screen.phase_window_bits((0, 0, 0, 0), 2)
    assert pw["fibre_size"] == 21
    assert abs(pw["bits"] - math.log2(21)) < 1e-12
    assert "reading" in pw["reading"].lower()


def test_ONE_015_odd_half_D_and_sigma_lambda_blindness():
    """D = w - w^-1 has eigenvalues 2i sin(theta) while Sigma, Lambda, and projectors are invariant under w <-> w^-1."""
    oe = screen.odd_eigenvalues_on_parts()
    assert oe["b"]["eigenvalues"] == (0.0j,)
    assert oe["u2"]["eigenvalues"] == (0.0j,)

    D = np.array(screen.odd_tick_matrix(), dtype=np.float64)
    p1 = np.array([[float(x) for x in r] for r in screen.P1()])
    p2 = np.array([[float(x) for x in r] for r in screen.P2()])
    p3 = np.array([[float(x) for x in r] for r in screen.P3()])
    p5p, p5m = screen.P5_planes()
    for key, P in [("b", p1), ("u2", p2), ("V3", p3), ("V(5,1)", p5p), ("V(5,2)", p5m)]:
        evs = sorted([z for z in np.linalg.eigvals(D @ P) if abs(z) > 1e-9], key=lambda c: c.imag, reverse=True)
        exp = sorted([z for z in oe[key]["eigenvalues"] if abs(z) > 1e-9], key=lambda c: c.imag, reverse=True)
        assert len(evs) == len(exp)
        assert all(abs(a - b) < 1e-11 for a, b in zip(evs, exp))

    # Symmetry under w <-> w^-1: compute Sigma, Lambda, K, P1..P5 from reversed reflection order (w_rev == w^-1)
    w = np.array(tick.tick_matrix(), dtype=np.int64)
    winv = np.array(tick.tick_matrix(list(reversed(tick.order_in_use()))), dtype=np.int64)
    assert bool((w @ winv == np.eye(8, dtype=np.int64)).all())
    pows_inv = [np.eye(8, dtype=np.int64)]
    for _ in range(29):
        pows_inv.append(winv @ pows_inv[-1])

    # Sigma, Lambda, D under w -> w^-1
    I8 = np.eye(8, dtype=np.int64)
    Sig_inv = I8 + winv + pows_inv[29]
    Lam_inv = pows_inv[2] + pows_inv[28] - I8
    D_inv = winv - pows_inv[29]
    assert bool((Sig_inv == np.array(screen.sigma_matrix(), dtype=np.int64)).all())
    assert bool((Lam_inv == np.array(screen.lambda_matrix(), dtype=np.int64)).all())
    assert bool((D_inv == -np.array(screen.odd_tick_matrix(), dtype=np.int64)).all())

    def _p1(t: int) -> int:
        return 1

    def _p2(t: int) -> int:
        return 1 if t % 2 == 0 else -1

    def _p3(t: int) -> int:
        return 2 if t % 3 == 0 else -1

    def _p5(t: int) -> int:
        return 4 if t % 5 == 0 else -1

    fn_map: list[tuple[str, Callable[[int], int]]] = [
        ("P1", _p1),
        ("P2", _p2),
        ("P3", _p3),
        ("P5", _p5),
    ]
    for nm, fn in fn_map:
        proj_inv = sum((Fraction(fn(t), 30) * pows_inv[t].astype(object) for t in range(30)), np.zeros((8, 8), dtype=object))
        proj_std = getattr(screen, nm)()
        assert all(proj_inv[i, j] == proj_std[i][j] for i in range(8) for j in range(8))

    K_inv = (2 * (winv + pows_inv[29]) + I8).astype(object) @ np.array(
        [[x for x in r] for r in screen.P5()], dtype=object
    )
    K_std = screen.K_operator()
    assert all(K_inv[i, j] == K_std[i][j] for i in range(8) for j in range(8))


def test_tick_window_reproduces_run1941_and_census() -> None:
    """Run 2406: tick-level window reproduces run 1941 (3596 body, 1280 single-link light, 1020 space, 1304 nothing;
    0 pure light), agrees with spacetime.link_reading, and keeps frames=4 as default because moving deuterons tie
    (12 body, 12 light) and the forward-18 hydrogen sum is 19 space vs 11 body at tick level."""
    from physics.observer import spacetime
    from physics.observer.nuclei import seesaws as S

    totals: collections.Counter[str] = collections.Counter()
    null_shapes: set[tuple[int, ...]] = set()
    pure_light = 0
    tie_body_roots = 0

    for r in e8.ROOTS:
        res = screen.arrives_as(r, frames="ticks")
        day_res = screen.arrives_as(r)
        assert res["day_form"] == day_res["form"]
        assert res["links"] == day_res["links"]
        assert len(res["window"]) == tick.DAY
        assert sum(res["ticks"].values()) == tick.DAY
        for t in (0, 7, 14, 21, 29):
            assert screen.window(r, t) == res["window"][t]
            if any(res["window"][t]):
                assert screen._link_form(res["window"][t]) == spacetime.link_reading(res["window"][t])
        for m in res["window"]:
            f, _ = screen._link_form(m)
            totals[f] += 1
            if f == "light":
                null_shapes.add(tuple(sorted(abs(int(x)) for x in m)))
        if res["ticks"]["light"] > 0 and res["ticks"]["body"] == 0 and res["ticks"]["space"] == 0:
            pure_light += 1
        if day_res["form"] == "body" and res["form"] != "body":
            tie_body_roots += 1

    assert dict(totals) == {"body": 3596, "light": 1280, "space": 1020, "nothing": 1304}
    assert null_shapes == {(0, 0, 0, 1)}
    assert pure_light == 0
    assert tie_body_roots == 16

    # Hydrogen one-root placements (60) and forward-18 sum
    sl = S.all_slots()
    one_root = [(k, l) for k in sl for l in sl if len(k & l) == 1]
    h_day_body = [screen.arrives_as((S.proton(k) + S.electron(l)), frames="ticks")
                  for k, l in one_root
                  if screen.arrives_as((S.proton(k) + S.electron(l)))["form"] == "body"]
    assert len(h_day_body) == 36 and all(x["form"] == "body" for x in h_day_body)
    fwd18 = [(S.proton(k) + S.electron(l)) for k, l in one_root
             if screen.arrives_as((S.proton(k) + S.electron(l)))["form"] == "body"
             and sum(screen.arrives_as((S.proton(k) + S.electron(l)))["links"]) < 0]
    fwd18_sum = tuple(sum(c) for c in zip(*fwd18))
    fwd18_ticks = screen.arrives_as(fwd18_sum, frames="ticks")
    assert fwd18_ticks["day_form"] == "body" and fwd18_ticks["ticks"] == {"body": 11, "light": 0, "space": 19, "nothing": 0}

    # Deuterons (30): 12 at rest (6 body, 24 nothing), 12 tied (12 body, 12 light, 3 space, 3 nothing), 6 moving body (16,0,6,8)
    deut_ticks = [screen.arrives_as(S.place(k, l), frames="ticks") for k, l in S.deuterons()]
    assert sum(1 for x in deut_ticks if x["ticks"] == {"body": 6, "light": 0, "space": 0, "nothing": 24}) == 12
    assert sum(1 for x in deut_ticks if x["ticks"] == {"body": 12, "light": 12, "space": 3, "nothing": 3}) == 12
    assert sum(1 for x in deut_ticks if x["ticks"] == {"body": 16, "light": 0, "space": 6, "nothing": 8}) == 6

    # Bare proton (10) and bare neutron (10)
    assert all(screen.arrives_as(S.proton(k), frames="ticks")["day_form"] == "body" for k in sl)
    assert sum(1 for k in sl if screen.arrives_as(S.neutron(k), frames="ticks")["day_form"] == "space") == 1


def test_unseen_direction_and_tick_level_two_views() -> None:
    """Run 2406: two_views()['unseen'] is <., s> for the unique C4-fixed neutral ring root pair +-s = +-(0,1,1,1,1,0,0,0),
    equal to ring[2] - ring[1] in Reading A and (B-L)(1) - (B-L)(2); stacked tick-level body window reaches rank 8 by t=5."""
    import sympy as sp

    tv = screen.two_views()
    ud = screen.unseen_direction()
    s = ud["root"]
    assert dictionary.name(particles.particle(s)) == "ring"
    assert particles.particle(s).ring == ud["ring_weights"]
    assert e8.act(turns.turn_of_four(), s) == s
    assert [r for r in e8.ROOTS if dictionary.name(particles.particle(r)) == "ring" and e8.act(turns.turn_of_four(), r) == r] == [
        tuple(-x for x in s), s
    ]

    u_col = sp.Matrix(list(ud["values"]))
    assert sp.Matrix.hstack(tv["unseen"], u_col).rank() == 1
    ring_diff = sp.Matrix([particles.particle(r).ring[2] - particles.particle(r).ring[1] for r in e8.ROOTS])
    assert sp.Matrix.hstack(u_col, ring_diff).rank() == 1
    bl_diff = sp.Matrix([
        sp.Rational(particles.b_minus_l(particles.particle(r), 1) - particles.b_minus_l(particles.particle(r), 2))
        for r in e8.ROOTS
    ])
    assert sp.Matrix.hstack(u_col, bl_diff).rank() == 1

    # Single-tick views never share Y; stacked ticks t=0..5 span full E8 (rank 8)
    t0 = screen.two_views_at_tick(0)
    t1 = screen.two_views_at_tick(1)
    assert (t0["rank_light"], t0["rank_body_tick"], t0["rank_both"], t0["shares_Y"]) == (4, 3, 7, False)
    assert (t1["rank_light"], t1["rank_body_tick"], t1["rank_both"], t1["shares_Y"]) == (4, 4, 8, False)
    p4_stack = sp.Matrix.hstack(*[
        sp.Matrix([[sp.Rational(x) for x in screen.window(r, t)] for r in e8.ROOTS])
        for t in range(6)
    ])
    assert p4_stack.rank() == 8


if __name__ == "__main__":
    for name in sorted(n for n in globals() if n.startswith("test_")):
        globals()[name]()
        print(f"ok  {name}")
