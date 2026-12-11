"""Tests for physics.screen ("the modem's screen", runs 2246-2254).  Run: .venv/bin/python -m physics.tests.test_screen

Verifies every exact rational/integer identity and sqrt(5) eigenspace relation:
  - Projectors P1, P2, P3, P5, K = (2(W + W^-1) + I)P5, K^2 = 5 P5, P5+, P5-
  - Sigma = I + W + W^-1 unimodular on A4 with eigenvalue phi
  - Lambda = W^2 + W^-2 - I = Sigma^2 - 2 Sigma - 2 I, integer, det 4, SNF (1,1,1,1,1,1,2,2)
  - Covariance of E8 ball under round = {4, 4, 4} and under pi5 = {1, 1, 4}
  - Nine-cell under pi5: 5 points, 5 regular tetrahedra, 36 edges onto 12 space steps, 80 signed triangles onto single null links, 20 movers to 0
  - Four corners of the nine-cell A3 tetrahedron in 4 distinct classes of E8 / Lambda E8 = Z/2 x Z/2
  - Exact Pisano periods 3, 8, 6, 20, 24, 16, 12, 60 for N = 2, 3, 4, 5, 6, 7, 8, 10
  - Cut-and-project 10-fold symmetry and Sigma scaling by phi on V_(5,1)
"""
from __future__ import annotations

import itertools
import math
import sys
from fractions import Fraction

import numpy as np

from .. import e8, screen, tick

SLOW: list = []


def _mat_mul_f(A, B):
    m, k_len, n = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(k_len)), Fraction(0)) for j in range(n)] for i in range(m)]


def test_CRY_NEW_4_projectors_and_K_squared():
    """K = (2(W + W^-1) + I)P5 satisfies K^2 = 5 P5 in exact rationals; P1..P5 partition I and P5+- split V5."""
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
    assert np.allclose(P5p + P5m, P5_np, atol=1e-13)
    assert np.allclose(P5p @ P5p, P5p, atol=1e-13)
    assert np.allclose(P5m @ P5m, P5m, atol=1e-13)
    assert np.allclose(P5p @ P5m, 0.0, atol=1e-13)
    assert round(float(np.trace(P5p))) == 2
    assert round(float(np.trace(P5m))) == 2


def test_CRY_NEW_4_sigma_unimodular_and_eigenvalue_phi():
    """Sigma = I + W + W^-1 is unimodular (det 1) on A4 with eigenvalues phi, phi, -1/phi, -1/phi."""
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


def test_CRY_NEW_5_lambda_integer_det4_snf_and_eigenvalues():
    """Lambda = W^2 + W^-2 - I = Sigma^2 - 2 Sigma - 2 I is integer with det 4 and SNF (1,1,1,1,1,1,2,2)."""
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


def test_CRY_NEW_5_covariance_round_444_and_pi5_114():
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


def test_CRY_NEW_1_nine_cell_under_pi5():
    """Nine-cell S_a under pi5: 5 points, 5 regular tetrahedra, 36 edges -> 12 space steps, 80 signed triangles -> null links, 20 movers -> 0."""
    chi = screen.five_chi()
    assert len(chi) == 5
    b = tuple(int(x) for x in tick.day_vector())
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
    W = tick.tick_matrix()
    step = lambda v: tuple(int(x) for x in (W @ np.array(v, dtype=np.int64)))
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


def test_CRY_NEW_12_tetrahedron_corners_four_classes():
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
            pre = screen._mat_vec(Lam_inv, diff)
            assert any(x.denominator != 1 for x in pre)


def test_CRY_NEW_4_pisano_periods():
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


def test_CRY_NEW_4_cut_and_project_and_inflation():
    """Cut-and-project on the 72-degree screen V_(5,1) is 10-fold symmetric and inflated by phi under Sigma."""
    qc = screen.cut_and_project(window=1.0, radius=4.0, only_a4=True)
    xy = qc["xy"]
    assert len(xy) > 20

    # 36-degree rotation preserves the A4 cut-and-project point set
    ang = math.radians(36.0)
    R36 = np.array([[math.cos(ang), -math.sin(ang)], [math.sin(ang), math.cos(ang)]])
    rot = xy @ R36.T
    d2 = np.sum((rot[:, None, :] - xy[None, :, :]) ** 2, axis=2)
    max_err = float(np.max(np.sqrt(np.min(d2, axis=1))))
    assert max_err < 1e-11

    # Applying Sigma to each point scales V_(5,1) by +phi and V_(5,2) by -1/phi
    e8_pts = qc["e8_coords"]
    S8 = np.array(screen.sigma_matrix(), dtype=np.int64)
    img_e8 = e8_pts @ S8.T
    xy_sig = np.array([screen.project_screen(v) for v in img_e8])
    assert np.allclose(xy_sig, screen.PHI * xy, atol=1e-11)
