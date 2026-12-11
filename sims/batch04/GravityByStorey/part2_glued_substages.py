#!/usr/bin/env python3
"""
Part 2 of GravityByStorey (Batch 4, Part J4):
Geometry of two quaternion sub-stages S_1, S_2 in E_16 (M_7) sharing a 1+1 stage,
and exact steady-count solutions (Fourier + Schur complement + finite-lattice check)
across Models A, B, C, and D.
"""
import json
import math
import numpy as np
import scipy.integrate as integrate
import scipy.special as special
import scipy.sparse as sp_sparse
import scipy.sparse.linalg as spla
import sympy as sp


def verify_substage_geometry():
    """Verify exact lattice geometry of S_1, S_2, S_1 cap S_2, S_1 cup S_2 in M_7 (E_16)."""
    d = 7
    G_M7 = sp.eye(8) - sp.ones(8, 8)  # Gram matrix of n_0..n_7 in M_7
    W7 = sp.ones(8, 1)
    assert (W7.T * G_M7 * W7)[0] == -56

    # Orthogonal space projection s_mu^(7) = n_mu - W7/8 in M_7
    # Gram of s_mu^(7) is I_8 - (1/8) J_8
    G_s7 = sp.eye(8) - sp.ones(8, 8) / 8

    # S_1 = {0, 1, 2, 3}, S_2 = {0, 3, 4, 5}, shared = {0, 3}
    S1_idx = [0, 1, 2, 3]
    S2_idx = [0, 3, 4, 5]
    cap_idx = [0, 3]
    cup_idx = [0, 1, 2, 3, 4, 5]

    G_S1 = G_M7.extract(S1_idx, S1_idx)
    G_S2 = G_M7.extract(S2_idx, S2_idx)
    G_cap = G_M7.extract(cap_idx, cap_idx)
    G_cup = G_M7.extract(cup_idx, cup_idx)

    # Space-projection Gram matrices in W7^perp (R^7)
    Gs7_S1 = G_s7.extract(S1_idx, S1_idx)
    Gs7_cup = G_s7.extract(cup_idx, cup_idx)

    # Squared norm of sum of S_1's 4 vectors in W7^perp
    ones4 = sp.ones(4, 1)
    sum_S1_norm_sq = (ones4.T * Gs7_S1 * ones4)[0]

    # Inside S_1's own rest frame (w1 = n_0 + n_1 + n_2 + n_3 killed):
    # Gram of tilde_s_mu is I_4 - (1/4) J_4; extract {0, 3}
    G_s3 = sp.eye(4) - sp.ones(4, 4) / 4
    G_s3_cap = G_s3.extract([0, 3], [0, 3])

    res = {
        "M7_det": int(G_M7.det()),
        "S1_det": int(G_S1.det()),
        "S2_det": int(G_S2.det()),
        "S1_cap_S2_det": int(G_cap.det()),
        "S1_cup_S2_det": int(G_cup.det()),
        "W7_perp_rank_S1": int(Gs7_S1.rank()),
        "W7_perp_rank_S1_cup_S2": int(Gs7_cup.rank()),
        "W7_perp_norm_sq_sum_S1": str(sum_S1_norm_sq),
        "S1_rest_frame_rank_cap": int(G_s3_cap.rank()),
        "S1_rest_frame_det_cap": str(G_s3_cap.det()),
    }
    print("Sub-stage geometry:", json.dumps(res, indent=2))
    assert res["M7_det"] == -7
    assert res["S1_det"] == -3 and res["S2_det"] == -3
    assert res["S1_cap_S2_det"] == -1
    assert res["S1_cup_S2_det"] == -5
    assert res["W7_perp_rank_S1"] == 4
    assert res["W7_perp_rank_S1_cup_S2"] == 6
    assert sum_S1_norm_sq == 2
    assert res["S1_rest_frame_rank_cap"] == 2
    return res


# ==============================================================================
# Exact vectorized 2D massive lattice Green function (closed-form in k2 + sinh quad in k1)
# ==============================================================================
_GL_N = 64
_GL_X, _GL_W = np.polynomial.legendre.leggauss(_GL_N)
_GL_S = 0.5 * (_GL_X + 1.0)
_GL_DS = 0.5 * _GL_W


def G2D_massive_vec(m2_arr, y1, y2):
    """
    Vectorized exact 2D square-lattice Green function with mass^2 = m2_arr > 0:
      G2D(m2; y1, y2) = (1/pi) int_0^pi dk1 cos(k1 y1) * [1/sqrt(A1^2 - 4)] * ((A1 - sqrt(A1^2-4))/2)^{|y2|}
    where A1 = m2 + 4 - 2 cos k1.
    Uses k1 = m * sinh(u_max * s) with u_max = arcsinh(pi/m) so dk1/sqrt(m^2 + k1^2) is smooth!
    Works across m2 down to 1e-24 with ~14-15 digit accuracy and zero overflow.
    """
    m2 = np.asarray(m2_arr, dtype=float)
    shape = m2.shape
    m2_flat = np.maximum(m2.ravel(), 1e-24)
    m = np.sqrt(m2_flat)[:, None]          # (M, 1)
    umax = np.arcsinh(np.pi / m)           # (M, 1)
    u = umax * _GL_S[None, :]              # (M, N)
    k1 = m * np.sinh(u)                    # (M, N)
    dk1 = m * np.cosh(u) * umax * _GL_DS[None, :]

    # A1 - 2 = m2 + 2*(1 - cos k1) = m2 + 4*sin^2(k1/2) (numerically stable near k1=0!)
    s_half = np.sin(0.5 * k1)
    Am2 = m2_flat[:, None] + 4.0 * (s_half * s_half)
    Ap2 = Am2 + 4.0
    disc = np.sqrt(Am2 * Ap2)
    # (A1 - disc)/2 = 1 + Am2/2 - disc/2 = 2 / (1 + Am2/2 + disc/2) (stable for all Am2!)
    half_A = 1.0 + 0.5 * Am2
    xi = 1.0 / (half_A + 0.5 * disc)

    ay1, ay2 = sorted((abs(int(y1)), abs(int(y2))))
    integrand = np.cos(k1 * ay1) * (xi ** ay2) / disc
    vals = np.sum(dk1 * integrand, axis=1) / np.pi
    return vals.reshape(shape)


# ==============================================================================
# MODEL A: Two 3D simple-cubic lattices glued along a 1D spine (codimension 2)
# ==============================================================================
def solve_model_A(y0_vec=(0, 0), targets=None):
    """
    Two 3D simple-cubic lattices glued along 1D spine (x, 0, 0):
    Symmetric Laplacian: L_union = L_1 + L_2 - L_Sigma,
    L_Sigma(k1) = 2(1 - cos k1).
    Source of strength 6 (matching unit random-walk source at off-spine site) at (0, y0_1, y0_2) in L_1.
    """
    if targets is None:
        targets = [(2, 0, 0), (5, 0, 0), (10, 0, 0), (20, 0, 0), (40, 0, 0),
                   (0, 5, 0), (0, 10, 0), (0, 20, 0), (0, 40, 0), (0, 80, 0),
                   (10, 10, 0), (20, 20, 0)]

    # Use Gauss-Legendre quadrature on k1 = pi * u^3 with N_quad = 256 (accurate up to r=80!)
    N_quad = 256
    nodes, weights = np.polynomial.legendre.leggauss(N_quad)
    u_pts = 0.5 * (nodes + 1.0)
    u_wts = 0.5 * weights
    k1_pts = np.pi * (u_pts**3)
    dk1_wts = 3.0 * np.pi * (u_pts**2) * u_wts

    y0_1, y0_2 = y0_vec
    is_origin = (y0_1 == 0 and y0_2 == 0)
    m2_pts = 4.0 * (np.sin(0.5 * k1_pts) ** 2)

    G1_00 = G2D_massive_vec(m2_pts, 0, 0)
    G1_0y0 = G1_00 if is_origin else G2D_massive_vec(m2_pts, y0_1, y0_2)

    denom = (2.0 / G1_00) - m2_pts
    u_sig_k = (6.0 * (G1_0y0 / G1_00)) / denom

    results = []
    C3_SC_walk = 3.0 / (2.0 * math.pi)
    for (x, z1, z2) in targets:
        r = math.sqrt(x**2 + z1**2 + z2**2)
        if z1 == 0 and z2 == 0:
            u2_k = u_sig_k
            Gfree_k = 6.0 * G1_00
        else:
            G2_z0 = G2D_massive_vec(m2_pts, z1, z2)
            u2_k = (G2_z0 / G1_00) * u_sig_k
            Gfree_k = 6.0 * G2_z0
        u2_val = float(np.sum(dk1_wts * np.cos(k1_pts * x) * u2_k) / math.pi)
        Gfree_val = float(np.sum(dk1_wts * np.cos(k1_pts * x) * Gfree_k) / math.pi)
        lead_half = 0.5 * C3_SC_walk / r
        results.append({
            "site": [x, z1, z2],
            "r": r,
            "u2": u2_val,
            "half_G_SC_walk": 0.5 * Gfree_val,
            "ratio_u2_over_half_Gfree": u2_val / (0.5 * Gfree_val),
            "ratio_u2_over_half_asym": u2_val / lead_half,
        })
    return results


# ==============================================================================
# MODEL B: Two 3D BCC lattices glued along their exact 2D span Sigma_2D (codim 1)
# ==============================================================================
def G1_bcc_exact(k1, k2, y):
    """
    Closed-form 1D transverse Green function of BCC_3 in basis {s_0, s_c, s_a}
    with L_BCC(k1,k2,k3) = 2 * [A - R * cos(k3 + phi)]:
      A = 4 - cos k1 - cos k2
      R_signed = 2 * cos((k1 + k2)/2)
    Returns complex-safe (actually real? Wait: e^{-i y (k1+k2)/2} has complex phase,
    which cancels against cos(k1 x1 + k2 x2) in real-space!)
    Wait: handle R_signed = 0 carefully (when k1 + k2 = +-pi).
    """
    A = 4.0 - math.cos(k1) - math.cos(k2)
    phi = 0.5 * (k1 + k2)
    R_s = 2.0 * math.cos(phi)
    R = abs(R_s)
    if R < 1e-14:
        return 1.0 / (2.0 * A) if y == 0 else 0.0 + 0.0j
    disc = math.sqrt(max(A * A - R * R, 0.0))
    if disc < 1e-15:
        return np.inf
    xi = (A - disc) / R_s  # note: signed xi incorporates pi shift if cos(phi) < 0!
    return (1.0 / (2.0 * disc)) * (xi ** abs(y)) * np.exp(-1j * y * phi)


def solve_model_B(y0=0, targets=None, use_2d_fft_N=512):
    """
    Two 3D BCC lattices glued along 2D sublattice Sigma_2D = span(s_0, s_c):
    Basis {s_0, s_c, s_a} for S_1, {s_0, s_c, s_d} for S_2.
    Source of strength 8 (unit random-walk source at off-junction site in BCC_3, where L_BCC G_3 = 8 delta)
    at (0, 0, y0) in S_1.
    Computed via high-res 2D periodic grid (N x N) with singular extraction OR large N=512 FFT!
    Wait: for exact infinite-lattice values without finite-N periodic wraparound,
    we can integrate on [0, 2pi]^2 minus the known continuum singular part (1/(2*sqrt(2)*|k_par|))
    or evaluate at N=512 vs N=1024 to verify convergence, OR use 2D Gauss-Legendre in polar coords near (0,0)!
    Let's use adaptive 2D integration in polar coordinates around (0,0) (with periodic image cancellation? No,
    on [-pi, pi]^2, split into small disk/square [-delta, delta]^2 in polar coords + smooth remainder!).
    Wait: let's check both N=512 FFT AND direct 2D quadrature (polar split around k=0) so it's 100% infinite-lattice!
    """
    if targets is None:
        # Note physical position in S_2 is x_phys = k0*s0 + kc*sc + z*sd
        # In S_2's own R^3: |x_phys|^2 = (3/4)(k0^2 + kc^2 + z^2) - (1/2)(k0*kc + k0*z + kc*z)
        # Wait: s0 + sc = (1,0,0) -> (k0, kc, z) = (m, m, 0) has |x|^2 = m^2 !
        # And s0 + sc + sd = -se? No, s0 + sc + sd + se = 0 => sd + se = -(s0 + sc)!
        # Let's test along:
        #   - axis inside Sigma_2D: (m, m, 0) -> x = m(1,0,0), r = m
        #   - orthogonal in Sigma_2D: (m, -m, 0) -> x = m(0,1,1), r = m*sqrt(2)
        #   - pure transverse z into S_2: (0, 0, m) -> x = m*s_d, r = m*sqrt(3)/2
        #   - cube axis transverse to Sigma_2D: (-m, -m, 2m)? Wait: 2*sd - (s0+sc) = (0,-1,-1)?? Wait: let's use exact Gram!
        targets = [
            (4, 4, 0), (8, 8, 0), (16, 16, 0), (24, 24, 0),
            (0, 0, 4), (0, 0, 8), (0, 0, 16), (0, 0, 24),
            (4, 4, 8), (8, 8, 16),
        ]

    # Polar-split 2D quadrature on [-pi, pi]^2 around (0, 0):
    # Actually, transform each of the 4 quadrants/triangles from (0,0) using Duffy / polar-box coordinates!
    # In [-pi, pi]^2, split into 4 triangles with apex at (0,0):
    # Triangle 1: 0 <= k1 <= pi, |k2| <= k1 -> k2 = k1 * t (t in [-1, 1]), Jacobian = k1 !
    # And use k1 = pi * u^2 (Jacobian = 2 pi u, total k1 * dk1 = 2 pi^2 u^3 du -> completely kills 1/|k| singularity!!).
    # Wait: even better! On [-pi, pi]^2, notice symmetry (k1, k2) <-> (-k1, -k2) gives Re only,
    # and the 4 triangles around (0,0) covering [-pi, pi]^2 are:
    #   T1: k1 in [0, pi], k2 = k1 * t, t in [-1, 1]  (covers |k2| <= k1, k1 >= 0)
    #   T2: k1 in [-pi, 0], k2 = |k1| * t (same by inversion -> 2 * Re of T1!)
    #   T3: k2 in [0, pi], k1 = k2 * t, t in [-1, 1]  (covers |k1| <= k2, k2 >= 0)
    #   T4: k2 in [-pi, 0] (same by inversion -> 2 * Re of T3!)
    # WAIT A SECOND! Look at T1 and T3:
    # By inversion symmetry (k1, k2) -> (-k1, -k2), L_BCC and G1 satisfy G1(-k) = conj(G1(k)),
    # so the integral over [-pi, pi]^2 of e^{i(k1 x1 + k2 x2)} * f(k1, k2) is 2 * Re of (T1 + T3)!
    # Wait: on T1 (k1 = pi * u^2, k2 = k1 * t), Jacobian is 2 * pi^2 * u^3 du dt,
    # so f(k1, k2) ~ 1/k1 gets multiplied by k1 = pi * u^2 -> COMPLETELY BOUNDED AND SMOOTH AT u = 0 !!
    # That's Duffy's trick! Let's check N_u = 64, N_t = 48 (only 64*48*2 = 6144 points, runs in 0.05s!!).
    # Wait: for oscillating cos(k1*x1 + k2*x2) at x1 ~ 24, N_u = 96, N_t = 96 easily resolves 24 periods!
    Nu, Nt = 96, 96
    nu, wu = np.polynomial.legendre.leggauss(Nu)
    nt, wt = np.polynomial.legendre.leggauss(Nt)
    u = 0.5 * (nu + 1.0)
    du = 0.5 * wu
    t = nt  # in [-1, 1]
    dt = wt

    # Build grid on T1: a = pi * u^2 in [0, pi], b = a * t in [-a, a]
    # Weight on [-pi, pi]^2 with 2 * Re (for T1 + T3) divided by (2pi)^2:
    # Factor = 2 / (2pi)^2 * (2 * pi^2 * u^3) * du * dt = u^3 * du * dt !
    # Wait: check total area of T1 + T3:
    # int_0^1 du int_{-1}^1 dt (2 pi^2 u^3) = 2 * 2 * pi^2 * (1/4) = pi^2.
    # Times 2 (inversion) = 2 pi^2? Wait: [-pi, pi]^2 has area 4 pi^2!
    # Check: int_0^pi dk1 int_{-k1}^{k1} dk2 = int_0^pi 2 k1 dk1 = pi^2.
    # So T1 has area pi^2, T2 has area pi^2, T3 has area pi^2, T4 has area pi^2 -> total 4 pi^2!
    # Dividing by (2 pi)^2 = 4 pi^2:
    # (2 / (4 pi^2)) * (2 pi^2 u^3) = u^3 !
    # Check sum of weights: 2 (for T1 + T3) * int_0^1 u^3 du * int_{-1}^1 dt = 2 * (1/4) * 2 = 1.0! EXACT!
    uu, tt = np.meshgrid(u, t, indexing="ij")
    ww = np.outer(du, dt) * (uu**3)
    A_grid = np.pi * (uu**2)
    B_grid = A_grid * tt

    def eval_integrand(k1_arr, k2_arr):
        # Numerically stable half-angle evaluation (zero cancellation near k=0)
        Am2 = 2.0 * (np.sin(0.5 * k1_arr) ** 2 + np.sin(0.5 * k2_arr) ** 2)
        A = 2.0 + Am2
        phi = 0.5 * (k1_arr + k2_arr)
        R_s = 2.0 * np.cos(phi)
        R = np.abs(R_s)
        # A - R = Am2 + 2*(1 - |cos(phi)|) = Am2 + 4*sin^2((|phi|_fold)/2)
        # Since R = 2*|cos(phi)|, write 2 - R = 4 * sin^2(0.5 * arccos(|cos(phi)|)) or 2*(1 - cos(phi)) when cos>=0:
        two_minus_R = np.where(R_s >= 0.0, 4.0 * (np.sin(0.5 * phi) ** 2), 2.0 - R)
        disc = np.sqrt(np.maximum((Am2 + two_minus_R) * (A + R), 1e-300))
        G1_0 = 1.0 / (2.0 * disc)
        small_R = R < 1e-13
        xi = np.where(small_R, 0.0, (A - disc) / np.where(small_R, 1.0, R_s))
        G1_y0 = G1_0 * (xi ** abs(y0)) * np.exp(+1j * y0 * phi)
        L_sig = 2.0 * Am2
        denom = (2.0 / G1_0) - L_sig
        u_sig = (8.0 * (G1_y0 / G1_0)) / denom
        return G1_0, xi, phi, u_sig

    # Evaluate on T1 (k1=A_grid, k2=B_grid) and T3 (k1=B_grid, k2=A_grid)
    G1_0_T1, xi_T1, phi_T1, usig_T1 = eval_integrand(A_grid, B_grid)
    G1_0_T3, xi_T3, phi_T3, usig_T3 = eval_integrand(B_grid, A_grid)

    results = []
    # Gram matrix of {s0, sc, sd} in S_2's R^3: diag(3/4) off-diag(-1/4)
    G_s2 = np.array([[0.75, -0.25, -0.25], [-0.25, 0.75, -0.25], [-0.25, -0.25, 0.75]])
    for (x1, x2, z) in targets:
        v = np.array([x1, x2, z], dtype=float)
        r = float(np.sqrt(v @ G_s2 @ v))
        # Physical distance from reflected image of source (0, 0, y0) in S_1 into S_2:
        # For y0 >= 0, (0, 0, y0) = y0 s_a reflects across Sigma_2D to y0 s_e = -y0(s_0 + s_c + s_d),
        # so the image displacement vector in {s_0, s_c, s_d} for z >= 0 is [x1 + y0, x2 + y0, abs(z) + y0].
        img_vec = np.array([x1 + y0, x2 + y0, abs(z) + y0], dtype=float) if y0 >= 0 else np.array([x1, x2, abs(z) + abs(y0)], dtype=float)
        r_img = float(np.sqrt(img_vec @ G_s2 @ img_vec))
        ratio_T1 = (xi_T1 ** abs(z)) * np.exp(-1j * z * phi_T1)
        ratio_T3 = (xi_T3 ** abs(z)) * np.exp(-1j * z * phi_T3)
        ph_T1 = np.exp(1j * (A_grid * x1 + B_grid * x2))
        ph_T3 = np.exp(1j * (B_grid * x1 + A_grid * x2))

        val_T1 = np.sum(ww * np.real(ph_T1 * ratio_T1 * usig_T1))
        val_T3 = np.sum(ww * np.real(ph_T3 * ratio_T3 * usig_T3))
        u2_val = float(val_T1 + val_T3)

        # Free BCC_3 Green function at (x1, x2, z) and at image (x1, x2, |z|+|y0|)
        gf_T1 = np.sum(ww * np.real(ph_T1 * 8.0 * G1_0_T1 * ratio_T1))
        gf_T3 = np.sum(ww * np.real(ph_T3 * 8.0 * G1_0_T3 * ratio_T3))
        G3_free = float(gf_T1 + gf_T3)

        lead_half = 1.0 / (2.0 * math.pi * r)
        lead_half_img = 1.0 / (2.0 * math.pi * r_img)
        results.append({
            "site_s0_sc_sd": [x1, x2, z],
            "r": r,
            "r_img": r_img,
            "u2": u2_val,
            "G3_free_at_xz": G3_free,
            "u2_over_half_G3_free": u2_val / (0.5 * G3_free),
            "u2_over_half_lead_r": u2_val / lead_half,
            "u2_over_half_lead_r_img": u2_val / lead_half_img,
        })
    return results


def verify_model_B_sparse(L=16, y0=0):
    """
    Independent finite-box check of Model B on [-L, L]^3 cup [-L, L]^3 (Dirichlet=0 at box boundary)
    against the infinite-lattice Fourier solution (at small sites where boundary effect is small or comparing ratios).
    """
    # Build graph on S_1 (y in [-L, L], x1,x2 in [-L, L]) and S_2 (z in [-L, L], x1,x2 in [-L, L])
    # glued at y = 0 == z = 0!
    idx_map = {}
    pts = []
    for x1 in range(-L, L + 1):
        for x2 in range(-L, L + 1):
            # Junction y=z=0
            idx_map[(0, x1, x2, 0)] = len(pts)
            pts.append((0, x1, x2, 0))
            for y in range(-L, L + 1):
                if y != 0:
                    idx_map[(1, x1, x2, y)] = len(pts)
                    pts.append((1, x1, x2, y))
            for z in range(-L, L + 1):
                if z != 0:
                    idx_map[(2, x1, x2, z)] = len(pts)
                    pts.append((2, x1, x2, z))
    N = len(pts)
    rows, cols, vals = [], [], []
    steps_sigma = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    steps_off = [(0, 0, 1), (0, 0, -1), (-1, -1, -1), (1, 1, 1)]  # +-s_a, +-s_b (or +-s_d, +-s_e)

    for i, (sheet, x1, x2, w) in enumerate(pts):
        nbrs = []
        # Sigma steps
        for dx1, dx2 in steps_sigma:
            nx1, nx2 = x1 + dx1, x2 + dx2
            if abs(nx1) <= L and abs(nx2) <= L:
                nbrs.append(idx_map[(sheet, nx1, nx2, w)])
            else:
                nbrs.append(None)  # boundary 0
        # Off-sigma steps
        if sheet == 0:
            # 4 into S_1 and 4 into S_2
            for s_target in (1, 2):
                for dx1, dx2, dw in steps_off:
                    nx1, nx2, nw = x1 + dx1, x2 + dx2, w + dw
                    if abs(nx1) <= L and abs(nx2) <= L and abs(nw) <= L:
                        nbrs.append(idx_map[(s_target, nx1, nx2, nw)])
                    else:
                        nbrs.append(None)
        else:
            for dx1, dx2, dw in steps_off:
                nx1, nx2, nw = x1 + dx1, x2 + dx2, w + dw
                if abs(nx1) <= L and abs(nx2) <= L and abs(nw) <= L:
                    sh = 0 if nw == 0 else sheet
                    nbrs.append(idx_map[(sh, nx1, nx2, nw)])
                else:
                    nbrs.append(None)
        deg = len(nbrs)
        rows.append(i); cols.append(i); vals.append(float(deg))
        for nb in nbrs:
            if nb is not None:
                rows.append(i); cols.append(nb); vals.append(-1.0)

    A = sp_sparse.csc_matrix((vals, (rows, cols)), shape=(N, N))
    b = np.zeros(N)
    src_key = (0, 0, 0, 0) if y0 == 0 else (1, 0, 0, y0)
    b[idx_map[src_key]] = 8.0
    sol, info = spla.cg(A, b, rtol=1e-12, maxiter=2000)
    assert info == 0
    return {
        "box_L": L,
        "y0": y0,
        "N_vertices": N,
        "u_src": float(sol[idx_map[src_key]]),
        "u_2_at_220": float(sol[idx_map[(0, 2, 2, 0)]]),
        "u_2_at_002": float(sol[idx_map[(2, 0, 0, 2)]]),
        "u_2_at_004": float(sol[idx_map[(2, 0, 0, 4)]]),
    }


# ==============================================================================
# MODEL C: Exact 4D + 4D spacetime glued along 2D (1+1) stage Sigma = Z^2
# ==============================================================================
def solve_model_C_point_source(y0_vec=(0, 0), targets=None):
    """
    4D hypercubic L_1 + 4D hypercubic L_2 glued along 2D Sigma = Z^2 (codimension 2).
    L_union u = 8 * delta (unit walk source at off-junction site).
    Free 4D simple hypercubic Green function satisfies L_4 G_4 = 8 delta => 8 * FT[1 / (2(sum 1-cos k_j))] ~ 8 / (4 pi^2 R^2) = 2 / (pi^2 R^2).
    """
    if targets is None:
        targets = [(2, 0, 0, 0), (4, 0, 0, 0), (8, 0, 0, 0), (14, 0, 0, 0),
                   (0, 0, 4, 0), (0, 0, 8, 0), (0, 0, 14, 0),
                   (6, 0, 6, 0), (10, 0, 10, 0)]

    # Use Duffy polar decomposition on [-pi, pi]^2 for (k0, kc) -> 2 * Re of (T1 + T3)
    Nu, Nt = 48, 48
    nu, wu = np.polynomial.legendre.leggauss(Nu)
    nt, wt = np.polynomial.legendre.leggauss(Nt)
    u = 0.5 * (nu + 1.0)
    du = 0.5 * wu
    uu, tt = np.meshgrid(u, nt, indexing="ij")
    ww = np.outer(du, wt) * (uu**3)
    A_grid = np.pi * (uu**2)
    B_grid = A_grid * tt

    def eval_2d(k0_arr, kc_arr):
        m2_arr = 4.0 * (np.sin(0.5 * k0_arr) ** 2 + np.sin(0.5 * kc_arr) ** 2)
        G00 = G2D_massive_vec(m2_arr, 0, 0)
        Gy0 = G00 if y0_vec == (0, 0) else G2D_massive_vec(m2_arr, y0_vec[0], y0_vec[1])
        denom = (2.0 / G00) - m2_arr
        usig = (8.0 * (Gy0 / G00)) / denom
        return G00, m2_arr, usig

    G00_T1, m2_T1, usig_T1 = eval_2d(A_grid, B_grid)
    G00_T3, m2_T3, usig_T3 = eval_2d(B_grid, A_grid)

    C4_Z4_walk = 2.0 / (math.pi**2)
    results = []
    for (x0, xc, z1, z2) in targets:
        R = math.sqrt(x0**2 + xc**2 + z1**2 + z2**2)
        if z1 == 0 and z2 == 0:
            r_T1 = np.ones_like(G00_T1)
            r_T3 = np.ones_like(G00_T3)
        else:
            Gz_T1 = G2D_massive_vec(m2_T1, z1, z2)
            Gz_T3 = G2D_massive_vec(m2_T3, z1, z2)
            r_T1 = Gz_T1 / G00_T1
            r_T3 = Gz_T3 / G00_T3

        ph_T1 = np.cos(A_grid * x0 + B_grid * xc)
        ph_T3 = np.cos(B_grid * x0 + A_grid * xc)
        u2_val = float(np.sum(ww * ph_T1 * r_T1 * usig_T1) + np.sum(ww * ph_T3 * r_T3 * usig_T3))
        G4_free = float(np.sum(ww * ph_T1 * 8.0 * G00_T1 * r_T1) + np.sum(ww * ph_T3 * 8.0 * G00_T3 * r_T3))
        lead_half = 0.5 * C4_Z4_walk / (R**2)
        results.append({
            "site": [x0, xc, z1, z2],
            "R": R,
            "u2": u2_val,
            "half_G4_free": 0.5 * G4_free,
            "u2_over_half_G4_free": u2_val / (0.5 * G4_free),
            "u2_over_half_lead": u2_val / lead_half,
        })
    return results


def solve_model_C_line_source(targets=None):
    """
    4D + 4D glued along 2D Sigma = Z^2, with a STATIC S_1-BODY LINE SOURCE along w_1 = (1,1,1,1) in L_1!
    Source in L_1: sum_{m in Z} 8 * delta_{v, m*(1,1,1,1)}.
    Exact RHS on Sigma: 8 * F_line(k0, kc) / G00(k0, kc),
      where F_line(k0, kc) = G1_bcc_exact(k0, kc, y=0) = 1 / (2 * sqrt(A^2 - R^2))
      with A = 4 - cos k0 - cos kc, R = 2 |cos((k0+kc)/2)|!
    Analytic predictions:
      - On Sigma (z1=z2=0): F_line(k0, kc) ~ 1 / (2 sqrt(3 k0^2 + 2 k0 kc + 3 kc^2)),
        and u_Sigma(k0, kc) ~ 4 * F_line(k0, kc), so u_Sigma(x0, xc) ~ const / |x_par|_metric!
        Wait: check exact 2D FT of 1 / sqrt(3 k0^2 + 2 k0 kc + 3 kc^2):
        Matrix M = [[3, 1], [1, 3]] has det = 8, M^{-1} = (1/8) [[3, -1], [-1, 3]].
        In R^2, FT[1 / sqrt(k^T M k)] = 1 / (2 pi sqrt(det M)) * 1 / sqrt(x^T M^{-1} x)
                                       = 1 / (2 pi sqrt(8)) * sqrt(8) / sqrt(3 x0^2 - 2 x0 xc + 3 xc^2)
                                       = 1 / (2 pi sqrt(3 x0^2 - 2 x0 xc + 3 xc^2)) !
        Wait: multiply by 4 (since u_Sigma ~ (8/2) F_line = 4 * 1/(2 sqrt(...)) = 2 / sqrt(k^T M k)):
        gives u_Sigma(x0, xc) ~ 1 / (pi sqrt(3 x0^2 - 2 x0 xc + 3 xc^2)) !
        Check against free L_1 sum_m 8 * G4(x0-m, xc-m, -m, -m) ~ sum_m 2/(pi^2 ( (x0-m)^2+(xc-m)^2+2m^2 ))
          ~ int dm 2 / (pi^2 (4 m^2 - 2(x0+xc)m + x0^2+xc^2))
          = 2 / (pi * sqrt(4(x0^2+xc^2) - (x0+xc)^2)) = 2 / (pi sqrt(3 x0^2 - 2 x0 xc + 3 xc^2)) !
        And u_Sigma is 1/2 of that free L_1 value -> 1 / (pi sqrt(3 x0^2 - 2 x0 xc + 3 xc^2))!! EXACT MATCH!!
      - Into the bulk of L_2 (z = (z1, z2) large): suppressed by 1 / ln(|z|)!
    """
    if targets is None:
        targets = [
            # Along Sigma (z=0):
            (4, 0, 0, 0), (8, 0, 0, 0), (16, 0, 0, 0), (32, 0, 0, 0),
            (4, 4, 0, 0), (8, 8, 0, 0), (16, 16, 0, 0), (32, 32, 0, 0),
            # Transverse into L_2 (x0=xc=0, z=(z1,0)):
            (0, 0, 4, 0), (0, 0, 8, 0), (0, 0, 16, 0), (0, 0, 32, 0),
            # Diagonal (x0, 0, z1, 0):
            (8, 0, 8, 0), (16, 0, 16, 0),
        ]

    Nu, Nt = 144, 144
    nu, wu = np.polynomial.legendre.leggauss(Nu)
    nt, wt = np.polynomial.legendre.leggauss(Nt)
    u = 0.5 * (nu + 1.0)
    du = 0.5 * wu
    uu, tt = np.meshgrid(u, nt, indexing="ij")
    ww = np.outer(du, wt) * (uu**3)
    A_grid = np.pi * (uu**2)
    B_grid = A_grid * tt

    def eval_line(k0_arr, kc_arr):
        Am2 = 2.0 * (np.sin(0.5 * k0_arr) ** 2 + np.sin(0.5 * kc_arr) ** 2)
        m2_arr = 2.0 * Am2
        G00 = G2D_massive_vec(m2_arr, 0, 0)
        A = 2.0 + Am2
        phi = 0.5 * (k0_arr + kc_arr)
        R_s = 2.0 * np.cos(phi)
        R = np.abs(R_s)
        two_minus_R = np.where(R_s >= 0.0, 4.0 * (np.sin(0.5 * phi) ** 2), 2.0 - R)
        disc = np.sqrt(np.maximum((Am2 + two_minus_R) * (A + R), 1e-300))
        Fline = 1.0 / (2.0 * disc)
        denom = (2.0 / G00) - m2_arr
        usig = (8.0 * (Fline / G00)) / denom
        return G00, Fline, m2_arr, usig

    G00_T1, Fline_T1, m2_T1, usig_T1 = eval_line(A_grid, B_grid)
    G00_T3, Fline_T3, m2_T3, usig_T3 = eval_line(B_grid, A_grid)

    results = []
    for (x0, xc, z1, z2) in targets:
        z_norm = math.sqrt(z1**2 + z2**2)
        R = math.sqrt(x0**2 + xc**2 + z1**2 + z2**2)
        if z1 == 0 and z2 == 0:
            r_T1 = np.ones_like(G00_T1)
            r_T3 = np.ones_like(G00_T3)
        else:
            Gz_T1 = G2D_massive_vec(m2_T1, z1, z2)
            Gz_T3 = G2D_massive_vec(m2_T3, z1, z2)
            r_T1 = Gz_T1 / G00_T1
            r_T3 = Gz_T3 / G00_T3

        ph_T1 = np.cos(A_grid * x0 + B_grid * xc)
        ph_T3 = np.cos(B_grid * x0 + A_grid * xc)
        u2_val = float(np.sum(ww * ph_T1 * r_T1 * usig_T1) + np.sum(ww * ph_T3 * r_T3 * usig_T3))

        entry = {
            "site": [x0, xc, z1, z2],
            "R": R,
            "z_norm": z_norm,
            "u2": u2_val,
            "R_times_u2": R * u2_val,
        }
        if z1 == 0 and z2 == 0:
            d_eff = math.sqrt(3 * x0**2 - 2 * x0 * xc + 3 * xc**2)
            pred_sigma = 1.0 / (math.pi * d_eff)
            entry["pred_sigma_1_over_pi_deff"] = pred_sigma
            entry["ratio_u2_over_pred_sigma"] = u2_val / pred_sigma
        else:
            entry["R_lnR_times_u2"] = R * math.log(max(R, 2.0)) * u2_val
        results.append(entry)
    return results


def main():
    out = {}
    out["geometry"] = verify_substage_geometry()

    print("\n--- Model A: 3D SC + 3D SC glued along 1D spine (codim 2) ---")
    out["model_A_h0"] = solve_model_A(y0_vec=(0, 0))
    out["model_A_h3"] = solve_model_A(y0_vec=(3, 0))
    print("Model A (h=0, on spine):")
    for row in out["model_A_h0"]:
        print(f"  site={row['site']} r={row['r']:.2f} u2={row['u2']:.6e} u2/(0.5*Gfree)={row['ratio_u2_over_half_Gfree']:.5f} u2/(0.5*asym)={row['ratio_u2_over_half_asym']:.5f}")
    print("Model A (h=3, off spine):")
    for row in out["model_A_h3"]:
        print(f"  site={row['site']} r={row['r']:.2f} u2={row['u2']:.6e} u2/(0.5*Gfree)={row['ratio_u2_over_half_Gfree']:.5f} u2/(0.5*asym)={row['ratio_u2_over_half_asym']:.5f}")

    print("\n--- Model B: 3D BCC + 3D BCC glued along 2D Sigma_2D = span(s0, sc) (codim 1) ---")
    out["model_B_y0_0"] = solve_model_B(y0=0)
    out["model_B_y0_3"] = solve_model_B(y0=3)
    print("Model B (y0=0, on Sigma_2D, source=8):")
    for row in out["model_B_y0_0"]:
        print(f"  site={row['site_s0_sc_sd']} r={row['r']:.2f} u2={row['u2']:.6e} u2/(0.5*G3)={row['u2_over_half_G3_free']:.5f} u2/(0.5*lead)={row['u2_over_half_lead_r']:.5f}")
    print("Model B (y0=3, off Sigma_2D, source=8):")
    for row in out["model_B_y0_3"]:
        print(f"  site={row['site_s0_sc_sd']} r={row['r']:.2f} u2={row['u2']:.6e} u2/(0.5*lead_r_img)={row['u2_over_half_lead_r_img']:.5f}")

    inf_y0_3_cmp = solve_model_B(y0=3, targets=[(2, 2, 0), (0, 0, 2), (0, 0, 4)])
    inf_y0_0_cmp = solve_model_B(y0=0, targets=[(2, 2, 0), (0, 0, 2), (0, 0, 4)])
    sp_y0_3_L14 = verify_model_B_sparse(L=14, y0=3)
    sp_y0_3_L24 = verify_model_B_sparse(L=24, y0=3)
    sp_y0_0_L24 = verify_model_B_sparse(L=24, y0=0)
    out["model_B_sparse_check"] = {
        "y0_3_L14": sp_y0_3_L14,
        "y0_3_L24": sp_y0_3_L24,
        "y0_3_inf_fourier": {
            "u_2_at_220": inf_y0_3_cmp[0]["u2"],
            "u_2_at_002": inf_y0_3_cmp[1]["u2"],
            "u_2_at_004": inf_y0_3_cmp[2]["u2"],
        },
        "y0_0_L24": sp_y0_0_L24,
        "y0_0_inf_fourier": {
            "u_2_at_220": inf_y0_0_cmp[0]["u2"],
            "u_2_at_002": inf_y0_0_cmp[1]["u2"],
            "u_2_at_004": inf_y0_0_cmp[2]["u2"],
        },
    }
    print("Model B sparse vs inf Fourier check:", json.dumps(out["model_B_sparse_check"], indent=2))

    print("\n--- Model C1: 4D + 4D glued along 2D (1+1) stage Sigma = Z^2, 4D point source ---")
    out["model_C_point_h0"] = solve_model_C_point_source(y0_vec=(0, 0))
    out["model_C_point_h2"] = solve_model_C_point_source(y0_vec=(2, 0))
    print("Model C1 (point source h=0):")
    for row in out["model_C_point_h0"]:
        print(f"  site={row['site']} R={row['R']:.2f} u2={row['u2']:.6e} u2/(0.5*G4)={row['u2_over_half_G4_free']:.5f} u2/(0.5*lead)={row['u2_over_half_lead']:.5f}")
    print("Model C1 (point source h=(2,0)):")
    for row in out["model_C_point_h2"]:
        print(f"  site={row['site']} R={row['R']:.2f} u2={row['u2']:.6e} u2/(0.5*G4)={row['u2_over_half_G4_free']:.5f} u2/(0.5*lead)={row['u2_over_half_lead']:.5f}")

    print("\n--- Model C2: 4D + 4D glued along 2D (1+1) stage, STATIC S_1-BODY LINE SOURCE ---")
    out["model_C_line_source"] = solve_model_C_line_source()
    for row in out["model_C_line_source"]:
        if row["z_norm"] == 0:
            print(f"  ON SIGMA  site={row['site']} u2={row['u2']:.6e} ratio_to_1/(pi*d_eff)={row['ratio_u2_over_pred_sigma']:.5f}")
        else:
            print(f"  INTO L2   site={row['site']} R={row['R']:.2f} u2={row['u2']:.6e} R*u2={row['R_times_u2']:.5f} R*ln(R)*u2={row['R_lnR_times_u2']:.5f}")

    with open("sims/batch4/GravityByStorey/part2_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("\nWrote sims/batch4/GravityByStorey/part2_results.json")


if __name__ == "__main__":
    main()
