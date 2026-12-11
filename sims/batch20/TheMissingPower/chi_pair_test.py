import sys
sys.dont_write_bytecode = True

import json
import math
import time
from pathlib import Path
import numpy as np
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def sympy_chi_and_pair():
    # General 3x3 symmetric A_{ij} with trace T = a00 + a11 + a22
    a00, a11, a22, a01, a02, a12 = sp.symbols("a00 a11 a22 a01 a02 a12", real=True)
    A = sp.Matrix([[a00, a01, a02], [a01, a11, a12], [a02, a12, a22]])
    AA = sp.simplify(sum(A[i, j] ** 2 for i in range(3) for j in range(3)))
    T = sp.trace(A)
    target_GR = sp.Rational(1, 5) * (AA - T ** 2 / 3)

    # BCC O_h exact degree-5 directional average (QuadrupoleRadiation.lean weights: 1/15 axes, 3/40 body diagonals)
    axes = [
        (sp.Integer(1), sp.Integer(0), sp.Integer(0)),
        (sp.Integer(-1), sp.Integer(0), sp.Integer(0)),
        (sp.Integer(0), sp.Integer(1), sp.Integer(0)),
        (sp.Integer(0), sp.Integer(-1), sp.Integer(0)),
        (sp.Integer(0), sp.Integer(0), sp.Integer(1)),
        (sp.Integer(0), sp.Integer(0), sp.Integer(-1)),
    ]
    diags = [
        (sx, sy, sz)
        for sx in (sp.Integer(1), sp.Integer(-1))
        for sy in (sp.Integer(1), sp.Integer(-1))
        for sz in (sp.Integer(1), sp.Integer(-1))
    ]

    def bcc_mean(expr_fn):
        tot = sp.Integer(0)
        for s in axes:
            n = sp.Matrix([s[0], s[1], s[2]])
            tot += sp.Rational(1, 15) * expr_fn(n)
        for s in diags:
            n = sp.Matrix([s[0], s[1], s[2]]) / sp.sqrt(3)
            tot += sp.Rational(3, 40) * expr_fn(n)
        return sp.expand(tot)

    # 1) Verify basis equivalence: 4 null links with Gram G = J - I (1 - n_j . n_k) <-> eta = diag(1, -1, -1, -1)
    eta = sp.diag(1, -1, -1, -1)
    # Tetrahedral null vectors v_j = (sqrt(3)/2) * (1, n_j) -> v_j^T eta v_k = (3/4)*(1 - n_j.n_k) = (J - I)_jk
    tet = [
        [1, 1, 1],
        [1, -1, -1],
        [-1, 1, -1],
        [-1, -1, 1],
    ]
    V = sp.Matrix([[sp.sqrt(3) / 2 * 1 if mu == 0 else sp.Rational(1, 2) * tet[j][mu - 1] for j in range(4)] for mu in range(4)])
    gram_V = sp.simplify(V.T * eta * V)
    G_target = sp.ones(4, 4) - sp.eye(4)
    gram_residual = sp.simplify(gram_V - G_target)

    # Check metric contraction invariance for arbitrary symmetric 4x4 table Psi:
    p00, p11, p22, p33, p01, p02, p03, p12, p13, p23 = sp.symbols("p00 p11 p22 p33 p01 p02 p03 p12 p13 p23", real=True)
    Psi_sym = sp.Matrix([
        [p00, p01, p02, p03],
        [p01, p11, p12, p13],
        [p02, p12, p22, p23],
        [p03, p13, p23, p33],
    ])
    # In link basis: h = V^T * Psi_sym * V (pullback tensor h_jk = v_j^mu Psi_{mu nu} v_k^nu),
    # and G^{-1} = (J - I)^{-1} = (1/3) J - I:
    G_inv = sp.Rational(1, 3) * sp.ones(4, 4) - sp.eye(4)
    h_link = V.T * Psi_sym * V
    tr_link = sp.simplify(sp.trace(G_inv * h_link) - sp.trace(eta * Psi_sym))
    frob_link = sp.simplify(sp.trace(G_inv * h_link * G_inv * h_link) - sp.trace(eta * Psi_sym * eta * Psi_sym))

    # 2) Candidate 1: One chi at a place (A_mu = (Phi, A_vec))
    # Retarded dipole/quadrupole wave (T=0 or Lorenz gauge): dPhi = 1/2 n.A.n, dA = 1/2 A.n
    def chi_det_fn(n):
        dPhi = sp.Rational(1, 2) * (n.T * A * n)[0, 0]
        dA = sp.Rational(1, 2) * (A * n)
        return dPhi ** 2 - (dA.T * dA)[0, 0]

    def chi_maxwell_fn(n):
        dA = sp.Rational(1, 2) * (A * n)
        ndA = (n.T * dA)[0, 0]
        return (dA.T * dA)[0, 0] - ndA ** 2

    def chi_grav_weight_fn(n):
        dPhi = sp.Rational(1, 2) * (n.T * A * n)[0, 0]
        dA = sp.Rational(1, 2) * (A * n)
        return dPhi ** 2 - 4 * (dA.T * dA)[0, 0]

    P_chi_det = bcc_mean(chi_det_fn)
    P_chi_maxwell = bcc_mean(chi_maxwell_fn)
    P_chi_grav4 = bcc_mean(chi_grav_weight_fn)

    # 3) Candidate 2: Pair of chi at a place (10-entry symmetric table dPsi_{mu nu})
    # Exact Lorenz-gauge retarded radiation fields of Box Psi_{mu nu} = -4 pi T_{mu nu}:
    #   dPsi_{0i} = (1/2) (A . n)_i
    #   dPsi_{ij} = (1/2) A_{ij}
    #   dPsi_{00} = (1/2) (n . A . n)   [note: satisfies Lorenz gauge n_i dPsi_{0i} = dPsi_{00}, n_j dPsi_{ij} = dPsi_{0i}!]
    # Also test QuadrupoleRadiation.lean field = (1/2)(n.A.n + T) for comparison.
    def build_dPsi(n, phi_has_T=False):
        d00 = sp.Rational(1, 2) * ((n.T * A * n)[0, 0] + (T if phi_has_T else 0))
        d0 = sp.Rational(1, 2) * (A * n)
        dij = sp.Rational(1, 2) * A
        M = sp.zeros(4, 4)
        M[0, 0] = d00
        for i in range(3):
            M[0, i + 1] = d0[i, 0]
            M[i + 1, 0] = d0[i, 0]
            for j in range(3):
                M[i + 1, j + 1] = dij[i, j]
        return M

    # Raw Minkowski Frobenius: 2 Tr(eta M eta M) = 2 d00^2 - 4 |d0|^2 + 2 dij:dij
    def pair_raw_fn(n):
        M = build_dPsi(n, phi_has_T=False)
        return 2 * sp.trace(eta * M * eta * M)

    # Trace-reversed Pauli-Fierz pairing: 2 Tr(eta M eta M) - (Tr(eta M))^2
    def pair_pf_lorenz_fn(n):
        M = build_dPsi(n, phi_has_T=False)
        return 2 * sp.trace(eta * M * eta * M) - (sp.trace(eta * M)) ** 2

    # Check exact TT projection mean: 2 * <(M_ij^{TT})^2> = 2 * <P_ik M_kl P_lj - 1/2 P_ij (P:M)>^2
    def pair_tt_fn(n):
        P = sp.eye(3) - n * n.T
        M3 = sp.Rational(1, 2) * A
        PM_tr = sp.trace(P * M3)
        M_tt = P * M3 * P - sp.Rational(1, 2) * P * PM_tr
        return 2 * sum(M_tt[i, j] ** 2 for i in range(3) for j in range(3))

    P_pair_raw = bcc_mean(pair_raw_fn)
    P_pair_pf_lorenz = bcc_mean(pair_pf_lorenz_fn)
    P_pair_tt = bcc_mean(pair_tt_fn)

    # Check differences at T = 0 vs general T != 0
    sub_T0 = {a22: -(a00 + a11)}
    return {
        "gram_residual_V_T_eta_V_minus_J_minus_I": str(gram_residual),
        "link_to_cartesian_tr_residual": str(tr_link),
        "link_to_cartesian_frob_residual": str(frob_link),
        "P_GR": str(sp.factor(target_GR)),
        "P_chi_det_T0": str(sp.factor(P_chi_det.subs(sub_T0))),
        "P_chi_maxwell_T0": str(sp.factor(P_chi_maxwell.subs(sub_T0))),
        "P_chi_grav4_T0": str(sp.factor(P_chi_grav4.subs(sub_T0))),
        "P_pair_raw_general": str(sp.factor(P_pair_raw)),
        "P_pair_raw_T0": str(sp.factor(P_pair_raw.subs(sub_T0))),
        "P_pair_PF_lorenz_general": str(sp.factor(P_pair_pf_lorenz)),
        "P_pair_TT_general": str(sp.factor(P_pair_tt)),
        "res_pair_PF_minus_GR_general": str(sp.simplify(P_pair_pf_lorenz - target_GR)),
        "res_pair_TT_minus_GR_general": str(sp.simplify(P_pair_tt - target_GR)),
        "res_pair_PF_minus_TT_general": str(sp.simplify(P_pair_pf_lorenz - P_pair_tt)),
    }


def build_bcc(L: int):
    half = L // 2
    idx = np.arange(L, dtype=np.float64)
    ii, jj, kk = np.meshgrid(idx, idx, idx, indexing="ij")
    X0, Y0, Z0 = ii - half, jj - half, kk - half
    X1, Y1, Z1 = X0 + 0.5, Y0 + 0.5, Z0 + 0.5
    X = np.stack([X0, X1], axis=0)
    Y = np.stack([Y0, Y1], axis=0)
    Z = np.stack([Z0, Z1], axis=0)
    R = np.sqrt(X * X + Y * Y + Z * Z)
    return X, Y, Z, R


def bcc_laplacian_batch(F: np.ndarray, lap: np.ndarray, buf0: np.ndarray, buf1: np.ndarray, L: int):
    F0 = F[:, 0]
    F1 = F[:, 1]
    buf0.fill(0.0)
    buf1.fill(0.0)
    for bx in (0, 1):
        sx_m = slice(1 - bx, L - 1 - bx)
        sx_p = slice(1 + bx, L - 1 + bx)
        for by in (0, 1):
            sy_m = slice(1 - by, L - 1 - by)
            sy_p = slice(1 + by, L - 1 + by)
            for bz in (0, 1):
                sz_m = slice(1 - bz, L - 1 - bz)
                sz_p = slice(1 + bz, L - 1 + bz)
                buf0 += F1[:, sx_m, sy_m, sz_m]
                buf1 += F0[:, sx_p, sy_p, sz_p]
    lap[:, 0, 1:-1, 1:-1, 1:-1] = buf0 - 8.0 * F0[:, 1:-1, 1:-1, 1:-1]
    lap[:, 1, 1:-1, 1:-1, 1:-1] = buf1 - 8.0 * F1[:, 1:-1, 1:-1, 1:-1]


def fibonacci_sphere(n_pts: int):
    i = np.arange(n_pts, dtype=np.float64) + 0.5
    phi = 2.0 * math.pi * i / ((1.0 + math.sqrt(5.0)) / 2.0)
    z = 1.0 - 2.0 * i / n_pts
    r_xy = np.sqrt(np.maximum(0.0, 1.0 - z * z))
    return np.stack([r_xy * np.cos(phi), r_xy * np.sin(phi), z], axis=1)


def trilinear_batch_sub0(F0_batch: np.ndarray, pts: np.ndarray, L: int) -> np.ndarray:
    half = L // 2
    gx = pts[:, 0] + half
    gy = pts[:, 1] + half
    gz = pts[:, 2] + half
    i0 = np.floor(gx).astype(np.int64) % L
    j0 = np.floor(gy).astype(np.int64) % L
    k0 = np.floor(gz).astype(np.int64) % L
    fx = gx - np.floor(gx)
    fy = gy - np.floor(gy)
    fz = gz - np.floor(gz)
    i1 = (i0 + 1) % L
    j1 = (j0 + 1) % L
    k1 = (k0 + 1) % L
    val = np.zeros((F0_batch.shape[0], len(pts)), dtype=np.float64)
    for a, wx in ((i0, 1.0 - fx), (i1, fx)):
        for b, wy in ((j0, 1.0 - fy), (j1, fy)):
            for c, wz in ((k0, 1.0 - fz), (k1, fz)):
                val += (wx * wy * wz)[None, :] * F0_batch[:, a, b, c]
    return val


def grad_radial_batch_sub0(F0_batch: np.ndarray, dirs: np.ndarray, r_det: float, L: int, eps: float = 0.25) -> np.ndarray:
    p_plus = (r_det + eps) * dirs
    p_minus = (r_det - eps) * dirs
    return (trilinear_batch_sub0(F0_batch, p_plus, L) - trilinear_batch_sub0(F0_batch, p_minus, L)) / (2.0 * eps)


def build_sommerfeld_stencil(X, Y, Z, R, r_bc_min: float, cube_lim: float, dt: float, L: int):
    mask = (R >= r_bc_min) & (np.abs(X) <= cube_lim) & (np.abs(Y) <= cube_lim) & (np.abs(Z) <= cube_lim)
    sub_idx, ix, iy, iz = np.where(mask)
    rx, ry, rz = X[mask], Y[mask], Z[mask]
    rr = R[mask]
    scale = (rr - dt) / rr
    half = L // 2
    gx = rx * scale + half
    gy = ry * scale + half
    gz = rz * scale + half
    i0 = np.floor(gx).astype(np.int64)
    j0 = np.floor(gy).astype(np.int64)
    k0 = np.floor(gz).astype(np.int64)
    fx = gx - i0
    fy = gy - j0
    fz = gz - k0
    return {
        "sub": sub_idx, "ix": ix, "iy": iy, "iz": iz,
        "scale": scale, "i0": i0, "j0": j0, "k0": k0,
        "fx": fx, "fy": fy, "fz": fz,
        "dead_mask": ~mask & (R >= r_bc_min),
    }


def apply_sommerfeld(F_next: np.ndarray, F_curr: np.ndarray, st: dict):
    F0 = F_curr[:, 0]
    i0, j0, k0 = st["i0"], st["j0"], st["k0"]
    fx, fy, fz = st["fx"], st["fy"], st["fz"]
    val = np.zeros((F_next.shape[0], len(i0)), dtype=np.float64)
    for a, wx in ((i0, 1.0 - fx), (i0 + 1, fx)):
        for b, wy in ((j0, 1.0 - fy), (j0 + 1, fy)):
            for c, wz in ((k0, 1.0 - fz), (k0 + 1, fz)):
                val += (wx * wy * wz)[None, :] * F0[:, a, b, c]
    val *= st["scale"][None, :]
    F_next[:, st["sub"], st["ix"], st["iy"], st["iz"]] = val


def bcc_6comp_test(L=40, r_det=10.5, sigma=0.55, dt=0.25, n_orb=5.0, omegas=(0.12, 0.16, 0.22)):
    """
    Evolve all 6 nonzero components of conserved Box Psi_{mu nu} = -4 pi T_{mu nu}
    for planar circular orbit in z=0:
      0: Psi_{00} (scalar count)
      1: Psi_{0x} (flow x)
      2: Psi_{0y} (flow y)
      3: Psi_{xx} (tensor xx)
      4: Psi_{xy} (tensor xy)
      5: Psi_{yy} (tensor yy)
    Compare exact flux channels:
      - Scalar (00)^2 -> ~ 1/6 P_GR
      - One chi transverse spin-1 Maxwell |dA_perp|^2 -> ~ 1/4 P_GR
      - Pair raw Frobenius 2 Tr(eta dPsi eta dPsi) = 2(00)^2 - 4|0i|^2 + 2(ij)^2 -> ~ 7/6 P_GR
      - Pair trace-reversed PF 2 Tr(eta dPsi eta dPsi) - (Tr(eta dPsi))^2 -> ~ 1.00 P_GR
    """
    X, Y, Z, R = build_bcc(L)
    r_bc_min = 0.5 * L - 3.2
    cube_lim = 0.5 * L - 2.0
    som_st = build_sommerfeld_stencil(X, Y, Z, R, r_bc_min, cube_lim, dt, L)
    outer_mask = som_st["dead_mask"]
    dirs = fibonacci_sphere(160)
    det_pts = r_det * dirs

    M1, M2, r0 = 0.5, 0.5, 1.0
    sep = 2.0 * r0
    mu = M1 * M2 / (M1 + M2)
    half = L // 2
    core_r = 8
    sl = slice(half - core_r, half + core_r + 1)
    Xc, Yc, Zc = X[:, sl, sl, sl], Y[:, sl, sl, sl], Z[:, sl, sl, sl]

    g0c = np.exp(-0.5 * (Xc * Xc + Yc * Yc + Zc * Zc) / (sigma * sigma))
    g0c *= 2.0 / np.sum(g0c)

    def gauss_core(x0, y0, z0):
        g = np.exp(-0.5 * ((Xc - x0) ** 2 + (Yc - y0) ** 2 + (Zc - z0) ** 2) / (sigma * sigma))
        g *= 2.0 / np.sum(g)
        return g

    n_rod = 17
    s_nodes = np.linspace(-r0, r0, n_rod)
    ds = (2.0 * r0) / (n_rod - 1)
    rod_w = np.full(n_rod, ds)
    rod_w[0] *= 0.5
    rod_w[-1] *= 0.5

    K = 6
    F_curr = np.zeros((K, 2, L, L, L), dtype=np.float64)
    F_prev = np.zeros((K, 2, L, L, L), dtype=np.float64)
    F_next = np.zeros((K, 2, L, L, L), dtype=np.float64)
    lap = np.zeros((K, 2, L, L, L), dtype=np.float64)
    buf0 = np.zeros((K, L - 2, L - 2, L - 2), dtype=np.float64)
    buf1 = np.zeros((K, L - 2, L - 2, L - 2), dtype=np.float64)

    nx, ny = dirs[:, 0], dirs[:, 1]
    dt2 = dt * dt
    dt2_src = dt2 * 4.0 * math.pi

    rows = []
    for om in omegas:
        T_orb = 2.0 * math.pi / om
        n_steps = int(round(n_orb * T_orb / dt))
        n_meas = int(round(T_orb / dt))
        ramp_steps = max(40, int(round(0.75 * T_orb / dt)))
        F_curr.fill(0.0); F_prev.fill(0.0); F_next.fill(0.0); lap.fill(0.0)

        p_00, p_flow, p_tens, p_maxw, p_raw, p_pf = [], [], [], [], [], []
        F_c = M1 * om * om * r0

        for step in range(n_steps):
            t = step * dt
            ramp = min(1.0, (step + 1) / ramp_steps)
            ang = om * t
            ca, sa = math.cos(ang), math.sin(ang)
            vx, vy = -om * sa * r0, om * ca * r0

            gp = gauss_core(r0 * ca, r0 * sa, 0.0)
            gm = gauss_core(-r0 * ca, -r0 * sa, 0.0)
            g_kin = M1 * gp + M2 * gm
            g_rod = np.zeros_like(Xc)
            for sv, wv in zip(s_nodes, rod_w):
                g_rod += wv * gauss_core(sv * ca, sv * sa, 0.0)

            bcc_laplacian_batch(F_curr, lap, buf0, buf1, L)
            F_next[:] = 2.0 * F_curr - F_prev + dt2 * lap

            Ts = ramp * dt2_src
            # Note T^{00} monopole subtracted; T^{0i} = M1 v1 g1 + M2 v2 g2 = (M1 gp - M2 gm) * v!
            g_flow = M1 * gp - M2 * gm
            F_next[0, :, sl, sl, sl] += Ts * (g_kin - (M1 + M2) * g0c)
            F_next[1, :, sl, sl, sl] += Ts * (g_flow * vx)
            F_next[2, :, sl, sl, sl] += Ts * (g_flow * vy)
            F_next[3, :, sl, sl, sl] += Ts * (g_kin * vx * vx - F_c * g_rod * ca * ca)
            F_next[4, :, sl, sl, sl] += Ts * (g_kin * vx * vy - F_c * g_rod * ca * sa)
            F_next[5, :, sl, sl, sl] += Ts * (g_kin * vy * vy - F_c * g_rod * sa * sa)

            apply_sommerfeld(F_next, F_curr, som_st)
            F_next[:, outer_mask] = 0.0

            if step >= n_steps - n_meas:
                F_dt = (F_next[:, 0] - F_prev[:, 0]) / (2.0 * dt)
                dtv = trilinear_batch_sub0(F_dt, det_pts, L)
                drv = grad_radial_batch_sub0(F_curr[:, 0], dirs, r_det, L)

                # Channel fluxes (r^2 * mean(-dt * dr)):
                fl_00 = (r_det ** 2) * float(np.mean(-dtv[0] * drv[0]))
                fl_flow = (r_det ** 2) * float(np.mean(-(dtv[1] * drv[1] + dtv[2] * drv[2])))
                fl_tens = (r_det ** 2) * float(np.mean(-(dtv[3] * drv[3] + 2.0 * dtv[4] * drv[4] + dtv[5] * drv[5])))
                # Transverse Maxwell (dA_perp): dA - n (n.dA)
                ndt = nx * dtv[1] + ny * dtv[2]
                ndr = nx * drv[1] + ny * drv[2]
                fl_maxw = (r_det ** 2) * float(np.mean(-((dtv[1] - nx * ndt) * (drv[1] - nx * ndr) + (dtv[2] - ny * ndt) * (drv[2] - ny * ndr) + (0.0))))
                # Wait: z-component of A_perp is -nz * (n.dA)! Include all 3 spatial components:
                # sum(dt_A * dr_A) - ndt * ndr!
                fl_maxw = fl_flow - (r_det ** 2) * float(np.mean(-ndt * ndr))

                # Trace term: Tr(eta Psi) = Psi_00 - (Psi_xx + Psi_yy)
                tr_dt = dtv[0] - (dtv[3] + dtv[5])
                tr_dr = drv[0] - (drv[3] + drv[5])
                fl_tr = (r_det ** 2) * float(np.mean(-tr_dt * tr_dr))

                fl_raw = 2.0 * fl_00 - 4.0 * fl_flow + 2.0 * fl_tens
                fl_pf = fl_raw - fl_tr

                p_00.append(fl_00)
                p_flow.append(fl_flow)
                p_tens.append(fl_tens)
                p_maxw.append(fl_maxw)
                p_raw.append(fl_raw)
                p_pf.append(fl_pf)

            F_prev, F_curr, F_next = F_curr, F_next, F_prev

        P_gr = (32.0 / 5.0) * (mu ** 2) * (sep ** 4) * (om ** 6)
        rows.append({
            "omega": om,
            "P_GR": P_gr,
            "ratio_scalar_00": float(np.mean(p_00)) / P_gr,
            "ratio_flow_raw": float(np.mean(p_flow)) / P_gr,
            "ratio_tens_raw": float(np.mean(p_tens)) / P_gr,
            "ratio_chi_maxwell": float(np.mean(p_maxw)) / P_gr,
            "ratio_pair_raw_2Tr": float(np.mean(p_raw)) / P_gr,
            "ratio_pair_PF": float(np.mean(p_pf)) / P_gr,
        })
        print(f"  [BCC6] om={om:.2f} 00={rows[-1]['ratio_scalar_00']:.3f} flow={rows[-1]['ratio_flow_raw']:.3f} "
              f"maxw={rows[-1]['ratio_chi_maxwell']:.3f} raw2Tr={rows[-1]['ratio_pair_raw_2Tr']:.3f} PF={rows[-1]['ratio_pair_PF']:.3f}", flush=True)
    return rows


def main():
    t0 = time.time()
    sym = sympy_chi_and_pair()
    bcc_rows = bcc_6comp_test()

    lines = [
        "J1 Extended: One chi (4 numbers) vs Pair of chi (10 numbers = 4x4 link table)",
        "=" * 86,
        "1) Exact SymPy identities (4 null links G = J - I <-> Minkowski eta = diag(1,-1,-1,-1)):",
        f"   V^T eta V - (J - I)         = {sym['gram_residual_V_T_eta_V_minus_J_minus_I']}",
        f"   Tr(G^-1 h) - Tr(eta Psi)    = {sym['link_to_cartesian_tr_residual']}",
        f"   Tr(G^-1 h G^-1 h) - Tr(...) = {sym['link_to_cartesian_frob_residual']}",
        "",
        "2) Exact BCC O_h averages over symmetric A (arbitrary trace T; GR exact = 1/5 (AA - T^2/3)):",
        f"   Target P_GR                 = {sym['P_GR']}",
        "   -- Candidate 1: One chi at a place (A_0, A_vec) --",
        f"   chi Minkowski det (T=0)     = {sym['P_chi_det_T0']}   (WRONG SIGN: -1/4 P_GR)",
        f"   chi Maxwell perp  (T=0)     = {sym['P_chi_maxwell_T0']}   (spin-1 vector only: +1/4 P_GR, ZERO TT)",
        f"   chi with w=-4     (T=0)     = {sym['P_chi_grav4_T0']}   (-3/2 P_GR)",
        "   -- Candidate 2: Pair of chi at a place (symmetric 4x4 table Psi_{mu nu}, 10 entries) --",
        f"   Raw Frobenius 2 Tr(eta dPsi eta dPsi) [automatic -4 on (0,i)!]:",
        f"     General T                 = {sym['P_pair_raw_general']}",
        f"     T = 0 circular            = {sym['P_pair_raw_T0']}   (7/6 P_GR: (0,0) gets +2 instead of +1!)",
        f"   Trace-reversed PF: 2 Tr(eta dPsi eta dPsi) - (Tr(eta dPsi))^2:",
        f"     General T                 = {sym['P_pair_PF_lorenz_general']}",
        f"     Diff from exact GR (T!=0) = {sym['res_pair_PF_minus_GR_general']}",
        f"     Diff from TT proj  (T!=0) = {sym['res_pair_PF_minus_TT_general']}",
        "",
        "3) 3D BCC 6-component numeric check (L=40 Sommerfeld, r_det=10.5, sigma=0.55):",
        "   omega   scalar(1/6)  flow_raw(1/12?->5/12)  chi_Maxw(1/4)  pair_raw(7/6)  pair_PF(1.00)",
    ]
    for r in bcc_rows:
        lines.append(
            f"   {r['omega']:5.2f}     {r['ratio_scalar_00']:6.4f}          {r['ratio_flow_raw']:6.4f}             "
            f"{r['ratio_chi_maxwell']:6.4f}        {r['ratio_pair_raw_2Tr']:6.4f}        {r['ratio_pair_PF']:6.4f}"
        )
    lines.append(f"\nRuntime: {time.time() - t0:.1f} s")

    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "chi_pair_out.txt").write_text(out_txt)
    (OUT_DIR / "chi_pair_results.json").write_text(json.dumps({"sympy": sym, "bcc_rows": bcc_rows}, indent=2))
    print(out_txt)


if __name__ == "__main__":
    main()
