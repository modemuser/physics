"""A3 LeakAllKinds: steady-count leak across all 70 kinds and rules."""
import json
import math
from itertools import combinations
from pathlib import Path
import numpy as np
import scipy.sparse as sp_sparse
import scipy.sparse.linalg as spla
import sympy as sp
from scipy import integrate, special

# ==============================================================================
# 0. Exact combinatorics of the 70 kinds and link incidences
# ==============================================================================
kinds = list(combinations(range(1, 9), 4))
ours = (1, 2, 3, 4)
link_incidence = {i: sum(1 for S in kinds if i in S) for i in range(1, 9)}
assert all(v == 35 for v in link_incidence.values())
link5_bridges_by_k = {
    k: [S for S in kinds if 5 in S and len(set(S) & set(ours)) == k]
    for k in [3, 2, 1, 0]
}
assert [len(link5_bridges_by_k[k]) for k in [3, 2, 1, 0]] == [4, 18, 12, 1]


def bcc_heat_kernel(a_par, t):
    """
    Exact (1/(2pi)^3) int d^3k exp(i k.x - t L_S0(k)) where L_S0 = sum_{i=0}^3 2(1 - cos k_i).
    Note |x|^2 = sum a_i^2 - (sum a_i)^2 / 4.
    For t <= 120, uses exact Bessel sum (with dynamic dr range); for t > 120, uses 2-term asymptotic
    0.5 * (4*pi*t)^(-3/2) * exp(-|x|^2/(4t)) * (1 + 9/(64*t)) (relative error < 1e-6 at t=120).
    """
    if t <= 0.0:
        return 1.0 if all(a == 0 for a in a_par) else 0.0
    if t > 120.0:
        r2 = sum(c * c for c in a_par) - (sum(a_par) ** 2) / 4.0
        return 0.5 * ((4.0 * math.pi * t) ** -1.5) * math.exp(-r2 / (4.0 * t)) * (1.0 + 9.0 / (64.0 * t))
    x = 2.0 * t
    s = 0.0
    r0 = -int(round(sum(a_par) / 4.0))
    rmax = max(35, int(8.0 * math.sqrt(max(x, 1.0))) + 10)
    # r0 term
    p0 = 1.0
    for ai in a_par:
        p0 *= special.ive(abs(ai + r0), x)
    s += p0
    for dr in range(1, rmax):
        pp = 1.0
        pm = 1.0
        for ai in a_par:
            pp *= special.ive(abs(ai + r0 + dr), x)
            pm *= special.ive(abs(ai + r0 - dr), x)
        s += pp + pm
        if pp + pm < 1e-16 * max(s, 1e-300):
            break
    return s


# ==============================================================================
# 1. Rule R0: All 70 kinds active everywhere (isotropic 8-link E16 net)
# ==============================================================================
def eval_R0_isotropic_e16(G3_0_ref):
    C7_deg_sym = 3 * sp.sqrt(2) / (4 * sp.pi**3)
    C7_union_sym = 3 * sp.sqrt(2) / (8 * sp.pi**3)
    C7_fs_sym = 3 * sp.sqrt(2) / (280 * sp.pi**3)

    def integrand_d7(t):
        x = t / 8.0
        s = special.ive(0, x) ** 8
        rmax = max(25, int(8.0 * math.sqrt(max(x, 1.0))) + 10)
        for r in range(1, rmax):
            term = special.ive(r, x) ** 8
            s += 2.0 * term
            if term < 1e-17 * max(s, 1e-300):
                break
        return s

    G7_0_trunc, _ = integrate.quad(integrand_d7, 0.0, 400.0, epsabs=1e-13, epsrel=1e-11)
    # Exact asymptotic tail int_{400}^inf (4/(pi*t))^(7/2)/sqrt(8) dt:
    G7_0_tail = ((4.0 / math.pi) ** 3.5 / math.sqrt(8.0)) / (2.5 * (400.0 ** 2.5))
    G7_0 = G7_0_trunc + G7_0_tail

    return {
        "G3_0_watson_check": G3_0_ref,
        "G7_0_degree_norm_16delta": G7_0,
        "G7_0_tail_t_gt_400": G7_0_tail,
        "degree_normalized_16delta": {
            "u_0": G7_0,
            "stayed_fraction_vs_G3_0": G7_0 / G3_0_ref,
            "C7_exact": str(C7_deg_sym),
            "C7_numeric": float(sp.N(C7_deg_sym, 20)),
        },
        "union_8delta": {
            "u_0": G7_0 / 2.0,
            "stayed_fraction_vs_G3_0": (G7_0 / 2.0) / G3_0_ref,
            "C7_exact": str(C7_union_sym),
            "C7_numeric": float(sp.N(C7_union_sym, 20)),
        },
        "flux_share_8delta_35kinds": {
            "u_0": G7_0 / 70.0,
            "stayed_fraction_vs_G3_0": (G7_0 / 70.0) / G3_0_ref,
            "C7_exact": str(C7_fs_sym),
            "C7_numeric": float(sp.N(C7_fs_sym, 20)),
        },
        "exponent_r": -5,
        "exponent_n": -5,
        "notes": "In 7D static space, potential falls as 1/r^5 (force 1/r^6), and across n as 1/n^5. Fixed 8*delta normalization scales union by 1/2 and flux_share (35 copies per link) by 1/70 relative to (I - P_8)u = delta (16*delta).",
    }


def G_BCC_3D_fourier(k1, k2, k3):
    return 2.0 * (
        (1.0 - np.cos(k1))
        + (1.0 - np.cos(k2))
        + (1.0 - np.cos(k3))
        + (1.0 - np.cos(k1 + k2 + k3))
    )


def make_3d_duffy(Nu=28):
    t, wt = np.polynomial.legendre.leggauss(Nu)
    k1d = np.pi * (t**3)
    w1d = 3.0 * np.pi * (t**2) * wt / (2.0 * np.pi)
    return k1d, w1d


# ==============================================================================
# 2. Rule R1a: 3D BCC stack S_0^(n) bridged by k=3 bridges (4 kinds)
#    Evaluated via exact 1D Bessel-Laplace integral (zero Fourier aliasing!)
# ==============================================================================
def eval_R1a_bcc_k3_stack():
    def G_4d_stack(a_par, n, alpha_eff, scale_S0):
        # Equation: scale_S0 * (L_S0 + 2*alpha_eff*(1 - cos k_n)) u = 8 * delta
        # Schwinger integral: (8 / scale_S0) * int_0^inf dt bcc_heat_kernel(a_par, t) * ive(|n|, 2*alpha_eff*t)
        r2 = sum(c * c for c in a_par) - (sum(a_par) ** 2) / 4.0
        panels = [0.0, 2.0, 20.0, 120.0, 1e3, 1e4, 1e5]
        tot = 0.0
        for a, b in zip(panels[:-1], panels[1:]):
            v, _ = integrate.quad(
                lambda t: bcc_heat_kernel(a_par, t) * special.ive(abs(n), 2.0 * alpha_eff * t),
                a, b, epsabs=1e-14, epsrel=1e-10, limit=80
            )
            tot += v
        # Asymptotic tail for t > 1e5:
        # bcc ~ 0.5 * (4*pi*t)^(-3/2), ive(n, 2*alpha*t) ~ (4*pi*alpha*t)^(-1/2)
        c_tail = 0.5 * ((4.0 * math.pi) ** -2.0) * (alpha_eff ** -0.5)
        tail = c_tail / 1e5
        return (8.0 / scale_S0) * (tot + tail)

    # Confined value (exact Bessel up to t=120 + 2-term asymptotic tail with 9/(64t)):
    G_conf_part, _ = integrate.quad(lambda t: 8.0 * bcc_heat_kernel((0, 0, 0, 0), t), 0.0, 120.0, epsabs=1e-13, epsrel=1e-11)
    u_conf_0 = G_conf_part + 8.0 * 0.5 * ((4.0 * math.pi) ** -1.5) * (2.0 / math.sqrt(120.0) + (9.0 / 64.0) * (2.0 / (3.0 * (120.0 ** 1.5))))

    results = {}
    for name, a_coup, scale_S0 in [("union", 1.0, 1.0), ("flux_share_additive", 4.0, 4.0), ("half_bridge", 0.5, 1.0)]:
        alpha = a_coup / scale_S0
        by_n = []
        for n in [0, 1, 2, 3, 4, 8, 12, 16, 24]:
            val = G_4d_stack((0, 0, 0, 0), n, alpha, scale_S0)
            by_n.append({
                "n": n,
                "u": val,
                "u_over_u_conf_0": val / u_conf_0,
                "n2_u": (n**2) * val if n > 0 else 0.0,
                "n3_u": (n**3) * val if n > 0 else 0.0,
            })

        # Along x = (m, 0, 0) => a_par = (m, m, 0, 0) since s0+s1 = (1,0,0), r = m
        in_copy0 = []
        for m in [1, 2, 4, 8, 16, 24]:
            val = G_4d_stack((m, m, 0, 0), 0, alpha, scale_S0)
            in_copy0.append({
                "r": m,
                "u": val,
                "r_u": m * val,
                "r2_u": (m**2) * val,
                "u_conf_lead": 1.0 / (math.pi * m),
            })

        in_copy1 = []
        for m in [0, 1, 2, 4, 8, 16, 24]:
            val = G_4d_stack((m, m, 0, 0), 1, alpha, scale_S0)
            in_copy1.append({
                "r": m,
                "u": val,
                "r2_u": (m**2) * val,
            })

        results[name] = {
            "alpha_eff": alpha,
            "stayed_fraction_at_origin": by_n[0]["u_over_u_conf_0"],
            "by_n": by_n,
            "in_copy0": in_copy0,
            "in_copy1": in_copy1,
        }
    return {"u_conf_0": u_conf_0, "variants": results}


# ==============================================================================
# 3. Rule R1b: Two-sided infinite 3D BCC stack with k=2 bridges ONLY (Bloch FT in k_n)
# ==============================================================================
def eval_R1b_sparse_k2_bridges(L=22, N_kn=36):
    """
    Two-sided (n in Z) k=2 bridged stack via:
    (1) Exact L = infty 2D Fourier + Schur complement for 1_bridge_B1 (Nu=160);
    (2) Larger L=22 sparse Jacobi-preconditioned CG Bloch solves using uniform N_kn=36
        midpoint rule on [0, pi] (zero Fourier aliasing out to n=35), separating
        uniform bridge_mult=1 from weighted bridge_mult=3 under union and flux_share.
    """
    # Exact L = infty 2D Fourier + Schur complement for 1_bridge_B1 (y2 == y3):
    Nu_inf = 160
    t_inf, w_inf = np.polynomial.legendre.leggauss(Nu_inf)
    kp = np.pi * (t_inf ** 3)
    wp = 3.0 * np.pi * (t_inf ** 2) * w_inf / (2.0 * np.pi)
    KU, KV = np.meshgrid(kp, kp, indexing="ij")
    W2 = np.outer(wp, wp)
    M_par = 2.0 * (1.0 - np.cos(KU)) + 2.0 * (1.0 - np.cos(KU + KV))
    a_inf = M_par + 4.0
    b_inf = 4.0 * np.cos(0.5 * KV)
    sq_inf = np.sqrt(np.maximum(a_inf**2 - b_inf**2, 1e-300))
    G0_inf = 1.0 / sq_inf
    rat_inf = b_inf / (a_inf + sq_inf)
    A_kn = 1.0 + 4.0 * G0_inf
    B_kn = 4.0 * G0_inf * np.cos(0.5 * KV)
    sq_kn = np.sqrt(np.maximum(A_kn**2 - B_kn**2, 1e-300))
    lam_kn = B_kn / (A_kn + sq_kn)
    Gs = np.array([[0.75, -0.25, -0.25], [-0.25, 0.75, -0.25], [-0.25, -0.25, 0.75]])

    b1_inf_by_n = []
    for n in [0, 1, 2, 4, 8, 16, 32]:
        un = 8.0 * float(np.sum(W2 * G0_inf * (lam_kn**n / sq_kn) * np.cos(0.5 * KV * n)))
        b1_inf_by_n.append({"n": n, "u": un, "n3_u": (n**3) * un if n > 0 else 0.0})
    b1_inf_r = []
    for m in [1, 2, 4, 8, 16]:
        u_on = 8.0 * float(np.sum(W2 * (G0_inf / sq_kn) * np.cos(KU * m)))
        u_off = 8.0 * float(np.sum(W2 * (G0_inf / sq_kn) * (rat_inf**m) * np.cos(KU * m + KV * 2.5 * m)))
        u_perp = 8.0 * float(np.sum(W2 * (G0_inf / sq_kn) * (rat_inf**m) * np.cos(0.5 * KV * m)))
        r_on = float(m * np.sqrt(0.75))
        v_off = np.array([m, 2 * m, 3 * m], dtype=float)
        r_off = float(np.sqrt(v_off @ Gs @ v_off))
        b1_inf_r.append({
            "m": m,
            "on_plane_r": r_on, "on_plane_u": u_on, "on_r1p5_u": (r_on**1.5) * u_on,
            "off_plane_r": r_off, "off_plane_u": u_off, "off_r1p5_u": (r_off**1.5) * u_off,
            "perp_r": r_on, "perp_u": u_perp, "perp_r1p5_u": (r_on**1.5) * u_perp,
        })

    pts = [(y1, y2, y3)
           for y1 in range(-L, L + 1)
           for y2 in range(-L, L + 1)
           for y3 in range(-L, L + 1)]
    idx = {pt: i for i, pt in enumerate(pts)}
    N = len(pts)
    S0_steps = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1), (1, 1, 1), (-1, -1, -1)]
    plane_specs = {
        "01": (lambda y1, y2, y3: y2 == y3, (0, -1, -1), [(1, 0, 0), (-1, -1, -1)]),
        "02": (lambda y1, y2, y3: y1 == y3, (-1, 0, -1), [(0, 1, 0), (-1, -1, -1)]),
        "03": (lambda y1, y2, y3: y1 == y2, (-1, -1, 0), [(0, 0, 1), (-1, -1, -1)]),
        "12": (lambda y1, y2, y3: y3 == 0,  (1, 1, 0),   [(1, 0, 0), (0, 1, 0)]),
        "13": (lambda y1, y2, y3: y2 == 0,  (1, 0, 1),   [(1, 0, 0), (0, 0, 1)]),
        "23": (lambda y1, y2, y3: y1 == 0,  (0, 1, 1),   [(0, 1, 0), (0, 0, 1)]),
    }

    # Finite-L lattice is smooth C^infty in k_n, so uniform midpoint quadrature on [0, pi] gives
    # exponential convergence and zero aliasing up to n = N_kn - 1:
    kn_pts = np.pi * (np.arange(N_kn) + 0.5) / N_kn
    kn_wts = np.full(N_kn, 1.0 / N_kn)  # int_0^pi dk_n / pi

    rhs = np.zeros(N, dtype=complex)
    i0 = idx[(0, 0, 0)]
    rhs[i0] = 8.0
    ns_out = [0, 1, 2, 3, 4, 8, 12, 16]
    off_sites = [(m, 2 * m, 3 * m) for m in [1, 2, 4] if 3 * m <= L]
    on_sites = [(m, 0, 0) for m in [1, 2, 4, 8, 12] if m <= L]

    def solve_case(active_planes, bridge_mult=1, rule="union"):
        r0, c0, v0 = [], [], []
        rp, cp, vp = [], [], []
        for i, (y1, y2, y3) in enumerate(pts):
            diag = 0.0
            nbr0 = {}
            nbrp = {}
            for dy1, dy2, dy3 in S0_steps:
                diag += 1.0
                key = (y1 + dy1, y2 + dy2, y3 + dy3)
                if key in idx:
                    j = idx[key]
                    nbr0[j] = nbr0.get(j, 0.0) + 1.0

            n5_added = False
            for pname in active_planes:
                cond, shift_x, int_2 = plane_specs[pname]
                if not cond(y1, y2, y3):
                    continue
                if rule == "union":
                    if not n5_added:
                        diag += 2.0
                        nbrp[i] = nbrp.get(i, 0.0) + 1.0
                        n5_added = True
                else:
                    diag += 2.0 * bridge_mult
                    nbrp[i] = nbrp.get(i, 0.0) + float(bridge_mult)

                w_x = float(bridge_mult)
                diag += 2.0 * w_x
                key_p = (y1 + shift_x[0], y2 + shift_x[1], y3 + shift_x[2])
                if key_p in idx:
                    jp = idx[key_p]
                    nbrp[jp] = nbrp.get(jp, 0.0) + w_x

                if rule == "flux_share":
                    for dy1, dy2, dy3 in int_2:
                        for sgn in (1, -1):
                            diag += bridge_mult
                            key_i = (y1 + sgn * dy1, y2 + sgn * dy2, y3 + sgn * dy3)
                            if key_i in idx:
                                ji = idx[key_i]
                                nbr0[ji] = nbr0.get(ji, 0.0) + float(bridge_mult)

            r0.append(i); c0.append(i); v0.append(diag)
            for j, w in nbr0.items():
                r0.append(i); c0.append(j); v0.append(-w)
            for j, w in nbrp.items():
                rp.append(i); cp.append(j); vp.append(-w)

        A0 = sp_sparse.csr_matrix((v0, (r0, c0)), shape=(N, N), dtype=complex)
        Ap = sp_sparse.csr_matrix((vp, (rp, cp)), shape=(N, N), dtype=complex)
        M_jac = sp_sparse.diags(1.0 / A0.diagonal().real)
        sol_n = {n: np.zeros(N, dtype=float) for n in ns_out}
        for kn, wk in zip(kn_pts, kn_wts):
            phase_p = np.exp(1j * kn)
            phase_m = np.exp(-1j * kn)
            Ak = A0 + phase_p * Ap + phase_m * Ap.T
            uk, info = spla.cg(Ak, rhs, rtol=1e-10, M=M_jac)
            assert info == 0
            for n in ns_out:
                sol_n[n] += wk * np.real(uk * np.exp(-1j * kn * n))

        by_n = [{"n": n, "u": float(sol_n[n][i0]), "n3_u": (n**3) * float(sol_n[n][i0]) if n > 0 else 0.0} for n in ns_out]
        off_plane_0 = []
        for y1, y2, y3 in off_sites:
            v_arr = np.array([y1, y2, y3], dtype=float)
            r = float(np.sqrt(v_arr @ Gs @ v_arr))
            uval = float(sol_n[0][idx[(y1, y2, y3)]])
            off_plane_0.append({"site": [y1, y2, y3], "r": r, "u": uval, "r1p5_u": (r**1.5) * uval})
        on_plane_0 = []
        for y1, y2, y3 in on_sites:
            v_arr = np.array([y1, y2, y3], dtype=float)
            r = float(np.sqrt(v_arr @ Gs @ v_arr))
            uval = float(sol_n[0][idx[(y1, y2, y3)]])
            on_plane_0.append({"site": [y1, y2, y3], "r": r, "u": uval, "r1p5_u": (r**1.5) * uval})
        return {"by_n": by_n, "off_plane_0": off_plane_0, "on_plane_0": on_plane_0}

    return {
        "box_half_width_L": L,
        "two_sided_bloch_kn": True,
        "1_bridge_B1_exact_L_inf": {"by_n": b1_inf_by_n, "r_scaling": b1_inf_r},
        "confined_0_bridges": solve_case([], 1, "union"),
        "1_bridge_B1": solve_case(["01"], 1, "union"),
        "3_Fano_bridges_union": solve_case(["01", "02", "03"], 1, "union"),
        "6_planes_18_k2_union_uniform": solve_case(["01", "02", "03", "12", "13", "23"], 1, "union"),
        "6_planes_18_k2_union_mult3": solve_case(["01", "02", "03", "12", "13", "23"], 3, "union"),
        "6_planes_18_k2_flux_share": solve_case(["01", "02", "03", "12", "13", "23"], 3, "flux_share"),
    }


# ==============================================================================
# 4. Rule R1c: 4D spacetime stack S_0^(n) along n_5 with k=3 hyperplane bridge a_4=0
# ==============================================================================
def eval_R1c_4d_k3_stack():
    """
    On the single codim-1 hyperplane a_4 = 0, the k=3 bridge B_4 = {1,2,3,5} is a 4-link sub-stage
    sharing (a_1,a_2,a_3) with S_0 = {1,2,3,4} and stepping along n_5:
      L_eff(k_1,k_2,k_3,k_n) = inv_GS0 + A_B4_extra + 2*(1 - cos k_n),
    where A_B4_extra = 0 (union) or m3 (flux_share) and m3 = sum_{i=1}^3 2(1 - cos k_i).
    Exact k_n integral:
      (1/(2pi)) int_{-pi}^pi cos(k_n n) / (A + 2 - 2 cos k_n) dk_n = lam(A)^|n| / sqrt(A*(A+4)),
    where lam(A) = (2 + A - sqrt(A*(A+4))) / 2.
    """
    # Use higher k=0 resolution (t^5 Duffy) so n=32 line decay stays completely converged
    t_56, wt_56 = np.polynomial.legendre.leggauss(56)
    k1d = np.pi * (t_56 ** 5)
    w1d = 5.0 * np.pi * (t_56 ** 4) * wt_56 / (2.0 * np.pi)
    K1, K2, K3 = np.meshgrid(k1d, k1d, k1d, indexing="ij")
    W3 = np.einsum("i,j,k->ijk", w1d, w1d, w1d)
    m3 = 4.0 * (np.sin(0.5 * K1)**2 + np.sin(0.5 * K2)**2 + np.sin(0.5 * K3)**2)
    inv_GS0 = np.sqrt(np.maximum(m3 * (m3 + 4.0), 1e-300))
    L_BCC = G_BCC_3D_fourier(K1, K2, K3)

    u4_conf_0 = float(np.sum(W3 * 8.0 / inv_GS0))
    u_line_conf_0 = float(np.sum(W3 * 8.0 / L_BCC))

    ns = [0, 1, 2, 4, 8, 16, 32]
    out = {"u4_point_conf_0": u4_conf_0, "u_line_conf_0": u_line_conf_0, "Nu": 56}
    for rule in ["union", "flux_share"]:
        A = inv_GS0 if rule == "union" else (inv_GS0 + m3)
        sq = np.sqrt(np.maximum(A * (A + 4.0), 1e-300))
        lam = 0.5 * (2.0 + A - sq)
        uk0_pt = 8.0 / sq
        uk0_ln = (8.0 * inv_GS0 / L_BCC) / sq

        pt_rows = []
        ln_rows = []
        for n in ns:
            fac = lam ** n
            u_pt = float(np.sum(W3 * uk0_pt * fac))
            u_ln = float(np.sum(W3 * uk0_ln * fac))
            pt_rows.append({"n": n, "u": u_pt, "n5_u": (n**5) * u_pt if n > 0 else 0.0})
            ln_rows.append({"n": n, "u": u_ln, "n3_u": (n**3) * u_ln if n > 0 else 0.0})
        # Also evaluate in-copy static w0-line profile along (m, 0, 0) on the a4=0 hyperplane (r^{-3/2}!)
        ln_in_copy0 = []
        for m_x in [1, 2, 4, 8, 16]:
            u_mx = float(np.sum(W3 * uk0_ln * np.cos(K1 * m_x)))
            r_mx = float(m_x * math.sqrt(0.75))
            ln_in_copy0.append({"m": m_x, "r": r_mx, "u": u_mx, "m1p5_u": (m_x**1.5) * u_mx, "r1p5_u": (r_mx**1.5) * u_mx})
        out[rule] = {
            "point_stayed_frac": pt_rows[0]["u"] / u4_conf_0,
            "point_by_n": pt_rows,
            "line_stayed_frac": ln_rows[0]["u"] / u_line_conf_0,
            "line_by_n": ln_rows,
            "line_in_copy0_on_a4_0": ln_in_copy0,
            "exponent_n_point": -5,
            "exponent_n_line": -3,
            "exponent_r_line_on_a4_0": -1.5,
        }
    return out


# ==============================================================================
# 5. Rule R2: Uniform weak leak epsilon on outside links {n_5..n_8} everywhere
# ==============================================================================
def eval_R2_weak_leak():
    def perp_heat_kernel(n_perp, eps, t):
        if eps * t > 120.0:
            n2 = sum(c * c for c in n_perp)
            return ((4.0 * math.pi * eps * t) ** -2.0) * math.exp(-n2 / (4.0 * eps * t))
        x = 2.0 * eps * t
        p = 1.0
        for nj in n_perp:
            p *= special.ive(abs(nj), x)
        return p

    def G_R2(a_par, n_perp, eps, source_factor=8.0):
        panels = [0.0, 2.0, 20.0, 120.0, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9]
        total = 0.0
        for a, b in zip(panels[:-1], panels[1:]):
            val, _ = integrate.quad(
                lambda t: bcc_heat_kernel(a_par, t) * perp_heat_kernel(n_perp, eps, t),
                a, b, epsabs=1e-15, epsrel=1e-9, limit=60
            )
            total += val
        T0 = panels[-1]
        if eps == 0.0:
            tail = 0.5 * ((4.0 * math.pi) ** -1.5) * (2.0 / math.sqrt(T0))
        else:
            c_tail = 0.5 * ((4.0 * math.pi) ** -3.5) * (eps ** -2.0)
            tail = c_tail * (2.0 / 5.0) * (T0 ** -2.5)
        return source_factor * (total + tail)

    G_conf_0 = G_R2((0, 0, 0, 0), (0, 0, 0, 0), 0.0)
    G_conf_x10 = G_R2((10, 10, 0, 0), (0, 0, 0, 0), 0.0)

    eps_list = [1.0, 0.1, 0.01, 1e-3, 1e-4, 1e-6]
    eps_summary = {}
    for eps in eps_list:
        u0 = G_R2((0, 0, 0, 0), (0, 0, 0, 0), eps)
        by_n = []
        for n in [0, 1, 2, 4, 8, 16]:
            un = G_R2((0, 0, 0, 0), (n, 0, 0, 0), eps)
            by_n.append({"n": n, "u": un, "n5_u": (n**5) * un if n > 0 else 0.0})

        in_copy0 = []
        for m in [1, 2, 4, 10, 20, 50, 100]:
            u_m = G_R2((m, m, 0, 0), (0, 0, 0, 0), eps)
            u_conf_m = G_R2((m, m, 0, 0), (0, 0, 0, 0), 0.0)
            rel_loss = (u_conf_m - u_m) / u_conf_m
            in_copy0.append({
                "r": m,
                "u": u_m,
                "u_conf": u_conf_m,
                "rel_loss": rel_loss,
                "r_u": m * u_m,
                "r5_u": (m**5) * u_m,
            })

        in_copy1 = []
        r_vals = [0, 1, 2, 4, 8, 12, 20, 40, 80, 160]
        u_vals = [G_R2((r, r, 0, 0), (1, 0, 0, 0), eps) for r in r_vals]
        for idx_r, r in enumerate(r_vals):
            if idx_r == 0:
                dudr = (u_vals[1] - u_vals[0]) / (r_vals[1] - r_vals[0])
            elif idx_r == len(r_vals) - 1:
                dudr = (u_vals[-1] - u_vals[-2]) / (r_vals[-1] - r_vals[-2])
            else:
                dudr = (u_vals[idx_r + 1] - u_vals[idx_r - 1]) / (r_vals[idx_r + 1] - r_vals[idx_r - 1])
            in_copy1.append({
                "r": r,
                "u_gain": u_vals[idx_r],
                "vc2_approx": r * abs(dudr),
                "M_eff_approx": (r**2) * abs(dudr),
            })

        eps_summary[str(eps)] = {
            "r_star_est": 1.0 / math.sqrt(eps),
            "stayed_fraction_origin": u0 / G_conf_0,
            "by_n": by_n,
            "in_copy0": in_copy0,
            "in_copy1_profile": in_copy1,
        }

    # Exact conservation check on 1D stack BCC_3 x Z at eps = 0.1, x = (10, 0, 0)
    def G_BCCxZ(a_par, n5, eps=0.1):
        tot = 0.0
        for a, b in [(0.0, 2.0), (2.0, 20.0), (20.0, 120.0), (120.0, 600.0), (600.0, 1e4), (1e4, 1e7), (1e7, 1e10)]:
            v, _ = integrate.quad(
                lambda t: bcc_heat_kernel(a_par, t) * (special.ive(abs(n5), 2.0 * eps * t) if eps * t <= 300.0 else ((4.0 * math.pi * eps * t) ** -0.5) * math.exp(-(n5 * n5) / (4.0 * eps * t))),
                a, b, epsabs=1e-14, epsrel=1e-10, limit=80
            )
            tot += v
        return 8.0 * tot

    sum_n5_trunc = G_BCCxZ((10, 10, 0, 0), 0, 0.1) + 2.0 * sum(G_BCCxZ((10, 10, 0, 0), n, 0.1) for n in range(1, 300))
    # For 8 * delta: u_asymp(n) = (1/pi^2) sqrt(eps) / (eps r^2 + n^2), so 2 * sum_{n>=300} u ~ 2 * (sqrt(eps)/pi^2) / 299.5
    lorentz_tail = 2.0 * (math.sqrt(0.1) / (math.pi ** 2)) / 299.5
    sum_n5 = sum_n5_trunc + lorentz_tail
    return {
        "G_conf_0": G_conf_0,
        "G_conf_x10": G_conf_x10,
        "conservation_check_BCCxZ_r10_eps0.1": {
            "sum_n_lt_300": sum_n5_trunc,
            "lorentz_tail": lorentz_tail,
            "sum_over_n5": sum_n5,
            "G_conf_x10": G_conf_x10,
            "rel_diff": abs(sum_n5 - G_conf_x10) / G_conf_x10,
        },
        "by_epsilon": eps_summary,
    }


# ==============================================================================
# 6. Rule R3: Point-coupled 1D stack (copies coupled ONLY at origin x=0, weight kappa)
# ==============================================================================
def eval_R3_point_coupled_stack(G3_0):
    """
    If copies S_0^(n) (n in Z) only couple at isolated places (e.g. origin x=0) with conductance kappa:
      (8 / G3_0 + 2*kappa) u_n(0) - kappa (u_{n-1}(0) + u_{n+1}(0)) = 8 * delta_{n,0}
    Exact closed-form solution: u_n(0) = A * r_exp^|n|,
    and inside EVERY copy n: u_n(x) = u_n(0) * G_3(x) / G_3(0) ~ (u_n(0)/G3_0) * (1/(pi r))!
    """
    out = {}
    invG = 8.0 / G3_0
    for kappa in [1.0, 0.1, 1e-3]:
        b = 1.0 + invG / (2.0 * kappa)
        r_exp = b - math.sqrt(b**2 - 1.0)
        u0 = 8.0 / (2.0 * kappa * math.sqrt(b**2 - 1.0))
        out[str(kappa)] = {
            "stayed_fraction": u0 / G3_0,
            "rel_loss_everywhere": 1.0 - u0 / G3_0,
            "exp_decay_factor_per_n": r_exp,
            "by_n": [u0 * (r_exp ** n) for n in range(6)],
            "law_in_copy0": "exact 1/r with coefficient (u0/G3_0)/pi",
            "law_in_copy1": "exact 1/r (point source at crossing!) with coefficient (u1/G3_0)/pi",
        }
    return out


def main():
    print("Running R1a (3D BCC k=3 stack)...")
    r1a = eval_R1a_bcc_k3_stack()
    print("Running R0...")
    r0 = eval_R0_isotropic_e16(r1a["u_conf_0"])
    print("Running R1b (3D BCC k=2 sparse)...")
    r1b = eval_R1b_sparse_k2_bridges()
    print("Running R1c (4D spacetime k=3 stack)...")
    r1c = eval_R1c_4d_k3_stack()
    print("Running R2 (weak leak epsilon)...")
    r2 = eval_R2_weak_leak()
    print("Running R3 (point-coupled stack)...")
    r3 = eval_R3_point_coupled_stack(r1a["u_conf_0"])

    out = {
        "combinatorics": {
            "total_kinds": len(kinds),
            "link_incidence": link_incidence,
            "link5_bridges_by_k": {str(k): len(v) for k, v in link5_bridges_by_k.items()},
        },
        "R0_all_70_everywhere": r0,
        "R1a_3D_BCC_k3_stack": r1a,
        "R1b_3D_BCC_k2_sparse": r1b,
        "R1c_4D_k3_stack": r1c,
        "R2_weak_leak_epsilon": r2,
        "R3_point_coupled_stack": r3,
    }
    Path("sims/batch5/LeakAllKinds/results.json").write_text(json.dumps(out, indent=2))
    print("Done! Saved sims/batch5/LeakAllKinds/results.json")


if __name__ == "__main__":
    main()
