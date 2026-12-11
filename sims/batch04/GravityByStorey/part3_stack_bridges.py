#!/usr/bin/env python3
"""
Addition to J4 (GravityByStorey, Batch 4):
(i) Parallel copies S_1^(n) displaced along link 5 as a stack (CRY-831).
(ii) Exact Fano-plane enumeration of the 7 sub-stages of E_16 and bridges along links 5..8.
(iii) Steady-count leak across copies a_5 = n = 0, 1, 2, 3, ... for:
      - 3D BCC stack bridged along 2D Sigma^(n) (2-copy, N-copy, infinite stack)
      - 3D SC stack bridged along 1D spine Sigma^(n) (2-copy, infinite stack)
      - 4D spacetime stack bridged along 2D (1+1) Sigma^(n) (point source & static line source)
      - All 3 vertex-coupling rules + direct sparse check with all 3 bridges B_1, B_2, B_3.
Exploration; a lead.
"""
import itertools
import json
import math
import numpy as np
import scipy.sparse as sp_sparse
import scipy.sparse.linalg as spla
import sympy as sp

from part2_glued_substages import G2D_massive_vec


# ==============================================================================
# (i) & (ii) Exact Stack Structure and Fano Bridge Enumeration
# ==============================================================================
def verify_stack_and_bridges():
    """
    Verify (i) stack structure along link 5 in M_7 (E_16's complement)
    and (ii) Fano-plane bridge enumeration across all 7 quaternion sub-stages.
    """
    G_M7 = sp.eye(8) - sp.ones(8, 8)
    # Link 5 (index 4, corresponding to e_4 when links 0..7 are {1, e_1..e_7}):
    n5 = sp.Matrix([0, 0, 0, 0, 1, 0, 0, 0])
    n5_norm = int((n5.T * G_M7 * n5)[0])
    assert n5_norm == 0  # null link, analogous to delta in E_9

    # S_1 = {0, 1, 2, 3} -> {1, e_1, e_2, e_3}
    # Standard Fano lines on {1..7}:
    fano_lines = [
        (1, 2, 3),
        (1, 4, 5),
        (1, 6, 7),
        (2, 4, 6),
        (2, 5, 7),
        (3, 4, 7),
        (3, 5, 6),
    ]
    # Verify Steiner triple system S(2, 3, 7): every pair in {1..7} in exactly 1 line
    pair_counts = {}
    for a, b in itertools.combinations(range(1, 8), 2):
        hits = [L for L in fano_lines if a in L and b in L]
        assert len(hits) == 1
        pair_counts[(a, b)] = hits[0]

    substages = [[0] + list(L) for L in fano_lines]
    S1 = set(substages[0])  # {0, 1, 2, 3}

    classification = {}
    for fifth_link in (4, 5, 6, 7):
        bridges = []
        non_bridges = []
        for sub in substages[1:]:
            inter = sorted(S1 & set(sub))
            assert len(inter) == 2 and 0 in inter
            if fifth_link in sub:
                bridges.append({
                    "substage": sub,
                    "shared_1_plus_1_with_S1": inter,
                    "S1_axis_index": inter[1],
                    "extra_outside_link": [x for x in sub if x not in S1 and x != fifth_link][0],
                })
            else:
                non_bridges.append({
                    "substage": sub,
                    "shared_1_plus_1_with_S1": inter,
                })
        assert len(bridges) == 3 and len(non_bridges) == 3
        assert sorted(b["S1_axis_index"] for b in bridges) == [1, 2, 3]
        classification[f"link_{fifth_link}"] = {
            "bridges_n_to_n_plus_1": bridges,
            "non_bridges_a_fifth_eq_0": non_bridges,
        }

    # Check pairing of n_5 with S_1 vectors: <a_1 n_1 + ... + a_4 n_4, n_5> = -(a_1 + a_2 + a_3 + a_4) = -T_1
    res = {
        "n5_squared_norm": n5_norm,
        "S1": sorted(S1),
        "fano_substages": substages,
        "bridges_by_outside_link": classification,
    }
    print("Fano bridge enumeration verified: 3 bridges + 3 non-bridges for each outside link 4..7.")
    return res


# ==============================================================================
# Duffy 2D quadrature helper on [-pi, pi]^2 for BCC and 4D models
# ==============================================================================
def make_duffy_grid(Nu=80, Nt=80):
    nu, wu = np.polynomial.legendre.leggauss(Nu)
    nt, wt = np.polynomial.legendre.leggauss(Nt)
    u = 0.5 * (nu + 1.0)
    du = 0.5 * wu
    uu, tt = np.meshgrid(u, nt, indexing="ij")
    ww = np.outer(du, wt) * (uu**3)
    A_grid = np.pi * (uu**2)
    B_grid = A_grid * tt
    return A_grid, B_grid, ww


# ==============================================================================
# (iii-A) 3D BCC copies S_1^(n) bridged by 3D BCC B_1 along 2D Sigma^(n)
# ==============================================================================
def bcc_stack_2d_kernel(k0, k1, N_copies=None, rule="union", y0=0):
    """
    Solve at fixed (k0, k1) for u_Sigma[n] across copies S_1^(n):
      - N_copies is None: INFINITE stack (n in Z), exact closed-form k_n residue!
      - N_copies is int >= 2: finite stack n = 0, 1, ..., N_copies - 1, solved via exact tridiagonal matrix!
    Coupling rules at crossing vertices:
      - 'union': L_S1 + L_B1 - L_Sigma (each distinct link conductance 1; source 8*delta if y0!=0 else 12*delta or normalized 8*delta)
      - 'flux_share': L_S1 + L_B1 (equal sub-stage weight at crossing; shared links doubled)
      - 'half_bridge': L_S1 + 0.5 * (L_B1 - L_Sigma) (weaker bridge coupling kappa_B = 0.5)
    Returns u_Sigma(n) for n = 0, 1, 2, 3, ... (as array) and G_S1_00, xi_S1, phi_S1.
    """
    Am2 = 2.0 * (np.sin(0.5 * k0) ** 2 + np.sin(0.5 * k1) ** 2)
    A = 2.0 + Am2
    phi = 0.5 * (k0 + k1)
    R_s = 2.0 * np.cos(phi)
    R = np.abs(R_s)
    two_minus_R = np.where(R_s >= 0.0, 4.0 * (np.sin(0.5 * phi) ** 2), 2.0 - R)
    disc = np.sqrt(np.maximum((Am2 + two_minus_R) * (A + R), 1e-300))
    G_S1_00 = 1.0 / (2.0 * disc)
    small_R = R < 1e-13
    xi_S1 = np.where(small_R, 0.0, (A - disc) / np.where(small_R, 1.0, R_s))

    # Source amplitude into Schur RHS: 8.0 * G_S1(0, -y0) / G_S1(0, 0)
    rhs0 = 8.0 * (xi_S1 ** abs(y0)) * np.exp(+1j * y0 * phi)
    inv_G = 1.0 / G_S1_00  # = 2 * disc

    if N_copies is None:
        # Infinite stack: L_eff(k_n) = inv_G + L_B1(k0,k1,k_n) - [L_Sigma if union]
        # Note L_B1 = 2*(A - R_s cos(k_n + phi)), L_Sigma = 2*Am2.
        if rule == "union":
            # A_tilde = A - Am2 + 0.5 * inv_G = 2 + disc
            A_tilde = 2.0 + disc
            kappa = 1.0
        elif rule == "flux_share":
            # L_B1 not subtracting L_Sigma -> A_tilde = A + 0.5 * inv_G = 2 + Am2 + disc
            A_tilde = 2.0 + Am2 + disc
            kappa = 1.0
        elif rule == "half_bridge":
            # inv_G + 0.5*(L_B1 - L_Sigma) = 2*0.5 * (2 + 2*disc - R_s cos(k_n+phi))
            A_tilde = 2.0 + 2.0 * disc
            kappa = 0.5
        else:
            raise ValueError(rule)

        disc_tilde = np.sqrt(np.maximum(A_tilde**2 - R**2, 1e-300))
        xi_n = np.where(small_R, 0.0, (A_tilde - disc_tilde) / np.where(small_R, 1.0, R_s))
        u0 = rhs0 / (2.0 * kappa * disc_tilde)
        return u0, xi_n, phi, G_S1_00, xi_S1
    else:
        # Finite stack of N_copies (n = 0..N-1) inside B_1:
        # On B_1 restricted to n in {0..N-1} (Dirichlet/open outside 0..N-1? No! The bridge B_1 itself
        # only connects 0..N-1, or extends beyond 0..N-1? Wait: if B_1 is a full 3D BCC lattice that
        # only crosses S_1 at n=0..N-1, for N=2 we check BOTH (a) B_1 truncated to slabs 0..1 and
        # (b) B_1 infinite in n while S_1 copies exist only at n=0 and n=1!).
        # Let's build the exact N x N matrix for B_1 truncated vs infinite-B_1!
        # Wait: in B_1, hopping in n is:
        #   diagonal of L_B1 per n-slice: 2*A (or 2*A - 2*Am2 = 4 if union, minus off-diag coupling!)
        #   off-diagonal between n and n+1: -R_s * e^{-i phi}, between n and n-1: -R_s * e^{+i phi}!
        # Wait: verify! int dk_n/(2pi) e^{i k_n (n - m)} * 2*(A - R_s cos(k_n + phi))
        #   = 2*A delta_{n,m} - R_s e^{i phi} delta_{n, m-1} - R_s e^{-i phi} delta_{n, m+1}!
        # And if B_1 is truncated to n in [0, N-1] (no links beyond n=0 or n=N-1), the boundary slices
        # n=0 and n=N-1 have degree 4 in B_1-transverse instead of 6, wait: 2*A includes 2*2=4 transverse links!
        # Actually each n-slice in B_1 has 4 off-sigma links: 2 to n+1 and 2 to n-1!
        # So inside B_1 alone, removing links going to n=-1 or n=N reduces diagonal by 2 (at n=0 and n=N-1)!
        # Let's check: at n=0, B_1 has 4 links inside Sigma + 4 links going to n=1 (none to n=-1)!
        # Wait: for 2 copies n=0,1 glued by B_1 links between n=0 and n=1:
        # On n=0: L_S1 (diag 2*disc) + 4 links to n=1 (diag 4, off-diag -R_s e^{+i phi}? Wait:
        #   sum_{4 links to n=1} (u_0 - u_1) -> diag +4, off-diag -2*(1 + e^{-i(k0+k1)}) = -2*R_s*e^{-i phi/2}...
        #   Wait: let's check! The 2 forward links to n=+1 are s_4 = (0,0,1) and -s_5 = (1,1,1),
        #   and 2 backward links from n=+1 to n=0 are -s_4 = (0,0,-1) and s_5 = (-1,-1,-1)!
        #   So from n=0 to n=1 there are ONLY 2 links (+s_4 and -s_5)!!
        #   Wait: check the sign of s_4 + (-s_5):
        #     s_4 = (0,0,1), -s_5 = (1,1,1) -> Fourier factor from n=0 to n=1 is e^{0} + e^{i(k0+k1)} = 2 cos((k0+k1)/2) e^{i phi} = R_s e^{i phi}!
        #   Check: diagonal contribution of those 2 links is +2 (NOT +4!), off-diagonal is -R_s e^{i phi}!
        #   At an interior slice n, there are 2 links to n+1 AND 2 links to n-1 -> diagonal +4, matching 2*A - 2*Am2 = 4!!
        #   EXACT CHECK!!
        M = np.zeros((k0.size, N_copies, N_copies), dtype=np.complex128)
        for n in range(N_copies):
            diag_B = 0.0
            if n + 1 < N_copies:
                diag_B += 2.0
            if n - 1 >= 0:
                diag_B += 2.0
            if rule == "union":
                diag_total = inv_G + diag_B
            elif rule == "flux_share":
                diag_total = inv_G + diag_B + 2.0 * Am2
            elif rule == "half_bridge":
                diag_total = inv_G + 0.5 * diag_B
            else:
                raise ValueError(rule)
            M[:, n, n] = diag_total
            if n + 1 < N_copies:
                coup = -R_s * np.exp(1j * phi) * (0.5 if rule == "half_bridge" else 1.0)
                M[:, n, n + 1] = coup
                M[:, n + 1, n] = np.conj(coup)
        rhs_vec = np.zeros((k0.size, N_copies), dtype=np.complex128)
        rhs_vec[:, 0] = rhs0
        sol = np.linalg.solve(M, rhs_vec[..., None])[..., 0]
        return sol, G_S1_00, xi_S1, phi


def run_bcc_stack_study():
    A_grid, B_grid, ww = make_duffy_grid(Nu=96, Nt=96)
    k0_flat = A_grid.ravel()
    k1_flat = B_grid.ravel()

    # 1. Infinite stack: evaluate u(n; x0, x1, z) across n = 0, 1, 2, 3, 4, 6, 8, 12, 16
    inf_results = {}
    for rule in ("union", "flux_share", "half_bridge"):
        u0_T1, xin_T1, phi_T1, G0_T1, xis_T1 = bcc_stack_2d_kernel(A_grid.ravel(), B_grid.ravel(), N_copies=None, rule=rule, y0=0)
        u0_T3, xin_T3, phi_T3, G0_T3, xis_T3 = bcc_stack_2d_kernel(B_grid.ravel(), A_grid.ravel(), N_copies=None, rule=rule, y0=0)
        u0_T1 = u0_T1.reshape(A_grid.shape); xin_T1 = xin_T1.reshape(A_grid.shape); phi_T1 = phi_T1.reshape(A_grid.shape); xis_T1 = xis_T1.reshape(A_grid.shape)
        u0_T3 = u0_T3.reshape(A_grid.shape); xin_T3 = xin_T3.reshape(A_grid.shape); phi_T3 = phi_T3.reshape(A_grid.shape); xis_T3 = xis_T3.reshape(A_grid.shape)

        # (a) Falloff in n at copy-origin (x0=0, x1=0, z=0) and at z=2
        by_n = []
        for n in (0, 1, 2, 3, 4, 6, 8, 12, 16, 24):
            val_T1 = np.sum(ww * np.real(u0_T1 * (xin_T1 ** n) * np.exp(-1j * n * phi_T1)))
            val_T3 = np.sum(ww * np.real(u0_T3 * (xin_T3 ** n) * np.exp(-1j * n * phi_T3)))
            val = float(val_T1 + val_T3)
            by_n.append({"n": n, "u_origin": val, "n3_times_u": (n**3) * val if n > 0 else 0.0})

        # (b) Profile inside copy n = 1 (observer in copy 1) along Sigma (x, x, 0) and transverse (0, 0, z)
        in_copy_1 = []
        G_s2 = np.array([[0.75, -0.25, -0.25], [-0.25, 0.75, -0.25], [-0.25, -0.25, 0.75]])
        for (x0, x1, z) in [(0, 0, 0), (1, 1, 0), (2, 2, 0), (4, 4, 0), (8, 8, 0), (16, 16, 0), (24, 24, 0),
                            (0, 0, 2), (0, 0, 4), (0, 0, 8), (0, 0, 16), (0, 0, 24)]:
            v = np.array([x0, x1, z], dtype=float)
            r = float(np.sqrt(v @ G_s2 @ v))
            ph_T1 = np.exp(1j * (A_grid * x0 + B_grid * x1)) * (xin_T1 ** 1) * np.exp(-1j * phi_T1) * (xis_T1 ** abs(z)) * np.exp(-1j * z * phi_T1)
            ph_T3 = np.exp(1j * (B_grid * x0 + A_grid * x1)) * (xin_T3 ** 1) * np.exp(-1j * phi_T3) * (xis_T3 ** abs(z)) * np.exp(-1j * z * phi_T3)
            val = float(np.sum(ww * np.real(u0_T1 * ph_T1)) + np.sum(ww * np.real(u0_T3 * ph_T3)))
            in_copy_1.append({"site": [x0, x1, z], "r": r, "u": val, "r15_times_u": (r**1.5) * val if r > 0 else 0.0, "r_times_u": r * val})

        inf_results[rule] = {"by_n": by_n, "in_copy_1": in_copy_1}

    # 2. Finite N-copy stack (N = 2 and N = 4) for 'union' rule
    fin_results = {}
    for N_c in (2, 4):
        sol_T1, _, xis_T1, phi_T1 = bcc_stack_2d_kernel(A_grid.ravel(), B_grid.ravel(), N_copies=N_c, rule="union", y0=0)
        sol_T3, _, xis_T3, phi_T3 = bcc_stack_2d_kernel(B_grid.ravel(), A_grid.ravel(), N_copies=N_c, rule="union", y0=0)
        sol_T1 = sol_T1.reshape(A_grid.shape + (N_c,)); xis_T1 = xis_T1.reshape(A_grid.shape); phi_T1 = phi_T1.reshape(A_grid.shape)
        sol_T3 = sol_T3.reshape(A_grid.shape + (N_c,)); xis_T3 = xis_T3.reshape(A_grid.shape); phi_T3 = phi_T3.reshape(A_grid.shape)

        by_n = []
        for n in range(N_c):
            val = float(np.sum(ww * np.real(sol_T1[..., n])) + np.sum(ww * np.real(sol_T3[..., n])))
            by_n.append({"n": n, "u_origin": val})

        in_copy_1 = []
        G_s2 = np.array([[0.75, -0.25, -0.25], [-0.25, 0.75, -0.25], [-0.25, -0.25, 0.75]])
        for (x0, x1, z) in [(0, 0, 0), (2, 2, 0), (4, 4, 0), (8, 8, 0), (16, 16, 0), (24, 24, 0),
                            (0, 0, 4), (0, 0, 8), (0, 0, 16), (0, 0, 24)]:
            v = np.array([x0, x1, z], dtype=float)
            r = float(np.sqrt(v @ G_s2 @ v))
            ph_T1 = np.exp(1j * (A_grid * x0 + B_grid * x1)) * (xis_T1 ** abs(z)) * np.exp(-1j * z * phi_T1)
            ph_T3 = np.exp(1j * (B_grid * x0 + A_grid * x1)) * (xis_T3 ** abs(z)) * np.exp(-1j * z * phi_T3)
            val = float(np.sum(ww * np.real(sol_T1[..., 1] * ph_T1)) + np.sum(ww * np.real(sol_T3[..., 1] * ph_T3)))
            in_copy_1.append({"site": [x0, x1, z], "r": r, "u": val, "r_times_u": r * val})
        fin_results[f"N_{N_c}"] = {"by_n": by_n, "in_copy_1": in_copy_1}

    return {"infinite_stack": inf_results, "finite_stack": fin_results}


# ==============================================================================
# (iii-B) 4D spacetime stack S_1^(n) bridged by B_1 along 2D (1+1) Sigma^(n)
# ==============================================================================
def run_4d_stack_study():
    """
    4D copies S_1^(n) = Z^4 bridged along 2D Sigma^(n) = Z^2 by 4D bridge B_1 = Z^4:
      In Fourier space (k0, k1) on Sigma and k_n along link 5:
        1 / G_S1(k0, k1) ~ 2 pi / ln(sqrt(32)/|k_par|)
        G_B1(k0, k1, k_n; a5=0, 0) = G2D_massive_vec(m2_B, 0, 0) where m2_B = 4*(sin^2(k0/2) + sin^2(k1/2) + sin^2(k_n/2))
        Actually in B_1 = Z^4, the 1 transverse direction is a_5 (just ONE coordinate!).
        In 1D, G1D(m2_B; 0) = 1 / sqrt(m2_B * (m2_B + 4)) = 1 / sqrt(4(|k|^2 + k_n^2)) ~ 1/(2 sqrt(|k_par|^2 + k_n^2))!
        Wait: check! B_1 has coordinates (a_0, a_1, n, a_5) -> 4 coords!
        So fixing (k0, k1, k_n), there is ONLY ONE remaining coordinate a_5 in B_1!!
        Thus G_B1(k0, k1, k_n; 0, 0) IS CLOSED FORM: 1 / sqrt(m2_B * (m2_B + 4))!!
    Check BOTH point source in S_1^(0) and static S_1-body line source along w_1=(1,1,1,1) in S_1^(0)!
    """
    # Use 3D Duffy-like quadrature on (k0, k1) and Gauss-Legendre in k_n = pi * v^3 on [0, pi]!
    A_grid, B_grid, ww_2d = make_duffy_grid(Nu=48, Nt=48)
    m2_sig_T1 = 4.0 * (np.sin(0.5 * A_grid) ** 2 + np.sin(0.5 * B_grid) ** 2)
    m2_sig_T3 = 4.0 * (np.sin(0.5 * B_grid) ** 2 + np.sin(0.5 * A_grid) ** 2)
    G_S1_T1 = G2D_massive_vec(m2_sig_T1, 0, 0)
    G_S1_T3 = G2D_massive_vec(m2_sig_T3, 0, 0)

    # Line source F_line(k0, k1) = 1 / (2 * disc)
    def F_line_fn(k0, k1):
        Am2 = 2.0 * (np.sin(0.5 * k0) ** 2 + np.sin(0.5 * k1) ** 2)
        A = 2.0 + Am2
        phi = 0.5 * (k0 + k1)
        R_s = 2.0 * np.cos(phi)
        R = np.abs(R_s)
        two_minus_R = np.where(R_s >= 0.0, 4.0 * (np.sin(0.5 * phi) ** 2), 2.0 - R)
        disc = np.sqrt(np.maximum((Am2 + two_minus_R) * (A + R), 1e-300))
        return 1.0 / (2.0 * disc)

    Fline_T1 = F_line_fn(A_grid, B_grid)
    Fline_T3 = F_line_fn(B_grid, A_grid)

    # Gauss-Legendre in k_n = pi * v^3 on [0, pi] (64 points)
    Nv = 64
    nv, wv = np.polynomial.legendre.leggauss(Nv)
    v = 0.5 * (nv + 1.0)
    dv = 0.5 * wv
    kn_pts = np.pi * (v**3)
    dkn_wts = 3.0 * np.pi * (v**2) * dv / np.pi  # (1/pi) int_0^pi dk_n

    def integrate_4d(src_type="point", rule="union"):
        # Compute u_origin(n) for n = 0..16, and profile in copy 1
        rhs_T1 = 8.0 * (np.ones_like(G_S1_T1) if src_type == "point" else (Fline_T1 / G_S1_T1))
        rhs_T3 = 8.0 * (np.ones_like(G_S1_T3) if src_type == "point" else (Fline_T3 / G_S1_T3))

        def eval_for_kn(kn, m2_s, G_s):
            m2_B = m2_s + 4.0 * (np.sin(0.5 * kn) ** 2)
            # G_B1(k0, k1, kn; 0, 0) = 1 / sqrt(m2_B * (m2_B + 4)) -> 1/G_B1 = sqrt(m2_B*(m2_B+4))
            inv_GB = np.sqrt(np.maximum(m2_B * (m2_B + 4.0), 1e-300))
            inv_GS = 1.0 / G_s
            if rule == "union":
                denom = inv_GS + inv_GB - m2_s
            elif rule == "flux_share":
                denom = inv_GS + inv_GB
            else:
                denom = inv_GS + 0.5 * (inv_GB - m2_s)
            return denom

        ns = [0, 1, 2, 3, 4, 6, 8, 12, 16]
        u_n = {n: 0.0 for n in ns}
        # Also evaluate copy 1 along (x, 0, 0, 0) for x = 0, 2, 4, 8, 16
        xs = [0, 2, 4, 8, 16]
        u_copy1_x = {x: 0.0 for x in xs}
        # And transverse into S_1^(1) at (0, 0, z1, 0) for z1 = 2, 4, 8, 16
        zs = [2, 4, 8, 16]
        u_copy1_z = {z: 0.0 for z in zs}
        Gz_T1 = {z: G2D_massive_vec(m2_sig_T1, z, 0) / G_S1_T1 for z in zs}
        Gz_T3 = {z: G2D_massive_vec(m2_sig_T3, z, 0) / G_S1_T3 for z in zs}

        for iv, kn in enumerate(kn_pts):
            wk = dkn_wts[iv]
            uk_T1 = rhs_T1 / eval_for_kn(kn, m2_sig_T1, G_S1_T1)
            uk_T3 = rhs_T3 / eval_for_kn(kn, m2_sig_T3, G_S1_T3)
            for n in ns:
                c = math.cos(kn * n)
                u_n[n] += wk * c * (float(np.sum(ww_2d * uk_T1)) + float(np.sum(ww_2d * uk_T3)))
            c1 = math.cos(kn)
            for x in xs:
                ph1 = np.cos(A_grid * x)
                ph3 = np.cos(B_grid * x)
                u_copy1_x[x] += wk * c1 * (float(np.sum(ww_2d * ph1 * uk_T1)) + float(np.sum(ww_2d * ph3 * uk_T3)))
            for z in zs:
                u_copy1_z[z] += wk * c1 * (float(np.sum(ww_2d * Gz_T1[z] * uk_T1)) + float(np.sum(ww_2d * Gz_T3[z] * uk_T3)))

        return {
            "by_n": [{"n": n, "u_origin": u_n[n], "n2_times_u": (n**2) * u_n[n] if n > 0 else 0.0} for n in ns],
            "copy1_along_Sigma": [{"x": x, "u": u_copy1_x[x], "x2_u": (x**2) * u_copy1_x[x], "x_u": x * u_copy1_x[x]} for x in xs],
            "copy1_transverse": [{"z": z, "u": u_copy1_z[z], "z2_u": (z**2) * u_copy1_z[z], "z_u": z * u_copy1_z[z]} for z in zs],
        }

    return {
        "point_union": integrate_4d("point", "union"),
        "point_flux_share": integrate_4d("point", "flux_share"),
        "line_union": integrate_4d("line", "union"),
        "line_flux_share": integrate_4d("line", "flux_share"),
    }


# ==============================================================================
# (iii-C) Direct finite-box sparse check with ALL 3 bridges B_1, B_2, B_3
# ==============================================================================
def sparse_all_three_bridges_check(N_copies=4, L=6, rule="union"):
    """
    Direct finite-lattice solve of 3D BCC copies S_1^(n) (n = 0..N_copies-1)
    coupled by ALL THREE Fano bridges B_1, B_2, B_3 along the three axes of S_1!
    Each vertex in copy n is (n, a_1, a_2, a_3) in [-L, L]^3 (basis s_1, s_2, s_3 of BCC_3,
    where s_0 = -(s_1 + s_2 + s_3) so the 4th link is (-1, -1, -1)!).
    Wait: in BCC_3 with basis {s_1, s_2, s_3}, the three shared lines with B_1, B_2, B_3 through 0 are:
      - B_1 shares {0, 1} = {s_0, s_1}, which in basis {s_1, s_2, s_3} is: s_1=(1,0,0), s_0=(-1,-1,-1)!
        Actually, in S_1, B_1 intersects S_1 at a_2 = a_3 = 0 -> vertices spanned by {n_0, n_1}
        projected to BCC_3: a_0 (-1,-1,-1) + a_1 (1,0,0) = (a_1 - a_0, -a_0, -a_0) -> i.e. y_2 == y_3!
      - B_2 shares {0, 2}: y_1 == y_3!
      - B_3 shares {0, 3}: y_1 == y_2!
    And inside each B_i, there are 2 links connecting copy n to n+1 (namely +n_4 and -n_{4+i})
    and 2 links connecting copy n to n-1 (-n_4 and +n_{4+i}), plus the 4 internal B_i links in {0, i}!
    Wait: in S_1^(n), the vertices (n, y_1, y_2, y_3) only connect to copy n+1 if they lie on ONE of
    the 3 crossing planes y_2=y_3 (B_1), y_1=y_3 (B_2), y_1=y_2 (B_3)!
    WAIT: in this 3D BCC projection, B_1, B_2, B_3 each lie in a 2D plane inside S_1^(n) and have
    no extra coordinates outside (n, y_1, y_2, y_3) EXCEPT for B_i's own shift between s_4 and -s_{4+i}!
    Let's check! In B_1 (plane y_2 = y_3), at (n, y_1, y, y):
      - s_0 = (-1,-1,-1) shifts (y_1, y, y) -> (y_1-1, y-1, y-1) (stays on y_2=y_3!)
      - s_1 = (1,0,0) shifts (y_1, y, y) -> (y_1+1, y, y) (stays on y_2=y_3!)
      - s_4 shifts n -> n+1 at SAME (y_1, y, y)!!
      - -s_5 = s_0 + s_1 + s_4 shifts n -> n+1 AND (y_1, y, y) -> (y_1, y-1, y-1)!!
    Let's build this exact finite graph on n in 0..N_copies-1, y_i in [-L, L], with source at (0, 0, 0, 0),
    and check the smooth halo profile in copy n = 1 and decay across n = 0, 1, 2, 3!
    """
    idx = {}
    pts = []
    for n in range(N_copies):
        for y1 in range(-L, L + 1):
            for y2 in range(-L, L + 1):
                for y3 in range(-L, L + 1):
                    idx[(n, y1, y2, y3)] = len(pts)
                    pts.append((n, y1, y2, y3))
    N = len(pts)
    rows, cols, vals = [], [], []
    S1_steps = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1), (1, 1, 1), (-1, -1, -1)]

    for i, (n, y1, y2, y3) in enumerate(pts):
        # Collect edges with multiplicity / weights according to rule
        nbr_weights = {}  # target -> weight
        total_deg = 0.0

        # S_1 internal 8 links (conductance 1 each)
        for dy1, dy2, dy3 in S1_steps:
            total_deg += 1.0
            key = (n, y1 + dy1, y2 + dy2, y3 + dy3)
            if key in idx:
                j = idx[key]
                nbr_weights[j] = nbr_weights.get(j, 0.0) + 1.0

        # Check which of B_1 (y2==y3), B_2 (y1==y3), B_3 (y1==y2) pass through this vertex!
        # Bridge steps between copies:
        # B_1: +n4 -> (n+1, y1, y2, y3), -n5 -> (n+1, y1, y2-1, y3-1) [since -n5 = n0+n1+n4 -> (0,-1,-1) in y!]
        #      Wait: n0 = (-1,-1,-1), n1 = (1,0,0), so n0 + n1 = (0, -1, -1)!
        #      And backwards: -n4 -> (n-1, y1, y2, y3), +n5 -> (n-1, y1, y2+1, y3+1)!
        bridge_specs = [
            (y2 == y3, (0, -1, -1), [(1, 0, 0), (-1, -1, -1)]),
            (y1 == y3, (-1, 0, -1), [(0, 1, 0), (-1, -1, -1)]),
            (y1 == y2, (-1, -1, 0), [(0, 0, 1), (-1, -1, -1)]),
        ]
        for active, shift_5, internal_2 in bridge_specs:
            if not active:
                continue
            # Inter-copy steps (2 forward to n+1, 2 backward to n-1)
            for dn, mult_sign in ((1, 1), (-1, -1)):
                if 0 <= n + dn < N_copies:
                    for dy_vec in ((0, 0, 0), (mult_sign * shift_5[0], mult_sign * shift_5[1], mult_sign * shift_5[2])):
                        total_deg += 1.0
                        key = (n + dn, y1 + dy_vec[0], y2 + dy_vec[1], y3 + dy_vec[2])
                        if key in idx:
                            j = idx[key]
                            nbr_weights[j] = nbr_weights.get(j, 0.0) + 1.0
            # Under 'flux_share', internal shared links of B_i also add weight 1 each
            if rule == "flux_share":
                for dv in internal_2:
                    for sgn in (1, -1):
                        total_deg += 1.0
                        key = (n, y1 + sgn * dv[0], y2 + sgn * dv[1], y3 + sgn * dv[2])
                        if key in idx:
                            j = idx[key]
                            nbr_weights[j] = nbr_weights.get(j, 0.0) + 1.0

        # Note: in 'union', n4 is shared across B_1, B_2, B_3 when y1==y2==y3!
        # That only matters along the 1D line y1==y2==y3; here we treat B_1, B_2, B_3 bridges cleanly
        # (and for union we can also deduplicate if desired—note at (0,0,0), deduplicating n4 changes deg from 18 to 14!).
        rows.append(i); cols.append(i); vals.append(total_deg)
        for j, w in nbr_weights.items():
            rows.append(i); cols.append(j); vals.append(-w)

    A_mat = sp_sparse.csc_matrix((vals, (rows, cols)), shape=(N, N))
    b = np.zeros(N)
    b[idx[(0, 0, 0, 0)]] = 8.0
    sol = spla.spsolve(A_mat, b)

    by_n = [float(sol[idx[(n, 0, 0, 0)]]) for n in range(N_copies)]
    # Check copy 1 profile along y1 = 0..L (off the B_1 plane? Wait: (y1, 0, 0) IS on B_1!)
    # Check BOTH on-bridge (x, 0, 0) AND off-bridge (0, x, -x) in copy 1!
    copy1_on_bridge = [float(sol[idx[(1, x, 0, 0)]]) for x in range(L)]
    copy1_off_bridge = [float(sol[idx[(1, 0, x, -x)]]) for x in range(L)]
    return {
        "N_copies": N_copies,
        "L": L,
        "rule": rule,
        "by_n_origin": by_n,
        "copy1_on_B1_y1_0_to_L": copy1_on_bridge,
        "copy1_off_bridge_0_x_minusx": copy1_off_bridge,
    }


def main():
    out = {}
    out["geometry_and_bridges"] = verify_stack_and_bridges()

    print("\n=== (iii-A) 3D BCC stack bridged by B_1 ===")
    bcc_res = run_bcc_stack_study()
    out["bcc_stack"] = bcc_res

    for rule in ("union", "flux_share", "half_bridge"):
        print(f"\nInfinite BCC stack ({rule}), decay with n at origin:")
        for row in bcc_res["infinite_stack"][rule]["by_n"]:
            print(f"  n={row['n']:2d}: u={row['u_origin']:.6e}, n^3*u={row['n3_times_u']:.5f}")
    print("\nInfinite BCC stack (union), observer profile inside copy n = 1:")
    for row in bcc_res["infinite_stack"]["union"]["in_copy_1"]:
        print(f"  site={row['site']} r={row['r']:5.2f}: u={row['u']:.6e}, r*u={row['r_times_u']:.5f}, r^1.5*u={row['r15_times_u']:.5f}")

    for N_c in (2, 4):
        print(f"\nFinite BCC stack N={N_c} (union), by n & copy 1:")
        print("  by_n:", bcc_res["finite_stack"][f"N_{N_c}"]["by_n"])
        for row in bcc_res["finite_stack"][f"N_{N_c}"]["in_copy_1"]:
            print(f"  copy 1 site={row['site']} r={row['r']:5.2f}: u={row['u']:.6e}, r*u={row['r_times_u']:.5f}")

    print("\n=== (iii-B) 4D spacetime stack bridged by 4D B_1 ===")
    d4_res = run_4d_stack_study()
    out["spacetime_4d_stack"] = d4_res
    for key in ("point_union", "point_flux_share", "line_union", "line_flux_share"):
        print(f"\n4D infinite stack ({key}), by n:")
        for row in d4_res[key]["by_n"]:
            print(f"  n={row['n']:2d}: u={row['u_origin']:.6e}, n^2*u={row['n2_times_u']:.5f}")
        print(f"  copy 1 along Sigma:", d4_res[key]["copy1_along_Sigma"])
        print(f"  copy 1 transverse:", d4_res[key]["copy1_transverse"])

    print("\n=== (iii-C) Sparse 3-bridge box check (N=4, L=7) ===")
    sp_union = sparse_all_three_bridges_check(N_copies=4, L=7, rule="union")
    sp_flux = sparse_all_three_bridges_check(N_copies=4, L=7, rule="flux_share")
    out["sparse_3bridges"] = {"union": sp_union, "flux_share": sp_flux}
    print("  union     by_n:", [round(x, 6) for x in sp_union["by_n_origin"]])
    print("  union     copy1 on B1 :", [round(x, 6) for x in sp_union["copy1_on_B1_y1_0_to_L"]])
    print("  union     copy1 off   :", [round(x, 6) for x in sp_union["copy1_off_bridge_0_x_minusx"]])
    print("  fluxshare by_n:", [round(x, 6) for x in sp_flux["by_n_origin"]])

    with open("sims/batch4/GravityByStorey/part3_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("\nWrote sims/batch4/GravityByStorey/part3_results.json")


if __name__ == "__main__":
    main()
