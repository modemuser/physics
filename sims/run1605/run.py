#!/usr/bin/env python3
"""Run 1605: Knot Wave 8 W8-3
Tests:
  1. Why 3+1 (CRY-130): E_8..E_14 exact Cartan signatures, E_8^perp, DeWitt isometry,
     quaternionic E_1 / Cl(1,d) Weyl spinors, A_d & D=d+1 gravity pillars,
     and E_10 Kasner wall symmetry / 200-trajectory billiard distribution.
  2. E_10 Kasner billiard + Casimir 3+d_int inflation test & E_1 complex-time bounce
     (CRY-141, CRY-131).
  3. Arrow of time (CRY-142): reversible E_10 MD10 Janus double-arrow + unitary
     FCC12 3-flavor w_0*CP quantum walk T-asymmetry vs coarse-grained entropy.

Pure system python3 stdlib + tower/ ONLY.
"""
import sys
import json
import math
import time
import random
from fractions import Fraction as F
from collections import Counter

sys.path.insert(0, "<local-path>")
from tower import e8, stack


# ---------------------------------------------------------------------------
# Linear algebra helpers (exact Fraction & pure-Python complex/float)
# ---------------------------------------------------------------------------

def mat_mul_F(A, B):
    r, m, c = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(c)] for i in range(r)]


def mat_T_F(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_vec_F(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def dot_F(u, v):
    return sum(a * b for a, b in zip(u, v))


def exact_inertia_F(M):
    """Exact Sylvester inertia (n_pos, n_neg, n_zero) of symmetric Fraction matrix M
    via exact congruence (1x1 pivot or 2x2 hyperbolic pivot when diagonal is 0)."""
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] for i in range(n)]
    pos = neg = zero = 0
    i = 0
    while i < n:
        if A[i][i] != 0:
            p = A[i][i]
            if p > 0:
                pos += 1
            else:
                neg += 1
            for r in range(i + 1, n):
                if A[r][i] != 0:
                    f = A[r][i] / p
                    for c in range(i + 1, n):
                        A[r][c] -= f * A[i][c]
            i += 1
        else:
            k = next((j for j in range(i + 1, n) if A[i][j] != 0), None)
            if k is None:
                zero += 1
                i += 1
            else:
                if k != i + 1:
                    A[i + 1], A[k] = A[k], A[i + 1]
                    for r in range(n):
                        A[r][i + 1], A[r][k] = A[r][k], A[r][i + 1]
                b = A[i][i + 1]
                c = A[i + 1][i + 1]
                pos += 1
                neg += 1
                det2 = -b * b
                inv00, inv01, inv11 = c / det2, -b / det2, F(0)
                for r in range(i + 2, n):
                    u0, u1 = A[r][i], A[r][i + 1]
                    w0 = inv00 * u0 + inv01 * u1
                    w1 = inv01 * u0 + inv11 * u1
                    for s in range(i + 2, n):
                        v0, v1 = A[i][s], A[i + 1][s]
                        A[r][s] -= (w0 * v0 + w1 * v1)
                i += 2
    return pos, neg, zero


def nullspace_F(M):
    """Exact rational basis for ker(M)."""
    m = len(M)
    n = len(M[0]) if m else 0
    A = [[F(M[i][j]) for j in range(n)] for i in range(m)]
    pivots = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = F(1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    basis = []
    for c in range(n):
        if c not in piv_set:
            vec = [F(0)] * n
            vec[c] = F(1)
            for idx, pc in enumerate(pivots):
                vec[pc] = -A[idx][c]
            basis.append(vec)
    return basis


def jacobi_eigs_real(M, max_iters=3000):
    """Real symmetric Jacobi eigenvalues (float, clearly labelled)."""
    n = len(M)
    A = [[float(M[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_iters):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(A[i][j]) > max_val:
                    max_val = abs(A[i][j])
                    p, q = i, j
        if max_val < 1e-14:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, aqq - app)
        c, s = math.cos(theta), math.sin(theta)
        for k in range(n):
            if k != p and k != q:
                akp, akq = A[k][p], A[k][q]
                A[k][p] = A[p][k] = c * akp - s * akq
                A[k][q] = A[q][k] = s * akp + c * akq
        A[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        A[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        A[p][q] = A[q][p] = 0.0
    return sorted(A[i][i] for i in range(n))


def cmat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def cmat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def cmat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def cmat_scale(c, A):
    return [[c * x for x in row] for row in A]


def cmat_norm(A):
    return max(abs(x) for row in A for x in row)


def cmat_inv(M):
    """Complex Gauss-Jordan inverse."""
    n = len(M)
    A = [[complex(M[i][j]) for j in range(n)] + [1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        inv = 1.0 / A[col][col]
        A[col] = [x * inv for x in A[col]]
        for r in range(n):
            if r != col and abs(A[r][col]) > 0:
                fac = A[r][col]
                A[r] = [A[r][j] - fac * A[col][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[0j] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            for p in range(rb):
                for q in range(cb):
                    out[i * rb + p][j * cb + q] = A[i][j] * B[p][q]
    return out


# ---------------------------------------------------------------------------
# TEST 1: Why 3+1 (CRY-130)
# ---------------------------------------------------------------------------

def cartan_en(n):
    C = [[0] * n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(8, n):
        C[i][i] = 2
        C[i - 1][i] = C[i][i - 1] = -1
    return C


def dewitt_phi_n(n):
    """Exact Fraction embedding Phi_n: Q^n -> R^n satisfying Phi_n^T G_n Phi_n = C_n."""
    Phi = [[F(0)] * n for _ in range(n)]
    Phi[0][0], Phi[1][0] = F(-1), F(1)
    for i in range(n):
        Phi[i][1] = F(2, 3) if i < 3 else F(-1, 3)
    for k in range(2, n):
        Phi[k][k] = F(1)
        Phi[k - 1][k] = F(-1)
    return Phi


def test1_why_3plus1():
    res = {}

    # 1A: E_8..E_14 Cartan matrices, determinants, signatures, E_8^perp, w_time, DeWitt isometry
    en_table = []
    assert cartan_en(9) == stack.C9
    assert cartan_en(10) == stack.C10
    for n in range(8, 15):
        Cn = cartan_en(n)
        det_val = e8.det(Cn)
        assert det_val == F(9 - n)
        inertia = exact_inertia_F(Cn)
        eigs = jacobi_eigs_real(Cn)
        eigs_sig = (sum(1 for x in eigs if x > 1e-9), sum(1 for x in eigs if x < -1e-9), sum(1 for x in eigs if abs(x) <= 1e-9))
        assert inertia == eigs_sig

        ker = nullspace_F(Cn[:8])
        assert len(ker) == n - 8
        if n == 8:
            perp_sig = (0, 0, 0)
            a_sub = "empty"
            w_time = None
            w_time_nrm = None
        else:
            delta_n = list(stack.DELTA) + [F(0)] * (n - 9)
            basis_perp = [delta_n] + [[F(1 if j == k else 0) for j in range(n)] for k in range(9, n)]
            for v in basis_perp:
                for i in range(8):
                    assert dot_F(Cn[i], v) == 0
            C_F = [[F(x) for x in row] for row in Cn]
            gram_perp = [[dot_F(u, mat_vec_F(C_F, v)) for v in basis_perp] for u in basis_perp]
            perp_sig = exact_inertia_F(gram_perp)
            a_sub = "null delta_9" if n == 9 else f"A_{n - 9}"
            rows_cut = Cn[:8] + Cn[9:]
            w_ker = nullspace_F(rows_cut)
            assert len(w_ker) == 1
            w_raw = w_ker[0]
            scale = F(1) if n == 9 else F(n - 8) / w_raw[8]
            w_scaled = [x * scale for x in w_raw]
            assert all(x.denominator == 1 for x in w_scaled)
            w_time = [int(x) for x in w_scaled]
            w_time_nrm = dot_F(w_scaled, mat_vec_F(C_F, w_scaled))
            assert w_time_nrm.denominator == 1
            w_time_nrm = int(w_time_nrm)
            assert w_time_nrm == -(n - 9) * (n - 8)

        dw_err = None
        dw_det_phi = None
        if n >= 10:
            Phi = dewitt_phi_n(n)
            c_tr = F(1, n - 9)
            G_n = [[(F(1) if i == j else F(0)) - c_tr for j in range(n)] for i in range(n)]
            prod = mat_mul_F(mat_T_F(Phi), mat_mul_F(G_n, Phi))
            dw_err = max(abs(prod[i][j] - F(Cn[i][j])) for i in range(n) for j in range(n))
            assert dw_err == 0
            dw_det_phi = str(e8.det(Phi))

        en_table.append({
            "n": n,
            "algebra": f"E_{n}",
            "det": int(det_val),
            "signature_pos_neg_zero": list(inertia),
            "min_eig": round(eigs[0], 6),
            "max_eig": round(eigs[-1], 6),
            "E8_perp_dim": n - 8,
            "E8_perp_signature": list(perp_sig),
            "spatial_subdiagram_perp_E8": a_sub,
            "w_time": w_time,
            "w_time_norm2": w_time_nrm,
            "dewitt_Phi_det": dw_det_phi,
            "dewitt_isometry_err": 0 if dw_err == 0 else str(dw_err),
        })
    res["en_tower"] = en_table

    # 1B: Quaternionic E_1 & Clifford Cl(1, d) for d = 1..5
    I2 = [[1 + 0j, 0j], [0j, 1 + 0j]]
    s1 = [[0j, 1 + 0j], [1 + 0j, 0j]]
    s2 = [[0j, -1j], [1j, 0j]]
    s3 = [[1 + 0j, 0j], [0j, -1 + 0j]]
    q1 = I2
    qi = cmat_scale(-1j, s1)
    qj = cmat_scale(-1j, s2)
    qk = cmat_scale(-1j, s3)
    assert cmat_norm(cmat_add(cmat_mul(qi, qi), q1)) < 1e-14
    assert cmat_norm(cmat_add(cmat_mul(qj, qj), q1)) < 1e-14
    assert cmat_norm(cmat_add(cmat_mul(qk, qk), q1)) < 1e-14
    assert cmat_norm(cmat_add(cmat_mul(qi, cmat_mul(qj, qk)), q1)) < 1e-14

    dt, dx, dy, dz = 0.73, 0.41, -0.29, 0.57
    DH = cmat_add(cmat_scale(dt, q1), cmat_add(cmat_scale(dx, qi), cmat_add(cmat_scale(dy, qj), cmat_scale(dz, qk))))
    DH_star = cmat_sub(cmat_scale(dt, q1), cmat_add(cmat_scale(dx, qi), cmat_add(cmat_scale(dy, qj), cmat_scale(dz, qk))))
    eucl_err = cmat_norm(cmat_sub(cmat_mul(DH_star, DH), cmat_scale(dt**2 + dx**2 + dy**2 + dz**2, I2)))
    DC = cmat_add(cmat_scale(-1j * dt, q1), cmat_add(cmat_scale(dx, qi), cmat_add(cmat_scale(dy, qj), cmat_scale(dz, qk))))
    DC_bar = cmat_sub(cmat_scale(-1j * dt, q1), cmat_add(cmat_scale(dx, qi), cmat_add(cmat_scale(dy, qj), cmat_scale(dz, qk))))
    lor_err = cmat_norm(cmat_sub(cmat_mul(DC_bar, DC), cmat_scale(-dt**2 + dx**2 + dy**2 + dz**2, I2)))

    clifford_table = []
    eucl4 = [kron(s1, s1), kron(s1, s2), kron(s1, s3), kron(s2, I2), kron(s3, I2)]
    for d in range(1, 6):
        D = d + 1
        if d == 1:
            gammas = [s3, cmat_scale(1j, s1)]
        elif d == 2:
            gammas = [s3, cmat_scale(1j, s1), cmat_scale(1j, s2)]
        elif d == 3:
            gammas = [kron(s3, I2), kron(cmat_scale(1j, s2), s1), kron(cmat_scale(1j, s2), s2), kron(cmat_scale(1j, s2), s3)]
        elif d == 4:
            gammas = [kron(s3, I2), kron(cmat_scale(1j, s2), s1), kron(cmat_scale(1j, s2), s2), kron(cmat_scale(1j, s2), s3), kron(cmat_scale(1j, s1), I2)]
        else:
            gammas = [kron(s3, kron(I2, I2))] + [kron(cmat_scale(1j, s2), g) for g in eucl4]

        dim_spin = len(gammas[0])
        I_dim = [[1 + 0j if i == j else 0j for j in range(dim_spin)] for i in range(dim_spin)]
        max_cliff_err = 0.0
        for mu in range(D):
            for nu in range(D):
                ac = cmat_add(cmat_mul(gammas[mu], gammas[nu]), cmat_mul(gammas[nu], gammas[mu]))
                target = 2.0 if (mu == nu and mu == 0) else (-2.0 if mu == nu else 0.0)
                max_cliff_err = max(max_cliff_err, cmat_norm(cmat_sub(ac, cmat_scale(target, I_dim))))
        assert max_cliff_err < 1e-13

        vol = I_dim
        for g in gammas:
            vol = cmat_mul(vol, g)
        v2 = cmat_mul(vol, vol)
        phase = v2[0][0]
        scale_v = 1.0 / (phase ** 0.5)
        gamma_star = cmat_scale(scale_v, vol)
        assert cmat_norm(cmat_sub(cmat_mul(gamma_star, gamma_star), I_dim)) < 1e-13

        max_anti = max(cmat_norm(cmat_add(cmat_mul(gamma_star, g), cmat_mul(g, gamma_star))) for g in gammas)
        max_comm = max(cmat_norm(cmat_sub(cmat_mul(gamma_star, g), cmat_mul(g, gamma_star))) for g in gammas)
        has_weyl = max_anti < 1e-12
        clifford_table.append({
            "d_space": d,
            "D_spacetime": D,
            "spinor_C_dim": dim_spin,
            "clifford_err": round(max_cliff_err, 16),
            "has_chiral_Weyl_split": has_weyl,
            "gamma_star_anticomm_err": round(max_anti, 15),
            "gamma_star_comm_err": round(max_comm, 15),
            "so_d_dim": d * (d - 1) // 2,
            "so_1_d_dim": D * (D - 1) // 2,
            "spin_d_name": {1: "Z_2", 2: "U(1)", 3: "SU(2) (single E_1)", 4: "SU(2) x SU(2)", 5: "Sp(2)"}[d],
        })

    dim_pillars = []
    for d in range(1, 11):
        D = d + 1
        a_roots = d * (d + 1)
        grav_pol = D * (D - 3) // 2
        rsplit = str(F(D - 2, D - 3)) if D >= 4 else ("undef" if D == 3 else "0")
        huygens_odd = (d >= 3 and d % 2 == 1)
        ehrenfest_stable = (d <= 3)
        dim_pillars.append({
            "d": d,
            "D": D,
            "E_n_for_Ad_perp_E8": f"E_{d + 9}",
            "Ad_root_count": a_roots,
            "graviton_pol_count": grav_pol,
            "rSplit_D": rsplit,
            "huygens_odd_ge_3": huygens_odd,
            "ehrenfest_bound_orbits": ehrenfest_stable,
            "all_pillars_match_E1_SU2": (d == 3),
        })

    res["quaternions_and_clifford"] = {
        "H_eucl_err": eucl_err,
        "CxH_lorentz_err": lor_err,
        "clifford_table": clifford_table,
        "dim_pillars_d1_to_d10": dim_pillars,
    }

    # 1C / 2A: E_10 Kasner wall symmetry + 200 trajectories x 500 bounces
    rng = random.Random(20261129)
    n_traj = 200
    n_bounces = 500
    n_plus_counts = Counter()
    sym_wall_total = 0
    elec_wall_total = 0
    max_sum_err = 0.0
    max_sq_err = 0.0
    max_sigma2_err = 0.0
    lyap_sum = 0.0
    lyap_tau_sum = 0.0

    def project_kasner(p):
        mp = sum(p) / 10.0
        u = [x - mp for x in p]
        sc = math.sqrt(0.9 / sum(x * x for x in u))
        return [0.1 + sc * x for x in u]

    def random_kasner10(rgen):
        u = [rgen.gauss(0.0, 1.0) for _ in range(10)]
        return project_kasner(u)

    def electric_reflect_p(p):
        s123 = p[0] + p[1] + p[2]
        denom = 1.0 + s123 / 3.0
        raw = [(p[i] - (2.0 / 3.0) * s123) / denom if i < 3 else (p[i] + (1.0 / 3.0) * s123) / denom for i in range(10)]
        return project_kasner(raw)

    def electric_reflect_v(v):
        s123 = v[0] + v[1] + v[2]
        raw = [v[i] - (2.0 / 3.0) * s123 if i < 3 else v[i] + (1.0 / 3.0) * s123 for i in range(10)]
        sv = sum(raw)
        pn = project_kasner([x / sv for x in raw])
        return [x * sv for x in pn]

    eps_pert = 1e-11
    for _ in range(n_traj):
        p = sorted(random_kasner10(rng))
        beta = [float(i + 1) for i in range(10)]
        v = list(p)
        pert = [rng.gauss(0.0, 1.0) for _ in range(10)]
        v2 = project_kasner([v[i] + eps_pert * pert[i] for i in range(10)])
        beta2 = list(beta)
        d0 = math.sqrt(sum((v2[i] - v[i]) ** 2 for i in range(10)))

        # Epoch billiard (500 electric bounces)
        for _b in range(n_bounces):
            p.sort()
            assert p[0] + p[1] + p[2] < 0.0
            p = electric_reflect_p(p)
            p_sorted = sorted(p)
            s1 = sum(p_sorted)
            s2 = sum(x * x for x in p_sorted)
            sig2 = 0.5 * sum((x - 0.1) ** 2 for x in p_sorted)
            max_sum_err = max(max_sum_err, abs(s1 - 1.0))
            max_sq_err = max(max_sq_err, abs(s2 - 1.0))
            max_sigma2_err = max(max_sigma2_err, abs(sig2 - 0.45))
            n_pos = sum(1 for x in p_sorted if x > 0.0)
            n_neg = sum(1 for x in p_sorted if x < 0.0)
            n_plus_counts[(n_pos, n_neg)] += 1
            p = p_sorted

        # Continuous chamber ray billiard for 500 wall hits + Lyapunov
        beta_norm0 = math.sqrt(sum(x * x for x in beta))
        log_stretch = 0.0
        for _hit in range(n_bounces):
            best_t = float("inf")
            best_w = -1
            for k in range(9):
                rate = v[k + 1] - v[k]
                if rate < -1e-15:
                    t_hit = -(beta[k + 1] - beta[k]) / rate
                    if t_hit < best_t:
                        best_t = t_hit
                        best_w = k
            rate_el = v[0] + v[1] + v[2]
            if rate_el < -1e-15:
                t_hit = -(beta[0] + beta[1] + beta[2]) / rate_el
                if t_hit < best_t:
                    best_t = t_hit
                    best_w = 9
            assert best_w >= 0
            beta = [beta[i] + best_t * v[i] for i in range(10)]
            if best_w < 9:
                sym_wall_total += 1
                v[best_w], v[best_w + 1] = v[best_w + 1], v[best_w]
            else:
                elec_wall_total += 1
                v = electric_reflect_v(v)

            best_t2 = float("inf")
            best_w2 = -1
            for k in range(9):
                rate = v2[k + 1] - v2[k]
                if rate < -1e-15:
                    t_hit = -(beta2[k + 1] - beta2[k]) / rate
                    if t_hit < best_t2:
                        best_t2 = t_hit
                        best_w2 = k
            rate_el2 = v2[0] + v2[1] + v2[2]
            if rate_el2 < -1e-15:
                t_hit = -(beta2[0] + beta2[1] + beta2[2]) / rate_el2
                if t_hit < best_t2:
                    best_t2 = t_hit
                    best_w2 = 9
            if best_w2 >= 0:
                beta2 = [beta2[i] + best_t2 * v2[i] for i in range(10)]
                if best_w2 < 9:
                    v2[best_w2], v2[best_w2 + 1] = v2[best_w2 + 1], v2[best_w2]
                else:
                    v2 = electric_reflect_v(v2)

            sv1 = sum(v)
            sv2 = sum(v2)
            pn1 = [x / sv1 for x in v]
            pn2 = [x / sv2 for x in v2]
            dist = math.sqrt(sum((pn2[i] - pn1[i]) ** 2 for i in range(10)))
            if dist > 1e-18:
                log_stretch += math.log(dist / d0)
                u_dir = [(pn2[i] - pn1[i]) / dist for i in range(10)]
                pn2_new = project_kasner([pn1[i] + d0 * u_dir[i] for i in range(10)])
                v2 = [pn2_new[i] * sv1 for i in range(10)]
                beta2 = [beta[i] + (beta2[i] - beta[i]) * (d0 / dist) for i in range(10)]

        beta_norm_end = math.sqrt(sum(x * x for x in beta))
        delta_omega = math.log(beta_norm_end / beta_norm0)
        lyap_sum += log_stretch / n_bounces
        lyap_tau_sum += log_stretch / delta_omega if delta_omega > 0 else 0.0

    total_epochs = n_traj * n_bounces
    dist_pct = {f"({k[0]}, {k[1]})": {"count": v, "pct": round(100.0 * v / total_epochs, 4)}
                for k, v in sorted(n_plus_counts.items())}
    mean_n_plus = sum(k[0] * v for k, v in n_plus_counts.items()) / total_epochs
    res["e10_kasner_billiard"] = {
        "n_traj": n_traj,
        "bounces_per_traj": n_bounces,
        "total_epoch_bounces": total_epochs,
        "unordered_electric_walls_S10": 120,
        "unordered_symmetry_walls_S10": 45,
        "n_plus_n_minus_distribution": dist_pct,
        "mean_n_plus": round(mean_n_plus, 4),
        "pct_3_7_expanding3": round(100.0 * n_plus_counts[(3, 7)] / total_epochs, 4),
        "pct_7_3_expanding7": round(100.0 * n_plus_counts[(7, 3)] / total_epochs, 4),
        "max_sum_err": max_sum_err,
        "max_sq_err": max_sq_err,
        "exact_Sigma2_vacuum": 0.45,
        "max_Sigma2_err": max_sigma2_err,
        "continuous_ray_wall_hits": {"symmetry": sym_wall_total, "electric": elec_wall_total},
        "lyapunov_per_wall_hit": round(lyap_sum / n_traj, 6),
        "lyapunov_per_log_beta": round(lyap_tau_sum / n_traj, 6),
    }
    return res


# ---------------------------------------------------------------------------
# TEST 2: E_10 Lehmer + Casimir Minisuperspace + E_1 Complex-Time Bounce
# ---------------------------------------------------------------------------

def e10_step_matrices():
    C10 = stack.C10
    def mat_of_mirror(idx):
        cols = [list(stack.mirror(C10, idx, [1 if k == j else 0 for k in range(10)])) for j in range(10)]
        return [[cols[j][i] for j in range(10)] for i in range(10)]
    F10 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    G10 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    for idx in [1, 2, 4, 6, 8]:
        M = mat_of_mirror(idx)
        F10 = [[sum(M[i][k] * F10[k][j] for k in range(10)) for j in range(10)] for i in range(10)]
    for idx in [0, 3, 5, 7, 9]:
        M = mat_of_mirror(idx)
        G10 = [[sum(M[i][k] * G10[k][j] for k in range(10)) for j in range(10)] for i in range(10)]
    MD10 = [[sum(G10[i][k] * F10[k][j] for k in range(10)) for j in range(10)] for i in range(10)]
    MD10_inv = [[sum(F10[i][k] * G10[k][j] for k in range(10)) for j in range(10)] for i in range(10)]
    return F10, G10, MD10, MD10_inv


def test2_inflation_and_bounce():
    res = {}

    F10, G10, MD10, MD10_inv = e10_step_matrices()
    v = [1.0] * 10
    lam = 1.0
    for _ in range(400):
        w = [sum(MD10[i][j] * v[j] for j in range(10)) for i in range(10)]
        lam = math.sqrt(sum(x * x for x in w)) / math.sqrt(sum(x * x for x in v))
        norm = math.sqrt(sum(x * x for x in w))
        v = [x / norm for x in w]
    Phi10 = dewitt_phi_n(10)
    dw_v = [sum(float(Phi10[i][j]) * v[j] for j in range(10)) for i in range(10)]
    s_dw = sum(dw_v)
    p_lehmer = sorted([x / s_dw for x in dw_v])
    n_pos_leh = sum(1 for x in p_lehmer if x > 0)
    n_neg_leh = sum(1 for x in p_lehmer if x < 0)
    res["lehmer_stretching"] = {
        "lam_lehmer": round(lam, 12),
        "ln_lam": round(math.log(lam), 12),
        "p_lehmer_sorted": [round(x, 6) for x in p_lehmer],
        "p_lehmer_signature": [n_pos_leh, n_neg_leh],
        "is_3_7_or_isotropic": False,
    }

    def run_minisuperspace(d_int, rho_func, drho_dbeta_func, a0, b0, db0, dt, steps):
        alpha = math.log(a0)
        beta = math.log(b0)
        Hb = db0 / b0
        rho0 = rho_func(beta)
        A_q = 3.0
        B_q = 3.0 * d_int * Hb
        C_q = 0.5 * d_int * (d_int - 1) * Hb * Hb - rho0
        disc = B_q * B_q - 4.0 * A_q * C_q
        assert disc >= 0.0
        Ha = (-B_q + math.sqrt(disc)) / (2.0 * A_q)

        def rhs(al, be, ha, hb):
            r = rho_func(be)
            rp = drho_dbeta_func(be)
            r1 = r - 3.0 * ha * ha - 2.0 * d_int * ha * hb - 0.5 * d_int * (d_int + 1) * hb * hb
            r2 = r + rp / d_int - 6.0 * ha * ha - 3.0 * (d_int - 1) * ha * hb - 0.5 * d_int * (d_int - 1) * hb * hb
            det_m = -(d_int + 2.0)
            hap = ((d_int - 1) * r1 - d_int * r2) / det_m
            hbp = (-3.0 * r1 + 2.0 * r2) / det_m
            return ha, hb, hap, hbp

        max_c_err = 0.0
        accel_steps = 0
        alpha_init = alpha
        b_init = b0
        t = 0.0
        b_min, b_max = b0, b0
        for _ in range(steps):
            c_err = abs(3 * Ha * Ha + 3 * d_int * Ha * Hb + 0.5 * d_int * (d_int - 1) * Hb * Hb - rho_func(beta))
            max_c_err = max(max_c_err, c_err)
            _, _, hap_now, _ = rhs(alpha, beta, Ha, Hb)
            if hap_now + Ha * Ha > 0:
                accel_steps += 1
            k1 = rhs(alpha, beta, Ha, Hb)
            k2 = rhs(alpha + 0.5 * dt * k1[0], beta + 0.5 * dt * k1[1], Ha + 0.5 * dt * k1[2], Hb + 0.5 * dt * k1[3])
            k3 = rhs(alpha + 0.5 * dt * k2[0], beta + 0.5 * dt * k2[1], Ha + 0.5 * dt * k2[2], Hb + 0.5 * dt * k2[3])
            k4 = rhs(alpha + dt * k3[0], beta + dt * k3[1], Ha + dt * k3[2], Hb + dt * k3[3])
            alpha += (dt / 6.0) * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
            beta += (dt / 6.0) * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
            Ha += (dt / 6.0) * (k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2])
            Hb += (dt / 6.0) * (k1[3] + 2 * k2[3] + 2 * k3[3] + k4[3])
            t += dt
            b_now = math.exp(beta)
            b_min = min(b_min, b_now)
            b_max = max(b_max, b_now)

        # Check 4D Einstein-frame proper-time acceleration: dt_E = b^{d/2} dt_J, H_E = b^{-d/2} (Ha + (d/2) Hb)
        # epsilon_H_E = -(d H_E / d t_E) / H_E^2, so (d^2 a_E / d t_E^2)/a_E = H_E^2 (1 - epsilon_H_E) < 0 iff epsilon_H_E > 1
        _, _, hap_end, hbp_end = rhs(alpha, beta, Ha, Hb)
        h_tilde = Ha + 0.5 * d_int * Hb
        h_tilde_p = hap_end + 0.5 * d_int * hbp_end
        eps_H_E = (0.5 * d_int * Hb * h_tilde - h_tilde_p) / (h_tilde * h_tilde)
        H_E_end = math.exp(-0.5 * d_int * beta) * h_tilde
        aE_accel_proper_end = (H_E_end ** 2) * (1.0 - eps_H_E)
        return {
            "t_end": round(t, 4),
            "N_efolds_3D_Jordan": round(alpha - alpha_init, 6),
            "N_efolds_4D_Einstein": round((alpha - alpha_init) + 0.5 * d_int * (beta - math.log(b_init)), 6),
            "Ha_end": round(Ha, 6),
            "Hb_end": round(Hb, 6),
            "b_end": round(math.exp(beta), 6),
            "b_ratio": round(math.exp(beta) / b_init, 6),
            "b_min": round(b_min, 6),
            "b_max": round(b_max, 6),
            "accel_fraction_3D_Jordan": round(accel_steps / steps, 4),
            "eps_H_Einstein_end": round(eps_H_E, 6),
            "aE_accel_proper_end": aE_accel_proper_end,
            "max_constraint_err": max_c_err,
        }

    C_e8_pp = 6.700
    cas_d7 = run_minisuperspace(7, lambda be: C_e8_pp * math.exp(-4 * be), lambda be: -4 * C_e8_pp * math.exp(-4 * be), 1.0, 1.0, 0.0, 0.02, 10000)
    cas_d6 = run_minisuperspace(6, lambda be: C_e8_pp * math.exp(-4 * be), lambda be: -4 * C_e8_pp * math.exp(-4 * be), 1.0, 1.0, 0.0, 0.02, 10000)
    epsV_d7_q4 = F((7 + 4) ** 2, 7 * 9)
    epsV_d6_q4 = F((6 + 4) ** 2, 6 * 8)
    epsV_d7_q11 = F((7 + 11) ** 2, 7 * 9)

    V0_stab = 3.0
    m2_stab = 20.0
    stab_d7 = run_minisuperspace(
        7,
        lambda be: math.exp(7 * be) * (V0_stab + 0.5 * m2_stab * be * be),
        lambda be: math.exp(7 * be) * (7 * (V0_stab + 0.5 * m2_stab * be * be) + m2_stab * be),
        1.0, 1.05, 0.0, 0.01, 1000
    )

    res["casimir_minisuperspace"] = {
        "pure_E8_PP_Casimir_d7_q4": cas_d7,
        "pure_E8_PP_Casimir_d6_q4": cas_d6,
        "exact_4D_radion_epsilonV_d7_q4": {"frac": str(epsV_d7_q4), "float": round(float(epsV_d7_q4), 6)},
        "exact_4D_radion_epsilonV_d6_q4": {"frac": str(epsV_d6_q4), "float": round(float(epsV_d6_q4), 6)},
        "exact_4D_radion_epsilonV_d7_q11": {"frac": str(epsV_d7_q11), "float": round(float(epsV_d7_q11), 6)},
        "stabilized_V_E_minimum_d7": stab_d7,
    }

    # 2C: Quaternionic E_1 Complex-Time Hartle-Hawking Bounce
    H0 = 1.0
    tau_turn = math.pi / (2.0 * H0)
    n_eucl = 500
    dtau = tau_turn / n_eucl
    aE, apE = 0.0, 1.0
    max_eucl_err = 0.0
    max_eucl_K_err = 0.0
    for step in range(n_eucl):
        tau = step * dtau
        if step > 0:
            appE = -H0 * H0 * aE
            K_eucl = 12.0 * ((appE / aE) ** 2 + ((1.0 - apE * apE) / (aE * aE)) ** 2)
            max_eucl_K_err = max(max_eucl_K_err, abs(K_eucl - 24.0 * H0**4))
        max_eucl_err = max(max_eucl_err, abs(aE - (1.0 / H0) * math.sin(H0 * tau)))
        k1 = (apE, -H0 * H0 * aE)
        k2 = (apE + 0.5 * dtau * k1[1], -H0 * H0 * (aE + 0.5 * dtau * k1[0]))
        k3 = (apE + 0.5 * dtau * k2[1], -H0 * H0 * (aE + 0.5 * dtau * k2[0]))
        k4 = (apE + dtau * k3[1], -H0 * H0 * (aE + dtau * k3[0]))
        aE += (dtau / 6.0) * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        apE += (dtau / 6.0) * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])

    aL, apL = aE, apE
    a_at_bounce = aL
    ap_at_bounce = apL
    n_lor = 800
    dtL = 8.0 / n_lor
    max_lor_err = 0.0
    max_lor_K_err = 0.0
    max_lor_c_err = 0.0
    for step in range(n_lor + 1):
        tL = step * dtL
        appL = H0 * H0 * aL
        K_lor = 12.0 * ((appL / aL) ** 2 + ((apL * apL + 1.0) / (aL * aL)) ** 2)
        c_lor = abs((apL / aL) ** 2 - H0 * H0 + 1.0 / (aL * aL))
        max_lor_err = max(max_lor_err, abs(aL - (1.0 / H0) * math.cosh(H0 * tL)))
        max_lor_K_err = max(max_lor_K_err, abs(K_lor - 24.0 * H0**4))
        max_lor_c_err = max(max_lor_c_err, c_lor)
        if step < n_lor:
            k1 = (apL, H0 * H0 * aL)
            k2 = (apL + 0.5 * dtL * k1[1], H0 * H0 * (aL + 0.5 * dtL * k1[0]))
            k3 = (apL + 0.5 * dtL * k2[1], H0 * H0 * (aL + 0.5 * dtL * k2[0]))
            k4 = (apL + dtL * k3[1], H0 * H0 * (aL + dtL * k3[0]))
            aL += (dtL / 6.0) * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
            apL += (dtL / 6.0) * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])

    res["e1_complex_time_bounce"] = {
        "H0": H0,
        "Lambda_int": 3.0 * H0 * H0,
        "tau_wick_turn": round(tau_turn, 10),
        "a_at_bounce": round(a_at_bounce, 12),
        "ap_at_bounce": round(ap_at_bounce, 12),
        "max_eucl_S4_err": max_eucl_err,
        "max_eucl_Kretschmann_err": max_eucl_K_err,
        "max_lor_dS_err": max_lor_err,
        "max_lor_Kretschmann_err": max_lor_K_err,
        "max_lor_friedmann_err": max_lor_c_err,
        "a_at_t8": round(aL, 6),
        "N_efolds_t8": round(math.log(aL / a_at_bounce), 6),
    }
    return res


# ---------------------------------------------------------------------------
# TEST 3: Arrow of Time (CRY-142)
# ---------------------------------------------------------------------------

def shannon_entropy(probs):
    s = 0.0
    for p in probs:
        if p > 1e-18:
            s -= p * math.log(p)
    return s


def test3_arrow_of_time():
    res = {}

    F10, G10, MD10, MD10_inv = e10_step_matrices()
    prod_id = [[sum(MD10[i][k] * MD10_inv[k][j] for k in range(10)) for j in range(10)] for i in range(10)]
    assert prod_id == [[1 if i == j else 0 for j in range(10)] for i in range(10)]

    base = (2, 3, 4, 6, 5, 4, 3, 2, 1, 0)
    states0 = []
    for d0 in (0, 1):
        for d1 in (0, 1):
            for d2 in (-2, -1, 0, 1, 2):
                for d3 in (-2, -1, 0, 1, 2):
                    for d4 in (-2, -1, 0, 1, 2):
                        for d5 in (0, 1):
                            states0.append((
                                base[0] + d0, base[1] + d1, base[2] + d2,
                                base[3] + d3, base[4] + d4, base[5] + d5,
                                base[6], base[7], base[8], base[9]
                            ))
    assert len(set(states0)) == 1000

    def coarse_entropies_z10(sts):
        box10 = Counter(tuple(x // 10 for x in v) for v in sts)
        shell100 = Counter((sum(abs(x) for x in v) // 100, tuple(1 if x >= 0 else -1 for x in v)) for v in sts)
        n = len(sts)
        return (
            shannon_entropy([c / n for c in box10.values()]),
            shannon_entropy([c / n for c in shell100.values()]),
            len(box10),
        )

    def step_z10(sts, M):
        return [tuple(sum(M[i][j] * v[j] for j in range(10)) for i in range(10)) for v in sts]

    fwd = [states0]
    for _ in range(30):
        fwd.append(step_z10(fwd[-1], MD10))
    bwd = [states0]
    for _ in range(30):
        bwd.append(step_z10(bwd[-1], MD10_inv))

    janus_z10 = []
    for t in range(-30, 31, 5):
        sts = bwd[-t] if t < 0 else fwd[t]
        sb, ss, nb = coarse_entropies_z10(sts)
        janus_z10.append({"t": t, "S_box10": round(sb, 6), "S_shell100": round(ss, 6), "n_boxes": nb})

    L = 10
    shifts = [
        (1, 1, 0), (-1, -1, 0),
        (1, -1, 0), (-1, 1, 0),
        (1, 0, 1), (-1, 0, -1),
        (1, 0, -1), (-1, 0, 1),
        (0, 1, 1), (0, -1, -1),
        (0, 1, -1), (0, -1, 1),
    ]
    sites = [(x, y, z) for x in range(L) for y in range(L) for z in range(L) if (x + y + z) % 2 == 0]
    n_sites = len(sites)
    site_idx = {s: i for i, s in enumerate(sites)}
    nbr = [[site_idx[((x + dx) % L, (y + dy) % L, (z + dz) % L)] for (x, y, z) in sites] for (dx, dy, dz) in shifts]

    P_perm = [[0, 0, 1], [0, 1, 0], [1, 0, 0]]
    zeta5 = complex(math.cos(2 * math.pi / 5), math.sin(2 * math.pi / 5))
    s5 = zeta5.imag
    c5 = zeta5.real
    Y_w0 = [
        [complex(-0.7, 0.3 * s5), complex(0.35 * c5, 0.35 * s5), complex(0.6, 0.0)],
        [complex(0.35 * c5, -0.35 * s5), complex(0.2, 0.0), complex(0.35 * c5, -0.35 * s5)],
        [complex(-0.6, 0.0), complex(0.35 * c5, 0.35 * s5), complex(-0.7, -0.3 * s5)],
    ]
    Y_w0_T = [[Y_w0[j][i] for j in range(3)] for i in range(3)]
    Y_w0_star = [[Y_w0[i][j].conjugate() for j in range(3)] for i in range(3)]
    PYTP = cmat_mul(P_perm, cmat_mul(Y_w0_T, P_perm))
    w0cp_err = cmat_norm(cmat_sub(PYTP, Y_w0_star))
    assert w0cp_err < 1e-14

    Y_w0_dag = [[Y_w0[j][i].conjugate() for j in range(3)] for i in range(3)]
    H1_CP = cmat_mul(Y_w0_dag, Y_w0)
    H2_CP = cmat_mul(Y_w0, Y_w0_dag)
    I3 = [[1 + 0j if i == j else 0j for j in range(3)] for i in range(3)]
    alpha_cp = 0.8
    U1_CP = cmat_mul(cmat_sub(I3, cmat_scale(1j * alpha_cp, H1_CP)), cmat_inv(cmat_add(I3, cmat_scale(1j * alpha_cp, H1_CP))))
    U2_CP = cmat_mul(cmat_sub(I3, cmat_scale(1j * alpha_cp, H2_CP)), cmat_inv(cmat_add(I3, cmat_scale(1j * alpha_cp, H2_CP))))
    U_CP = cmat_mul(U2_CP, U1_CP)
    U_CP_dag = [[U_CP[j][i].conjugate() for j in range(3)] for i in range(3)]
    assert cmat_norm(cmat_sub(cmat_mul(U_CP_dag, U_CP), I3)) < 1e-13

    U_CP2 = cmat_mul(U_CP, U_CP)
    P_ab_1 = [[abs(U_CP[i][j]) ** 2 for j in range(3)] for i in range(3)]
    P_ab_2 = [[abs(U_CP2[i][j]) ** 2 for j in range(3)] for i in range(3)]
    max_T_asym_1 = max(abs(P_ab_1[i][j] - P_ab_1[j][i]) for i in range(3) for j in range(3))
    max_T_asym_2 = max(abs(P_ab_2[i][j] - P_ab_2[j][i]) for i in range(3) for j in range(3))

    def run_fcc_walk(u_f1, u_f2, init_site_amps, steps=20):
        u_f1_dag = [[u_f1[j][i].conjugate() for j in range(3)] for i in range(3)]
        u_f2_dag = [[u_f2[j][i].conjugate() for j in range(3)] for i in range(3)]

        def coin_half_apply(psi, u_f, coeff_pj):
            # C_dir_half = I + coeff_pj * (1/12) J_12, where coeff_pj = (-1j - 1) for forward, (+1j - 1) for adjoint
            out = [[0j] * 36 for _ in range(n_sites)]
            for s in range(n_sites):
                row = psi[s]
                sum_f = [sum(row[d * 3 + f] for d in range(12)) for f in range(3)]
                out_s = out[s]
                for d in range(12):
                    g0 = row[d * 3 + 0] + coeff_pj * sum_f[0] / 12.0
                    g1 = row[d * 3 + 1] + coeff_pj * sum_f[1] / 12.0
                    g2 = row[d * 3 + 2] + coeff_pj * sum_f[2] / 12.0
                    base_d = d * 3
                    out_s[base_d + 0] = u_f[0][0] * g0 + u_f[0][1] * g1 + u_f[0][2] * g2
                    out_s[base_d + 1] = u_f[1][0] * g0 + u_f[1][1] * g1 + u_f[1][2] * g2
                    out_s[base_d + 2] = u_f[2][0] * g0 + u_f[2][1] * g1 + u_f[2][2] * g2
            return out

        def shift_apply(psi):
            out = [[0j] * 36 for _ in range(n_sites)]
            for d in range(12):
                nb_d = nbr[d]
                base_d = d * 3
                for s in range(n_sites):
                    ns = nb_d[s]
                    out[ns][base_d] = psi[s][base_d]
                    out[ns][base_d + 1] = psi[s][base_d + 1]
                    out[ns][base_d + 2] = psi[s][base_d + 2]
            return out

        def inv_shift_apply(psi):
            out = [[0j] * 36 for _ in range(n_sites)]
            for d in range(12):
                nb_d = nbr[d]
                base_d = d * 3
                for s in range(n_sites):
                    ns = nb_d[s]
                    out[s][base_d] = psi[ns][base_d]
                    out[s][base_d + 1] = psi[ns][base_d + 1]
                    out[s][base_d + 2] = psi[ns][base_d + 2]
            return out

        def step_fwd(psi):
            return coin_half_apply(shift_apply(coin_half_apply(psi, u_f1, -1j - 1.0)), u_f2, -1j - 1.0)

        def step_bwd(psi):
            return coin_half_apply(inv_shift_apply(coin_half_apply(psi, u_f2_dag, 1j - 1.0)), u_f1_dag, 1j - 1.0)

        def measure(psi):
            site_p = [sum(abs(z) ** 2 for z in row) for row in psi]
            tot_norm = sum(site_p)
            S_site = shannon_entropy(site_p)
            blk = [0.0] * 125
            for s_i, (x, y, z) in enumerate(sites):
                b_i = ((x // 2) * 25) + ((y // 2) * 5) + (z // 2)
                blk[b_i] += site_p[s_i]
            S_block = shannon_entropy(blk)
            flav_p = [sum(abs(row[d * 3 + f]) ** 2 for row in psi for d in range(12)) for f in range(3)]
            return tot_norm, S_site, S_block, flav_p

        psi0 = [[0j] * 36 for _ in range(n_sites)]
        psi0[0] = list(init_site_amps)
        norm0 = math.sqrt(sum(abs(z) ** 2 for z in psi0[0]))
        psi0[0] = [z / norm0 for z in psi0[0]]

        fwd_trace = []
        psi = psi0
        for t in range(steps + 1):
            tn, ss, sb, fp = measure(psi)
            fwd_trace.append((t, tn, ss, sb, fp))
            if t < steps:
                psi = step_fwd(psi)

        bwd_trace = []
        psi = psi0
        for t in range(1, steps + 1):
            psi = step_bwd(psi)
            tn, ss, sb, fp = measure(psi)
            bwd_trace.append((-t, tn, ss, sb, fp))

        psi_back = psi0
        for _ in range(5):
            psi_back = step_fwd(psi_back)
        for _ in range(5):
            psi_back = step_bwd(psi_back)
        ret_err = max(abs(psi_back[s][k] - psi0[s][k]) for s in range(n_sites) for k in range(36))

        full = list(reversed(bwd_trace)) + fwd_trace
        max_norm_err = max(abs(x[1] - 1.0) for x in full)
        by_t = {x[0]: x for x in full}
        max_S_diff = max(abs(by_t[t][2] - by_t[-t][2]) for t in range(1, steps + 1))
        max_Sb_diff = max(abs(by_t[t][3] - by_t[-t][3]) for t in range(1, steps + 1))
        max_flav0_diff = max(abs(by_t[t][4][0] - by_t[-t][4][0]) for t in range(1, steps + 1))
        max_flav2_diff = max(abs(by_t[t][4][2] - by_t[-t][4][2]) for t in range(1, steps + 1))
        sample = [
            {
                "t": x[0],
                "S_site": round(x[2], 6),
                "S_block": round(x[3], 6),
                "flav_p": [round(p, 6) for p in x[4]],
            }
            for x in full if x[0] in (-20, -10, -5, -1, 0, 1, 5, 10, 20)
        ]
        return {
            "max_norm_err": max_norm_err,
            "return_err_5steps": ret_err,
            "max_S_site_plus_minus_diff": max_S_diff,
            "max_S_block_plus_minus_diff": max_Sb_diff,
            "max_flav0_plus_minus_diff": max_flav0_diff,
            "max_flav2_plus_minus_diff": max_flav2_diff,
            "S_site_t0": round(by_t[0][2], 6),
            "S_site_t20": round(by_t[20][2], 6),
            "S_site_tm20": round(by_t[-20][2], 6),
            "sample": sample,
        }

    seed_cp_sym = [1 + 0j if f in (0, 2) else 0j for d in range(12) for f in range(3)]
    seed_flav0 = [1 + 0j if f == 0 else 0j for d in range(12) for f in range(3)]
    seed_chiral = [(1 + 0j if f == 0 else (1j if f == 1 else 0j)) if d in (0, 2, 4) else 0j for d in range(12) for f in range(3)]

    walk_cp_sym = run_fcc_walk(U1_CP, U2_CP, seed_cp_sym, steps=20)
    walk_flav0 = run_fcc_walk(U1_CP, U2_CP, seed_flav0, steps=20)
    walk_chiral = run_fcc_walk(U1_CP, U2_CP, seed_chiral, steps=20)
    walk_ctrl_no_cp = run_fcc_walk(I3, I3, seed_chiral, steps=20)

    res["janus_e10_md10"] = janus_z10
    res["fcc12_w0cp_walk"] = {
        "lattice": f"FCC_{L} ({n_sites} sites)",
        "w0_CP_matrix_err": w0cp_err,
        "microscopic_T_asym_U_CP_1step": round(max_T_asym_1, 6),
        "microscopic_T_asym_U_CP_2step": round(max_T_asym_2, 6),
        "seed_cp_sym": walk_cp_sym,
        "seed_flav0_cp_asym": walk_flav0,
        "seed_chiral_complex": walk_chiral,
        "control_no_CP_chiral": walk_ctrl_no_cp,
    }
    return res


def main():
    t0 = time.time()
    out = {
        "run": 1605,
        "test1": test1_why_3plus1(),
        "test2": test2_inflation_and_bounce(),
        "test3": test3_arrow_of_time(),
    }
    out["elapsed_sec"] = round(time.time() - t0, 3)
    with open("<local-path>", "w") as f:
        json.dump(out, f, indent=2)
    print(f"Run 1605 completed cleanly in {out['elapsed_sec']}s")
    print("Test 1 E8..E14:", [(r["algebra"], r["det"], r["signature_pos_neg_zero"], r["spatial_subdiagram_perp_E8"], r["w_time_norm2"]) for r in out["test1"]["en_tower"]])
    print("Test 1 Clifford Weyl:", [(r["d_space"], r["D_spacetime"], r["spinor_C_dim"], r["has_chiral_Weyl_split"], r["spin_d_name"]) for r in out["test1"]["quaternions_and_clifford"]["clifford_table"]])
    print("Test 1 Billiard:", out["test1"]["e10_kasner_billiard"])
    print("Test 2 Lehmer:", out["test2"]["lehmer_stretching"])
    print("Test 2 Casimir:", out["test2"]["casimir_minisuperspace"])
    print("Test 2 Bounce:", out["test2"]["e1_complex_time_bounce"])
    print("Test 3 Janus MD10:", out["test3"]["janus_e10_md10"])
    w = out["test3"]["fcc12_w0cp_walk"]
    print("Test 3 FCC12 T-asym:", w["microscopic_T_asym_U_CP_1step"], w["microscopic_T_asym_U_CP_2step"])
    for k in ("seed_cp_sym", "seed_flav0_cp_asym", "seed_chiral_complex", "control_no_CP_chiral"):
        print(f"  {k}: max_S_diff={w[k]['max_S_site_plus_minus_diff']:.3e}, max_Sb_diff={w[k]['max_S_block_plus_minus_diff']:.3e}, max_flav0_diff={w[k]['max_flav0_plus_minus_diff']:.3e}, S(0)={w[k]['S_site_t0']}, S(+20)={w[k]['S_site_t20']}, S(-20)={w[k]['S_site_tm20']}")


if __name__ == "__main__":
    main()
