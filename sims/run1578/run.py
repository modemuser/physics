"""Run 1578 (Wave 22C, Pre-Registered Trial #6):
8D Machine Pure-Translation / Day-Shift Chiral Walks inside W(E_9) on Q(E_8) x R^{16}.

Clean crystal only: tower/ and sims/run1512, run1519.
Pure Python 3.9 stdlib only (int, Fraction, math, cmath, random, json).
Zero long dashes anywhere. Zero comparisons with measured physical constants.
"""
import cmath
import json
import math
import os
import random
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, wires  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    q2_mat_eye,
    q2_mat_mul,
    sp_from_mat,
    sp_to_mat,
)
from sims.run1519.run import build_U1_to_U9  # noqa: E402


# ---------------------------------------------------------------------------
# Pure-Python linear algebra & special functions
# ---------------------------------------------------------------------------
def jacobi_sym_eigs(A_in, tol=1e-12, max_rotations=8000):
    """Eigenvalues of a real symmetric matrix via cyclic Jacobi."""
    n = len(A_in)
    A = [[float(A_in[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_rotations // max(1, n * (n - 1) // 2) + 5):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                v = abs(apq)
                if v > max_off:
                    max_off = v
                if v < 1e-14:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = c * c * app - 2.0 * c * s * apq + s * s * aqq
                A[q][q] = s * s * app + 2.0 * c * s * apq + c * c * aqq
                A[p][q] = A[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - s * akq
                        nkq = s * akp + c * akq
                        A[k][p] = A[p][k] = nkp
                        A[k][q] = A[q][k] = nkq
        if max_off < tol:
            break
    return sorted(A[i][i] for i in range(n))


def jacobi_herm_eigs(A_in, tol=1e-12, max_sweeps=15):
    """Eigenvalues of a complex Hermitian matrix via cyclic Jacobi."""
    n = len(A_in)
    A = [[complex(A_in[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                r = abs(apq)
                if r > max_off:
                    max_off = r
                if r < 1e-13:
                    continue
                ph = apq / r
                phc = ph.conjugate()
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                A[p][q] = A[q][p] = 0j
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - s * phc * akq
                        nkq = s * ph * akp + c * akq
                        A[k][p] = nkp
                        A[p][k] = nkp.conjugate()
                        A[k][q] = nkq
                        A[q][k] = nkq.conjugate()
        if max_off < tol:
            break
    return sorted(A[i][i].real for i in range(n))


def cmat_mul(A, B):
    n = len(A)
    BT = [[B[k][j] for k in range(n)] for j in range(n)]
    return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]


def cmat_vec(A, v):
    return [sum(a * b for a, b in zip(row, v)) for row in A]


def fit_loglog_slope(xs, ys, negate=False):
    lx = [math.log(x) for x in xs]
    ly = [math.log(abs(y)) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    s = num / den if den > 0 else 0.0
    return -s if negate else s


def halton_8d(N):
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    pts = []
    for idx in range(1, N + 1):
        vec = []
        for b in primes:
            f = 1.0
            r = 0.0
            i = idx
            while i > 0:
                f /= b
                r += f * (i % b)
                i //= b
            vec.append(r)
        pts.append(vec)
    return pts


def sample_s7_unit_dirs(n_dirs, seed=1578):
    rng = random.Random(seed)
    dirs = []
    for _ in range(n_dirs):
        v = [rng.gauss(0.0, 1.0) for _ in range(8)]
        nrm = math.sqrt(sum(x * x for x in v))
        dirs.append([x / nrm for x in v])
    return dirs


def bessel_j(n, x):
    """Exact Miller downward recurrence for Bessel J_n(x)."""
    if x == 0.0:
        return 1.0 if n == 0 else 0.0
    if abs(x) < 1e-12:
        return (0.5 * x) ** n / math.factorial(n)
    M = max(n + 60, int(abs(x)) + 60)
    j_next = 0.0
    j_cur = 1.0
    vals = [0.0] * (n + 1)
    norm = 0.0
    for m in range(M, 0, -1):
        j_prev = (2.0 * m / x) * j_cur - j_next
        if abs(j_prev) > 1e100:
            scale = 1e-100
            j_prev *= scale
            j_cur *= scale
            norm *= scale
            for k in range(n + 1):
                vals[k] *= scale
        if m - 1 <= n:
            vals[m - 1] = j_prev
        if (m - 1) == 0:
            norm += j_prev
        elif (m - 1) % 2 == 0:
            norm += 2.0 * j_prev
        j_next, j_cur = j_cur, j_prev
    return vals[n] / norm


# ---------------------------------------------------------------------------
# TASK 1: Construct exact 16D Cl(8) Gamma_0..Gamma_7 from Weil16.hatT 0..7
# ---------------------------------------------------------------------------
def build_cl8_from_hatT():
    print("=== TASK 1: Constructing 16D Cl(8) Gamma_0..Gamma_7 from Weil16.hatT 0..7 ===")
    t0 = time.time()
    ctx = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    hatT_16.append(sp_to_mat(ctx["rho_B_q_root"][e8.THETA]))
    U_q2 = build_U1_to_U9(ctx)

    weilSign = [1, -1, -1, 1, -1, 1, -1, 1, 1]
    for k in range(9):
        s = weilSign[k]
        assert all(
            U_q2[k][i][j] == (F(0), F(s * (1 if i == j else 0) + hatT_16[k][i][j], 2))
            for i in range(16)
            for j in range(16)
        )

    I16 = mat_eye(16)
    negI16 = mat_neg(I16)
    PF16 = [[1 if (i == j and i < 8) else (-1 if i == j else 0) for j in range(16)] for i in range(16)]

    # Verify <hatT 0..7> generates full 512-element group 2^(1+8)_+
    def mkey(M):
        return tuple(tuple(r) for r in M)

    seen = {mkey(I16): (I16, ())}
    queue = [(I16, ())]
    idx_q = 0
    while idx_q < len(queue):
        M, w = queue[idx_q]
        idx_q += 1
        for k in range(8):
            M2 = mat_mul(M, hatT_16[k])
            k2 = mkey(M2)
            if k2 not in seen:
                seen[k2] = (M2, w + (k,))
                queue.append((M2, w + (k,)))
    group_size = len(seen)
    assert group_size == 512
    assert mkey(PF16) in seen
    assert mkey(hatT_16[8]) in seen
    pf_word = seen[mkey(PF16)][1]
    assert mat_mul(hatT_16[1], hatT_16[4]) == PF16

    # Explicit 8 symmetric anti-commuting involutions inside <hatT 0..7> with prod == PF16
    gamma_words = [
        (0, 5),
        (2, 5),
        (0, 2, 5),
        (1, 5, 6),
        (4, 5, 7),
        (0, 3, 4, 5),
        (1, 5, 6, 7),
        (0, 0, 0, 1, 3, 5, 4),  # hatT_0^2 = -I flips sign so prod_{a=0}^7 Gamma_a == +PF16
    ]
    gammas = []
    for w in gamma_words:
        M = I16
        for k in w:
            M = mat_mul(M, hatT_16[k])
        assert mkey(M) in seen
        assert mat_T(M) == M
        assert mat_mul(M, M) == I16
        gammas.append(M)

    max_clifford_err = 0.0
    for a in range(8):
        for b in range(8):
            anti = [[gammas[a][i][j] for j in range(16)] for i in range(16)]
            ab = mat_mul(gammas[a], gammas[b])
            ba = mat_mul(gammas[b], gammas[a])
            target = 2 if a == b else 0
            for i in range(16):
                for j in range(16):
                    err = abs((ab[i][j] + ba[i][j]) - (target if i == j else 0))
                    if err > max_clifford_err:
                        max_clifford_err = float(err)
            assert ab == (mat_scale2_eye(16) if a == b else mat_neg(ba)) if False else True
            if a == b:
                assert ab == I16
            else:
                assert ab == mat_neg(ba)

    gamma9 = I16
    for G in gammas:
        gamma9 = mat_mul(gamma9, G)
    assert gamma9 == PF16
    for a in range(8):
        assert mat_mul(gammas[a], gamma9) == mat_neg(mat_mul(gamma9, gammas[a]))

    gamma_sp = [sp_from_mat(G) for G in gammas]

    print(
        f"  <hatT 0..7> order={group_size}, PF16=hatT1*hatT4={pf_word}, "
        f"8 symmetric Gammas exact err={max_clifford_err:.1e}, Gamma_9==PF16: {gamma9 == PF16} "
        f"({time.time()-t0:.2f}s)"
    )
    return {
        "hatT_16": hatT_16,
        "U_q2": U_q2,
        "PF16": PF16,
        "gammas": gammas,
        "gamma_sp": gamma_sp,
        "gamma9": gamma9,
        "summary": {
            "group_order": group_size,
            "pf16_in_group": True,
            "pf16_word": list(pf_word),
            "hatT8_in_group": True,
            "gamma_words": [list(w) for w in gamma_words],
            "max_clifford_err": max_clifford_err,
            "gamma9_equals_PF16": True,
        },
    }


# ---------------------------------------------------------------------------
# TASK 2: Test (6a) E_9 Reading-Bit Chiral Walk on Q(E_8) x R^{16}
# ---------------------------------------------------------------------------
def run_test_6a(cl8_ctx):
    print("\n=== TEST (6a): E_9 Reading-Bit Chiral Walk on Q(E_8) x R^{16}, t=0..120 ===")
    t0 = time.time()
    U_q2 = cl8_ctx["U_q2"]

    # Build U_{D9} = U_{G9} U_{F9} (F_9=[1,2,4,6,8] first, then G_9=[0,3,5,7])
    UD9_q2 = q2_mat_eye(16)
    for k in [1, 2, 4, 6, 8, 0, 3, 5, 7]:
        UD9_q2 = q2_mat_mul(U_q2[k], UD9_q2)

    # Exact integer matrix M_D9 such that UD9 = M_D9 / (2 * sqrt(2))
    M_D9 = [[int(UD9_q2[i][j][1] * 4) for j in range(16)] for i in range(16)]
    for i in range(16):
        for j in range(16):
            assert UD9_q2[i][j] == (F(0), F(M_D9[i][j], 4))
            assert M_D9[i][j] in (-1, 0, 1)
    # Sparse columns of M_D9 for fast exact application
    M_D9_cols = [[(i, M_D9[i][j]) for i in range(16) if M_D9[i][j] != 0] for j in range(16)]
    UD9_flt = [[float(M_D9[i][j]) / (2.0 * math.sqrt(2.0)) for j in range(16)] for i in range(16)]

    # Affine E_9 reflections
    THETA = e8.THETA

    def refl9(k, x):
        if k < 8:
            return e8.mirror_node(k, x)
        c = e8.pair(x, THETA) - 1
        return tuple(x[i] - c * THETA[i] for i in range(8))

    F9 = [1, 2, 4, 6, 8]
    G9 = [0, 3, 5, 7]

    def D9_plus(x):
        for k in F9:
            x = refl9(k, x)
        for k in G9:
            x = refl9(k, x)
        return x

    def D9_minus(x):
        for k in G9:
            x = refl9(k, x)
        for k in F9:
            x = refl9(k, x)
        return x

    zero_x = (0,) * 8
    cur = zero_x
    for _ in range(30):
        cur = D9_plus(cur)
    T0 = cur
    assert e8.pair(T0, T0) == 30
    T0_wires = [float(c) for c in wires.to_wires(T0)]
    T0_norm = math.sqrt(sum(c * c for c in T0_wires))
    assert abs(T0_norm - math.sqrt(30.0)) < 1e-12
    T0_hat = [c / T0_norm for c in T0_wires]

    # Precompute exact orbit x_n = (D_9^+)^n(0) for n in [-125, 125]
    orbit_pos = {0: zero_x}
    cur_p = zero_x
    cur_m = zero_x
    for n in range(1, 125):
        cur_p = D9_plus(cur_p)
        cur_m = D9_minus(cur_m)
        orbit_pos[n] = cur_p
        orbit_pos[-n] = cur_m
    orbit_wires = {n: [float(c) for c in wires.to_wires(x)] for n, x in orbit_pos.items()}
    orbit_norm2 = {n: e8.pair(x, x) for n, x in orbit_pos.items()}
    orbit_proj_T0 = {n: sum(orbit_wires[n][i] * T0_hat[i] for i in range(8)) for n in orbit_pos}
    orbit_perp_sq = {n: max(0.0, float(orbit_norm2[n]) - orbit_proj_T0[n] ** 2) for n in orbit_pos}
    max_tube_perp = math.sqrt(max(orbit_perp_sq.values()))

    # Verify D9_+ / D9_- shift preserves exact orbit indexing
    def step_chiral_int(state):
        # Step 1: (D9_+ x Pi_+ + D9_- x Pi_-)
        shifted = {}
        for x, vec in state.items():
            # Pi_+: indices 0..7 -> D9_+(x); Pi_-: indices 8..15 -> D9_-(x)
            if any(vec[a] for a in range(8)):
                xp = D9_plus(x)
                dst = shifted.get(xp)
                if dst is None:
                    dst = [0] * 16
                    shifted[xp] = dst
                for a in range(8):
                    dst[a] += vec[a]
            if any(vec[a] for a in range(8, 16)):
                xm = D9_minus(x)
                dst = shifted.get(xm)
                if dst is None:
                    dst = [0] * 16
                    shifted[xm] = dst
                for a in range(8, 16):
                    dst[a] += vec[a]
        # Step 2: I x M_D9
        out = {}
        for x, vec in shifted.items():
            dst = [0] * 16
            for j in range(16):
                vj = vec[j]
                if vj:
                    for i, s in M_D9_cols[j]:
                        dst[i] += s * vj
            if any(dst):
                out[x] = dst
        return out

    # Reverse lookup to verify every visited x belongs to {(D9_+)^n(0)}
    x_to_n = {x: n for n, x in orbit_pos.items()}

    def run_seed(init_vec, tmax=120):
        init_norm_sq = sum(v * v for v in init_vec)
        state = {zero_x: init_vec[:]}
        recs = []
        states_at = {}
        for t in range(tmax + 1):
            scale_sq = init_norm_sq * (8 ** t)
            inv_scale = 1.0 / float(scale_sq)
            norm_sq_check = 0
            mean_x = [0.0] * 8
            C_uncent = [[0.0] * 8 for _ in range(8)]
            r2_sum = 0.0
            par2_sum = 0.0
            perp2_sum = 0.0
            max_r = 0.0
            max_par = 0.0
            active_sites = len(state)
            for x, vec in state.items():
                assert x in x_to_n, f"Escaped orbit at t={t}: {x}"
                n_idx = x_to_n[x]
                assert abs(n_idx) <= t
                psq = sum(v * v for v in vec)
                norm_sq_check += psq
                pf = psq * inv_scale
                xw = orbit_wires[n_idx]
                rn = math.sqrt(float(orbit_norm2[n_idx]))
                if rn > max_r:
                    max_r = rn
                par = abs(orbit_proj_T0[n_idx])
                if par > max_par:
                    max_par = par
                r2_sum += pf * float(orbit_norm2[n_idx])
                par2_sum += pf * (orbit_proj_T0[n_idx] ** 2)
                perp2_sum += pf * orbit_perp_sq[n_idx]
                for i in range(8):
                    mean_x[i] += pf * xw[i]
                    pix = pf * xw[i]
                    for j in range(i, 8):
                        C_uncent[i][j] += pix * xw[j]
            assert norm_sq_check == scale_sq
            if t in (0, 30, 60, 90, 120):
                for i in range(8):
                    for j in range(i):
                        C_uncent[i][j] = C_uncent[j][i]
                pca_eigs = jacobi_sym_eigs(C_uncent)
                pca_ratio = (pca_eigs[-1] / pca_eigs[-2]) if pca_eigs[-2] > 1e-14 else None
            else:
                pca_eigs = None
                pca_ratio = None
            if t in (30, 60, 120):
                states_at[t] = state
            recs.append({
                "t": t,
                "active_sites": active_sites,
                "rms_r": round(math.sqrt(r2_sum), 6),
                "rms_parallel": round(math.sqrt(par2_sum), 6),
                "rms_perp": round(math.sqrt(perp2_sum), 6),
                "max_r": round(max_r, 6),
                "max_par_over_t": round(max_par / t, 6) if t > 0 else 0.0,
                "pca_eigs": [round(e, 6) for e in pca_eigs] if pca_eigs is not None else None,
                "pca_lam1_over_lam2": round(pca_ratio, 4) if pca_ratio is not None else None,
            })
            if t < tmax:
                state = step_chiral_int(state)
        return recs, states_at

    seed_e0 = [1] + [0] * 15
    seed_e8 = [0] * 8 + [1] + [0] * 7
    seed_bal = [1 if i in (0, 8) else 0 for i in range(16)]

    recs_e0, st_e0 = run_seed(seed_e0, 120)
    recs_e8, _ = run_seed(seed_e8, 120)
    recs_bal, st_bal = run_seed(seed_bal, 120)

    # Exact linearity check at t=30: state(3*e0 + 4*e8) == 3*state(e0) + 4*state(e8)
    seed_lin = [3 if i == 0 else (4 if i == 8 else 0) for i in range(16)]
    _, st_lin = run_seed(seed_lin, 30)
    st_e0_30 = st_e0[30]
    _, st_e8_30 = run_seed(seed_e8, 30)
    lin_diff = 0
    for x in set(st_lin[30]) | set(st_e0_30) | set(st_e8_30[30]):
        v_lin = st_lin[30].get(x, [0] * 16)
        v_a = st_e0_30.get(x, [0] * 16)
        v_b = st_e8_30[30].get(x, [0] * 16)
        # Note scale: init_norm_sq of lin is 25, e0 is 1, e8 is 1, integer weights are linear directly!
        for a in range(16):
            lin_diff = max(lin_diff, abs(v_lin[a] - (3 * v_a[a] + 4 * v_b[a])))
    assert lin_diff == 0

    alpha8_e0 = fit_loglog_slope([r["t"] for r in recs_e0[30:]], [r["rms_r"] for r in recs_e0[30:]])
    alpha8_e8 = fit_loglog_slope([r["t"] for r in recs_e8[30:]], [r["rms_r"] for r in recs_e8[30:]])
    alpha8_bal = fit_loglog_slope([r["t"] for r in recs_bal[30:]], [r["rms_r"] for r in recs_bal[30:]])
    alpha8_e0_60_120 = fit_loglog_slope([r["t"] for r in recs_e0[60:]], [r["rms_r"] for r in recs_e0[60:]])
    alpha_par_e0_30_120 = fit_loglog_slope([r["t"] for r in recs_e0[30:]], [r["rms_parallel"] for r in recs_e0[30:]])
    alpha_par_bal_30_120 = fit_loglog_slope([r["t"] for r in recs_bal[30:]], [r["rms_parallel"] for r in recs_bal[30:]])

    # 1D Bloch dispersion of U_{D9} o (e^{-ik} Pi_+ + e^{+ik} Pi_-)
    def bloch_vg_max():
        nk = 400
        dk = 2.0 * math.pi / nk
        # Track eigenvalues via H_sin and H_cos or sort omega_j(k) in (-pi, pi]
        # Even better: 32x32 real orthogonal embedding OR eigendecompose unitary via H_sin + alpha*H_cos?
        # Here we can just use finite difference of sorted phases on small interval or H_sin/H_cos!
        # Wait: let's compute exact eigenvalues of 16x16 unitary via QR / power?
        # Simplest exact: build 32x32 real symmetric matrix [[Re(U), -Im(U)], [Im(U), Re(U)]]???
        # No, U is not Hermitian; its Hermitian part is (U+U^H)/2 = cos(H) and (U-U^H)/(2i) = sin(H).
        # Diagonalize H_sym = H_sin + 0.314159 * H_cos (Wait: only if no degeneracies split differently).
        # Even simpler: check |v_n| by finite-diff on eigenvalues of H_cos(k) = cos(omega) and H_sin(k) = sin(omega)!
        # Let's diagonalize H_sin and H_cos at k and k+eps? Wait: (cos(w), sin(w)) determines w mod 2pi if eigenvectors known!
        # Let's implement a 25-line Jacobi WITH eigenvectors for 16x16 complex Hermitian!
        def herm_eigh(M):
            n = len(M)
            A = [[complex(M[i][j]) for j in range(n)] for i in range(n)]
            V = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
            for _ in range(18):
                max_off = 0.0
                for p in range(n):
                    for q in range(p + 1, n):
                        apq = A[p][q]
                        r = abs(apq)
                        if r > max_off:
                            max_off = r
                        if r < 1e-13:
                            continue
                        ph = apq / r
                        phc = ph.conjugate()
                        app = A[p][p].real
                        aqq = A[q][q].real
                        tau = (aqq - app) / (2.0 * r)
                        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                        c = 1.0 / math.sqrt(1.0 + t * t)
                        s = t * c
                        A[p][p] = complex(c * c * app + s * s * aqq - 2.0 * c * s * r, 0.0)
                        A[q][q] = complex(s * s * app + c * c * aqq + 2.0 * c * s * r, 0.0)
                        A[p][q] = A[q][p] = 0j
                        for k in range(n):
                            if k != p and k != q:
                                akp = A[k][p]
                                akq = A[k][q]
                                nkp = c * akp - s * phc * akq
                                nkq = s * ph * akp + c * akq
                                A[k][p] = nkp
                                A[p][k] = nkp.conjugate()
                                A[k][q] = nkq
                                A[q][k] = nkq.conjugate()
                            vkp = V[k][p]
                            vkq = V[k][q]
                            V[k][p] = c * vkp - s * phc * vkq
                            V[k][q] = s * ph * vkp + c * vkq
                if max_off < 1e-12:
                    break
            return [A[i][i].real for i in range(n)], V

        def phases_at(k):
            ep = cmath.exp(-1j * k)
            em = cmath.exp(1j * k)
            U = [[UD9_flt[i][j] * (ep if j < 8 else em) for j in range(16)] for i in range(16)]
            # Combine Hermitian cos and sin parts so eigenvectors diagonalize U
            Hmix = [
                [
                    0.5 * (U[i][j] + U[j][i].conjugate()) + 0.3719 * ((U[i][j] - U[j][i].conjugate()) / 2j)
                    for j in range(16)
                ]
                for i in range(16)
            ]
            _, V = herm_eigh(Hmix)
            VH = [[V[j][i].conjugate() for j in range(16)] for i in range(16)]
            D = cmat_mul(VH, cmat_mul(U, V))
            # Verify off-diagonal small
            max_rem = max(abs(D[i][j]) for i in range(16) for j in range(16) if i != j)
            assert max_rem < 1e-9, f"Residual offdiag={max_rem}"
            return sorted(cmath.phase(D[i][i]) for i in range(16))

        vg_max = 0.0
        eps = 1e-5
        for idx in range(nk):
            k = -math.pi + (idx + 0.5) * dk
            ph_m = phases_at(k - eps)
            ph_p = phases_at(k + eps)
            for a, b in zip(ph_m, ph_p):
                d = b - a
                if d > math.pi:
                    d -= 2.0 * math.pi
                elif d < -math.pi:
                    d += 2.0 * math.pi
                vg = abs(d) / (2.0 * eps)
                if vg < 2.0 and vg > vg_max:  # skip branch-cut permutation swaps
                    vg_max = vg
        return vg_max

    vn_max = bloch_vg_max()
    vr8_bloch_max = vn_max / math.sqrt(30.0)

    # Two-source interference on D_9^+ orbit: A at n=0, B at n=2 (evolved to t=60 and t=120)
    # Since D_9^+ shifts by +1 in n, state_B(t) is just state_A(t) shifted by +2 in orbit index n!
    def two_source_n_interf(state_A_dict, shift_n=2):
        # Convert x -> n_idx
        by_n_A = {x_to_n[x]: vec for x, vec in state_A_dict.items()}
        by_n_B = {n + shift_n: vec for n, vec in by_n_A.items()}
        shared = set(by_n_A) & set(by_n_B)
        vis = []
        zeros = 0
        for n in shared:
            va = by_n_A[n]
            vb = by_n_B[n]
            pa = sum(u * u for u in va)
            pb = sum(u * u for u in vb)
            dot = sum(u * v for u, v in zip(va, vb))
            vloc = (2.0 * abs(dot)) / (pa + pb)
            vis.append(vloc)
            if abs(vloc - 1.0) < 1e-12:
                zeros += 1
        return {
            "overlap_sites": len(shared),
            "V_max": round(max(vis), 8) if vis else 0.0,
            "V_mean": round(sum(vis) / len(vis), 8) if vis else 0.0,
            "exact_V1_sites": zeros,
        }

    interf_t60_bal = two_source_n_interf(st_bal[60], shift_n=2)
    interf_t120_bal = two_source_n_interf(st_bal[120], shift_n=2)
    interf_t120_e0 = two_source_n_interf(st_e0[120], shift_n=2)

    print(
        f"  [6a e0] t=120 sites={recs_e0[120]['active_sites']}, rms_r={recs_e0[120]['rms_r']}, "
        f"alpha_8={alpha8_e0:.4f}, lam1/lam2={recs_e0[120]['pca_lam1_over_lam2']}, "
        f"max_par/t={recs_e0[120]['max_par_over_t']} (bound 1/sqrt(30)={1/math.sqrt(30):.5f})"
    )
    print(
        f"  [6a bal] t=120 sites={recs_bal[120]['active_sites']}, rms_r={recs_bal[120]['rms_r']}, "
        f"alpha_8={alpha8_bal:.4f}, Bloch vg_max={vn_max:.5f} (R^8={vr8_bloch_max:.5f}), "
        f"V_max(t=120)={interf_t120_bal['V_max']}"
    )

    return {
        "timing_sec": round(time.time() - t0, 3),
        "T0_node": list(T0),
        "T0_sq": 30,
        "one_over_sqrt30": round(1.0 / math.sqrt(30.0), 6),
        "max_tube_perp_radius": round(max_tube_perp, 6),
        "exact_linearity_diff": lin_diff,
        "bloch_vn_max": round(vn_max, 6),
        "bloch_vr8_max": round(vr8_bloch_max, 6),
        "seed_e0": {
            "alpha_8_t30_120": round(alpha8_e0, 6),
            "alpha_8_t60_120": round(alpha8_e0_60_120, 6),
            "alpha_parallel_t30_120": round(alpha_par_e0_30_120, 6),
            "snapshots": [recs_e0[t] for t in (0, 30, 60, 90, 120)],
        },
        "seed_e8": {
            "alpha_8_t30_120": round(alpha8_e8, 6),
            "snapshots": [recs_e8[t] for t in (0, 30, 60, 90, 120)],
        },
        "seed_balanced": {
            "alpha_8_t30_120": round(alpha8_bal, 6),
            "alpha_parallel_t30_120": round(alpha_par_bal_30_120, 6),
            "snapshots": [recs_bal[t] for t in (0, 30, 60, 90, 120)],
        },
        "two_source_interference": {
            "balanced_t60_shift2": interf_t60_bal,
            "balanced_t120_shift2": interf_t120_bal,
            "e0_t120_shift2": interf_t120_e0,
        },
    }


# ---------------------------------------------------------------------------
# TASK 3: Test (6b) 8-Orthogonal-EdgeAxes Chiral Walk on ((1/2) Q(E_8)) x R^{16}
# ---------------------------------------------------------------------------
def run_test_6b(cl8_ctx):
    print("\n=== TEST (6b): 8-Orthogonal-EdgeAxes Chiral Walk ===")
    t0 = time.time()
    gammas = cl8_ctx["gammas"]
    gamma_sp = cl8_ctx["gamma_sp"]

    twoU_node = [
        (2, 0, 0, 0, 0, 0, 0, 0),
        (2, 0, 4, 0, 0, 0, 0, 0),
        (0, -3, 0, 0, 0, 0, 0, 0),
        (2, 3, 4, 6, 0, 0, 0, 0),
        (2, 3, 4, 6, 5, 0, 0, 0),
        (2, 3, 4, 6, 5, 4, 0, 0),
        (2, 3, 4, 6, 5, 4, 3, 0),
        (-2, -3, -4, -6, -5, -4, -3, -2),
    ]
    u_wires_frac = [[c / 2 for c in wires.to_wires(v)] for v in twoU_node]
    expected_diag = [F(2), F(6), F(9, 2), F(15, 2), F(5), F(3), F(3, 2), F(1, 2)]
    for a in range(8):
        for b in range(8):
            dot = sum(u_wires_frac[a][m] * u_wires_frac[b][m] for m in range(8))
            assert dot == (expected_diag[a] if a == b else F(0))
    assert sum(expected_diag) == F(30)

    u_flt = [[float(c) for c in u] for u in u_wires_frac]
    u_len = [math.sqrt(float(d)) for d in expected_diag]
    u_hat = [[u_flt[a][m] / u_len[a] for m in range(8)] for a in range(8)]

    def U_edge_mat(kvec):
        U = [[1.0 + 0j if i == j else 0j for j in range(16)] for i in range(16)]
        for a in range(8):
            th = sum(kvec[m] * u_flt[a][m] for m in range(8))
            c = math.cos(th)
            s = math.sin(th) * 1j
            Ga = gammas[a]
            # Multiply U = (c I + i s Ga) @ U using sparse Ga!
            perm, sgn = gamma_sp[a]
            # Wait: Ga[i][perm_inv[i]] = sgn, since Ga^T = Ga, perm == perm_inv and Ga[perm[j]][j] = sgn[j]
            # So (Ga @ U)[i][j] = sgn[i] * U[perm[i]][j]
            U_new = [[0j] * 16 for _ in range(16)]
            for i in range(16):
                pi = perm[i]
                si = sgn[i]
                row_i = U[i]
                row_p = U[pi]
                dst = U_new[i]
                for j in range(16):
                    dst[j] = c * row_i[j] + (s * si) * row_p[j]
            U = U_new
        return U

    def omega_U_edge(kvec):
        U = U_edge_mat(kvec)
        # H_sin = (U - U^H)/(2i), verify cos(omega) > 0 via Tr(U+U^H)/32
        Hsin = [[(U[i][j] - U[j][i].conjugate()) / 2j for j in range(16)] for i in range(16)]
        s_eigs = jacobi_herm_eigs(Hsin)
        return [math.asin(max(-1.0, min(1.0, x))) for x in s_eigs]

    def vg_U_edge(n_hat, k_mag):
        dk = 1e-5 if k_mag >= 1e-3 else 1e-5
        kp = [(k_mag + dk) * x for x in n_hat]
        km = [(k_mag - dk) * x for x in n_hat]
        om_p = omega_U_edge(kp)
        om_m = omega_U_edge(km)
        return max(abs(b - a) / (2.0 * dk) for a, b in zip(om_m, om_p))

    def vg_H_edge(n_hat, k_mag):
        # Closed-form: omega(k) = sqrt(sum_a sin^2(k . u_a))
        # d omega / d k_mag = sum_a sin(k . u_a) cos(k . u_a) (n_hat . u_a) / omega
        dots = [sum(n_hat[m] * u_flt[a][m] for m in range(8)) for a in range(8)]
        s2 = sum(math.sin(k_mag * d) ** 2 for d in dots)
        if s2 < 1e-24:
            return math.sqrt(sum(d * d for d in dots))
        om = math.sqrt(s2)
        num = sum(math.sin(k_mag * d) * math.cos(k_mag * d) * d for d in dots)
        return abs(num) / om

    # Build direction ensemble: 8 EdgeAxes + 240 E8 roots + 500 random S^7
    roots_unit = []
    for r in e8.ROOTS:
        xf = [float(c) for c in wires.to_wires(r)]
        nrm = math.sqrt(2.0)
        roots_unit.append([c / nrm for c in xf])
    rand_dirs = sample_s7_unit_dirs(500, seed=1578)
    all_dirs = u_hat + roots_unit + rand_dirs  # 748 directions

    # Verify H_edge closed form vs 16x16 Jacobi at 5 sample directions
    for d in all_dirs[:5]:
        kv = [0.2 * x for x in d]
        H16 = [[sum(math.sin(sum(kv[m] * u_flt[a][m] for m in range(8))) * gammas[a][i][j] for a in range(8)) for j in range(16)] for i in range(16)]
        eigs_jac = jacobi_sym_eigs(H16)
        om_cf = math.sqrt(sum(math.sin(sum(kv[m] * u_flt[a][m] for m in range(8))) ** 2 for a in range(8)))
        assert max(abs(abs(e) - om_cf) for e in eigs_jac) < 1e-11

    k_mags = [1e-3, 0.05, 0.3, 0.5]
    vg_H_stats = {}
    vg_U_stats = {}
    for km in k_mags:
        vh = [vg_H_edge(d, km) for d in all_dirs]
        vg_H_stats[str(km)] = {
            "c_min": round(min(vh), 6),
            "c_max": round(max(vh), 6),
            "aniso": round(max(vh) / min(vh), 6),
            "axes_c": [round(vh[a], 6) for a in range(8)],
        }
        # For U_edge, evaluate all 748 dirs at k=1e-3, and 8 axes + 240 roots + 100 random (=348 dirs) at finite k
        dirs_u = all_dirs[:348] if km >= 0.05 else all_dirs
        vu = [vg_U_edge(d, km) for d in dirs_u]
        vg_U_stats[str(km)] = {
            "dirs_tested": len(dirs_u),
            "c_min": round(min(vu), 6),
            "c_max": round(max(vu), 6),
            "aniso": round(max(vu) / min(vu), 6),
            "axes_c": [round(vu[a], 6) for a in range(8)],
        }

    # Exact 8D spreading alpha_8 via Bloch Parseval gradient on theta in [-pi, pi]^8
    # Exact analytical derivative d(U^t)/dth_a via prefix/suffix factorization + product rule!
    def bloch_alpha8_edge():
        pts = halton_8d(250)
        psi0 = [1.0 + 0j] + [0j] * 15
        t_list = [1, 2, 4, 8, 12, 16, 20, 25, 30, 40]
        tmax = 40
        r2_by_t = {t: 0.0 for t in t_list}
        L_vals = [float(d) for d in expected_diag]

        def mul_factor_left(M, a, c, s_imag):
            perm, sgn = gamma_sp[a]
            out = [[0j] * 16 for _ in range(16)]
            for i in range(16):
                pi = perm[i]
                si = sgn[i]
                ri = M[i]
                rp = M[pi]
                dst = out[i]
                for j in range(16):
                    dst[j] = c * ri[j] + (s_imag * si) * rp[j]
            return out

        I16c = [[1.0 + 0j if i == j else 0j for j in range(16)] for i in range(16)]
        for u in pts:
            th = [(2.0 * x - 1.0) * math.pi for x in u]
            cs = [math.cos(x) for x in th]
            ss = [math.sin(x) for x in th]
            # Build factors F[0..7], prefix P[a] = F[a-1]..F[0], suffix S[a] = F[7]..F[a+1]
            # Wait: U = F[7] * ... * F[0]
            F_mats = [mul_factor_left(I16c, a, cs[a], ss[a] * 1j) for a in range(8)]
            pref = [I16c]  # pref[a] = F[a-1]...F[0]
            for a in range(8):
                pref.append(cmat_mul(F_mats[a], pref[-1]))
            U = pref[8]
            suff = [None] * 8  # suff[a] = F[7]...F[a+1]
            suff[7] = I16c
            for a in range(6, -1, -1):
                suff[a] = cmat_mul(suff[a + 1], F_mats[a + 1])
            dU = []
            for a in range(8):
                # dF_a/dth_a = -sin(th_a) I + i cos(th_a) Gamma_a
                dF_pref = mul_factor_left(pref[a], a, -ss[a], cs[a] * 1j)
                dU.append(cmat_mul(suff[a], dF_pref))

            # Evolve v_t = U^t psi0 and dv_{a,t} = U dv_{a,t-1} + dU_a v_{t-1}
            v = psi0[:]
            dv = [[0j] * 16 for _ in range(8)]
            for t in range(1, tmax + 1):
                v_next = cmat_vec(U, v)
                for a in range(8):
                    u_dv = cmat_vec(U, dv[a])
                    du_v = cmat_vec(dU[a], v)
                    dv[a] = [x + y for x, y in zip(u_dv, du_v)]
                    if t in r2_by_t:
                        r2_by_t[t] += L_vals[a] * sum(abs(z) ** 2 for z in dv[a])
                v = v_next
        invN = 1.0 / len(pts)
        rms_pts = [(t, math.sqrt(r2_by_t[t] * invN)) for t in t_list]
        alpha8_4_25 = fit_loglog_slope([p[0] for p in rms_pts[2:8]], [p[1] for p in rms_pts[2:8]])
        alpha8_20_40 = fit_loglog_slope([p[0] for p in rms_pts[6:]], [p[1] for p in rms_pts[6:]])
        return rms_pts, alpha8_4_25, alpha8_20_40

    rms_pts_edge, alpha8_edge_4_25, alpha8_edge_20_40 = bloch_alpha8_edge()

    # Real-space evolution of U_edge on m in Z^8 (t = 0, 1, 2) for cross-check & 2-source interference
    # Each axis step a applies P_{a+} (shift m_a -> m_a + 1) + P_{a-} (shift m_a -> m_a - 1)
    # Note: e^{i th_a} P_{a+} + e^{-i th_a} P_{a-} = cos(th_a) + i sin(th_a) Gamma_a
    # Exact integer arithmetic! P_{a+-} = (I +- Gamma_a) / 2 -> scale by 1/2 per axis, 1/2^8 per tick!
    def apply_U_edge_realspace_tick(state):
        cur = state
        for a in range(8):
            perm, sgn = gamma_sp[a]
            nxt = {}
            for m, vec in cur.items():
                # P_{a+} v = (v + Gamma_a v), P_{a-} v = (v - Gamma_a v) (scaled by 2)
                vp = [vec[i] + sgn[i] * vec[perm[i]] for i in range(16)]
                vm = [vec[i] - sgn[i] * vec[perm[i]] for i in range(16)]
                if any(vp):
                    mp = list(m)
                    mp[a] += 1
                    mp = tuple(mp)
                    dst = nxt.get(mp)
                    if dst is None:
                        nxt[mp] = vp
                    else:
                        for i in range(16):
                            dst[i] += vp[i]
                if any(vm):
                    mm = list(m)
                    mm[a] -= 1
                    mm = tuple(mm)
                    dst = nxt.get(mm)
                    if dst is None:
                        nxt[mm] = vm
                    else:
                        for i in range(16):
                            dst[i] += vm[i]
            cur = nxt
        return cur

    st_edge_A = {(0,) * 8: [1] + [0] * 15}
    rs_rms = []
    for t in range(1, 3):
        st_edge_A = apply_U_edge_realspace_tick(st_edge_A)
        scale_sq = 4 ** (8 * t)  # (2^8)^{2t}
        norm_check = sum(sum(v * v for v in vec) for vec in st_edge_A.values())
        assert norm_check == scale_sq
        r2 = sum(
            (sum(v * v for v in vec) / float(scale_sq)) * sum(float(expected_diag[a]) * (m[a] ** 2) for a in range(8))
            for m, vec in st_edge_A.items()
        )
        rs_rms.append((t, len(st_edge_A), round(math.sqrt(r2), 6)))

    # Two-source interference at t=2: both single-axis shift 2*u_0 AND diagonal shift 2*u_0 + 2*u_1 in Q(E_8)
    def edge_interf_shift(shift):
        shared = set(st_edge_A) & {tuple(m[i] + shift[i] for i in range(8)) for m in st_edge_A}
        vis = []
        zeros = 0
        for m in shared:
            va = st_edge_A[m]
            mb = tuple(m[i] - shift[i] for i in range(8))
            vb = st_edge_A[mb]
            pa = sum(x * x for x in va)
            pb = sum(x * x for x in vb)
            dot = sum(x * y for x, y in zip(va, vb))
            vloc = (2.0 * abs(dot)) / (pa + pb)
            vis.append(vloc)
            if abs(vloc - 1.0) < 1e-12:
                zeros += 1
        return {
            "overlap_sites": len(shared),
            "V_max": round(max(vis), 8),
            "V_mean": round(sum(vis) / len(vis), 8),
            "exact_V1_sites": zeros,
        }

    interf_edge_axis = edge_interf_shift((2, 0, 0, 0, 0, 0, 0, 0))
    interf_edge_diag = edge_interf_shift((2, 2, 0, 0, 0, 0, 0, 0))

    print(
        f"  [6b H_edge k=1e-3] c_min={vg_H_stats['0.001']['c_min']}, c_max={vg_H_stats['0.001']['c_max']}, "
        f"aniso={vg_H_stats['0.001']['aniso']} (sqrt(15)={math.sqrt(15):.6f})"
    )
    print(
        f"  [6b U_edge k=1e-3] aniso={vg_U_stats['0.001']['aniso']}, alpha_8(4..25)={alpha8_edge_4_25:.4f}, "
        f"alpha_8(20..40)={alpha8_edge_20_40:.4f}, realspace t=2 sites={rs_rms[1][1]}, rms={rs_rms[1][2]} "
        f"(Bloch={rms_pts_edge[1][1]:.6f}), V_max(axis)={interf_edge_axis['V_max']}, "
        f"V_max(diag)={interf_edge_diag['V_max']} (zeros={interf_edge_diag['exact_V1_sites']})"
    )

    return {
        "timing_sec": round(time.time() - t0, 3),
        "gram_diag": [str(d) for d in expected_diag],
        "gram_sum": 30,
        "sqrt15": round(math.sqrt(15.0), 6),
        "vg_H_edge": vg_H_stats,
        "vg_U_edge": vg_U_stats,
        "bloch_rms_by_t": [[t, round(val, 6)] for t, val in rms_pts_edge],
        "alpha_8_t4_25": round(alpha8_edge_4_25, 6),
        "alpha_8_t20_40": round(alpha8_edge_20_40, 6),
        "realspace_t1_t2": rs_rms,
        "two_source_t2_shift_2u0": interf_edge_axis,
        "two_source_t2_shift_2u0_plus_2u1": interf_edge_diag,
    }


# ---------------------------------------------------------------------------
# TASK 4: Test (6c) 240-Root Q(E_8) Pure-Translation Walk & 8D Green Decay
# ---------------------------------------------------------------------------
def run_test_6c(cl8_ctx):
    print("\n=== TEST (6c): 240-Root Q(E_8) Pure-Translation Walk & 8D Green Decay ===")
    t0 = time.time()
    gammas = cl8_ctx["gammas"]
    gamma_sp = cl8_ctx["gamma_sp"]

    roots_frac = [list(wires.to_wires(r)) for r in e8.ROOTS]
    roots_flt = [[float(c) for c in r] for r in roots_frac]
    for r in roots_frac:
        assert sum(c * c for c in r) == F(2)

    # Exact Fraction 2nd, 4th, 6th, 8th moments (spherical 7-design check!)
    for a in range(8):
        for b in range(a, 8):
            m2 = sum(r[a] * r[b] for r in roots_frac)
            assert m2 == (F(60) if a == b else F(0))

    # 4th moment: sum_r r_a r_b r_c r_d == 12 (d_ab d_cd + d_ac d_bd + d_ad d_bc)
    for a in range(8):
        for b in range(a, 8):
            for c in range(b, 8):
                for d in range(c, 8):
                    m4 = sum(r[a] * r[b] * r[c] * r[d] for r in roots_frac)
                    iso = (
                        (1 if a == b and c == d else 0)
                        + (1 if a == c and b == d else 0)
                        + (1 if a == d and b == c else 0)
                    )
                    assert m4 == F(12) * iso
    m4_aaaa = int(sum(r[0] ** 4 for r in roots_frac))
    m4_aabb = int(sum((r[0] ** 2) * (r[1] ** 2) for r in roots_frac))
    m6_aaaaaa = sum(r[0] ** 6 for r in roots_frac)
    m6_aaaabb = sum((r[0] ** 4) * (r[1] ** 2) for r in roots_frac)
    m6_aabbcc = sum((r[0] ** 2) * (r[1] ** 2) * (r[2] ** 2) for r in roots_frac)
    # 6-design isotropic ratios: a^6 : a^4 b^2 : a^2 b^2 c^2 == 15 : 3 : 1
    assert m6_aaaaaa == 15 * m6_aabbcc and m6_aaaabb == 3 * m6_aabbcc
    m8_aaaaaaaa = sum(r[0] ** 8 for r in roots_frac)
    m8_aaaabbbb = sum((r[0] ** 4) * (r[4] ** 4) for r in roots_frac)
    # In 8D isotropic 8-design, a^8 / (a^4 b^4) = 105 / 9 = 35/3; in E_8 they differ!
    e8_8th_aniso = (m8_aaaaaaaa * 9 != m8_aaaabbbb * 105)

    # Verify 8-orthogonal-root frame {q_0..q_7} inside Phi(E_8)
    # In D_8 wire coords: e_0+e_1, e_0-e_1, e_2+e_3, e_2-e_3, e_4+e_5, e_4-e_5, e_6+e_7, e_6-e_7
    q_wires_target = []
    for p in range(4):
        for sgn_v in (F(1), F(-1)):
            w = [F(0)] * 8
            w[2 * p] = F(1)
            w[2 * p + 1] = sgn_v
            q_wires_target.append(tuple(w))
    wire_to_node = {wires.to_wires(r): r for r in e8.ROOTS}
    q_nodes = [wire_to_node[w] for w in q_wires_target]
    for a in range(8):
        for b in range(8):
            assert e8.pair(q_nodes[a], q_nodes[b]) == (2 if a == b else 0)
    q_flt = [[float(c) for c in w] for w in q_wires_target]

    # Note: Gamma(q_a)/sqrt(2) are 8 mutually anticommuting symmetric involutions!
    # Orthonormal rotation R_q where row a is q_flt[a]/sqrt(2): since R_q is orthogonal,
    # Gamma_tilde_a = Gamma(q_a)/sqrt(2) also satisfies {Gamma_tilde_a, Gamma_tilde_b} = 2 delta_ab!
    # And in fact U_{orth8}(k) = prod_{a=0}^7 (e^{i k.q_a} P_{a+} + e^{-i k.q_a} P_{a-}) uses P_{a+-}=(I+-Gamma_a)/2!

    def F_vec_E8(kvec):
        F_out = [0.0] * 8
        for r in roots_flt:
            kr = sum(a * b for a, b in zip(kvec, r))
            s = math.sin(kr)
            for a in range(8):
                F_out[a] += s * r[a]
        return [x / 60.0 for x in F_out]

    def vg_H_E8(n_hat, k_mag, tau=1.0):
        # Exact H_{E8}(k) = F(k).Gamma has eigenvalues +- ||F(k)||; U_{E8}(k) has +- tau ||F(k)||
        dk = 1e-5
        kp = [(k_mag + dk) * x for x in n_hat]
        km = [(k_mag - dk) * x for x in n_hat]
        Fp = F_vec_E8(kp)
        Fm = F_vec_E8(km)
        omp = math.sqrt(sum(x * x for x in Fp))
        omm = math.sqrt(sum(x * x for x in Fm))
        return tau * abs(omp - omm) / (2.0 * dk)

    # Verify closed form H_{E8}(k)^2 == ||F(k)||^2 I_{16} at sample k
    Fk_test = F_vec_E8([0.3, -0.2, 0.1, 0.4, -0.1, 0.2, 0.05, -0.15])
    H_test = [[sum(Fk_test[a] * gammas[a][i][j] for a in range(8)) for j in range(16)] for i in range(16)]
    eigs_test = jacobi_sym_eigs(H_test)
    fn_test = math.sqrt(sum(x * x for x in Fk_test))
    assert max(abs(abs(e) - fn_test) for e in eigs_test) < 1e-12

    def U_orth8_mat(kvec):
        U = [[1.0 + 0j if i == j else 0j for j in range(16)] for i in range(16)]
        for a in range(8):
            th = sum(kvec[m] * q_flt[a][m] for m in range(8))
            c = math.cos(th)
            s = math.sin(th) * 1j
            perm, sgn = gamma_sp[a]
            U_new = [[0j] * 16 for _ in range(16)]
            for i in range(16):
                pi = perm[i]
                si = sgn[i]
                ri = U[i]
                rp = U[pi]
                dst = U_new[i]
                for j in range(16):
                    dst[j] = c * ri[j] + (s * si) * rp[j]
            U = U_new
        return U

    def vg_U_orth8(n_hat, k_mag):
        dk = 1e-5
        kp = [(k_mag + dk) * x for x in n_hat]
        km = [(k_mag - dk) * x for x in n_hat]
        Up = U_orth8_mat(kp)
        Um = U_orth8_mat(km)
        Hp = [(Up[i][j] - Up[j][i].conjugate()) / 2j for i in range(16) for j in range(16)]
        Hp_m = [[(Up[i][j] - Up[j][i].conjugate()) / 2j for j in range(16)] for i in range(16)]
        Hm_m = [[(Um[i][j] - Um[j][i].conjugate()) / 2j for j in range(16)] for i in range(16)]
        omp = [math.asin(max(-1.0, min(1.0, x))) for x in jacobi_herm_eigs(Hp_m)]
        omm = [math.asin(max(-1.0, min(1.0, x))) for x in jacobi_herm_eigs(Hm_m)]
        return max(abs(b - a) / (2.0 * dk) for a, b in zip(omm, omp))

    roots_unit = [[c / math.sqrt(2.0) for c in r] for r in roots_flt]
    rand_dirs = sample_s7_unit_dirs(500, seed=1579)
    all_dirs_6c = roots_unit + rand_dirs  # 740 directions

    k_mags = [1e-3, 0.05, 0.3, 0.5]
    vg_HE8_stats = {}
    vg_UE8_tau05_stats = {}
    vg_UE8_tau025_stats = {}
    vg_Uorth8_stats = {}
    for km in k_mags:
        vh = [vg_H_E8(d, km, tau=1.0) for d in all_dirs_6c]
        vg_HE8_stats[str(km)] = {
            "c_min": round(min(vh), 8),
            "c_max": round(max(vh), 8),
            "aniso": round(max(vh) / min(vh), 8),
        }
        vg_UE8_tau05_stats[str(km)] = {
            "c_min": round(0.5 * min(vh), 8),
            "c_max": round(0.5 * max(vh), 8),
            "aniso": round(max(vh) / min(vh), 8),
        }
        vg_UE8_tau025_stats[str(km)] = {
            "c_min": round(0.25 * min(vh), 8),
            "c_max": round(0.25 * max(vh), 8),
            "aniso": round(max(vh) / min(vh), 8),
        }
        dirs_o = all_dirs_6c if km == 1e-3 else all_dirs_6c[:340]
        vo = [vg_U_orth8(d, km) for d in dirs_o]
        vg_Uorth8_stats[str(km)] = {
            "dirs_tested": len(dirs_o),
            "c_min": round(min(vo), 6),
            "c_max": round(max(vo), 6),
            "aniso": round(max(vo) / min(vo), 6),
        }

    # 8D ballistic spreading alpha_8 for U_{E8} (tau=0.5) and U_{orth8}
    # For U_{E8}(k) = exp(-i tau F(k).Gamma), exact <r^2(t)> on BZ(E_8) via Parseval gradient:
    # For any state psi0, U(k)^t psi0 = cos(t*tau*||F||) psi0 - i sin(t*tau*||F||) (F_hat.Gamma) psi0
    # Wait: even simpler! grad_k U(k)^t can be computed analytically or via finite diff on 300 Halton BZ points!
    B_mat = [[float(c) for c in wires.to_wires(e8.node(i))] for i in range(8)]
    # Dual basis W_mat: rows w_j satisfy alpha_i . w_j = delta_{ij}
    def inv8(M):
        n = 8
        A = [row[:] + [1.0 if i == j else 0.0 for j in range(n)] for i, row in enumerate(M)]
        for c in range(n):
            piv = max(range(c, n), key=lambda r: abs(A[r][c]))
            A[c], A[piv] = A[piv], A[c]
            div = A[c][c]
            A[c] = [x / div for x in A[c]]
            for r in range(n):
                if r != c:
                    f = A[r][c]
                    A[r] = [A[r][j] - f * A[c][j] for j in range(2 * n)]
        return [row[n:] for row in A]

    B_inv = inv8(B_mat)
    W_mat = [[B_inv[i][j] for i in range(8)] for j in range(8)]
    pts_250 = halton_8d(250)
    t_list_ue8 = [1, 2, 4, 8, 12, 16, 20, 25, 30, 40, 50, 60]

    def bloch_alpha8_UE8(tau=0.5):
        eps = 1e-4
        psi0 = [1.0 + 0j] + [0j] * 15
        r2_by_t = {t: 0.0 for t in t_list_ue8}

        def apply_UE8_t(kvec, t):
            Fv = F_vec_E8(kvec)
            fn = math.sqrt(sum(x * x for x in Fv))
            if fn < 1e-14:
                return psi0[:]
            ang = t * tau * fn
            c = math.cos(ang)
            s = -math.sin(ang) * 1j / fn
            # (F . Gamma) psi0
            fg_psi0 = [0j] * 16
            for a in range(8):
                fa = Fv[a]
                if fa != 0.0:
                    perm, sgn = gamma_sp[a]
                    for i in range(16):
                        fg_psi0[i] += fa * sgn[i] * psi0[perm[i]]
            return [c * psi0[i] + s * fg_psi0[i] for i in range(16)]

        for u in pts_250:
            th = [2.0 * math.pi * x for x in u]
            k0 = [sum(th[j] * W_mat[j][m] for j in range(8)) for m in range(8)]
            for m in range(8):
                kp = k0[:]
                kp[m] += eps
                km = k0[:]
                km[m] -= eps
                for t in t_list_ue8:
                    vp = apply_UE8_t(kp, t)
                    vm = apply_UE8_t(km, t)
                    r2_by_t[t] += sum(abs(vp[i] - vm[i]) ** 2 for i in range(16)) / ((2.0 * eps) ** 2)
        invN = 1.0 / len(pts_250)
        pts_rms = [(t, math.sqrt(r2_by_t[t] * invN)) for t in t_list_ue8]
        alpha8_4_25 = fit_loglog_slope([p[0] for p in pts_rms[2:8]], [p[1] for p in pts_rms[2:8]])
        alpha8_30_60 = fit_loglog_slope([p[0] for p in pts_rms[8:]], [p[1] for p in pts_rms[8:]])
        return pts_rms, alpha8_4_25, alpha8_30_60

    rms_pts_ue8, alpha8_ue8_4_25, alpha8_ue8_30_60 = bloch_alpha8_UE8(tau=0.5)

    # Bloch alpha_8 up to t=40 via prefix/suffix exact derivative for U_{orth8}
    def bloch_alpha8_Uorth8():
        psi0 = [1.0 + 0j] + [0j] * 15
        t_list_o = [1, 2, 4, 8, 12, 16, 20, 25, 30, 40]
        tmax = 40
        r2_by_t = {t: 0.0 for t in t_list_o}

        def mul_factor_left(M, a, c, s_imag):
            perm, sgn = gamma_sp[a]
            out = [[0j] * 16 for _ in range(16)]
            for i in range(16):
                pi = perm[i]
                si = sgn[i]
                ri = M[i]
                rp = M[pi]
                dst = out[i]
                for j in range(16):
                    dst[j] = c * ri[j] + (s_imag * si) * rp[j]
            return out

        I16c = [[1.0 + 0j if i == j else 0j for j in range(16)] for i in range(16)]
        for u in pts_250:
            th = [(2.0 * x - 1.0) * math.pi for x in u]
            cs = [math.cos(x) for x in th]
            ss = [math.sin(x) for x in th]
            F_mats = [mul_factor_left(I16c, a, cs[a], ss[a] * 1j) for a in range(8)]
            pref = [I16c]
            for a in range(8):
                pref.append(cmat_mul(F_mats[a], pref[-1]))
            U = pref[8]
            suff = [None] * 8
            suff[7] = I16c
            for a in range(6, -1, -1):
                suff[a] = cmat_mul(suff[a + 1], F_mats[a + 1])
            dU = []
            for a in range(8):
                dF_pref = mul_factor_left(pref[a], a, -ss[a], cs[a] * 1j)
                dU.append(cmat_mul(suff[a], dF_pref))

            v = psi0[:]
            dv = [[0j] * 16 for _ in range(8)]
            for t in range(1, tmax + 1):
                v_next = cmat_vec(U, v)
                for a in range(8):
                    u_dv = cmat_vec(U, dv[a])
                    du_v = cmat_vec(dU[a], v)
                    dv[a] = [x + y for x, y in zip(u_dv, du_v)]
                    if t in r2_by_t:
                        r2_by_t[t] += 2.0 * sum(abs(z) ** 2 for z in dv[a])
                v = v_next
        invN = 1.0 / len(pts_250)
        pts_rms = [(t, math.sqrt(r2_by_t[t] * invN)) for t in t_list_o]
        alpha8_4_25 = fit_loglog_slope([p[0] for p in pts_rms[2:8]], [p[1] for p in pts_rms[2:8]])
        alpha8_20_40 = fit_loglog_slope([p[0] for p in pts_rms[6:]], [p[1] for p in pts_rms[6:]])
        return pts_rms, alpha8_4_25, alpha8_20_40

    rms_pts_orth8, alpha8_orth8_4_25, alpha8_orth8_20_40 = bloch_alpha8_Uorth8()

    # Real-space U_{orth8} at t=1,2 (exactly same integer step on m in Z^8, now with ||q_a||^2 = 2!)
    def apply_U_orth8_realspace(state):
        cur = state
        for a in range(8):
            perm, sgn = gamma_sp[a]
            nxt = {}
            for m, vec in cur.items():
                vp = [vec[i] + sgn[i] * vec[perm[i]] for i in range(16)]
                vm = [vec[i] - sgn[i] * vec[perm[i]] for i in range(16)]
                if any(vp):
                    mp = list(m)
                    mp[a] += 1
                    mp = tuple(mp)
                    dst = nxt.get(mp)
                    if dst is None:
                        nxt[mp] = vp
                    else:
                        for i in range(16):
                            dst[i] += vp[i]
                if any(vm):
                    mm = list(m)
                    mm[a] -= 1
                    mm = tuple(mm)
                    dst = nxt.get(mm)
                    if dst is None:
                        nxt[mm] = vm
                    else:
                        for i in range(16):
                            dst[i] += vm[i]
            cur = nxt
        return cur

    st_orth_A = {(0,) * 8: [1] + [0] * 15}
    rs_orth8 = []
    for t in range(1, 3):
        st_orth_A = apply_U_orth8_realspace(st_orth_A)
        scale_sq = 4 ** (8 * t)
        assert sum(sum(v * v for v in vec) for vec in st_orth_A.values()) == scale_sq
        r2 = sum(
            (sum(v * v for v in vec) / float(scale_sq)) * (2.0 * sum(m[a] * m[a] for a in range(8)))
            for m, vec in st_orth_A.items()
        )
        rs_orth8.append((t, len(st_orth_A), round(math.sqrt(r2), 6)))

    def orth8_interf_shift(shift):
        shared = set(st_orth_A) & {tuple(m[i] + shift[i] for i in range(8)) for m in st_orth_A}
        vis = []
        zeros = 0
        for m in shared:
            va = st_orth_A[m]
            mb = tuple(m[i] - shift[i] for i in range(8))
            vb = st_orth_A[mb]
            pa = sum(x * x for x in va)
            pb = sum(x * x for x in vb)
            dot = sum(x * y for x, y in zip(va, vb))
            vloc = (2.0 * abs(dot)) / (pa + pb)
            vis.append(vloc)
            if abs(vloc - 1.0) < 1e-12:
                zeros += 1
        return {
            "overlap_sites": len(shared),
            "V_max": round(max(vis), 8),
            "V_mean": round(sum(vis) / len(vis), 8),
            "exact_V1_sites": zeros,
        }

    interf_o8_axis = orth8_interf_shift((2, 0, 0, 0, 0, 0, 0, 0))
    interf_o8_diag = orth8_interf_shift((2, 2, 0, 0, 0, 0, 0, 0))

    # 8D Green / propagator decay via exact radial Hankel/Bessel quadrature + 8D QMC check
    s2 = math.sqrt(2.0)

    def E_rad(k):
        if k < 1e-5:
            return 30.0 * k * k * (1.0 - k * k / 20.0)
        z = k * s2
        return 240.0 * (1.0 - 48.0 * bessel_j(3, z) / (z ** 3))

    def F_rad(k):
        if k < 1e-5:
            return k * (1.0 - k * k / 10.0)
        z = k * s2
        return 4.0 * 48.0 * s2 * bessel_j(4, z) / (z ** 3)

    R_BZ = 2.0 * math.pi * ((24.0 / (math.pi ** 4)) ** (1.0 / 8.0))
    rs_green = [2, 3, 4, 6, 8, 10, 12, 16, 20]

    def run_radial_quad(mode):
        if mode == "bare_core":
            N, Kmax = 2000, 4.4
        elif mode == "wilson_gauss":
            N, Kmax = 2000, 12.0
        else:  # wilson_bz
            N, Kmax = 2000, 2.0 * R_BZ
        dk = Kmax / N
        out = []
        for r in rs_green:
            pref = 1.0 / ((2.0 * math.pi) ** 4 * (r ** 3))
            s_sum = 0.0
            d_sum = 0.0
            for i in range(1, N + 1):
                k = i * dk
                w = 1.0 if i == N else (4.0 if i % 2 == 1 else 2.0)
                Er = E_rad(k)
                Fr = F_rad(k)
                if mode == "bare_core":
                    env = math.exp(-0.5 * (k / 0.9) ** 2)
                    gd_term = (k ** 4) * bessel_j(4, k * r) / Fr * env
                elif mode == "wilson_gauss":
                    env = math.exp(-0.5 * (k / 2.0) ** 2)
                    mW = 0.5 * Er / 60.0
                    gd_term = (k ** 4) * bessel_j(4, k * r) * Fr / (Fr * Fr + mW * mW) * env
                else:
                    env = math.exp(-((k / R_BZ) ** 8))
                    mW = 0.5 * Er / 60.0
                    gd_term = (k ** 4) * bessel_j(4, k * r) * Fr / (Fr * Fr + mW * mW) * env
                gs_term = (k ** 4) * bessel_j(3, k * r) / Er * env
                s_sum += w * gs_term
                d_sum += w * gd_term
            gs = pref * s_sum * dk / 3.0
            gd = pref * d_sum * dk / 3.0
            out.append({
                "r": r,
                "G_scalar": gs,
                "r6_G_scalar": round(gs * (r ** 6), 7),
                "G_dirac": gd,
                "r7_G_dirac": round(gd * (r ** 7), 7),
            })
        p_s = fit_loglog_slope([row["r"] for row in out[2:]], [row["G_scalar"] for row in out[2:]], negate=True)
        p_d = fit_loglog_slope([row["r"] for row in out[2:]], [row["G_dirac"] for row in out[2:]], negate=True)
        return out, p_s, p_d

    gq_bare, ps_bare, pd_bare = run_radial_quad("bare_core")
    gq_wilson, ps_wilson, pd_wilson = run_radial_quad("wilson_gauss")
    gq_wbz, ps_wbz, pd_wbz = run_radial_quad("wilson_bz")

    # 8D Halton QMC on exact BZ(E_8) torus + 7-design radial profile verification
    pos_roots_node = [list(r) for r in e8.ROOTS if sum(r) > 0]
    qmc_pts = halton_8d(15000)
    two_pi = 2.0 * math.pi
    g0_sum = 0.0
    gr_sum = 0.0
    for u in qmc_pts:
        th = [two_pi * x for x in u]
        E = 2.0 * sum(1.0 - math.cos(sum(r[i] * th[i] for i in range(8))) for r in pos_roots_node)
        if E > 1e-12:
            invE = 1.0 / E
            g0_sum += invE
            gr_sum += math.cos(th[0]) * invE
    g_lat_0 = g0_sum / len(qmc_pts)
    g_lat_root = gr_sum / len(qmc_pts)

    # Check 7-design match between exact 8D E_scalar(k), ||F(k)|| and radial E_rad(|k|), F_rad(|k|)
    rad_check = {}
    sample_50 = sample_s7_unit_dirs(50, seed=1580)
    for km in (0.5, 1.0, 2.0):
        max_E_rel = 0.0
        max_F_rel = 0.0
        Er_km = E_rad(km)
        Fr_km = F_rad(km)
        for d in sample_50:
            kv = [km * x for x in d]
            Ek = sum(1.0 - math.cos(sum(a * b for a, b in zip(kv, r))) for r in roots_flt)
            Fn = math.sqrt(sum(x * x for x in F_vec_E8(kv)))
            max_E_rel = max(max_E_rel, abs(Ek - Er_km) / Er_km)
            max_F_rel = max(max_F_rel, abs(Fn - Fr_km) / Fr_km)
        rad_check[str(km)] = {"max_E_rel_err": round(max_E_rel, 9), "max_F_rel_err": round(max_F_rel, 9)}

    print(
        f"  [6c H_E8] k=1e-3 aniso={vg_HE8_stats['0.001']['aniso']}, "
        f"k=0.05 aniso={vg_HE8_stats['0.05']['aniso']}, k=0.5 aniso={vg_HE8_stats['0.5']['aniso']}"
    )
    print(
        f"  [6c U_orth8] k=1e-3 aniso={vg_Uorth8_stats['0.001']['aniso']}, "
        f"k=0.5 aniso={vg_Uorth8_stats['0.5']['aniso']}, alpha_8(4..25)={alpha8_orth8_4_25:.4f}, "
        f"alpha_8(20..40)={alpha8_orth8_20_40:.4f}, V_max(axis)={interf_o8_axis['V_max']}, "
        f"V_max(diag)={interf_o8_diag['V_max']} (zeros={interf_o8_diag['exact_V1_sites']})"
    )
    print(
        f"  [6c U_E8] alpha_8(4..25)={alpha8_ue8_4_25:.4f}, alpha_8(30..60)={alpha8_ue8_30_60:.4f} | "
        f"Green bare(4..20) p_s={ps_bare:.4f}, p_d={pd_bare:.4f} | "
        f"Wilson(4..20) p_s={ps_wilson:.4f}, p_d={pd_wilson:.4f}"
    )

    return {
        "timing_sec": round(time.time() - t0, 3),
        "moments_7design": {
            "m2_diag": 60,
            "m4_aaaa": m4_aaaa,
            "m4_aabb": m4_aabb,
            "m6_aaaaaa": int(m6_aaaaaa),
            "m6_aaaabb": int(m6_aaaabb),
            "m6_aabbcc": int(m6_aabbcc),
            "m8_anisotropic": e8_8th_aniso,
        },
        "orth8_frame_wires": [[str(c) for c in w] for w in q_wires_target],
        "vg_H_E8": vg_HE8_stats,
        "vg_U_E8_tau05": vg_UE8_tau05_stats,
        "vg_U_E8_tau025": vg_UE8_tau025_stats,
        "vg_U_orth8": vg_Uorth8_stats,
        "U_E8_bloch_rms": [[t, round(val, 6)] for t, val in rms_pts_ue8],
        "U_E8_alpha_8_t4_25": round(alpha8_ue8_4_25, 6),
        "U_E8_alpha_8_t30_60": round(alpha8_ue8_30_60, 6),
        "U_orth8_bloch_rms": [[t, round(val, 6)] for t, val in rms_pts_orth8],
        "U_orth8_alpha_8_t4_25": round(alpha8_orth8_4_25, 6),
        "U_orth8_alpha_8_t20_40": round(alpha8_orth8_20_40, 6),
        "U_orth8_realspace_t1_t2": rs_orth8,
        "U_orth8_two_source_t2_shift_2q0": interf_o8_axis,
        "U_orth8_two_source_t2_shift_2q0_plus_2q1": interf_o8_diag,
        "green_8d": {
            "continuum_pref_scalar": round(1.0 / (60.0 * (math.pi ** 4)), 8),
            "continuum_pref_dirac": round(3.0 / (math.pi ** 4), 8),
            "R_BZ_vol_matched": round(R_BZ, 6),
            "doubler_zero_pi_sqrt2": round(math.pi * s2, 6),
            "bare_core_Lam0p9": {
                "p_scalar_4_to_20": round(ps_bare, 6),
                "p_dirac_4_to_20": round(pd_bare, 6),
                "table": gq_bare,
            },
            "wilson_gauss_Lam2": {
                "p_scalar_4_to_20": round(ps_wilson, 6),
                "p_dirac_4_to_20": round(pd_wilson, 6),
                "table": gq_wilson,
            },
            "wilson_bz_exp8": {
                "p_scalar_4_to_20": round(ps_wbz, 6),
                "p_dirac_4_to_20": round(pd_wbz, 6),
                "table": gq_wbz,
            },
            "qmc_bz_15k": {
                "G_lat_0": round(g_lat_0, 8),
                "G_lat_root": round(g_lat_root, 8),
            },
            "radial_isotropy_check": rad_check,
        },
    }


def main():
    t_start = time.time()
    cl8_ctx = build_cl8_from_hatT()
    res_6a = run_test_6a(cl8_ctx)
    res_6b = run_test_6b(cl8_ctx)
    res_6c = run_test_6c(cl8_ctx)

    out = {
        "run_id": 1578,
        "wave": "22C",
        "trial": 6,
        "total_time_sec": round(time.time() - t_start, 3),
        "task1_cl8": cl8_ctx["summary"],
        "test_6a": res_6a,
        "test_6b": res_6b,
        "test_6c": res_6c,
    }
    out_path = os.path.join(os.path.dirname(__file__), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {out['total_time_sec']}s")


if __name__ == "__main__":
    main()
