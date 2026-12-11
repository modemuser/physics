"""Run 1580: Wave 23B / Pre-Registered Trial #8 (Phase 2: Gravity - Wave-Front Bending & Tick Slowing on Phase 1 Chiral Walks).

Open Debt #1 (stated plainly): The step from the One (1, 0, whole ticks) to E_8 / E_{10}
is NOT solid; it is the biggest open debt of the entire project.

Put-In Ledger:
  (8a) Starts from Phase 1 reading-bit chiral walks W_chiral^{(9)} (CRY-384) and
       W_chiral^{(10)} (CRY-385) and inserts ONE localized machine-own mirror defect
       strictly at site n = 0 (U_5, U_9, U_{F9}/U_{G9}, U_{F10}/U_{G10}, or reading-bit
       flip D^+ <-> D^- via U_D^{-1} or T_m; ZERO invented matrix!).
  (8b) Explicitly PUTS IN coupling Phase 1 static Green potential Phi(r) = g / r^{d-2}
       (1/r on 3D A_3, 1/r^6 on 8D Q(E_8)) into the local coin angle theta(r) of a
       gapless isotropic 2D split-step chiral Dirac walk W = W_y(r) W_x(r) so
       c_loc(r) = cos(theta(r)) = c_0 (1 - Phi(r)) with exact l^2 unitarity.

Pure Python 3.9 stdlib only. Clean crystal only.
Zero comparisons with measured physical values. Zero long dashes.
"""
import cmath
import json
import math
import os
import sys
import time

sys.path.insert(0, "<local-path>")

from tower import e8  # noqa: E402
from sims.run1576.run import build_d9_orbits, build_weil16_exact  # noqa: E402
from sims.run1577.run import build_and_verify_32d, eig_unitary_32  # noqa: E402

INV_SQRT2 = 1.0 / math.sqrt(2.0)


def fmt_opt(x, spec="+.3f"):
    return "n/a" if x is None else format(x, spec)


def fit_loglog_slope(xs, ys):
    """Least-squares slope of ln(y) vs ln(x)."""
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    return num / den if den > 0 else 0.0


def mat_mul_flt(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_T_flt(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def mat_unitarity_err(A):
    n = len(A)
    P = mat_mul_flt(A, mat_T_flt(A))
    return max(abs(P[i][j] - (1.0 if i == j else 0.0)) for i in range(n) for j in range(n))


def make_fast_mv(M):
    """Compile unrolled pure-Python sparse matrix-vector multiply for real M."""
    d = len(M)
    rows = [[(j, M[i][j]) for j in range(d) if abs(M[i][j]) > 1e-15] for i in range(d)]
    r_vars = ", ".join(f"r{j}" for j in range(d))
    i_vars = ", ".join(f"i{j}" for j in range(d))
    lines = ["def fmv(rn, in_):", f"  {r_vars} = rn", f"  {i_vars} = in_"]
    out_r_exprs = []
    out_i_exprs = []
    for i in range(d):
        if not rows[i]:
            out_r_exprs.append("0.0")
            out_i_exprs.append("0.0")
            continue
        mags = {round(abs(v), 12) for _, v in rows[i]}
        if len(mags) == 1:
            sc = abs(rows[i][0][1])
            er = []
            ei = []
            for idx_k, (j, v) in enumerate(rows[i]):
                if idx_k == 0:
                    er.append(f"r{j}" if v > 0 else f"-r{j}")
                    ei.append(f"i{j}" if v > 0 else f"-i{j}")
                else:
                    er.append(f"+ r{j}" if v > 0 else f"- r{j}")
                    ei.append(f"+ i{j}" if v > 0 else f"- i{j}")
            sr = " ".join(er)
            si = " ".join(ei)
            if abs(sc - 1.0) < 1e-14:
                out_r_exprs.append(sr)
                out_i_exprs.append(si)
            else:
                out_r_exprs.append(f"({sc!r}) * ({sr})")
                out_i_exprs.append(f"({sc!r}) * ({si})")
        else:
            out_r_exprs.append(" + ".join(f"({val!r}) * r{j}" for j, val in rows[i]))
            out_i_exprs.append(" + ".join(f"({val!r}) * i{j}" for j, val in rows[i]))
    lines.append("  return [" + ", ".join(out_r_exprs) + "], [" + ", ".join(out_i_exprs) + "]")
    ns = {}
    exec("\n".join(lines), ns)
    return ns["fmv"]


def make_fast_mv_real(M):
    """Compile unrolled pure-Python sparse matrix-vector multiply for real vector & real M."""
    d = len(M)
    rows = [[(j, M[i][j]) for j in range(d) if abs(M[i][j]) > 1e-15] for i in range(d)]
    r_vars = ", ".join(f"r{j}" for j in range(d))
    lines = ["def fmv_r(rn):", f"  {r_vars} = rn"]
    out_r_exprs = []
    for i in range(d):
        if not rows[i]:
            out_r_exprs.append("0.0")
            continue
        mags = {round(abs(v), 12) for _, v in rows[i]}
        if len(mags) == 1:
            sc = abs(rows[i][0][1])
            er = []
            for idx_k, (j, v) in enumerate(rows[i]):
                if idx_k == 0:
                    er.append(f"r{j}" if v > 0 else f"-r{j}")
                else:
                    er.append(f"+ r{j}" if v > 0 else f"- r{j}")
            sr = " ".join(er)
            out_r_exprs.append(sr if abs(sc - 1.0) < 1e-14 else f"({sc!r}) * ({sr})")
        else:
            out_r_exprs.append(" + ".join(f"({val!r}) * r{j}" for j, val in rows[i]))
    lines.append("  return [" + ", ".join(out_r_exprs) + "]")
    ns = {}
    exec("\n".join(lines), ns)
    return ns["fmv_r"]


def right_moving_eig(U, P_diag, k0):
    """Return (max_vg, eigenvector, omega) for right-moving Bloch mode at k0."""
    d = len(U)
    ep = cmath.exp(-1j * k0)
    em = cmath.exp(1j * k0)
    M = [[U[i][j] * (ep if P_diag[j] == 1 else em) for j in range(d)] for i in range(d)]
    evals, evecs = eig_unitary_32(M, check_res=True)
    best_a = max(
        range(d),
        key=lambda a: sum((evecs[a][i].real ** 2 + evecs[a][i].imag ** 2) * P_diag[i] for i in range(d)),
    )
    v = evecs[best_a]
    vg = sum((v[i].real ** 2 + v[i].imag ** 2) * P_diag[i] for i in range(d))
    om = -cmath.phase(evals[best_a])
    return vg, v, om


def run_1d_scattering(
    U,
    P_diag,
    defect_kind,
    defect_mat,
    k0,
    n_max=240,
    tmax=180,
    extra_t=None,
    n0=-40,
    sig=6.0,
    precomputed_mode=None,
):
    """Evolve Gaussian right-moving packet on 1D chiral walk across defect at n = 0."""
    d = len(U)
    if precomputed_mode is None:
        vg, v_eig, _ = right_moving_eig(U, P_diag, k0)
    else:
        vg, v_eig = precomputed_mode

    N = 2 * n_max + 1
    c0 = n_max
    re = [[0.0] * d for _ in range(N)]
    im = [[0.0] * d for _ in range(N)]
    nre = [[0.0] * d for _ in range(N)]
    nim = [[0.0] * d for _ in range(N)]

    inv4s2 = 1.0 / (4.0 * sig * sig)
    norm2 = 0.0
    for n in range(-n_max, n_max + 1):
        dx = n - n0
        env = math.exp(-dx * dx * inv4s2)
        if env < 1e-12:
            continue
        ph = cmath.exp(1j * k0 * dx) * env
        idx = c0 + n
        for s in range(d):
            z = ph * v_eig[s]
            re[idx][s] = z.real
            im[idx][s] = z.imag
        norm2 += abs(ph) ** 2
    invn = 1.0 / math.sqrt(norm2)
    for idx in range(N):
        for s in range(d):
            re[idx][s] *= invn
            im[idx][s] *= invn

    fmv_coin = make_fast_mv(U)
    fmv_def = make_fast_mv(defect_mat) if defect_mat is not None else None
    half = d // 2
    is_split_half = (P_diag == [1] * half + [-1] * half)
    is_even_odd = (P_diag == [1 if s % 2 == 0 else -1 for s in range(d)])
    p_idx = [s for s in range(d) if P_diag[s] == 1]
    m_idx = [s for s in range(d) if P_diag[s] == -1]

    lo = max(0, c0 + n0 - 40)
    hi = min(N - 1, c0 + n0 + 40)
    max_norm_err = 0.0
    t_target = max(tmax, extra_t) if extra_t is not None else tmax
    t_cross_half = None
    snaps = {}

    def measure(t_cur):
        probs = [sum(re[i][s] ** 2 + im[i][s] ** 2 for s in range(d)) for i in range(N)]
        tot = sum(probs)
        R = sum(probs[:c0]) / tot
        P0 = probs[c0] / tot
        T = sum(probs[c0 + 1:]) / tot
        mean_all = sum((i - c0) * probs[i] for i in range(N)) / tot
        mean_T = sum((i - c0) * probs[i] for i in range(c0 + 1, N)) / (T * tot) if T > 1e-9 else None
        mean_R = sum((i - c0) * probs[i] for i in range(c0)) / (R * tot) if R > 1e-9 else None
        return {
            "t": t_cur,
            "norm_err": abs(tot - 1.0),
            "T": T,
            "R": R,
            "P0": P0,
            "unitary_sum_err": abs(T + R + P0 - 1.0),
            "mean_all": mean_all,
            "mean_T": mean_T,
            "mean_R": mean_R,
        }

    for t in range(1, t_target + 1):
        if defect_kind == "before_shift":
            re[c0], im[c0] = fmv_def(re[c0], im[c0])
        nlo = max(0, lo - 1)
        nhi = min(N - 1, hi + 1)
        for idx in range(nlo, nhi + 1):
            nre[idx] = [0.0] * d
            nim[idx] = [0.0] * d
        if is_split_half:
            for idx in range(lo, hi + 1):
                rn = re[idx]
                in_ = im[idx]
                if idx + 1 < N:
                    nre[idx + 1][:half] = rn[:half]
                    nim[idx + 1][:half] = in_[:half]
                if idx - 1 >= 0:
                    nre[idx - 1][half:] = rn[half:]
                    nim[idx - 1][half:] = in_[half:]
        elif is_even_odd:
            for idx in range(lo, hi + 1):
                rn = re[idx]
                in_ = im[idx]
                if idx + 1 < N:
                    nre[idx + 1][0::2] = rn[0::2]
                    nim[idx + 1][0::2] = in_[0::2]
                if idx - 1 >= 0:
                    nre[idx - 1][1::2] = rn[1::2]
                    nim[idx - 1][1::2] = in_[1::2]
        else:
            for idx in range(lo, hi + 1):
                rn = re[idx]
                in_ = im[idx]
                if idx + 1 < N:
                    dr = nre[idx + 1]
                    di = nim[idx + 1]
                    for s in p_idx:
                        dr[s] = rn[s]
                        di[s] = in_[s]
                if idx - 1 >= 0:
                    dr = nre[idx - 1]
                    di = nim[idx - 1]
                    for s in m_idx:
                        dr[s] = rn[s]
                        di[s] = in_[s]
        if defect_kind == "after_shift":
            nre[c0], nim[c0] = fmv_def(nre[c0], nim[c0])
        for idx in range(nlo, nhi + 1):
            if idx == c0 and defect_kind == "replace_coin":
                re[idx], im[idx] = fmv_def(nre[idx], nim[idx])
            else:
                re[idx], im[idx] = fmv_coin(nre[idx], nim[idx])
        lo, hi = nlo, nhi

        # Track centroid crossing n = 0 (first tick where mean_all >= 0) and norm error
        if t % 20 == 0 or t == tmax or (extra_t is not None and t == extra_t):
            tot_c = sum(re[i][s] ** 2 + im[i][s] ** 2 for i in range(lo, hi + 1) for s in range(d))
            max_norm_err = max(max_norm_err, abs(tot_c - 1.0))
        if t_cross_half is None and lo <= c0 <= hi:
            # Fast centroid check for crossing
            if sum(re[i][s] ** 2 + im[i][s] ** 2 for i in range(c0 + 1, hi + 1) for s in range(d)) >= 0.5:
                t_cross_half = t
        if t == tmax or (extra_t is not None and t == extra_t):
            snaps[t] = measure(t)

    res = snaps[tmax]
    res["vg_k0"] = vg
    res["max_norm_err"] = max_norm_err
    res["t_cross_half"] = t_cross_half
    if extra_t is not None:
        res["extra_snap"] = snaps[extra_t]
    return res


def run_1d_bound_state(U, P_diag, defect_kind, defect_mat, seed_vec=None, n_max=410, tmax=400):
    """Seed strictly at n = 0 and measure trapped probability P(|n| <= 3) at t = 200 and t = 400."""
    d = len(U)
    N = 2 * n_max + 1
    c0 = n_max
    re = [[0.0] * d for _ in range(N)]
    nre = [[0.0] * d for _ in range(N)]
    if seed_vec is None:
        p0 = next(s for s in range(d) if P_diag[s] == 1)
        m0 = next(s for s in range(d) if P_diag[s] == -1)
        re[c0][p0] = INV_SQRT2
        re[c0][m0] = INV_SQRT2
    else:
        for s in range(d):
            re[c0][s] = seed_vec[s]

    fmv_coin = make_fast_mv_real(U)
    fmv_def = make_fast_mv_real(defect_mat) if defect_mat is not None else None
    half = d // 2
    is_split_half = (P_diag == [1] * half + [-1] * half)
    is_even_odd = (P_diag == [1 if s % 2 == 0 else -1 for s in range(d)])
    p_idx = [s for s in range(d) if P_diag[s] == 1]
    m_idx = [s for s in range(d) if P_diag[s] == -1]

    lo = hi = c0
    p200 = p400 = p0_200 = p0_400 = 0.0
    max_norm_err = 0.0
    for t in range(1, tmax + 1):
        if defect_kind == "before_shift":
            re[c0] = fmv_def(re[c0])
        nlo = max(0, lo - 1)
        nhi = min(N - 1, hi + 1)
        for idx in range(nlo, nhi + 1):
            nre[idx] = [0.0] * d
        if is_split_half:
            for idx in range(lo, hi + 1):
                rn = re[idx]
                if idx + 1 < N:
                    nre[idx + 1][:half] = rn[:half]
                if idx - 1 >= 0:
                    nre[idx - 1][half:] = rn[half:]
        elif is_even_odd:
            for idx in range(lo, hi + 1):
                rn = re[idx]
                if idx + 1 < N:
                    nre[idx + 1][0::2] = rn[0::2]
                if idx - 1 >= 0:
                    nre[idx - 1][1::2] = rn[1::2]
        else:
            for idx in range(lo, hi + 1):
                rn = re[idx]
                if idx + 1 < N:
                    dr = nre[idx + 1]
                    for s in p_idx:
                        dr[s] = rn[s]
                if idx - 1 >= 0:
                    dr = nre[idx - 1]
                    for s in m_idx:
                        dr[s] = rn[s]
        if defect_kind == "after_shift":
            nre[c0] = fmv_def(nre[c0])
        for idx in range(nlo, nhi + 1):
            if idx == c0 and defect_kind == "replace_coin":
                re[idx] = fmv_def(nre[idx])
            else:
                re[idx] = fmv_coin(nre[idx])
        lo, hi = nlo, nhi
        if t == 200:
            tot = sum(re[i][s] ** 2 for i in range(lo, hi + 1) for s in range(d))
            max_norm_err = max(max_norm_err, abs(tot - 1.0))
            p200 = sum(re[c0 + k][s] ** 2 for k in range(-3, 4) for s in range(d))
            p0_200 = sum(re[c0][s] ** 2 for s in range(d))
        elif t == 400:
            tot = sum(re[i][s] ** 2 for i in range(lo, hi + 1) for s in range(d))
            max_norm_err = max(max_norm_err, abs(tot - 1.0))
            p400 = sum(re[c0 + k][s] ** 2 for k in range(-3, 4) for s in range(d))
            p0_400 = sum(re[c0][s] ** 2 for s in range(d))
    return {
        "P_trap3_t200": round(p200, 8),
        "P_trap3_t400": round(p400, 8),
        "P0_t200": round(p0_200, 8),
        "P0_t400": round(p0_400, 8),
        "decay_ratio_400_200": round(p400 / p200, 6) if p200 > 1e-12 else 0.0,
        "max_norm_err": max_norm_err,
    }


def exact_box_eigensolve_2x2(U_coin, defect_kind, defect_mat, n_box=12):
    """Exact unitary eigensolve on n in [-n_box, n_box] for 2x2 walk to detect localized bound states."""
    L = 2 * n_box + 1
    dim = 2 * L
    c0 = n_box
    W = [[0.0] * dim for _ in range(dim)]
    # Basis: site i in 0..L-1 -> (2*i, 2*i+1)
    for col in range(dim):
        v = [0.0] * dim
        v[col] = 1.0
        # Optional before_shift at c0
        if defect_kind == "before_shift":
            a, b = v[2 * c0], v[2 * c0 + 1]
            v[2 * c0] = defect_mat[0][0] * a + defect_mat[0][1] * b
            v[2 * c0 + 1] = defect_mat[1][0] * a + defect_mat[1][1] * b
        # Periodic shift on box (bound states decay exponentially so boundary is <1e-6)
        sv = [0.0] * dim
        for i in range(L):
            ip = (i + 1) % L
            im = (i - 1) % L
            sv[2 * ip] = v[2 * i]
            sv[2 * im + 1] = v[2 * i + 1]
        if defect_kind == "after_shift":
            a, b = sv[2 * c0], sv[2 * c0 + 1]
            sv[2 * c0] = defect_mat[0][0] * a + defect_mat[0][1] * b
            sv[2 * c0 + 1] = defect_mat[1][0] * a + defect_mat[1][1] * b
        for i in range(L):
            a, b = sv[2 * i], sv[2 * i + 1]
            M = defect_mat if (i == c0 and defect_kind == "replace_coin") else U_coin
            W[2 * i][col] = M[0][0] * a + M[0][1] * b
            W[2 * i + 1][col] = M[1][0] * a + M[1][1] * b

    evals, evecs = eig_unitary_32(W, check_res=True)
    bound_states = []
    for ev, vec in zip(evals, evecs):
        p_trap3 = sum(abs(vec[2 * (c0 + k)]) ** 2 + abs(vec[2 * (c0 + k) + 1]) ** 2 for k in range(-3, 4))
        p_edge = sum(abs(vec[2 * i]) ** 2 + abs(vec[2 * i + 1]) ** 2 for i in (0, 1, L - 2, L - 1))
        if p_trap3 > 0.70 and p_edge < 0.01:
            bound_states.append({
                "omega": round(cmath.phase(ev), 8),
                "P_trap3": round(p_trap3, 8),
                "P_edge": round(p_edge, 10),
            })
    return {
        "dim": dim,
        "n_bound_states": len(bound_states),
        "bound_states": bound_states,
    }


def run_e9_orbit_defect_check(orbits, UD9, U5_16):
    """Check E9 L=5, F=1 orbit (80D per frame) with free vs U_5 defect at n = 0."""
    orb = next(o for o in orbits if o["L"] == 5 and o["F_orb"] == 1)
    L = orb["L"]
    dn = orb["dn"]

    def evolve_orb(with_u5, seed_n0=False):
        re = {}
        im = {}
        if seed_n0:
            blk_r = [[0.0] * 16 for _ in range(L)]
            blk_r[0][0] = INV_SQRT2
            blk_r[0][8] = INV_SQRT2
            re[0] = blk_r
            im[0] = [[0.0] * 16 for _ in range(L)]
            tmax = 200
        else:
            # Gaussian centered at n0 = -12, sigma = 3 on m = 0, uniform symmetric spinor
            n0 = -12
            sig = 3.0
            norm2 = 0.0
            for n in range(-30, 6):
                env = math.exp(-((n - n0) ** 2) / (4.0 * sig * sig))
                if env < 1e-10:
                    continue
                ph = cmath.exp(1j * 0.6 * (n - n0)) * env
                blk_r = [[0.0] * 16 for _ in range(L)]
                blk_i = [[0.0] * 16 for _ in range(L)]
                blk_r[0][0] = ph.real * INV_SQRT2
                blk_i[0][0] = ph.imag * INV_SQRT2
                blk_r[0][8] = ph.real * INV_SQRT2
                blk_i[0][8] = ph.imag * INV_SQRT2
                re[n] = blk_r
                im[n] = blk_i
                norm2 += abs(ph) ** 2
            invn = 1.0 / math.sqrt(norm2)
            for n in re:
                for s in (0, 8):
                    re[n][0][s] *= invn
                    im[n][0][s] *= invn
            tmax = 180

        fmv_ud9 = make_fast_mv(UD9)
        fmv_u5 = make_fast_mv(U5_16)
        for _ in range(tmax):
            nre, nim = {}, {}
            for n, blk_r in re.items():
                blk_i = im[n]
                for m in range(L):
                    vr, vi = blk_r[m], blk_i[m]
                    if any(vr[:8]) or any(vi[:8]):
                        nn_p = n + dn[m]
                        mp = (m + 1) % L
                        if nn_p not in nre:
                            nre[nn_p] = [[0.0] * 16 for _ in range(L)]
                            nim[nn_p] = [[0.0] * 16 for _ in range(L)]
                        dr, di = nre[nn_p][mp], nim[nn_p][mp]
                        for s in range(8):
                            dr[s] += vr[s]
                            di[s] += vi[s]
                    if any(vr[8:]) or any(vi[8:]):
                        mm = (m - 1) % L
                        nn_m = n - dn[mm]
                        if nn_m not in nre:
                            nre[nn_m] = [[0.0] * 16 for _ in range(L)]
                            nim[nn_m] = [[0.0] * 16 for _ in range(L)]
                        dr, di = nre[nn_m][mm], nim[nn_m][mm]
                        for s in range(8, 16):
                            dr[s] += vr[s]
                            di[s] += vi[s]
            re, im = {}, {}
            for n, blk_r in nre.items():
                blk_i = nim[n]
                out_r, out_i = [], []
                for m in range(L):
                    vr, vi = blk_r[m], blk_i[m]
                    if with_u5 and n == 0:
                        vr, vi = fmv_u5(vr, vi)
                    vr, vi = fmv_ud9(vr, vi)
                    out_r.append(vr)
                    out_i.append(vi)
                re[n] = out_r
                im[n] = out_i

        probs = {n: sum(re[n][m][s] ** 2 + im[n][m][s] ** 2 for m in range(L) for s in range(16)) for n in re}
        tot = sum(probs.values())
        if seed_n0:
            pt3 = sum(probs.get(k, 0.0) for k in range(-3, 4)) / tot
            return {"norm_err": abs(tot - 1.0), "P_trap3_t200": round(pt3, 8), "P0_t200": round(probs.get(0, 0.0) / tot, 8)}
        else:
            T = sum(p for n, p in probs.items() if n > 0) / tot
            R = sum(p for n, p in probs.items() if n < 0) / tot
            P0 = probs.get(0, 0.0) / tot
            mn = sum(n * p for n, p in probs.items()) / tot
            return {"norm_err": abs(tot - 1.0), "T": round(T, 6), "R": round(R, 6), "P0": round(P0, 6), "mean_n": round(mn, 5)}

    return {
        "orbit_L": L,
        "orbit_F": orb["F_orb"],
        "scatter_n0_m12_t180_free": evolve_orb(False, False),
        "scatter_n0_m12_t180_U5": evolve_orb(True, False),
        "bound_n0_t200_free": evolve_orb(False, True),
        "bound_n0_t200_U5": evolve_orb(True, True),
    }


def run_part_8a():
    t0 = time.time()
    print("\n=== PART (8a): Machine Localized Mirror Defect at n = 0 ===")

    # 1. Build E_9 (16D) and E_{10} (32D) exact machine operators
    w16 = build_weil16_exact()
    UD9 = w16["UD9_f"]
    U5_16 = w16["U5_f"]
    s2 = math.sqrt(2.0)
    UF9 = [[float(x[0]) + float(x[1]) * s2 for x in row] for row in w16["UF9_q2"]]
    UG9 = [[float(x[0]) + float(x[1]) * s2 for x in row] for row in w16["UG9_q2"]]
    UD9_inv = mat_T_flt(UD9)
    PF16 = w16["PF_diag"]
    hatT5_16 = [[(-1.0 if ((i >> 1) & 1) else 1.0) if j == (i ^ 10) else 0.0 for j in range(16)] for i in range(16)]
    assert mat_unitarity_err(UD9) < 1e-13 and mat_unitarity_err(UF9) < 1e-13 and mat_unitarity_err(UG9) < 1e-13

    w32 = build_and_verify_32d()
    UD10 = w32["UD_flt"]
    UD10_inv = mat_T_flt(UD10)
    U5_32 = w32["U_flt"][5]
    U9_32 = w32["U_flt"][9]
    Z32 = w32["gradings"]["Z32"]
    PF32 = w32["gradings"]["PF32"]
    T5_32 = [[float(x) for x in row] for row in w32["T_list"][5]]
    T9_32 = [[float(x) for x in row] for row in w32["T_list"][9]]

    # Build UF10 and UG10 from U_flt
    I32_f = [[1.0 if i == j else 0.0 for j in range(32)] for i in range(32)]
    UF10 = [row[:] for row in I32_f]
    for k in (1, 2, 4, 6, 8):
        UF10 = mat_mul_flt(w32["U_flt"][k], UF10)
    UG10 = [row[:] for row in I32_f]
    for k in (0, 3, 5, 7, 9):
        UG10 = mat_mul_flt(w32["U_flt"][k], UG10)
    ud10_chk = mat_mul_flt(UG10, UF10)
    assert max(abs(ud10_chk[i][j] - UD10[i][j]) for i in range(32) for j in range(32)) < 1e-13
    assert mat_unitarity_err(UF10) < 1e-13 and mat_unitarity_err(UG10) < 1e-13

    # 2. Clean 2x2 sole-mixer reference (U_2 = [[1, 1], [-1, 1]]/sqrt(2))
    U2 = [[INV_SQRT2, INV_SQRT2], [-INV_SQRT2, INV_SQRT2]]
    U2_inv = mat_T_flt(U2)
    U2_sq = mat_mul_flt(U2, U2)  # T_2 = [[0, 1], [-1, 0]]
    sx2 = [[0.0, 1.0], [1.0, 0.0]]
    P2 = [1, -1]
    k0_list = [0.3, 0.6, 1.0, 1.4]

    ref2x2_defects = [
        ("free", "none", None),
        ("extra_U_mixer", "after_shift", U2),
        ("extra_T_mixer_after", "after_shift", U2_sq),
        ("extra_T_mixer_before", "before_shift", U2_sq),
        ("flip_coin_U_inv", "replace_coin", U2_inv),
        ("swap_chiral_sx_after", "after_shift", sx2),
    ]
    ref2x2_scatter = {}
    ref2x2_bound = {}
    ref2x2_eig = {}
    for dname, dkind, dmat in ref2x2_defects:
        ref2x2_bound[dname] = run_1d_bound_state(U2, P2, dkind, dmat)
        ref2x2_eig[dname] = exact_box_eigensolve_2x2(U2, dkind, dmat, n_box=12)
        per_k = {}
        for k0 in k0_list:
            r = run_1d_scattering(U2, P2, dkind, dmat, k0, n_max=240, tmax=180)
            per_k[str(k0)] = r
        ref2x2_scatter[dname] = per_k
    for dname, _, _ in ref2x2_defects:
        for k0 in k0_list:
            rk = ref2x2_scatter[dname][str(k0)]
            fk = ref2x2_scatter["free"][str(k0)]
            rk["dt_T"] = (fk["mean_T"] - rk["mean_T"]) / rk["vg_k0"] if rk["mean_T"] is not None else None
        print(
            f"  [2x2 {dname:20s}] k=0.6: T={ref2x2_scatter[dname]['0.6']['T']:.5f}, "
            f"R={ref2x2_scatter[dname]['0.6']['R']:.5f}, dt_T={fmt_opt(ref2x2_scatter[dname]['0.6']['dt_T'])} | "
            f"bound(n=0): P200={ref2x2_bound[dname]['P_trap3_t200']:.5f}, P400={ref2x2_bound[dname]['P_trap3_t400']:.5f}, "
            f"eig_bound={ref2x2_eig[dname]['n_bound_states']}"
        )

    # 3. E_9 (16D, 1D U_{D9}, PF16 grading)
    e9_defects = [
        ("free", "none", None),
        ("U5", "after_shift", U5_16),
        ("UF9", "after_shift", UF9),
        ("UG9", "after_shift", UG9),
        ("flip_coin_UD9_inv", "replace_coin", UD9_inv),
        ("hatT5_after", "after_shift", hatT5_16),
        ("hatT5_before", "before_shift", hatT5_16),
    ]
    e9_modes = {k0: right_moving_eig(UD9, PF16, k0)[:2] for k0 in k0_list}
    e9_scatter = {}
    e9_bound = {}
    for dname, dkind, dmat in e9_defects:
        e9_bound[dname] = run_1d_bound_state(UD9, PF16, dkind, dmat)
        per_k = {}
        for k0 in k0_list:
            per_k[str(k0)] = run_1d_scattering(
                UD9, PF16, dkind, dmat, k0, n_max=240, tmax=180, precomputed_mode=e9_modes[k0]
            )
        e9_scatter[dname] = per_k
    for dname, _, _ in e9_defects:
        for k0 in k0_list:
            rk = e9_scatter[dname][str(k0)]
            fk = e9_scatter["free"][str(k0)]
            rk["dt_T"] = (fk["mean_T"] - rk["mean_T"]) / rk["vg_k0"] if rk["mean_T"] is not None else None
        print(
            f"  [E9_1D {dname:18s}] k=0.6: T={e9_scatter[dname]['0.6']['T']:.5f}, "
            f"R={e9_scatter[dname]['0.6']['R']:.5f}, dt_T={fmt_opt(e9_scatter[dname]['0.6']['dt_T'])} | "
            f"P200={e9_bound[dname]['P_trap3_t200']:.5f}, ratio={e9_bound[dname]['decay_ratio_400_200']:.3f}"
        )

    # E_9 L=5, F=1 orbit check
    _, _, _, orbits, _, _ = build_d9_orbits()
    e9_orbit_check = run_e9_orbit_defect_check(orbits, UD9, U5_16)
    print(f"  [E9_L5_F1] free={e9_orbit_check['scatter_n0_m12_t180_free']}, U5={e9_orbit_check['scatter_n0_m12_t180_U5']}")

    # 4. E_{10} (32D, U_{D10}) for BOTH Z32 and PF32 gradings
    def run_e10_grading(gname, P_diag, T_mixer, full_k_for_all=True):
        defects = [
            ("free", "none", None),
            ("U5", "after_shift", U5_32),
            ("U9", "after_shift", U9_32),
            ("UF10", "after_shift", UF10),
            ("UG10", "after_shift", UG10),
            ("flip_coin_UD10_inv", "replace_coin", UD10_inv),
            ("T_mixer_after", "after_shift", T_mixer),
            ("T_mixer_before", "before_shift", T_mixer),
        ]
        modes = {k0: right_moving_eig(UD10, P_diag, k0)[:2] for k0 in k0_list}
        scatter = {}
        bound = {}
        for dname, dkind, dmat in defects:
            bound[dname] = run_1d_bound_state(UD10, P_diag, dkind, dmat)
            per_k = {}
            if full_k_for_all:
                ks_run = k0_list if dname in ("free", "U5", "U9", "UF10", "flip_coin_UD10_inv") else [0.6]
            else:
                ks_run = k0_list if dname in ("free", "U5", "U9") else [0.6]
            for k0 in ks_run:
                extra = 240 if k0 == 0.6 else None
                per_k[str(k0)] = run_1d_scattering(
                    UD10, P_diag, dkind, dmat, k0, n_max=250, tmax=180, extra_t=extra, precomputed_mode=modes[k0]
                )
            scatter[dname] = per_k
            r06 = scatter[dname]["0.6"]
            r240 = r06["extra_snap"]
            print(
                f"  [E10_{gname:4s} {dname:18s}] done | P200={bound[dname]['P_trap3_t200']:.5f}, "
                f"ratio={bound[dname]['decay_ratio_400_200']:.3f}",
                flush=True,
            )
        for dname, _, _ in defects:
            for kstr, rk in scatter[dname].items():
                fk = scatter["free"][kstr]
                rk["dt_T"] = (fk["mean_T"] - rk["mean_T"]) / rk["vg_k0"] if rk["mean_T"] is not None else None
                if "extra_snap" in rk and "extra_snap" in fk:
                    rk["extra_snap"]["dt_T"] = (
                        (fk["extra_snap"]["mean_T"] - rk["extra_snap"]["mean_T"]) / rk["vg_k0"]
                        if rk["extra_snap"]["mean_T"] is not None else None
                    )
            r06 = scatter[dname]["0.6"]
            r240 = r06["extra_snap"]
            print(
                f"  [E10_{gname:4s} {dname:18s}] t=180(k=0.6): T={r06['T']:.4f}, R={r06['R']:.4f}, dt={fmt_opt(r06['dt_T'], '+.2f')} | "
                f"t=240: T={r240['T']:.4f}, R={r240['R']:.4f}, dt={fmt_opt(r240['dt_T'], '+.2f')} | "
                f"P200={bound[dname]['P_trap3_t200']:.5f}, ratio={bound[dname]['decay_ratio_400_200']:.3f}"
            )
        return {"scatter": scatter, "bound": bound}

    e10_z32 = run_e10_grading("Z32", Z32, T9_32, full_k_for_all=True)
    e10_pf32 = run_e10_grading("PF32", PF32, T5_32, full_k_for_all=False)

    # Global max norm error in 8a
    all_norm_errs = []
    for ddict in (ref2x2_scatter, e9_scatter, e10_z32["scatter"], e10_pf32["scatter"]):
        for per_k in ddict.values():
            for rec in per_k.values():
                all_norm_errs.append(rec["max_norm_err"])
                all_norm_errs.append(rec["norm_err"])
    for bdict in (ref2x2_bound, e9_bound, e10_z32["bound"], e10_pf32["bound"]):
        for rec in bdict.values():
            all_norm_errs.append(rec["max_norm_err"])

    return {
        "runtime_s": round(time.time() - t0, 3),
        "max_norm_err_8a": max(all_norm_errs),
        "ref2x2": {"scatter": ref2x2_scatter, "bound": ref2x2_bound, "eig_box": ref2x2_eig},
        "E9_1D": {"scatter": e9_scatter, "bound": e9_bound},
        "E9_L5_F1_orbit": e9_orbit_check,
        "E10_Z32": e10_z32,
        "E10_PF32": e10_pf32,
    }


# ---------------------------------------------------------------------------
# Part (8b): Explicitly PUT-IN Gravitational Tick-Slowing & Wave-Front Bending
# ---------------------------------------------------------------------------

def verify_2d_split_step_dispersion():
    """Verify exact dispersion cos(omega) = cos^2(theta) cos(k) + sin^2(theta) and c_loc = cos(theta)."""
    def om_4(kx, ky, th):
        c, s = math.cos(th), math.sin(th)
        # Wx(kx, th) and Wy(ky, th) 4x4 checks
        I2 = [[1, 0], [0, 1]]
        sx = [[0, 1], [1, 0]]
        sy = [[0, -1j], [1j, 0]]
        sz = [[1, 0], [0, -1]]

        def kron(A, B):
            return [[A[i // 2][j // 2] * B[i % 2][j % 2] for j in range(4)] for i in range(4)]

        def mm(A, B):
            return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

        Gx = kron(sz, I2)
        Mx = kron(sx, I2)
        Gy = kron(sx, sz)
        My = kron(I2, sy)

        def exp_m(M, ang):
            ca, sa = math.cos(ang), math.sin(ang)
            return [[(ca if i == j else 0.0) - 1j * sa * M[i][j] for j in range(4)] for i in range(4)]

        def sh_m(G, k):
            ep, em = cmath.exp(-1j * k), cmath.exp(1j * k)
            Sp = [[0.5 * ((1.0 if i == j else 0.0) * (1 + ep) + G[i][j] * (ep - 1)) for j in range(4)] for i in range(4)]
            Sm = [[0.5 * ((1.0 if i == j else 0.0) * (1 + em) - G[i][j] * (em - 1)) for j in range(4)] for i in range(4)]
            return Sp, Sm

        Spx, Smx = sh_m(Gx, kx)
        Spy, Smy = sh_m(Gy, ky)
        Wx = mm(Smx, mm(exp_m(Mx, -th), mm(Spx, exp_m(Mx, th))))
        Wy = mm(Smy, mm(exp_m(My, -th), mm(Spy, exp_m(My, th))))
        M = mm(Wy, Wx)
        M2 = mm(M, M)
        tr1 = sum(M[i][i] for i in range(4)).real
        tr2 = sum(M2[i][i] for i in range(4)).real
        st = 0.5 * tr1
        s2t = 0.25 * (tr2 + 4.0)
        p = 0.5 * (st * st - s2t)
        disc = max(0.0, st * st - 4.0 * p)
        ca = 0.5 * (st + math.sqrt(disc))
        return math.acos(max(-1.0, min(1.0, ca)))

    checks = []
    max_formula_err = 0.0
    for phi in (0.0, 0.05, 0.10, 0.15):
        cloc = 1.0 - phi
        th = math.acos(cloc)
        # Exact dispersion on axes vs formula
        for k_val in (0.01, 0.6):
            om_x = om_4(k_val, 0.0, th)
            om_y = om_4(0.0, k_val, th)
            om_diag = om_4(k_val / math.sqrt(2.0), k_val / math.sqrt(2.0), th)
            om_formula = math.acos(max(-1.0, min(1.0, (cloc ** 2) * math.cos(k_val) + (1.0 - cloc ** 2))))
            max_formula_err = max(max_formula_err, abs(om_x - om_formula), abs(om_y - om_formula))
            if k_val == 0.01:
                checks.append({
                    "Phi": phi,
                    "expected_c_loc": cloc,
                    "c_x_at_0.01": round(om_x / 0.01, 8),
                    "c_y_at_0.01": round(om_y / 0.01, 8),
                    "c_diag_at_0.01": round(om_diag / 0.01, 8),
                })
        # Also measure v_0 at k_x = 0.6 for Phi = 0
    return {"max_formula_err": max_formula_err, "small_k_checks": checks}


def evolve_2d_packet(Nx, Ny, x0_idx, y0_idx, T, b, g, mode, a2, spin_sign, x_start=-18, kx0=0.6, sig=4.0):
    """Exact unitary 4-component 2D split-step chiral Dirac walk on flat buffers."""
    N = Nx * Ny
    c_grid = [1.0] * N
    s_grid = [0.0] * N
    max_phi = 0.0
    if g > 0.0:
        for ix in range(Nx):
            x = ix - x0_idx
            base = ix * Ny
            for iy in range(Ny):
                y = iy - y0_idx
                r2 = x * x + y * y + a2
                phi = (g / math.sqrt(r2)) if mode == "3D" else (g / (r2 * r2 * r2))
                if phi > max_phi:
                    max_phi = phi
                cloc = max(0.5, min(1.0, 1.0 - phi))
                c_grid[base + iy] = cloc
                s_grid[base + iy] = math.sqrt(max(0.0, 1.0 - cloc * cloc))

    r0 = [0.0] * N
    r1 = [0.0] * N
    r2 = [0.0] * N
    r3 = [0.0] * N
    i0 = [0.0] * N
    i1 = [0.0] * N
    i2 = [0.0] * N
    i3 = [0.0] * N
    nr0 = [0.0] * N
    nr1 = [0.0] * N
    nr2 = [0.0] * N
    nr3 = [0.0] * N
    ni0 = [0.0] * N
    ni1 = [0.0] * N
    ni2 = [0.0] * N
    ni3 = [0.0] * N

    # Standard wavepacket envelope exp(-(dx^2 + dy^2)/(4*sig^2)) -> |psi|^2 std = sig = 4?
    # Wait: use exp(-(dx^2 + dy^2)/(2*sig^2)) so |psi|^2 width is 2.83 (avoids 8D tail overlap at r=0 for b>=10)
    # and amplitude std is sig = 4.0!
    inv_env = 1.0 / (2.0 * sig * sig)
    s0 = INV_SQRT2
    s1_im = spin_sign * INV_SQRT2
    norm2 = 0.0
    xlo, xhi, ylo, yhi = Nx, -1, Ny, -1
    xs_idx = x0_idx + x_start
    ys_idx = y0_idx + b
    for ix in range(Nx):
        dx = ix - xs_idx
        base = ix * Ny
        for iy in range(Ny):
            dy = iy - ys_idx
            env = math.exp(-(dx * dx + dy * dy) * inv_env)
            if env < 1e-8:
                continue
            if ix < xlo:
                xlo = ix
            if ix > xhi:
                xhi = ix
            if iy < ylo:
                ylo = iy
            if iy > yhi:
                yhi = iy
            ph = cmath.exp(1j * kx0 * dx) * env
            idx = base + iy
            r0[idx] = ph.real * s0
            i0[idx] = ph.imag * s0
            r1[idx] = -ph.imag * s1_im
            i1[idx] = ph.real * s1_im
            norm2 += ph.real * ph.real + ph.imag * ph.imag
    invn = 1.0 / math.sqrt(norm2)
    for ix in range(xlo, xhi + 1):
        base = ix * Ny
        for iy in range(ylo, yhi + 1):
            idx = base + iy
            r0[idx] *= invn
            i0[idx] *= invn
            r1[idx] *= invn
            i1[idx] *= invn

    ix_p = [(ix + 1) % Nx for ix in range(Nx)]
    ix_m = [(ix - 1) % Nx for ix in range(Nx)]
    iy_p = [(iy + 1) % Ny for iy in range(Ny)]
    iy_m = [(iy - 1) % Ny for iy in range(Ny)]
    full_x = False
    full_y = False

    def zero_box(ax0, ax1, ay0, ay1):
        for ix in range(ax0, ax1 + 1):
            base = ix * Ny
            for iy in range(ay0, ay1 + 1):
                idx = base + iy
                nr0[idx] = nr1[idx] = nr2[idx] = nr3[idx] = 0.0
                ni0[idx] = ni1[idx] = ni2[idx] = ni3[idx] = 0.0

    for _ in range(T):
        if not full_x:
            if xlo <= 1 or xhi >= Nx - 2:
                full_x = True
                nxlo, nxhi = 0, Nx - 1
            else:
                nxlo, nxhi = xlo - 1, xhi + 1
        else:
            nxlo, nxhi = 0, Nx - 1
        if not full_y:
            if ylo <= 1 or yhi >= Ny - 2:
                full_y = True
                nylo, nyhi = 0, Ny - 1
            else:
                nylo, nyhi = ylo - 1, yhi + 1
        else:
            nylo, nyhi = 0, Ny - 1

        # 1. Rx(th) = exp(-i th (sx x I2))
        if g > 0.0:
            for ix in range(xlo, xhi + 1):
                base = ix * Ny
                for iy in range(ylo, yhi + 1):
                    idx = base + iy
                    s = s_grid[idx]
                    if s == 0.0:
                        continue
                    c = c_grid[idx]
                    ar0, ar2 = r0[idx], r2[idx]
                    ai0, ai2 = i0[idx], i2[idx]
                    r0[idx] = c * ar0 + s * ai2
                    i0[idx] = c * ai0 - s * ar2
                    r2[idx] = c * ar2 + s * ai0
                    i2[idx] = c * ai2 - s * ar0
                    ar1, ar3 = r1[idx], r3[idx]
                    ai1, ai3 = i1[idx], i3[idx]
                    r1[idx] = c * ar1 + s * ai3
                    i1[idx] = c * ai1 - s * ar3
                    r3[idx] = c * ar3 + s * ai1
                    i3[idx] = c * ai3 - s * ar1
        # 2. Sp_x
        zero_box(nxlo, nxhi, ylo, yhi)
        for ix in range(xlo, xhi + 1):
            base = ix * Ny
            bp = ix_p[ix] * Ny
            for iy in range(ylo, yhi + 1):
                idx = base + iy
                ip = bp + iy
                nr0[ip] = r0[idx]
                nr1[ip] = r1[idx]
                ni0[ip] = i0[idx]
                ni1[ip] = i1[idx]
                nr2[idx] = r2[idx]
                nr3[idx] = r3[idx]
                ni2[idx] = i2[idx]
                ni3[idx] = i3[idx]
        r0, nr0 = nr0, r0
        r1, nr1 = nr1, r1
        r2, nr2 = nr2, r2
        r3, nr3 = nr3, r3
        i0, ni0 = ni0, i0
        i1, ni1 = ni1, i1
        i2, ni2 = ni2, i2
        i3, ni3 = ni3, i3
        # 3. Rx(-th)
        if g > 0.0:
            for ix in range(nxlo, nxhi + 1):
                base = ix * Ny
                for iy in range(ylo, yhi + 1):
                    idx = base + iy
                    s = s_grid[idx]
                    if s == 0.0:
                        continue
                    c = c_grid[idx]
                    ar0, ar2 = r0[idx], r2[idx]
                    ai0, ai2 = i0[idx], i2[idx]
                    r0[idx] = c * ar0 - s * ai2
                    i0[idx] = c * ai0 + s * ar2
                    r2[idx] = c * ar2 - s * ai0
                    i2[idx] = c * ai2 + s * ar0
                    ar1, ar3 = r1[idx], r3[idx]
                    ai1, ai3 = i1[idx], i3[idx]
                    r1[idx] = c * ar1 - s * ai3
                    i1[idx] = c * ai1 + s * ar3
                    r3[idx] = c * ar3 - s * ai1
                    i3[idx] = c * ai3 + s * ar1
        # 4. Sm_x
        zero_box(nxlo, nxhi, ylo, yhi)
        for ix in range(nxlo, nxhi + 1):
            base = ix * Ny
            bm = ix_m[ix] * Ny
            for iy in range(ylo, yhi + 1):
                idx = base + iy
                im = bm + iy
                nr0[idx] = r0[idx]
                nr1[idx] = r1[idx]
                ni0[idx] = i0[idx]
                ni1[idx] = i1[idx]
                nr2[im] = r2[idx]
                nr3[im] = r3[idx]
                ni2[im] = i2[idx]
                ni3[im] = i3[idx]
        r0, nr0 = nr0, r0
        r1, nr1 = nr1, r1
        r2, nr2 = nr2, r2
        r3, nr3 = nr3, r3
        i0, ni0 = ni0, i0
        i1, ni1 = ni1, i1
        i2, ni2 = ni2, i2
        i3, ni3 = ni3, i3
        # 5. Ry(th)
        if g > 0.0:
            for ix in range(nxlo, nxhi + 1):
                base = ix * Ny
                for iy in range(ylo, yhi + 1):
                    idx = base + iy
                    s = s_grid[idx]
                    if s == 0.0:
                        continue
                    c = c_grid[idx]
                    a0, a1 = r0[idx], r1[idx]
                    r0[idx] = c * a0 - s * a1
                    r1[idx] = s * a0 + c * a1
                    a2_, a3 = r2[idx], r3[idx]
                    r2[idx] = c * a2_ - s * a3
                    r3[idx] = s * a2_ + c * a3
                    b0, b1 = i0[idx], i1[idx]
                    i0[idx] = c * b0 - s * b1
                    i1[idx] = s * b0 + c * b1
                    b2, b3 = i2[idx], i3[idx]
                    i2[idx] = c * b2 - s * b3
                    i3[idx] = s * b2 + c * b3
        # 6. Sp_y
        zero_box(nxlo, nxhi, nylo, nyhi)
        for ix in range(nxlo, nxhi + 1):
            base = ix * Ny
            for iy in range(ylo, yhi + 1):
                idx = base + iy
                iyp = base + iy_p[iy]
                a0, a1, a2_, a3 = r0[idx], r1[idx], r2[idx], r3[idx]
                b0, b1, b2, b3 = i0[idx], i1[idx], i2[idx], i3[idx]
                rp02 = 0.5 * (a0 + a2_)
                rp13 = 0.5 * (a1 - a3)
                ip02 = 0.5 * (b0 + b2)
                ip13 = 0.5 * (b1 - b3)
                rm02 = 0.5 * (a0 - a2_)
                rm13 = 0.5 * (a1 + a3)
                im02 = 0.5 * (b0 - b2)
                im13 = 0.5 * (b1 + b3)
                nr0[iyp] += rp02
                nr2[iyp] += rp02
                nr1[iyp] += rp13
                nr3[iyp] -= rp13
                ni0[iyp] += ip02
                ni2[iyp] += ip02
                ni1[iyp] += ip13
                ni3[iyp] -= ip13
                nr0[idx] += rm02
                nr2[idx] -= rm02
                nr1[idx] += rm13
                nr3[idx] += rm13
                ni0[idx] += im02
                ni2[idx] -= im02
                ni1[idx] += im13
                ni3[idx] += im13
        r0, nr0 = nr0, r0
        r1, nr1 = nr1, r1
        r2, nr2 = nr2, r2
        r3, nr3 = nr3, r3
        i0, ni0 = ni0, i0
        i1, ni1 = ni1, i1
        i2, ni2 = ni2, i2
        i3, ni3 = ni3, i3
        # 7. Ry(-th)
        if g > 0.0:
            for ix in range(nxlo, nxhi + 1):
                base = ix * Ny
                for iy in range(nylo, nyhi + 1):
                    idx = base + iy
                    s = s_grid[idx]
                    if s == 0.0:
                        continue
                    c = c_grid[idx]
                    a0, a1 = r0[idx], r1[idx]
                    r0[idx] = c * a0 + s * a1
                    r1[idx] = -s * a0 + c * a1
                    a2_, a3 = r2[idx], r3[idx]
                    r2[idx] = c * a2_ + s * a3
                    r3[idx] = -s * a2_ + c * a3
                    b0, b1 = i0[idx], i1[idx]
                    i0[idx] = c * b0 + s * b1
                    i1[idx] = -s * b0 + c * b1
                    b2, b3 = i2[idx], i3[idx]
                    i2[idx] = c * b2 + s * b3
                    i3[idx] = -s * b2 + c * b3
        # 8. Sm_y
        zero_box(nxlo, nxhi, nylo, nyhi)
        for ix in range(nxlo, nxhi + 1):
            base = ix * Ny
            for iy in range(nylo, nyhi + 1):
                idx = base + iy
                iym = base + iy_m[iy]
                a0, a1, a2_, a3 = r0[idx], r1[idx], r2[idx], r3[idx]
                b0, b1, b2, b3 = i0[idx], i1[idx], i2[idx], i3[idx]
                rp02 = 0.5 * (a0 + a2_)
                rp13 = 0.5 * (a1 - a3)
                ip02 = 0.5 * (b0 + b2)
                ip13 = 0.5 * (b1 - b3)
                rm02 = 0.5 * (a0 - a2_)
                rm13 = 0.5 * (a1 + a3)
                im02 = 0.5 * (b0 - b2)
                im13 = 0.5 * (b1 + b3)
                nr0[idx] += rp02
                nr2[idx] += rp02
                nr1[idx] += rp13
                nr3[idx] -= rp13
                ni0[idx] += ip02
                ni2[idx] += ip02
                ni1[idx] += ip13
                ni3[idx] -= ip13
                nr0[iym] += rm02
                nr2[iym] -= rm02
                nr1[iym] += rm13
                nr3[iym] += rm13
                ni0[iym] += im02
                ni2[iym] -= im02
                ni1[iym] += im13
                ni3[iym] += im13
        r0, nr0 = nr0, r0
        r1, nr1 = nr1, r1
        r2, nr2 = nr2, r2
        r3, nr3 = nr3, r3
        i0, ni0 = ni0, i0
        i1, ni1 = ni1, i1
        i2, ni2 = ni2, i2
        i3, ni3 = ni3, i3
        xlo, xhi, ylo, yhi = nxlo, nxhi, nylo, nyhi

    tot = 0.0
    mx = 0.0
    my = 0.0
    px_e = 0.0
    py_e = 0.0
    edge_leak = 0.0
    for ix in range(xlo, xhi + 1):
        x = ix - x0_idx
        base = ix * Ny
        bp = ix_p[ix] * Ny
        bm = ix_m[ix] * Ny
        for iy in range(ylo, yhi + 1):
            y = iy - y0_idx
            idx = base + iy
            p = (
                r0[idx] ** 2 + r1[idx] ** 2 + r2[idx] ** 2 + r3[idx] ** 2
                + i0[idx] ** 2 + i1[idx] ** 2 + i2[idx] ** 2 + i3[idx] ** 2
            )
            if p == 0.0:
                continue
            tot += p
            mx += x * p
            my += y * p
            if ix <= 2 or ix >= Nx - 3 or iy <= 2 or iy >= Ny - 3:
                edge_leak += p
            ip = base + iy_p[iy]
            im = base + iy_m[iy]
            py_e += 0.5 * (
                r0[idx] * (i0[ip] - i0[im]) - i0[idx] * (r0[ip] - r0[im])
                + r1[idx] * (i1[ip] - i1[im]) - i1[idx] * (r1[ip] - r1[im])
                + r2[idx] * (i2[ip] - i2[im]) - i2[idx] * (r2[ip] - r2[im])
                + r3[idx] * (i3[ip] - i3[im]) - i3[idx] * (r3[ip] - r3[im])
            )
            ipx = bp + iy
            imx = bm + iy
            px_e += 0.5 * (
                r0[idx] * (i0[ipx] - i0[imx]) - i0[idx] * (r0[ipx] - r0[imx])
                + r1[idx] * (i1[ipx] - i1[imx]) - i1[idx] * (r1[ipx] - r1[imx])
                + r2[idx] * (i2[ipx] - i2[imx]) - i2[idx] * (r2[ipx] - r2[imx])
                + r3[idx] * (i3[ipx] - i3[imx]) - i3[idx] * (r3[ipx] - r3[imx])
            )
    return {
        "norm_err": abs(tot - 1.0),
        "edge_leak": edge_leak,
        "mean_x": mx / tot,
        "mean_y": my / tot,
        "px": px_e / tot,
        "py": py_e / tot,
        "max_phi": max_phi,
    }


def run_part_8b():
    t0 = time.time()
    print("\n=== PART (8b): Explicitly PUT-IN Gravitational Tick-Slowing & Wave Bending ===")
    disp = verify_2d_split_step_dispersion()
    print(f"  [Dispersion] max_formula_err={disp['max_formula_err']:.2e}, small_k={disp['small_k_checks']}")

    # Grid 104 x 120, x0=48, y0=46, x_start=-15, T=32 (exact periodic torus -> norm_err < 1e-13)
    Nx, Ny = 104, 120
    x0_idx, y0_idx = 48, 46
    T = 32
    x_start = -15
    kx0 = 0.6
    sig = 4.0

    # Free control at b = 8 (translation-invariant in y when g = 0, verified!)
    f1 = evolve_2d_packet(Nx, Ny, x0_idx, y0_idx, T, 8, 0.0, "3D", 4.0, +1, x_start=x_start, kx0=kx0, sig=sig)
    f2 = evolve_2d_packet(Nx, Ny, x0_idx, y0_idx, T, 8, 0.0, "3D", 4.0, -1, x_start=x_start, kx0=kx0, sig=sig)
    x_free = 0.5 * (f1["mean_x"] + f2["mean_x"])
    y_free_rel = 0.5 * (f1["mean_y"] + f2["mean_y"]) - 8.0
    v0_eff = (x_free - x_start) / T
    print(f"  [Free control] <x>={x_free:.6f} (v0_eff={v0_eff:.6f}), <y>-b={y_free_rel:+.2e}, norm_err={max(f1['norm_err'], f2['norm_err']):.2e}")

    b_list = [6, 8, 10, 12, 15, 18, 22]

    def run_potential(mode, g, a2):
        rows = []
        for b in b_list:
            r1 = evolve_2d_packet(Nx, Ny, x0_idx, y0_idx, T, b, g, mode, a2, +1, x_start=x_start, kx0=kx0, sig=sig)
            r2 = evolve_2d_packet(Nx, Ny, x0_idx, y0_idx, T, b, g, mode, a2, -1, x_start=x_start, kx0=kx0, sig=sig)
            xg = 0.5 * (r1["mean_x"] + r2["mean_x"])
            yg = 0.5 * (r1["mean_y"] + r2["mean_y"])
            px = 0.5 * (r1["px"] + r2["px"])
            py = 0.5 * (r1["py"] + r2["py"])
            dth = math.atan2(py, px)
            dy = (yg - b) - y_free_rel
            dx = x_free - xg
            dt = dx / v0_eff
            # Eikonal comparison along finite segment x in [x_start, xg] with 2-Phi_eff
            n_quad = 200
            x_a, x_b = float(x_start), xg
            h_q = (x_b - x_a) / n_quad
            eik_dth = 0.0
            shap_dx = 0.0
            for q in range(n_quad):
                xq = x_a + (q + 0.5) * h_q
                r2q = xq * xq + b * b + a2
                if mode == "3D":
                    # cos(omega) ~ 1 - (1-Phi)^2(1-cos k) -> effective potential ~ 2 Phi (or 1.03*2*Phi at k=0.6)
                    phi_q = g / math.sqrt(r2q)
                    dphi_dy = -g * b / (r2q ** 1.5)
                else:
                    phi_q = g / (r2q ** 3)
                    dphi_dy = -6.0 * g * b / (r2q ** 4)
                eik_dth += dphi_dy * h_q
                shap_dx += phi_q * h_q
            rows.append({
                "b": b,
                "norm_err": max(r1["norm_err"], r2["norm_err"]),
                "edge_leak": max(r1["edge_leak"], r2["edge_leak"]),
                "mean_x": round(xg, 6),
                "mean_y": round(yg, 6),
                "dy": round(dy, 6),
                "dx_lag": round(dx, 6),
                "dt_shapiro": round(dt, 6),
                "delta_theta": round(dth, 8),
                "slope_dy_dx": round(dy / (xg - x_start), 8),
                "eik_1phi_dth": round(eik_dth, 8),
                "shapiro_1phi_dx": round(shap_dx, 6),
                "max_phi": round(r1["max_phi"], 6),
            })
            print(
                f"  [{mode} b={b:2d}] norm={rows[-1]['norm_err']:.1e}, dth={dth:+.6f} "
                f"(eik_2phi={2*eik_dth:+.6f}), dy={dy:+.4f}, dt={dt:+.4f}"
            )
        return rows

    rows_3d = run_potential("3D", 0.25, 4.0)      # max Phi = 0.25/2 = 0.125 <= 0.15
    rows_8d = run_potential("8D", 614.4, 16.0)    # a=4, a^2=16, 16^3=4096, max Phi = 614.4/4096 = 0.15

    # Power-law fits: |delta_theta(b)| ~ b^{-p} and dt(b) scaling
    bs_10_22 = [r["b"] for r in rows_3d if r["b"] >= 10]
    th_3d_10_22 = [abs(r["delta_theta"]) for r in rows_3d if r["b"] >= 10]
    p3_10_22 = -fit_loglog_slope(bs_10_22, th_3d_10_22)

    bs_12_22 = [r["b"] for r in rows_3d if r["b"] >= 12]
    th_3d_12_22 = [abs(r["delta_theta"]) for r in rows_3d if r["b"] >= 12]
    p3_12_22 = -fit_loglog_slope(bs_12_22, th_3d_12_22)

    th_8d_10_22 = [abs(r["delta_theta"]) for r in rows_8d if r["b"] >= 10]
    p8_10_22 = -fit_loglog_slope(bs_10_22, th_8d_10_22)

    th_8d_12_22 = [abs(r["delta_theta"]) for r in rows_8d if r["b"] >= 12]
    p8_12_22 = -fit_loglog_slope(bs_12_22, th_8d_12_22)

    # Shapiro delay scaling: 3D vs ln(1/b) linear correlation & 8D power law over b in [10..22]
    dt_3d_all = [r["dt_shapiro"] for r in rows_3d]
    ln_inv_b = [math.log(1.0 / r["b"]) for r in rows_3d]
    mx_l = sum(ln_inv_b) / len(ln_inv_b)
    my_d = sum(dt_3d_all) / len(dt_3d_all)
    num_c = sum((a - mx_l) * (b_ - my_d) for a, b_ in zip(ln_inv_b, dt_3d_all))
    den_c = math.sqrt(sum((a - mx_l) ** 2 for a in ln_inv_b) * sum((b_ - my_d) ** 2 for b_ in dt_3d_all))
    corr_3d_ln = num_c / den_c if den_c > 0 else 0.0

    dt_8d_10_22 = [r["dt_shapiro"] for r in rows_8d if r["b"] >= 10]
    p8_dt_10_22 = -fit_loglog_slope(bs_10_22, dt_8d_10_22) if all(x > 0 for x in dt_8d_10_22) else None
    dt_8d_10_18 = [r["dt_shapiro"] for r in rows_8d if 10 <= r["b"] <= 18]
    p8_dt_10_18 = -fit_loglog_slope([10, 12, 15, 18], dt_8d_10_18) if all(x > 0 for x in dt_8d_10_18) else None

    max_norm_8b = max([f1["norm_err"], f2["norm_err"]] + [r["norm_err"] for r in rows_3d + rows_8d])
    print(f"  [Fits] p3(10..22)={p3_10_22:.4f}, p3(12..22)={p3_12_22:.4f} | p8(10..22)={p8_10_22:.4f}, p8(12..22)={p8_12_22:.4f}")
    print(f"  [Shapiro] corr(dt_3D, ln(1/b))={corr_3d_ln:.5f} | p8_dt(10..18)={p8_dt_10_18}, p8_dt(10..22)={p8_dt_10_22}")

    return {
        "runtime_s": round(time.time() - t0, 3),
        "grid": {"Nx": Nx, "Ny": Ny, "x0": x0_idx, "y0": y0_idx, "T": T, "x_start": x_start, "kx0": kx0, "sigma": sig},
        "dispersion_checks": disp,
        "free_control": {"x_free": round(x_free, 6), "y_free_rel": round(y_free_rel, 8), "v0_eff": round(v0_eff, 6)},
        "max_norm_err_8b": max_norm_8b,
        "potential_3D_1_over_r": {"g": 0.25, "a2": 4.0, "rows": rows_3d},
        "potential_8D_1_over_r6": {"g": 614.4, "a2": 16.0, "rows": rows_8d},
        "fits": {
            "p3_dth_b10_22": round(p3_10_22, 6),
            "p3_dth_b12_22": round(p3_12_22, 6),
            "p8_dth_b10_22": round(p8_10_22, 6),
            "p8_dth_b12_22": round(p8_12_22, 6),
            "corr_dt3d_vs_ln_inv_b": round(corr_3d_ln, 6),
            "p8_dt_b10_18": round(p8_dt_10_18, 6) if p8_dt_10_18 is not None else None,
            "p8_dt_b10_22": round(p8_dt_10_22, 6) if p8_dt_10_22 is not None else None,
        },
    }


def main():
    t_start = time.time()
    print("=== Run 1580: Wave 23B / Pre-Registered Trial #8 ===")
    res_8a = run_part_8a()
    res_8b = run_part_8b()
    total_s = round(time.time() - t_start, 3)

    out = {
        "trial": 8,
        "wave": "23B",
        "open_debt_1": "The step from the One (1, 0, whole ticks) to E_8 / E_{10} is NOT solid; it is the biggest open debt of the entire project.",
        "total_runtime_s": total_s,
        "part_8a": res_8a,
        "part_8b": res_8b,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Saved {out_path} in {total_s:.3f}s")


if __name__ == "__main__":
    main()
