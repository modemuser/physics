"""Run 1576: Wave 22A (Pre-Registered Trial #4, Phase 1: Light Cone, Top Speed, and Waves That Add)
E_9 Reading-Bit / P_F-Chiral Half-Step Walk:
  W_chiral = (I x U_{D9}) o S_chiral
  S_chiral = (D_9^+ x Pi_+) + (D_9^- x Pi_-),  Pi_+- = (I +- PF16) / 2
where D_9^+ = G_9 o F_9 (five-first), D_9^- = F_9 o G_9 = (D_9^+)^{-1} (four-first),
and U_{D9} = U_{G9} U_{F9} in SO(16) (Weil16.lean Basis B; sole P_F mixer is 0-based U_5 / Bourbaki U_6).

Pure Python 3.9 stdlib only. Clean crystal only.
No empirical comparisons. No long dashes.
"""
import cmath
import json
import math
import os
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack
from sims.run1506.run import C9, apply_word, B_N

F9_NODES = (1, 2, 4, 6, 8)  # Bourbaki {2, 3, 5, 7, closing 9}
G9_NODES = (0, 3, 5, 7)     # Bourbaki {1, 4, 6, 8}
WEIL_SIGN = (1, -1, -1, 1, -1, 1, -1, 1, 1)


# ---------------------------------------------------------------------------
# Exact Q(sqrt(2)) matrix helpers for 16D Weil16.lean verification
# ---------------------------------------------------------------------------
Q2_ZERO = (F(0), F(0))
Q2_ONE = (F(1), F(0))
Q2_INV_SQRT2 = (F(0), F(1, 2))


def q2_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q2_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q2_mat_mul(A, B):
    n = len(A)
    res = [[Q2_ZERO] * n for _ in range(n)]
    for i in range(n):
        ai = A[i]
        for k in range(n):
            aik = ai[k]
            if aik[0] == 0 and aik[1] == 0:
                continue
            bk = B[k]
            for j in range(n):
                res[i][j] = q2_add(res[i][j], q2_mul(aik, bk[j]))
    return res


def q2_mat_T(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def q2_mat_eye(n):
    return [[Q2_ONE if i == j else Q2_ZERO for j in range(n)] for i in range(n)]


def build_weil16_exact():
    """Build exact Basis B generators hatT 0..8, PF16, U_0..U_8, U_{F9}, U_{G9}, U_{D9} matching Weil16.lean."""
    def bit_at(i, k):
        return bool((i >> k) & 1)

    def signed_perm16(mask, sgn_fn):
        M = [[0] * 16 for _ in range(16)]
        for i in range(16):
            M[i][i ^ mask] = -1 if sgn_fn(i) else 1
        return M

    hatT = [
        signed_perm16(4, lambda i: bit_at(i, 2)),
        signed_perm16(1, lambda i: bit_at(i, 0) ^ bit_at(i, 1) ^ bit_at(i, 3)),
        signed_perm16(1, lambda i: not (bit_at(i, 0) ^ bit_at(i, 1) ^ bit_at(i, 2) ^ bit_at(i, 3))),
        signed_perm16(2, lambda i: not bit_at(i, 1)),
        signed_perm16(1, lambda i: not (bit_at(i, 0) ^ bit_at(i, 1))),
        signed_perm16(10, lambda i: bit_at(i, 1)),
        signed_perm16(1, lambda i: not (bit_at(i, 0) ^ bit_at(i, 3))),
        signed_perm16(2, lambda i: bit_at(i, 0) ^ bit_at(i, 1)),
        signed_perm16(1, lambda i: bit_at(i, 0)),
    ]

    PF16_int = [[(1 if i < 8 else -1) if i == j else 0 for j in range(16)] for i in range(16)]
    PF16_q2 = [[(F(PF16_int[i][j]), F(0)) for j in range(16)] for i in range(16)]

    weilA = []
    U_q2 = []
    for k in range(9):
        Ak = [[(WEIL_SIGN[k] if i == j else 0) + hatT[k][i][j] for j in range(16)] for i in range(16)]
        weilA.append(Ak)
        Uk = [[q2_mul(Q2_INV_SQRT2, (F(Ak[i][j]), F(0))) for j in range(16)] for i in range(16)]
        U_q2.append(Uk)

    I16_q2 = q2_mat_eye(16)
    negI16_q2 = [[(F(-1) if i == j else F(0), F(0)) for j in range(16)] for i in range(16)]

    # Verify orthogonality, [PF16, U_k] = 0 for k != 5, U_5 mixing at 1/sqrt(2)
    for k in range(9):
        assert q2_mat_mul(U_q2[k], q2_mat_T(U_q2[k])) == I16_q2
        comm_pf = (q2_mat_mul(PF16_q2, U_q2[k]) == q2_mat_mul(U_q2[k], PF16_q2))
        if k != 5:
            assert comm_pf
        else:
            assert not comm_pf

    # Check U_5 V_+ <-> V_- off-diagonal entries are exact +-1/sqrt(2)
    u5_cross_vals = set()
    u5_vp_to_vm_wt = F(0)
    for i in range(8, 16):
        for j in range(8):
            val = U_q2[5][i][j]
            if val != Q2_ZERO:
                assert val in (Q2_INV_SQRT2, (F(0), F(-1, 2)))
                u5_cross_vals.add(val)
                u5_vp_to_vm_wt = u5_vp_to_vm_wt + q2_mul(val, val)[0]
    assert u5_vp_to_vm_wt == F(4)  # 4 out of 8 basis states = 50%

    # Commutation inside F9 and G9
    for grp in (F9_NODES, G9_NODES):
        for i in grp:
            for j in grp:
                assert q2_mat_mul(U_q2[i], U_q2[j]) == q2_mat_mul(U_q2[j], U_q2[i])

    UF9_q2 = I16_q2
    for k in F9_NODES:
        UF9_q2 = q2_mat_mul(U_q2[k], UF9_q2)
    UG9_q2 = I16_q2
    for k in G9_NODES:
        UG9_q2 = q2_mat_mul(U_q2[k], UG9_q2)
    UD9_q2 = q2_mat_mul(UG9_q2, UF9_q2)

    # Verify orders: UF9^4 = -I, UG9^4 = +I, UD9^30 = +I, UD9^15 != +-I
    uf2 = q2_mat_mul(UF9_q2, UF9_q2)
    uf4 = q2_mat_mul(uf2, uf2)
    assert uf4 == negI16_q2
    ug2 = q2_mat_mul(UG9_q2, UG9_q2)
    ug4 = q2_mat_mul(ug2, ug2)
    assert ug4 == I16_q2

    pows = [I16_q2]
    for _ in range(30):
        pows.append(q2_mat_mul(UD9_q2, pows[-1]))
    assert pows[30] == I16_q2
    assert pows[15] != I16_q2 and pows[15] != negI16_q2
    assert pows[10] != I16_q2 and pows[6] != I16_q2

    # Convert to float 16x16 matrices
    def to_flt(M):
        s2 = math.sqrt(2.0)
        return [[float(x[0]) + float(x[1]) * s2 for x in row] for row in M]

    UD9_f = to_flt(UD9_q2)
    U5_f = to_flt(U_q2[5])
    ud9_cross = sum(UD9_f[i][j] ** 2 for i in range(8, 16) for j in range(8))

    return {
        "U_q2": U_q2,
        "UF9_q2": UF9_q2,
        "UG9_q2": UG9_q2,
        "UD9_q2": UD9_q2,
        "UD9_f": UD9_f,
        "U5_f": U5_f,
        "PF_diag": [1 if i < 8 else -1 for i in range(16)],
        "ud9_vp_to_vm_weight_of_8": round(ud9_cross, 12),
        "u5_vp_to_vm_weight_of_8": int(u5_vp_to_vm_wt),
    }


# ---------------------------------------------------------------------------
# E_9 root action and exact D_9 orbit decomposition
# ---------------------------------------------------------------------------
def sigma_loop(r, n):
    b = B_N(C9, stack.DELTA, tuple(r) + (0,))
    return 1 if ((n * b) & 1) == 0 else -1


def build_d9_orbits():
    roots = e8.ROOTS
    idx_map = e8.INDEX
    D9_word = [(i, 1) for i in F9_NODES] + [(i, 1) for i in G9_NODES]
    D9_rev_word = [(i, 1) for i in G9_NODES] + [(i, 1) for i in F9_NODES]

    d9_plus = [None] * 240
    d9_rev = [None] * 240
    for idx, r in enumerate(roots):
        w, s = apply_word(C9, D9_word, stack.of_pair(r, 0), 1)
        rw, nf = stack.w_of(w), stack.frame_of(w)
        assert nf == r[7]
        sl = sigma_loop(r, 0) * s * sigma_loop(rw, nf)
        d9_plus[idx] = (idx_map[rw], nf, sl)

        wr, sr = apply_word(C9, D9_rev_word, stack.of_pair(r, 0), 1)
        rwr, nfr = stack.w_of(wr), stack.frame_of(wr)
        slr = sigma_loop(r, 0) * sr * sigma_loop(rwr, nfr)
        d9_rev[idx] = (idx_map[rwr], nfr, slr)

    # Exact inverse of d9_plus
    d9_inv = [None] * 240
    sign_diffs_rev_vs_inv = 0
    for idx, (nr, dn, sg) in enumerate(d9_plus):
        d9_inv[nr] = (idx, -dn, sg)
        assert d9_rev[nr][0] == idx and d9_rev[nr][1] == -dn
        if d9_rev[nr][2] != sg:
            sign_diffs_rev_vs_inv += 1

    # Decompose into closed orbits
    seen = [False] * 240
    orbits = []
    root_to_orb = {}
    for i in range(240):
        if seen[i]:
            continue
        cyc = []
        dn_list = []
        sg_plus_list = []
        cur = i
        while not seen[cur]:
            seen[cur] = True
            cyc.append(cur)
            nr, dn, sg = d9_plus[cur]
            dn_list.append(dn)
            sg_plus_list.append(sg)
            cur = nr
        assert cur == i
        L = len(cyc)
        # Verify invariance under D9_minus
        sg_rev_list = []
        for m in range(L):
            r_cur = cyc[m]
            r_prev = cyc[(m - 1) % L]
            assert d9_rev[r_cur][0] == r_prev and d9_rev[r_cur][1] == -dn_list[(m - 1) % L]
            sg_rev_list.append(d9_rev[r_cur][2])

        F_orb = sum(dn_list)
        S_orb = 1
        for sg in sg_plus_list:
            S_orb *= sg
        orb_id = len(orbits)
        for m, r_idx in enumerate(cyc):
            root_to_orb[r_idx] = (orb_id, m)
        orbits.append({
            "id": orb_id,
            "L": L,
            "F_orb": F_orb,
            "F_30": F_orb * (30 // L),
            "S_orb": S_orb,
            "abs_drift": abs(F_orb) / L,
            "drift_frac": str(F(F_orb, L)),
            "cyc": cyc,
            "dn": dn_list,
            "sg_plus": sg_plus_list,
            "sg_rev": sg_rev_list,
            "rep_root": roots[cyc[0]],
        })

    return d9_plus, d9_inv, d9_rev, orbits, root_to_orb, sign_diffs_rev_vs_inv


# ---------------------------------------------------------------------------
# Orbit-sector time evolution engine
# ---------------------------------------------------------------------------
def make_coin_apply(M):
    """Return fast function applying 16x16 real matrix M to length-16 complex list."""
    # Precompute nonzero entries per row
    rows_nz = [[(j, M[i][j]) for j in range(16) if abs(M[i][j]) > 1e-15] for i in range(16)]

    def apply(v):
        out = [0j] * 16
        for i in range(16):
            acc = 0j
            for j, mij in rows_nz[i]:
                acc += mij * v[j]
            out[i] = acc
        return out

    return apply


def evolve_orbit_step(orb, frames, coin_fn, mode="geom", op_order="coin_after"):
    """One tick on a single invariant D_9 orbit.
    frames: dict {n: list of L lists of 16 complex}.
    mode: 'geom' (signs +1), 'tits_inv' (sg_plus forward, sg_plus[m-1] backward), 'tits_rev' (sg_plus forward, sg_rev backward).
    op_order: 'coin_after' -> (I x U) o S_chiral; 'coin_before' -> S_chiral o (I x U).
    """
    L = orb["L"]
    dn = orb["dn"]
    if mode == "geom":
        sg_p = [1] * L
        sg_m = [1] * L
    elif mode == "tits_inv":
        sg_p = orb["sg_plus"]
        sg_m = [orb["sg_plus"][(m - 1) % L] for m in range(L)]
    elif mode == "tits_rev":
        sg_p = orb["sg_plus"]
        sg_m = orb["sg_rev"]
    else:
        raise ValueError(mode)

    def apply_coin(st):
        out = {}
        for n, blk in st.items():
            out[n] = [coin_fn(blk[m]) for m in range(L)]
        return out

    def apply_shift(st):
        out = {}
        for n, blk in st.items():
            for m in range(L):
                v = blk[m]
                # V_+ part (0..7)
                has_p = any(v[s] != 0j for s in range(8))
                if has_p:
                    nn_p = n + dn[m]
                    mp = (m + 1) % L
                    sp = sg_p[m]
                    dst = out.get(nn_p)
                    if dst is None:
                        dst = [[0j] * 16 for _ in range(L)]
                        out[nn_p] = dst
                    dm = dst[mp]
                    for s in range(8):
                        if v[s] != 0j:
                            dm[s] += sp * v[s]
                # V_- part (8..15)
                has_m = any(v[s] != 0j for s in range(8, 16))
                if has_m:
                    mm = (m - 1) % L
                    nn_m = n - dn[mm]
                    sm = sg_m[m]
                    dst = out.get(nn_m)
                    if dst is None:
                        dst = [[0j] * 16 for _ in range(L)]
                        out[nn_m] = dst
                    dm = dst[mm]
                    for s in range(8, 16):
                        if v[s] != 0j:
                            dm[s] += sm * v[s]
        return out

    if op_order == "coin_after":
        return apply_coin(apply_shift(frames))
    elif op_order == "coin_before":
        return apply_shift(apply_coin(frames))
    else:
        raise ValueError(op_order)


def state_prob_by_n(frames):
    prob = {}
    for n, blk in frames.items():
        p = 0.0
        for v in blk:
            for z in v:
                p += z.real * z.real + z.imag * z.imag
        if p > 1e-30:
            prob[n] = p
    return prob


def stats_from_prob(prob, t):
    tot = sum(prob.values())
    mean_n = sum(n * p for n, p in prob.items()) / tot
    var_n = sum(((n - mean_n) ** 2) * p for n, p in prob.items()) / tot
    sigma_n = math.sqrt(max(0.0, var_n))
    nz = [n for n, p in prob.items() if p > 1e-26]
    max_abs = max((abs(n) for n in nz), default=0)
    sorted_abs = sorted(prob.items(), key=lambda kv: abs(kv[0]))
    cum = 0.0
    q90 = 0
    q99 = 0
    got90 = False
    for n, p in sorted_abs:
        cum += p / tot
        if not got90 and cum >= 0.90:
            q90 = abs(n)
            got90 = True
        if cum >= 0.99:
            q99 = abs(n)
            break
    out3 = sum(p for n, p in prob.items() if abs(n) > 3) / tot
    left3 = sum(p for n, p in prob.items() if n < -3) / tot
    right3 = sum(p for n, p in prob.items() if n > 3) / tot
    peak_n = max(prob, key=lambda n: prob[n])
    return {
        "tot_norm": tot,
        "mean_n": mean_n,
        "sigma_n": sigma_n,
        "max_abs_n": max_abs,
        "c_outer_t": max_abs / t if t > 0 else 0.0,
        "q90": q90,
        "q99": q99,
        "v90": q90 / t if t > 0 else 0.0,
        "v99": q99 / t if t > 0 else 0.0,
        "frac_outside_3": out3,
        "frac_left_3": left3,
        "frac_right_3": right3,
        "peak_n": peak_n,
    }


def log_log_slope(ts, sigmas):
    pts = [(math.log(t), math.log(s)) for t, s in zip(ts, sigmas) if t > 0 and s > 1e-12]
    if len(pts) < 2:
        return 0.0
    mx = sum(x for x, _ in pts) / len(pts)
    my = sum(y for _, y in pts) / len(pts)
    den = sum((x - mx) ** 2 for x, _ in pts)
    if den == 0.0:
        return 0.0
    return sum((x - mx) * (y - my) for x, y in pts) / den


def make_init_state(orb, m0, n0, spinor_vec):
    L = orb["L"]
    blk = [[0j] * 16 for _ in range(L)]
    blk[m0] = [complex(x) for x in spinor_vec]
    return {n0: blk}


def run_evolution_for_orbit(orb, coin_fn, m0=0, spinor=None, mode="geom", op_order="coin_after", t_max=200):
    if spinor is None:
        s2 = 1.0 / math.sqrt(2.0)
        spinor = [s2 if i in (0, 8) else 0.0 for i in range(16)]
    st = make_init_state(orb, m0, 0, spinor)
    max_norm_err = 0.0
    max_c_outer = 0.0
    cone_violations = 0
    ts_fit = []
    sig_fit = []
    ts_fit_late = []
    sig_fit_late = []
    snaps = {}
    for t in range(1, t_max + 1):
        st = evolve_orbit_step(orb, st, coin_fn, mode=mode, op_order=op_order)
        prob = state_prob_by_n(st)
        tot = sum(prob.values())
        max_norm_err = max(max_norm_err, abs(tot - 1.0))
        for n, p in prob.items():
            if abs(n) > 2 * t and p > 1e-26:
                cone_violations += 1
        s_t = stats_from_prob(prob, t)
        max_c_outer = max(max_c_outer, s_t["c_outer_t"])
        if t >= 30:
            ts_fit.append(t)
            sig_fit.append(s_t["sigma_n"])
        if t >= 60:
            ts_fit_late.append(t)
            sig_fit_late.append(s_t["sigma_n"])
        if t in (1, 2, 5, 10, 30, 60, 120, 200):
            snaps[str(t)] = {k: round(v, 8) if isinstance(v, float) else v for k, v in s_t.items()}
    return {
        "max_norm_err": max_norm_err,
        "cone_violations": cone_violations,
        "sup_c_outer": max_c_outer,
        "alpha_30_200": round(log_log_slope(ts_fit, sig_fit), 6),
        "alpha_60_200": round(log_log_slope(ts_fit_late, sig_fit_late), 6),
        "snapshots": snaps,
    }


# ---------------------------------------------------------------------------
# Exact pure-Python unitary eigensolver (Cayley transform + Hermitian Jacobi)
# ---------------------------------------------------------------------------
def mat_inv_c(A):
    n = len(A)
    M = [row[:] + [1.0 + 0j if i == j else 0j for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-12:
            raise ZeroDivisionError("Singular")
        M[col], M[piv] = M[piv], M[col]
        inv_p = 1.0 / M[col][col]
        M[col] = [x * inv_p for x in M[col]]
        mc = M[col]
        for r in range(n):
            if r != col and M[r][col] != 0j:
                f = M[r][col]
                mr = M[r]
                for c in range(col, 2 * n):
                    mr[c] -= f * mc[c]
    return [row[n:] for row in M]


def mm_c(A, B):
    n = len(A)
    BT = list(zip(*B))
    return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]


def hermitian_jacobi_eigs_vecs(H, tol=1e-11, max_sweeps=10, need_vecs=True):
    """Return sorted eigenvalues and unitary eigenvector columns V (H V = V diag(evals))."""
    n = len(H)
    A = [row[:] for row in H]
    V = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)] if need_vecs else None
    for _ in range(max_sweeps):
        changed = False
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                mag = abs(apq)
                if mag < tol:
                    continue
                changed = True
                app = A[p][p].real
                aqq = A[q][q].real
                phase = apq / mag
                tau = (aqq - app) / (2.0 * mag)
                t = (1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau))) * (1.0 if tau >= 0 else -1.0)
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                sp = s * phase
                sp_c = s * phase.conjugate()
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - sp_c * akq
                        nkq = sp * akp + c * akq
                        A[k][p] = nkp
                        A[p][k] = nkp.conjugate()
                        A[k][q] = nkq
                        A[q][k] = nkq.conjugate()
                A[p][p] = app - t * mag
                A[q][q] = aqq + t * mag
                A[p][q] = 0j
                A[q][p] = 0j
                if need_vecs:
                    for k in range(n):
                        vk = V[k]
                        vkp = vk[p]
                        vkq = vk[q]
                        vk[p] = c * vkp - sp_c * vkq
                        vk[q] = sp * vkp + c * vkq
        if not changed:
            break
    eigs = [A[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda i: eigs[i])
    eigs_s = [eigs[i] for i in order]
    vecs_s = [[V[r][i] for i in order] for r in range(n)] if need_vecs else None
    return eigs_s, vecs_s


def unitary_eigsystem(U, need_vecs=True, jacobi_tol=1e-11, jacobi_sweeps=10):
    """Exact eigenangles omega in (-pi, pi] where U v = exp(-i omega) v, and eigenvectors."""
    n = len(U)
    for shift in (0.13729, 0.91843, 1.84127, 2.71035):
        ep = cmath.exp(1j * shift)
        IpU = [[(1.0 if i == j else 0j) + ep * U[i][j] for j in range(n)] for i in range(n)]
        try:
            inv_IpU = mat_inv_c(IpU)
        except ZeroDivisionError:
            continue
        if max(abs(x) for row in inv_IpU for x in row) > 1e4:
            continue
        ImU = [[(1.0 if i == j else 0j) - ep * U[i][j] for j in range(n)] for i in range(n)]
        H = mm_c(ImU, inv_IpU)
        H = [[0.5 * (1j * H[i][j] + (1j * H[j][i]).conjugate()) for j in range(n)] for i in range(n)]
        lam_H, vecs = hermitian_jacobi_eigs_vecs(H, tol=jacobi_tol, max_sweeps=jacobi_sweeps, need_vecs=need_vecs)
        pairs = []
        for idx, l in enumerate(lam_H):
            alpha = 2.0 * math.atan(l) - shift
            omega = -alpha
            omega = (omega + math.pi) % (2.0 * math.pi) - math.pi
            col = [vecs[r][idx] for r in range(n)] if need_vecs else None
            pairs.append((omega, col))
        pairs.sort(key=lambda x: x[0])
        return [p[0] for p in pairs], ([p[1] for p in pairs] if need_vecs else None)
    raise RuntimeError("Cayley failed on unitary matrix")


def full_orbit_bloch_matrix(orb, coin_M, k_val, mode="geom"):
    """Build explicit 16L x 16L Bloch matrix M_orbit(k) for verification and Tits-rev testing."""
    L = orb["L"]
    dn = orb["dn"]
    dim = 16 * L
    if mode == "geom":
        sg_p = [1] * L
        sg_m = [1] * L
    elif mode == "tits_inv":
        sg_p = orb["sg_plus"]
        sg_m = [orb["sg_plus"][(m - 1) % L] for m in range(L)]
    elif mode == "tits_rev":
        sg_p = orb["sg_plus"]
        sg_m = orb["sg_rev"]
    else:
        raise ValueError(mode)

    M = [[0j] * dim for _ in range(dim)]
    for m in range(L):
        mp = (m + 1) % L
        mm = (m - 1) % L
        ph_p = sg_p[m] * cmath.exp(-1j * k_val * dn[m])
        ph_m = sg_m[m] * cmath.exp(1j * k_val * dn[mm])
        for s_in in range(8):
            col = m * 16 + s_in
            row_base = mp * 16
            for s_out in range(16):
                if coin_M[s_out][s_in] != 0.0:
                    M[row_base + s_out][col] += coin_M[s_out][s_in] * ph_p
        for s_in in range(8, 16):
            col = m * 16 + s_in
            row_base = mm * 16
            for s_out in range(16):
                if coin_M[s_out][s_in] != 0.0:
                    M[row_base + s_out][col] += coin_M[s_out][s_in] * ph_m
    return M


def bloch_1d_theta_matrix(coin_M, theta):
    """M_1D(theta) = U_coin * diag(e^{-i theta} on V_+, e^{+i theta} on V_-)."""
    ep = cmath.exp(-1j * theta)
    em = cmath.exp(1j * theta)
    return [[coin_M[i][j] * (ep if j < 8 else em) for j in range(16)] for i in range(16)]


def hellmann_feynman_domega_dtheta(omegas, cols, M_1d, coin_M, theta):
    """Exact group velocities d omega / d theta, handling degenerate subspaces via P_F projection."""
    # Group nearly degenerate eigenangles (within 1e-8)
    n = len(omegas)
    # Build P_F matrix elements in eigenbasis: <v_a | PF | v_b>
    # Remember M_1d |v_a> = e^{-i omega_a} |v_a>, and i M^H dM/dtheta = PF16
    # Wait: check sign! M = U diag(e^{-i theta}, e^{+i theta}), so dM/dtheta = M (-i PF16)
    # Differentiating M |v> = e^{-i omega} |v>: <v | (-i PF16) | v> = -i (d omega / d theta)
    # -> d omega / d theta = <v | PF16 | v>!
    groups = []
    i = 0
    while i < n:
        j = i + 1
        while j < n and abs(omegas[j] - omegas[i]) < 1e-7:
            j += 1
        groups.append((i, j))
        i = j

    v_thetas = [0.0] * n
    for a, b in groups:
        if b - a == 1:
            col = cols[a]
            val = sum((col[r].real ** 2 + col[r].imag ** 2) * (1.0 if r < 8 else -1.0) for r in range(16))
            v_thetas[a] = val
        else:
            # Diagonalize Hermitian PF16 projected onto degenerate subspace [a, b)
            d = b - a
            P_sub = [[0j] * d for _ in range(d)]
            for u in range(d):
                cu = cols[a + u]
                for w in range(u, d):
                    cw = cols[a + w]
                    val = sum(cu[r].conjugate() * cw[r] * (1.0 if r < 8 else -1.0) for r in range(16))
                    P_sub[u][w] = val
                    P_sub[w][u] = val.conjugate()
            e_sub, _ = hermitian_jacobi_eigs_vecs(P_sub)
            for idx_sub, ev in enumerate(e_sub):
                v_thetas[a + idx_sub] = ev
    return v_thetas


# ---------------------------------------------------------------------------
# Main run
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    print("=== Run 1576: Wave 22A / Pre-Registered Trial #4 (E9 Chiral Reading-Bit Walk) ===")

    w16 = build_weil16_exact()
    UD9 = w16["UD9_f"]
    U5 = w16["U5_f"]
    print(f"[1] Weil16 verified: UD9^30=I, [PF16, U_k]=0 (k!=5), U5 cross={w16['u5_vp_to_vm_weight_of_8']}/8, UD9 cross={w16['ud9_vp_to_vm_weight_of_8']}/8")

    d9_plus, d9_inv, d9_rev, orbits, root_to_orb, sign_diffs = build_d9_orbits()
    orb_summary = Counter((o["L"], o["F_orb"], o["S_orb"]) for o in orbits)
    print(f"[2] 240 roots -> {len(orbits)} D9-orbits; rev vs inv sign diffs = {sign_diffs}/240")

    # Select representative orbits for every distinct (L, |F|, S_orb) class
    seen_classes = set()
    rep_orbits = []
    for o in sorted(orbits, key=lambda x: (-x["abs_drift"], -x["F_orb"], x["L"])):
        key = (o["L"], abs(o["F_orb"]), o["S_orb"])
        if key not in seen_classes:
            seen_classes.add(key)
            rep_orbits.append(o)
    # Identify theta's orbit (L=30, F=1, c_outer(1)=2) AND the max-drift orbit (L=5, F=1, |F|/L=1/5)
    theta_idx = e8.INDEX[e8.THETA]
    theta_orb_id, theta_m0 = root_to_orb[theta_idx]
    theta_orb = orbits[theta_orb_id]
    max_drift_orb = next(o for o in orbits if o["L"] == 5 and o["F_orb"] == 1)
    max_m0 = 0
    print(f"    theta is at orbit #{theta_orb_id} (L={theta_orb['L']}, F={theta_orb['F_orb']}, S={theta_orb['S_orb']}), step m0={theta_m0}")
    print(f"    max-drift orbit #{max_drift_orb['id']} (L={max_drift_orb['L']}, F={max_drift_orb['F_orb']}, S={max_drift_orb['S_orb']}), rep={max_drift_orb['rep_root']}")

    coin_UD9 = make_coin_apply(UD9)
    coin_U5 = make_coin_apply(U5)
    s2 = 1.0 / math.sqrt(2.0)
    spin_sym = [s2 if i in (0, 8) else 0.0 for i in range(16)]
    spin_vp = [1.0 if i == 0 else 0.0 for i in range(16)]

    # Part (a) & (b) & (c): Direct time evolution t = 0..200 across all orbit classes + variants
    print("[3] Running direct time evolution t = 0..200 across all orbit classes and variants...")
    evo_by_class = {}
    for o in rep_orbits:
        label = f"L={o['L']},F={o['F_orb']},S={o['S_orb']}"
        res_o = run_evolution_for_orbit(o, coin_UD9, m0=0, spinor=spin_sym, mode="geom", t_max=200)
        evo_by_class[label] = {
            "drift_frac": o["drift_frac"],
            "rep_root": list(o["rep_root"]),
            **res_o,
        }
        s120 = res_o["snapshots"]["120"]
        s200 = res_o["snapshots"]["200"]
        print(
            f"    {label:16s} ({o['drift_frac']:>5s}): alpha(30..200)={res_o['alpha_30_200']:.4f}, "
            f"v99(200)={s200['v99']:.4f}, out3(120,200)=({s120['frac_outside_3']:.4f},{s200['frac_outside_3']:.4f}), "
            f"cone_viol={res_o['cone_violations']}"
        )

    # Variants on max-drift orbit (L=5, F=1, S=-1) AND theta_orb (L=30, F=1, c_outer(1)=2)
    variants = {}
    variant_specs = [
        ("geom_UD9_max5_sym", max_drift_orb, coin_UD9, max_m0, spin_sym, "geom", "coin_after"),
        ("geom_UD9_max5_vp", max_drift_orb, coin_UD9, max_m0, spin_vp, "geom", "coin_after"),
        ("tits_inv_UD9_max5_sym", max_drift_orb, coin_UD9, max_m0, spin_sym, "tits_inv", "coin_after"),
        ("tits_rev_UD9_max5_sym", max_drift_orb, coin_UD9, max_m0, spin_sym, "tits_rev", "coin_after"),
        ("geom_U5_max5_sym", max_drift_orb, coin_U5, max_m0, spin_sym, "geom", "coin_after"),
        ("geom_UD9_rev_op_max5_sym", max_drift_orb, coin_UD9, max_m0, spin_sym, "geom", "coin_before"),
        ("geom_UD9_theta_sym", theta_orb, coin_UD9, theta_m0, spin_sym, "geom", "coin_after"),
        ("tits_rev_UD9_theta_sym", theta_orb, coin_UD9, theta_m0, spin_sym, "tits_rev", "coin_after"),
    ]
    for vname, vorb, vcoin, vm0, vspin, vmode, vorder in variant_specs:
        vres = run_evolution_for_orbit(vorb, vcoin, m0=vm0, spinor=vspin, mode=vmode, op_order=vorder, t_max=200)
        variants[vname] = vres
        s200 = vres["snapshots"]["200"]
        print(
            f"    variant {vname:26s}: alpha={vres['alpha_30_200']:.4f}, sup_c={vres['sup_c_outer']:.3f}, "
            f"v99(200)={s200['v99']:.4f}, out3(200)={s200['frac_outside_3']:.4f}, norm_err={vres['max_norm_err']:.2e}"
        )

    # Late-time asymptotic check t = 0..500 on max_drift_orb (L=5) and theta_orb (L=30)
    asymp_500 = {}
    for aname, aorb, am0, acoin, amode in [
        ("geom_UD9_max5_sym", max_drift_orb, max_m0, coin_UD9, "geom"),
        ("tits_rev_UD9_max5_sym", max_drift_orb, max_m0, coin_UD9, "tits_rev"),
        ("geom_U5_max5_sym", max_drift_orb, max_m0, coin_U5, "geom"),
        ("geom_UD9_theta_sym", theta_orb, theta_m0, coin_UD9, "geom"),
        ("tits_rev_UD9_theta_sym", theta_orb, theta_m0, coin_UD9, "tits_rev"),
    ]:
        st = make_init_state(aorb, am0, 0, spin_sym)
        ts_all, sig_all = [], []
        s500_stats = None
        for t in range(1, 501):
            st = evolve_orbit_step(aorb, st, acoin, mode=amode)
            prob = state_prob_by_n(st)
            st_t = stats_from_prob(prob, t)
            ts_all.append(t)
            sig_all.append(st_t["sigma_n"])
            if t == 500:
                s500_stats = {k: round(v, 8) if isinstance(v, float) else v for k, v in st_t.items()}
        a_200_500 = log_log_slope(ts_all[199:], sig_all[199:])
        a_300_500 = log_log_slope(ts_all[299:], sig_all[299:])
        asymp_500[aname] = {
            "alpha_200_500": round(a_200_500, 6),
            "alpha_300_500": round(a_300_500, 6),
            "snap_500": s500_stats,
        }
        print(f"    asymp t=500 {aname:24s}: alpha(200..500)={a_200_500:.4f}, alpha(300..500)={a_300_500:.4f}, out3(500)={s500_stats['frac_outside_3']:.4f}, v99(500)={s500_stats['v99']:.4f}")

    # Check linearity error on max_drift_orb across t = 1..60
    psi_a = make_init_state(max_drift_orb, max_m0, -3, spin_sym)
    psi_b = make_init_state(max_drift_orb, max_m0, 3, [s2 if i in (1, 9) else 0.0 for i in range(16)])
    c1 = 0.6 + 0.2j
    c2 = -0.3 + 0.5j
    psi_lin = {}
    for n, blk in psi_a.items():
        psi_lin[n] = [[c1 * z for z in v] for v in blk]
    for n, blk in psi_b.items():
        if n not in psi_lin:
            psi_lin[n] = [[c2 * z for z in v] for v in blk]
        else:
            for m in range(max_drift_orb["L"]):
                for s in range(16):
                    psi_lin[n][m][s] += c2 * blk[m][s]
    max_lin_err = 0.0
    for _ in range(60):
        psi_a = evolve_orbit_step(max_drift_orb, psi_a, coin_UD9, mode="geom")
        psi_b = evolve_orbit_step(max_drift_orb, psi_b, coin_UD9, mode="geom")
        psi_lin = evolve_orbit_step(max_drift_orb, psi_lin, coin_UD9, mode="geom")
        for n in set(psi_a) | set(psi_b) | set(psi_lin):
            ba = psi_a.get(n)
            bb = psi_b.get(n)
            bl = psi_lin.get(n)
            for m in range(max_drift_orb["L"]):
                for s in range(16):
                    va = ba[m][s] if ba is not None else 0j
                    vb = bb[m][s] if bb is not None else 0j
                    vl = bl[m][s] if bl is not None else 0j
                    err = abs(vl - (c1 * va + c2 * vb))
                    if err > max_lin_err:
                        max_lin_err = err
    print(f"    Linearity error (t=1..60): {max_lin_err:.3e}")

    # Part (d): Exact Bloch dispersion on 1D theta-grid + orbit reduction verification
    print("[4] Computing exact Bloch dispersion (full-orbit trace check + 721-pt theta scan + 201-pt k-grid)...")
    # Step 4a: Verify M_orbit(k) <-> q-reduced 16x16 blocks on ALL 7 distinct (L, |F|, S) orbit types at k = 0.37
    k_check = 0.37
    max_bloch_unit_err = 0.0
    max_trace_red_err = 0.0
    for o in rep_orbits:
        L = o["L"]
        F_orb = o["F_orb"]
        pi_a = math.pi if o["S_orb"] == -1 else 0.0
        M_full = full_orbit_bloch_matrix(o, UD9, k_check, mode="geom")
        dim = 16 * L
        # Check M_full^H M_full = I
        for c1_i in range(dim):
            for c2_i in range(c1_i, dim):
                dot = sum(M_full[r][c1_i].conjugate() * M_full[r][c2_i] for r in range(dim))
                target = 1.0 if c1_i == c2_i else 0.0
                max_bloch_unit_err = max(max_bloch_unit_err, abs(dot - target))
        # Compare Tr(M_full) and Tr(M_full^2) against q-blocks
        tr1_full = sum(M_full[i][i] for i in range(dim))
        tr2_full = sum(M_full[i][j] * M_full[j][i] for i in range(dim) for j in range(dim))
        tr1_q = 0j
        tr2_q = 0j
        for q in range(L):
            th_q = (2.0 * math.pi * q + pi_a + k_check * F_orb) / L
            M16 = bloch_1d_theta_matrix(UD9, th_q)
            tr1_q += sum(M16[i][i] for i in range(16))
            tr2_q += sum(M16[i][j] * M16[j][i] for i in range(16) for j in range(16))
        max_trace_red_err = max(max_trace_red_err, abs(tr1_full - tr1_q), abs(tr2_full - tr2_q))
    print(f"    Full-orbit Bloch unitarity err={max_bloch_unit_err:.3e}, q-reduction trace err={max_trace_red_err:.3e}")

    # Step 4b: Fine theta scan on M_1D(theta) for UD9 and U5 (N_theta = 720 on [-pi, pi))
    def scan_1d_coin(coin_M, N_theta=720):
        thetas = [-math.pi + 2.0 * math.pi * i / N_theta for i in range(N_theta)]
        # Sample exact omega, v_theta, min gaps
        all_v = []
        min_gap_0 = 10.0
        min_gap_pi = 10.0
        min_gap_global = 10.0
        at_0_info = None
        at_pi_info = None
        # For fast lookup, store (omega_list, v_theta_list)
        grid = []
        for idx_t, th in enumerate(thetas):
            M16 = bloch_1d_theta_matrix(coin_M, th)
            om, cols = unitary_eigsystem(M16, need_vecs=True)
            vt = hellmann_feynman_domega_dtheta(om, cols, M16, coin_M, th)
            grid.append((th, om, vt))
            mg_here = min(abs(x) for x in om)
            mg_pi_here = min(math.pi - abs(x) for x in om)
            min_gap_global = min(min_gap_global, mg_here)
            all_v.extend(abs(x) for x in vt)
            if abs(th) < 1e-12:
                min_gap_0 = mg_here
                at_0_info = {"omegas": [round(x, 8) for x in om], "v_theta": [round(x, 8) for x in vt]}
            if idx_t == 0:  # th == -pi
                min_gap_pi = mg_here
                at_pi_info = {"omegas": [round(x, 8) for x in om], "v_theta": [round(x, 8) for x in vt]}

        # Check band velocities at each theta: max |v_theta| across all 16 bands
        max_vt = max(all_v)
        # Check exact max |v_theta| at each band index (sorted by omega; note crossings)
        band_max_vt = [max(abs(row[2][b]) for row in grid) for b in range(16)]
        band_min_vt = [min(abs(row[2][b]) for row in grid) for b in range(16)]

        # Also check near-zero crossings (potential Dirac cones): find theta where min |omega| or pair gap is small
        smallest_gaps = []
        for th, om, vt in grid:
            mg = min(abs(x) for x in om)
            if mg < 0.05:
                b_min = min(range(16), key=lambda b: abs(om[b]))
                smallest_gaps.append((round(th, 5), round(om[b_min], 6), round(vt[b_min], 6)))

        return {
            "N_theta": N_theta,
            "max_abs_v_theta": max_vt,
            "min_abs_omega_global": min_gap_global,
            "min_abs_omega_at_0": min_gap_0,
            "min_abs_omega_at_pi": min_gap_pi,
            "at_0": at_0_info,
            "at_pi": at_pi_info,
            "band_max_abs_v_theta": [round(x, 6) for x in band_max_vt],
            "band_min_abs_v_theta": [round(x, 6) for x in band_min_vt],
            "near_zero_crossings_under_0p05": smallest_gaps[:20],
            "_grid": grid,
        }

    scan_ud9 = scan_1d_coin(UD9, N_theta=720)
    scan_u5 = scan_1d_coin(U5, N_theta=360)
    print(f"    1D coin UD9: max |d omega/d theta| = {scan_ud9['max_abs_v_theta']:.6f}, min |omega| = {scan_ud9['min_abs_omega_global']:.6f}, at_0 = {scan_ud9['min_abs_omega_at_0']:.6f}")
    print(f"    1D coin U5 : max |d omega/d theta| = {scan_u5['max_abs_v_theta']:.6f}, min |omega| = {scan_u5['min_abs_omega_global']:.6f} (expect pi/4={math.pi/4:.6f})")

    # Step 4c: Compute exact >=200 k-point Bloch dispersion on every orbit class.
    # Notice: for N_theta = 720 on [-pi, pi), theta_q(k) = (2*pi*q + pi_a + k*F_orb)/L at k_j = -pi + 2*pi*j/240
    # lands on a grid point of N_theta = 720 whenever |F_orb| * 3 / L is integer? Even better:
    # For N_theta = 720, any k_j in a 201-pt k-grid can be evaluated directly for L=5 (201*5 = 1005 solves),
    # and for ALL orbit classes (L=5,6,10,15,30), if we sample N_k = 240 k-points using N_theta = 720*2?
    # Better yet: evaluate directly on N_k = 201 for L=5, and on N_k = 21 direct k-points for L=6,10,15,30
    # (plus exact theta_q(k) across all 720 theta points which covers [-pi, pi) densely for every F!=0 orbit!).
    N_k = 201
    k_vals = [-math.pi + 2.0 * math.pi * i / (N_k - 1) for i in range(N_k)]
    bloch_by_pos_class = {}
    bloch_by_class = {}
    total_ballistic_bands = 0
    total_flat_bands = 0
    global_vg_max = 0.0
    for o in orbits:
        L = o["L"]
        F_orb = o["F_orb"]
        pi_a = math.pi if o["S_orb"] == -1 else 0.0
        pos_key = (L, abs(F_orb), o["S_orb"])
        key = (L, F_orb, o["S_orb"])
        if pos_key not in bloch_by_pos_class:
            F_pos = abs(F_orb)
            if F_pos == 0:
                max_vg = 0.0
                ballistic_cnt = 0
                flat_cnt = 16 * L
                min_gap = 10.0
                for q in range(L):
                    th_q = (2.0 * math.pi * q + pi_a) / L
                    M16 = bloch_1d_theta_matrix(UD9, th_q)
                    om, _ = unitary_eigsystem(M16, need_vecs=False)
                    min_gap = min(min_gap, min(abs(x) for x in om))
            else:
                max_vg = 0.0
                min_gap = 10.0
                k_sample = k_vals if L == 5 else [-math.pi + 2.0 * math.pi * i / 10 for i in range(11)]
                band_max_vg = [0.0] * (16 * L)
                for k_val in k_sample:
                    all_om_vt = []
                    for q in range(L):
                        th_q = (2.0 * math.pi * q + pi_a + k_val * F_pos) / L
                        M16 = bloch_1d_theta_matrix(UD9, th_q)
                        om, cols = unitary_eigsystem(M16, need_vecs=True)
                        vt = hellmann_feynman_domega_dtheta(om, cols, M16, UD9, th_q)
                        for b in range(16):
                            vg = vt[b] * (F_pos / L)
                            all_om_vt.append((om[b], vg))
                            min_gap = min(min_gap, abs(om[b]))
                            max_vg = max(max_vg, abs(vg))
                    all_om_vt.sort(key=lambda x: x[0])
                    for idx_b, (_, vg) in enumerate(all_om_vt):
                        if abs(vg) > band_max_vg[idx_b]:
                            band_max_vg[idx_b] = abs(vg)
                for th, om, vt in scan_ud9["_grid"]:
                    for b in range(16):
                        max_vg = max(max_vg, abs(vt[b] * (F_pos / L)))
                        min_gap = min(min_gap, abs(om[b]))
                ballistic_cnt = sum(1 for x in band_max_vg if x > 0.01)
                flat_cnt = sum(1 for x in band_max_vg if x <= 1e-10)
            bloch_by_pos_class[pos_key] = {
                "v_g_max": max_vg,
                "topo_bound_F_over_L": F_pos / L,
                "ballistic_bands_gt_0p01": ballistic_cnt,
                "flat_bands": flat_cnt,
                "min_abs_omega": min_gap,
            }
        if key not in bloch_by_class:
            base_info = bloch_by_pos_class[pos_key]
            bloch_by_class[key] = {
                "L": L,
                "F_orb": F_orb,
                "S_orb": o["S_orb"],
                **base_info,
            }
        info = bloch_by_class[key]
        total_ballistic_bands += info["ballistic_bands_gt_0p01"]
        total_flat_bands += info["flat_bands"]
        global_vg_max = max(global_vg_max, info["v_g_max"])

    assert total_ballistic_bands + total_flat_bands <= 3840
    print(f"    Global v_g,max = {global_vg_max:.6f} (vs bare 1/5 = 0.2000, Trial #1b <= 0.045)")
    print(f"    Total bands (3840): ballistic (>0.01) = {total_ballistic_bands}, flat = {total_flat_bands}, slow (0 < v_g <= 0.01) = {3840 - total_ballistic_bands - total_flat_bands}")

    # Step 4d: Check Tits-rev (80x80) Bloch spectrum on max_drift_orb (L=5, F=1) at k = 0.37
    tits_rev_bloch = {}
    for k_t in (0.37,):
        M80 = full_orbit_bloch_matrix(max_drift_orb, UD9, k_t, mode="tits_rev")
        om80, cols80 = unitary_eigsystem(M80, need_vecs=True, jacobi_tol=1e-9, jacobi_sweeps=8)
        dim = 80
        dM80 = [[0j] * dim for _ in range(dim)]
        dn = max_drift_orb["dn"]
        sg_p = max_drift_orb["sg_plus"]
        sg_m = max_drift_orb["sg_rev"]
        for m in range(5):
            mp = (m + 1) % 5
            mm = (m - 1) % 5
            dph_p = sg_p[m] * (-1j * dn[m]) * cmath.exp(-1j * k_t * dn[m])
            dph_m = sg_m[m] * (1j * dn[mm]) * cmath.exp(1j * k_t * dn[mm])
            for s_in in range(8):
                col = m * 16 + s_in
                for s_out in range(16):
                    if UD9[s_out][s_in] != 0.0:
                        dM80[mp * 16 + s_out][col] += UD9[s_out][s_in] * dph_p
            for s_in in range(8, 16):
                col = m * 16 + s_in
                for s_out in range(16):
                    if UD9[s_out][s_in] != 0.0:
                        dM80[mm * 16 + s_out][col] += UD9[s_out][s_in] * dph_m
        M80_nz = [[(c, M80[r][c]) for c in range(dim) if M80[r][c] != 0j] for r in range(dim)]
        dM80_nz = [[(c, dM80[r][c]) for c in range(dim) if dM80[r][c] != 0j] for r in range(dim)]
        vgs = []
        for col in cols80:
            Mcol = [sum(val * col[c] for c, val in row) for row in M80_nz]
            dMcol = [sum(val * col[c] for c, val in row) for row in dM80_nz]
            vg = (1j * sum(Mcol[r].conjugate() * dMcol[r] for r in range(dim))).real
            vgs.append(vg)
        tits_rev_bloch[f"{k_t:.4f}"] = {
            "max_abs_vg": max(abs(x) for x in vgs),
            "rms_vg": math.sqrt(sum(x * x for x in vgs) / dim),
            "min_abs_omega": min(abs(x) for x in om80),
            "ballistic_count_gt_0p01": sum(1 for x in vgs if abs(x) > 0.01),
        }
    print(f"    Tits-rev 80x80 Bloch check (k=0.37): max|vg| = {tits_rev_bloch['0.3700']['max_abs_vg']:.5f}, rms_vg={tits_rev_bloch['0.3700']['rms_vg']:.5f}, ballistic={tits_rev_bloch['0.3700']['ballistic_count_gt_0p01']}/80")

    # Part (e): Separated two-packet wave interference (d = 3, 5, 10) on max_drift_orb (L=5, F=1)
    print("[5] Running separated two-packet interference (d = 3, 5, 10) on max-drift orbit (L=5, F=1)...")
    interference_res = {}
    phis = [2.0 * math.pi * j / 24 for j in range(24)]
    for coin_label, coin_op in (("UD9", coin_UD9), ("U5", coin_U5)):
        coin_res = {}
        for d in (3, 5, 10):
            t_horizon = max(200, d * 25)
            s1 = make_init_state(max_drift_orb, max_m0, -d, spin_sym)
            s2_st = make_init_state(max_drift_orb, max_m0, d, spin_sym)
            best_t = None
            best_ov = -1.0
            best_s1 = None
            best_s2 = None
            best_chan_V = (0.0, 0, 0, 0.0)
            best_n0_V = (0.0, 0, 0.0)
            for t in range(1, t_horizon + 1):
                s1 = evolve_orbit_step(max_drift_orb, s1, coin_op, mode="geom")
                s2_st = evolve_orbit_step(max_drift_orb, s2_st, coin_op, mode="geom")
                shared = set(s1) & set(s2_st)
                if not shared:
                    continue
                p1 = state_prob_by_n(s1)
                p2 = state_prob_by_n(s2_st)
                shared_p = set(p1) & set(p2)
                if not shared_p:
                    continue
                ov = sum(math.sqrt(p1[n] * p2[n]) for n in shared_p)
                if ov > best_ov:
                    best_ov = ov
                    best_t = t
                    best_s1 = {n: [v[:] for v in blk] for n, blk in s1.items()}
                    best_s2 = {n: [v[:] for v in blk] for n, blk in s2_st.items()}
                # Also scan channel-resolved V and central n=0 frame-summed V across all t
                all_n_t = set(s1) | set(s2_st)
                ip_0 = im_0 = 0.0
                max_frame_t = max(p1.get(n, 0.0) + p2.get(n, 0.0) for n in all_n_t)
                for n in shared:
                    b1 = s1[n]
                    b2 = s2_st[n]
                    for m in range(max_drift_orb["L"]):
                        for s in range(16):
                            z1, z2 = b1[m][s], b2[m][s]
                            ip_c = ((z1 + z2) * s2)
                            im_c = ((z1 - z2) * s2)
                            vp_sq = ip_c.real ** 2 + ip_c.imag ** 2
                            vm_sq = im_c.real ** 2 + im_c.imag ** 2
                            csum = vp_sq + vm_sq
                            if csum >= 1e-4:
                                vc = abs(vp_sq - vm_sq) / csum
                                if vc > best_chan_V[0]:
                                    best_chan_V = (vc, t, n, csum)
                            if n == 0:
                                ip_0 += vp_sq
                                im_0 += vm_sq
                if 0 in shared and (ip_0 + im_0) >= 1e-3 * max_frame_t:
                    v0 = abs(ip_0 - im_0) / (ip_0 + im_0)
                    if v0 > best_n0_V[0]:
                        best_n0_V = (v0, t, ip_0 + im_0)

            all_n = sorted(set(best_s1) | set(best_s2))
            frame_I_plus = {}
            frame_I_minus = {}
            for n in all_n:
                b1 = best_s1.get(n)
                b2 = best_s2.get(n)
                ip = im = 0.0
                for m in range(max_drift_orb["L"]):
                    for s in range(16):
                        z1 = b1[m][s] if b1 is not None else 0j
                        z2 = b2[m][s] if b2 is not None else 0j
                        zp = (z1 + z2) * s2
                        zm = (z1 - z2) * s2
                        ip += zp.real ** 2 + zp.imag ** 2
                        im += zm.real ** 2 + zm.imag ** 2
                frame_I_plus[n] = ip
                frame_I_minus[n] = im

            max_sum_I = max(frame_I_plus[n] + frame_I_minus[n] for n in all_n)
            vis_list = []
            for n in all_n:
                denom = frame_I_plus[n] + frame_I_minus[n]
                if denom >= 1e-4 * max_sum_I:
                    v_n = abs(frame_I_plus[n] - frame_I_minus[n]) / denom
                    vis_list.append((n, v_n, frame_I_plus[n], frame_I_minus[n]))
            v_max_n, v_max_val, ip_best, im_best = max(vis_list, key=lambda x: x[1])

            def phase_sweep_at(n_target):
                b1 = best_s1.get(n_target)
                b2 = best_s2.get(n_target)
                vals = []
                for phi in phis:
                    ep = cmath.exp(1j * phi)
                    tot_n = 0.0
                    for m in range(max_drift_orb["L"]):
                        for s in range(16):
                            z1 = b1[m][s] if b1 is not None else 0j
                            z2 = b2[m][s] if b2 is not None else 0j
                            z = (z1 + ep * z2) * s2
                            tot_n += z.real ** 2 + z.imag ** 2
                    vals.append(tot_n)
                pmin, pmax = min(vals), max(vals)
                return {
                    "p_min": pmin,
                    "p_max": pmax,
                    "min_over_max": (pmin / pmax) if pmax > 0 else 1.0,
                    "V_phi": ((pmax - pmin) / (pmax + pmin)) if (pmax + pmin) > 0 else 0.0,
                }

            sw_best = phase_sweep_at(v_max_n)
            sw_zero = phase_sweep_at(0)
            peak_n_frame = max(all_n, key=lambda n: frame_I_plus[n] + frame_I_minus[n])
            sw_peak = phase_sweep_at(peak_n_frame)

            coin_res[f"d={d}"] = {
                "t_ov": best_t,
                "overlap_integral": round(best_ov, 6),
                "V_max_frame_at_t_ov": round(v_max_val, 8),
                "V_max_frame_n": v_max_n,
                "I_plus_at_n_star": round(ip_best, 8),
                "I_minus_at_n_star": round(im_best, 8),
                "phase_sweep_at_n_star": {k: round(v, 8) for k, v in sw_best.items()},
                "phase_sweep_at_n0": {k: round(v, 8) for k, v in sw_zero.items()},
                "peak_I_frame_n": peak_n_frame,
                "phase_sweep_at_peak_I": {k: round(v, 8) for k, v in sw_peak.items()},
                "best_n0_frame_V_any_t": {"V": round(best_n0_V[0], 6), "t": best_n0_V[1], "I": round(best_n0_V[2], 6)},
                "best_channel_V_any_t": {"V": round(best_chan_V[0], 8), "t": best_chan_V[1], "n": best_chan_V[2], "I": round(best_chan_V[3], 6)},
            }
            print(
                f"    {coin_label:3s} d={d:2d}: t_ov={best_t:3d}, V_frame(t_ov)={v_max_val:.4f} (min/max={sw_best['min_over_max']:.4f}), "
                f"best_n0_V={best_n0_V[0]:.4f} (t={best_n0_V[1]}), V_chan={best_chan_V[0]:.6f} (t={best_chan_V[1]})"
            )
        interference_res[coin_label] = coin_res

    # Strip _grid before JSON dump
    scan_ud9_out = {k: v for k, v in scan_ud9.items() if k != "_grid"}
    scan_u5_out = {k: v for k, v in scan_u5.items() if k != "_grid"}

    runtime = round(time.time() - t0, 3)
    print(f"=== Done in {runtime}s ===")

    out = {
        "runtime_s": runtime,
        "weil16_checks": {
            "ud9_vp_to_vm_weight_of_8": w16["ud9_vp_to_vm_weight_of_8"],
            "u5_vp_to_vm_weight_of_8": w16["u5_vp_to_vm_weight_of_8"],
        },
        "d9_orbits_summary": {f"L={k[0]},F={k[1]},S={k[2]}": v for k, v in sorted(orb_summary.items())},
        "sign_diffs_N_F9_G9_vs_inv": sign_diffs,
        "theta_orbit": {"id": theta_orb_id, "L": theta_orb["L"], "F_orb": theta_orb["F_orb"], "S_orb": theta_orb["S_orb"], "m0": theta_m0},
        "max_drift_orbit": {"id": max_drift_orb["id"], "L": max_drift_orb["L"], "F_orb": max_drift_orb["F_orb"], "S_orb": max_drift_orb["S_orb"], "rep_root": list(max_drift_orb["rep_root"])},
        "linearity_err_t1_60": max_lin_err,
        "evolution_by_orbit_class": evo_by_class,
        "walk_variants_on_theta_orbit": variants,
        "asymp_500_theta_orb": asymp_500,
        "bloch_verification": {
            "full_orbit_unitarity_err": max_bloch_unit_err,
            "q_reduction_trace_err": max_trace_red_err,
        },
        "bloch_1d_scan_UD9": scan_ud9_out,
        "bloch_1d_scan_U5": scan_u5_out,
        "bloch_by_orbit_class": {f"L={k[0]},F={k[1]},S={k[2]}": v for k, v in sorted(bloch_by_class.items())},
        "bloch_summary": {
            "global_v_g_max": global_vg_max,
            "total_ballistic_bands_gt_0p01": total_ballistic_bands,
            "total_flat_bands": total_flat_bands,
            "total_slow_bands": 3840 - total_ballistic_bands - total_flat_bands,
        },
        "tits_rev_80x80_bloch": tits_rev_bloch,
        "interference_two_packet": interference_res,
    }

    os.makedirs("<local-path>", exist_ok=True)
    with open("<local-path>", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
