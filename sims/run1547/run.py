"""Run 1547: Three E_{10} level decompositions side by side:
  Part 1: A_9 (SL(10), deleting node 2, l = v_2) pushed to l = 7 (and l = 8 if fast).
  Part 2: D_9 (SO(18), deleting node 1, l = v_1) for l = 0..4.
  Part 3: E_6 x A_3 (deleting node 7, l = v_7) for l = 0..4.
All mapped onto clean-crystal (L, f, h_x, M^2, P_F, K_{10}) and E_8 Standard Model sectors.

Clean crystal only: tower/e8.py, tower/stack.py, tower/standard_model.py.
Pure Python 3.9 stdlib only (int, fractions.Fraction, math, collections, json).
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, standard_model  # noqa: E402


# ---------------------------------------------------------------------------
# Shared exact E_{10} helpers, billiard reduction, web & SM coordinates
# ---------------------------------------------------------------------------

C10 = stack.C10
C10_EDGES = [(i, j) for i in range(10) for j in range(i + 1, 10) if C10[i][j] == -1]


def pair10(u, v):
    s = 2 * sum(u[i] * v[i] for i in range(10))
    for i, j in C10_EDGES:
        s -= u[i] * v[j] + u[j] * v[i]
    return s


def nrm10(v):
    return pair10(v, v)


def pairing_vec10(v):
    return [sum(C10[i][j] * v[j] for j in range(10)) for i in range(10)]


def invert_matrix_exact(M):
    n = len(M)
    aug = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    det = F(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det *= pv
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(2 * n)]
    return [row[n:] for row in aug], det


def to_web(v10):
    L = v10[9]
    f = v10[8] - v10[9]
    x = tuple(v10[i] - v10[8] * stack.DELTA[i] for i in range(8))
    return x, L, f


def half_sq8(x):
    p = e8.pair(x, x)
    assert p % 2 == 0
    return p // 2


def pf_parity(v10):
    """Matter parity P_F = (-1)^{v_6} == (-1)^{pair_8(x, alpha_2 + alpha_5)}."""
    p_v6 = -1 if (v10[5] % 2 == 1) else 1
    return p_v6


def pf_parity_checked(v10):
    x, _, _ = to_web(v10)
    p_v6 = pf_parity(v10)
    p_alg = -1 if (e8.pair(x, e8.add(e8.node(1), e8.node(4))) % 2 == 1) else 1
    assert p_v6 == p_alg
    return p_v6


def billiard_reduce(v10, max_steps=200000):
    """Reduce v10 into anti-dominant chamber K_10 = {v : C_10 v <= 0}."""
    cur = list(v10)
    p = pairing_vec10(cur)
    steps = 0
    for _ in range(max_steps):
        idx = next((i for i in range(10) if p[i] > 0), None)
        if idx is None:
            return tuple(cur), steps
        c = p[idx]
        cur[idx] -= c
        for j in range(10):
            if C10[j][idx] != 0:
                p[j] -= c * C10[j][idx]
        steps += 1
    raise RuntimeError("Exceeded max_steps in billiard_reduce")


def k10_orbit_label(v10):
    nv = nrm10(v10)
    if nv > 0:
        return None, nv, 0, None
    v_red, bounces = billiard_reduce(v10)
    assert nrm10(v_red) == nv
    if nv == 0:
        g = math.gcd(*v_red)
        assert v_red == tuple(g * c for c in stack.DELTA10)
        lbl = "DELTA10" if g == 1 else f"{g}*DELTA10"
        return lbl, 0, bounces, v_red
    p_red = pairing_vec10(v_red)
    a = [-c for c in p_red]
    assert all(c >= 0 for c in a)
    # Friendly coweight name (w_i where a = e_{i-1})
    nz = [(i + 1, c) for i, c in enumerate(a) if c > 0]
    w_name = " + ".join(f"{c}*w_{idx}" if c > 1 else f"w_{idx}" for idx, c in nz)
    _, L_r, f_r = to_web(v_red)
    lbl = f"{w_name} (M2={-nv}, a={a}, L={L_r}, f={f_r})"
    return lbl, nv, bounces, v_red


def distinct_permutations(seq):
    counts = Counter(seq)
    items = sorted(counts.keys())
    n = len(seq)
    cur = [0] * n
    out = []

    def backtrack(pos):
        if pos == n:
            out.append(tuple(cur))
            return
        for val in items:
            if counts[val] > 0:
                counts[val] -= 1
                cur[pos] = val
                backtrack(pos + 1)
                counts[val] += 1

    backtrack(0)
    return out


# ---------------------------------------------------------------------------
# PART 1: A_9 (SL(10), deleting Bourbaki node 2) through l = 7 (and l = 8)
# ---------------------------------------------------------------------------

A9_DEL = 1
G_NODES = [9, 8, 7, 6, 5, 4, 3, 2, 0]
B_NODES = [0, 2, 3, 4, 5, 6, 7, 8, 9]
INV_CA9_10 = [[(min(i, j) + 1) * (9 - max(i, j)) for j in range(9)] for i in range(9)]
A9_POS_ROOTS_GL10 = [(i, j) for i in range(10) for j in range(i + 1, 10)]


def v10_to_a9_G(v10):
    l = v10[A9_DEL]
    p_G = tuple(sum(C10[idx][j] * v10[j] for j in range(10)) for idx in G_NODES)
    return l, p_G


def a9_G_to_v10(l, p_G):
    rhs = [p_G[j] + (l if j == 6 else 0) for j in range(9)]
    if sum((j + 1) * rhs[j] for j in range(9)) % 10 != 0:
        return None
    v_list = [0] * 10
    v_list[A9_DEL] = l
    for i in range(9):
        num = sum(INV_CA9_10[i][j] * rhs[j] for j in range(9))
        assert num % 10 == 0
        v_list[G_NODES[i]] = num // 10
    v10 = tuple(v_list)
    l_chk, p_chk = v10_to_a9_G(v10)
    assert l_chk == l and p_chk == tuple(p_G)
    return v10


def a9_to_gl10(w):
    x = [0] * 10
    acc = 0
    for i in range(8, -1, -1):
        acc += w[i]
        x[i] = acc
    return tuple(x)


def gl10_to_a9(x):
    return tuple(x[i] - x[i + 1] for i in range(9))


def a9_dom(w):
    return gl10_to_a9(sorted(a9_to_gl10(w), reverse=True))


def a9_anti(w):
    return gl10_to_a9(sorted(a9_to_gl10(w)))


def a9_pair_10(u, v):
    xu = a9_to_gl10(u)
    xv = a9_to_gl10(v)
    return 10 * sum(a * b for a, b in zip(xu, xv)) - sum(xu) * sum(xv)


def weyl_dim_a9(p):
    num = 1
    den = 1
    for i in range(10):
        for j in range(i + 1, 10):
            num *= (j - i) + sum(p[k] for k in range(i, j))
            den *= (j - i)
    assert num % den == 0
    return num // den


def enumerate_dominant_a9_bound(bound10, tenality_mod10):
    out = []
    p = [0] * 9

    def rec(idx, cur_sum_ten, cur_q10):
        if idx == 9:
            if cur_sum_ten % 10 == tenality_mod10:
                out.append(tuple(p))
            return
        max_val = 0
        while True:
            cross = sum(p[i] * INV_CA9_10[i][idx] for i in range(idx))
            q10_new = cur_q10 + max_val * max_val * INV_CA9_10[idx][idx] + 2 * max_val * cross
            if q10_new > bound10:
                break
            p[idx] = max_val
            rec(idx + 1, cur_sum_ten + (idx + 1) * max_val, q10_new)
            max_val += 1
        p[idx] = 0

    rec(0, 0, 0)
    return out


def a9_weyl_orbit_v10(l, p_G):
    x = a9_to_gl10(p_G)
    return [a9_G_to_v10(l, gl10_to_a9(xp)) for xp in distinct_permutations(x)]


_A9_FREUD_CACHE = {}


def freudenthal_a9_dominant(p_G):
    if p_G in _A9_FREUD_CACHE:
        return _A9_FREUD_CACHE[p_G]
    bound10 = a9_pair_10(p_G, p_G)
    tenality = sum((j + 1) * p_G[j] for j in range(9)) % 10
    dom_cands = enumerate_dominant_a9_bound(bound10, tenality)
    valid_q = []
    for q in dom_cands:
        diff = [p_G[j] - q[j] for j in range(9)]
        coeffs10 = [sum(INV_CA9_10[i][j] * diff[j] for j in range(9)) for i in range(9)]
        if all(c >= 0 and c % 10 == 0 for c in coeffs10):
            valid_q.append((sum(c // 10 for c in coeffs10), q))
    valid_q.sort(key=lambda item: item[0])
    mults = {p_G: 1}
    p_rho_sq = a9_pair_10(tuple(p_G[i] + 1 for i in range(9)), tuple(p_G[i] + 1 for i in range(9)))
    for _, q in valid_q:
        if q == p_G:
            continue
        q_rho = tuple(q[i] + 1 for i in range(9))
        denom = p_rho_sq - a9_pair_10(q_rho, q_rho)
        assert denom > 0
        xq = a9_to_gl10(q)
        rhs10 = 0
        for a, b in A9_POS_ROOTS_GL10:
            k = 1
            while True:
                xk = list(xq)
                xk[a] += k
                xk[b] -= k
                wk_dom = a9_dom(gl10_to_a9(xk))
                m_wk = mults.get(wk_dom, 0)
                if m_wk == 0:
                    break
                rhs10 += 2 * 10 * (xk[a] - xk[b]) * m_wk
                k += 1
        assert rhs10 % denom == 0
        val = rhs10 // denom
        if val > 0:
            mults[q] = val
    dim_sum = sum(mq * len(distinct_permutations(a9_to_gl10(q))) for q, mq in mults.items())
    wdim = weyl_dim_a9(p_G)
    assert dim_sum == wdim, f"A_9 Weyl dim mismatch for {p_G}: {dim_sum} != {wdim}"
    _A9_FREUD_CACHE[p_G] = (mults, wdim)
    return mults, wdim


def peterson_rhs_generic(l, v_anti, c_dict):
    """Exact Peterson numerator sum_{l1+l2=l} (v1, v2) c_{v1} c_{v2} using smaller dict."""
    rhs = F(0)
    for l1 in range(0, l // 2 + 1):
        l2 = l - l1
        fac = 1 if l1 == l2 else 2
        d1 = c_dict[l1]
        d2 = c_dict[l2]
        if len(d1) <= len(d2):
            src, dst = d1, d2
        else:
            src, dst = d2, d1
        v0, v1_, v2_, v3_, v4_, v5_, v6_, v7_, v8_, v9_ = v_anti
        for u, cu in src.items():
            if (u[0] > v0 or u[1] > v1_ or u[2] > v2_ or u[3] > v3_ or u[4] > v4_
                    or u[5] > v5_ or u[6] > v6_ or u[7] > v7_ or u[8] > v8_ or u[9] > v9_):
                continue
            w = (
                v0 - u[0], v1_ - u[1], v2_ - u[2], v3_ - u[3], v4_ - u[4],
                v5_ - u[5], v6_ - u[6], v7_ - u[7], v8_ - u[8], v9_ - u[9],
            )
            cw = dst.get(w)
            if cw is not None:
                rhs += fac * pair10(u, w) * cu * cw
    return rhs


def run_part1_a9(max_level_target=8):
    print(f"=== PART 1: E_10 A_9 (SL(10)) Level Decomposition (l = 0..{max_level_target}) ===")
    t0_all = time.time()
    c_dict = {l: {} for l in range(max_level_target + 1)}
    mult_vec = {l: {} for l in range(max_level_target + 1)}
    mult_dom = {l: {} for l in range(max_level_target + 1)}
    level_irreps = {}
    level_timings = {}

    t0 = time.time()
    a9_roots = []
    for a in range(9):
        for b in range(a, 9):
            v = [0] * 10
            for k in range(a, b + 1):
                v[G_NODES[k]] = 1
            v = tuple(v)
            assert nrm10(v) == 2
            a9_roots.append(v)
            c_dict[0][v] = F(1)
            mult_vec[0][v] = 1
            for d in range(2, 24):
                c_dict[0][tuple(d * c for c in v)] = F(1, d)
    level_timings[0] = round(time.time() - t0, 4)
    print(f"l = 0: {len(a9_roots)} A_9 positive roots [{level_timings[0]:.3f}s]")

    computed_levels = [0]
    for l in range(1, max_level_target + 1):
        if l == 8 and (time.time() - t0_all) > 35.0:
            print(f"Skipping l = 8 due to time budget ({time.time() - t0_all:.1f}s elapsed)")
            break
        tl = time.time()
        bound10 = 20 + l * l
        tenality = (-7 * l) % 10
        dom_cands = enumerate_dominant_a9_bound(bound10, tenality)

        cand_info = []
        for p_G in dom_cands:
            p_anti = a9_anti(p_G)
            v_anti = a9_G_to_v10(l, p_anti)
            assert v_anti is not None and all(x >= 0 for x in v_anti)
            nv = nrm10(v_anti)
            assert nv <= 2 and nv % 2 == 0
            cand_info.append((sum(v_anti), -nv, p_G, v_anti, nv))

        # Strictly non-decreasing height guarantees all v2 at l2 = l are already computed
        cand_info.sort()

        for d in range(2, l + 1):
            if l % d == 0:
                l_sub = l // d
                for u in mult_vec[l_sub]:
                    if nrm10(u) == 2:
                        nu = tuple(d * c for c in u)
                        c_dict[l][nu] = F(1, d)

        for h_anti, _, p_G, v_anti, nv in cand_info:
            if v_anti == (0, 1, 0, 0, 0, 0, 0, 0, 0, 0):
                c_val = F(1)
                m_val = 1
            else:
                denom = F(nv - 2 * h_anti)
                assert denom < 0
                rhs = peterson_rhs_generic(l, v_anti, c_dict)
                c_val = rhs / denom
                sub = F(0)
                for d in range(2, l + 1):
                    if l % d == 0 and all(v_anti[k] % d == 0 for k in range(10)):
                        u_sub = tuple(v_anti[k] // d for k in range(10))
                        m_sub = mult_vec[l // d].get(u_sub, 0)
                        if m_sub:
                            sub += F(m_sub, d)
                m_exact = c_val - sub
                assert m_exact.denominator == 1 and m_exact >= 0, (
                    f"Bad A9 mult {m_exact} at l={l}, p_G={p_G}"
                )
                m_val = int(m_exact)

            mult_dom[l][p_G] = m_val
            if c_val != 0 or m_val > 0:
                orb = a9_weyl_orbit_v10(l, p_G)
                for w in orb:
                    if c_val != 0:
                        c_dict[l][w] = c_val
                    if m_val > 0:
                        mult_vec[l][w] = m_val

        rem = Counter(mult_dom[l])
        ordered_p = sorted(
            [p_G for p_G in dom_cands if rem[p_G] > 0],
            key=lambda p: (sum(a9_G_to_v10(l, p)), p),
            reverse=True,
        )
        irreps = []
        for p_G in ordered_p:
            outer = rem[p_G]
            if outer == 0:
                continue
            assert outer > 0
            irr_mults, wdim = freudenthal_a9_dominant(p_G)
            for q_G, inner_m in irr_mults.items():
                rem[q_G] -= outer * inner_m
                assert rem[q_G] >= 0
            v_dom = a9_G_to_v10(l, p_G)
            nv = nrm10(v_dom)
            hw_k10, _, _, _ = k10_orbit_label(v_dom) if nv <= 0 else (None, nv, 0, None)

            # Compute P_F split for timelike or null irreps (full irrep weight space, outer=1 copy)
            pf_irrep = None
            dom_weights_info = []
            if nv <= 0 or l >= 6:
                pf_plus = 0
                pf_minus = 0
                for q, im in sorted(irr_mults.items(), key=lambda kv: (-nrm10(a9_G_to_v10(l, kv[0])), kv[0])):
                    vq_orb = a9_weyl_orbit_v10(l, q)
                    nq = nrm10(vq_orb[0])
                    q_k10 = k10_orbit_label(vq_orb[0])[0] if nq <= 0 else None
                    q_pf_p = sum(1 for w in vq_orb if pf_parity(w) == 1)
                    q_pf_m = len(vq_orb) - q_pf_p
                    pf_plus += im * q_pf_p
                    pf_minus += im * q_pf_m
                    dom_weights_info.append({
                        "q_G": list(q),
                        "q_B": list(reversed(q)),
                        "inner_mult": im,
                        "orbit_size": len(vq_orb),
                        "nrm": nq,
                        "M2": -nq,
                        "K10_orbit": q_k10,
                        "P_F_orbit_split": {"+1": q_pf_p, "-1": q_pf_m},
                        "root_mult_total": mult_dom[l].get(q, 0),
                    })
                pf_irrep = {"+1": pf_plus, "-1": pf_minus}
            else:
                for q, im in sorted(irr_mults.items(), key=lambda kv: (-nrm10(a9_G_to_v10(l, kv[0])), kv[0])):
                    vq_dom = a9_G_to_v10(l, q)
                    nq = nrm10(vq_dom)
                    dom_weights_info.append({
                        "q_G": list(q),
                        "q_B": list(reversed(q)),
                        "inner_mult": im,
                        "orbit_size": len(distinct_permutations(a9_to_gl10(q))),
                        "nrm": nq,
                        "root_mult_total": mult_dom[l].get(q, 0),
                    })

            irreps.append({
                "p_G": list(p_G),
                "p_B": list(reversed(p_G)),
                "dim": wdim,
                "outer_mult": outer,
                "nrm_hw": nv,
                "M2_hw": -nv,
                "K10_orbit_hw": hw_k10,
                "P_F_irrep_split_per_copy": pf_irrep,
                "dominant_weights": dom_weights_info,
            })
        assert all(val == 0 for val in rem.values())
        level_irreps[l] = irreps
        level_timings[l] = round(time.time() - tl, 4)
        computed_levels.append(l)
        total_dim = sum(ir["dim"] * ir["outer_mult"] for ir in irreps)
        summary = ", ".join(
            f"{ir['outer_mult']}*{ir['dim']}{ir['p_G']}(nrm={ir['nrm_hw']})"
            for ir in irreps
        )
        print(
            f"l = {l}: cands={len(dom_cands)}, distinct={len(mult_vec[l])}, "
            f"dim={total_dim}, irreps=[{summary}] [{level_timings[l]:.3f}s]"
        )

    # Summarize imaginary/timelike K10 orbits and P_F splits at l >= 6
    imag_summary = {}
    for l in computed_levels:
        if l < 6:
            continue
        k10_cnt = Counter()
        web_cnt = Counter()
        for v, m in mult_vec[l].items():
            nv = nrm10(v)
            if nv <= 0:
                lbl, _, _, _ = k10_orbit_label(v)
                pf = pf_parity_checked(v)
                x, L, f = to_web(v)
                hx = half_sq8(x)
                k10_cnt[(nv, lbl, m, pf)] += 1
                if nv < 0:
                    web_cnt[(nv, L, f, hx, m, pf)] += 1
        imag_summary[str(l)] = {
            "k10_orbits": [
                {"nrm": nv, "M2": -nv, "K10_orbit": lbl, "mult_each": m, "P_F": pf, "vec_count": cnt}
                for (nv, lbl, m, pf), cnt in sorted(k10_cnt.items())
            ],
            "timelike_web_slices": [
                {"nrm": nv, "M2": -nv, "L": L, "f": f, "h_x": hx, "mult_each": m, "P_F": pf, "vec_count": cnt}
                for (nv, L, f, hx, m, pf), cnt in sorted(web_cnt.items())
            ],
        }
        print(f"  l = {l} K10 imaginary orbits: {imag_summary[str(l)]['k10_orbits']}")

    return {
        "computed_levels": computed_levels,
        "levels": {
            str(l): {
                "timing_sec": level_timings[l],
                "distinct_root_vectors": len(mult_vec[l]),
                "total_root_space_dim": sum(mult_vec[l].values()),
                "irreps": level_irreps.get(l, []),
            }
            for l in computed_levels
        },
        "imag_summary_ge_6": imag_summary,
    }


# ---------------------------------------------------------------------------
# PART 2: D_9 (SO(18), deleting Bourbaki node 1, l = v_1)
# ---------------------------------------------------------------------------

D9_DEL = 0  # Bourbaki node 1 (alpha_1)
# Standard D_9 Bourbaki order (1..9): nodes (10, 9, 8, 7, 6, 5, 4, 3, 2)
D9_NODES = [9, 8, 7, 6, 5, 4, 3, 2, 1]
C_D9 = [[C10[D9_NODES[i]][D9_NODES[j]] for j in range(9)] for i in range(9)]
INV_CD9_F, DET_CD9 = invert_matrix_exact(C_D9)
assert DET_CD9 == F(4)
INV_CD9_4 = [[int(4 * INV_CD9_F[i][j]) for j in range(9)] for i in range(9)]

# Verify D_9 attachment of alpha_1 (only to D9[7] = alpha_3)
for i in range(9):
    assert C10[D9_DEL][D9_NODES[i]] == (-1 if i == 7 else 0)

# Doubled orthonormal R^9 coordinates y = 2*x (all even or all odd integers)
D9_POS_ROOTS_Y = []
for i in range(9):
    for j in range(i + 1, 9):
        r1 = [0] * 9
        r1[i], r1[j] = 2, -2
        D9_POS_ROOTS_Y.append(tuple(r1))
        r2 = [0] * 9
        r2[i], r2[j] = 2, 2
        D9_POS_ROOTS_Y.append(tuple(r2))
assert len(D9_POS_ROOTS_Y) == 72

D9_RHO_Y = tuple(2 * (8 - i) for i in range(9))  # (16, 14, 12, 10, 8, 6, 4, 2, 0)


def d9_p_to_y(p):
    y = [0] * 9
    acc = 0
    for k in range(6, -1, -1):
        acc += 2 * p[k]
        y[k] = acc
    s89 = p[7] + p[8]
    for k in range(8):
        y[k] += s89
    y[8] = -p[7] + p[8]
    return tuple(y)


def d9_y_to_p(y):
    p = [(y[k] - y[k + 1]) // 2 for k in range(7)]
    p.append((y[7] - y[8]) // 2)
    p.append((y[7] + y[8]) // 2)
    return tuple(p)


def d9_dom_y(y):
    ab = sorted((abs(c) for c in y), reverse=True)
    if ab[8] == 0:
        return tuple(ab)
    neg_parity = 1
    for c in y:
        if c < 0:
            neg_parity = -neg_parity
    return tuple(ab[:8] + [neg_parity * ab[8]])


def d9_anti_y(y):
    ab = sorted((abs(c) for c in y), reverse=True)
    if ab[8] == 0:
        return tuple(-c for c in ab)
    neg_parity = 1
    for c in y:
        if c < 0:
            neg_parity = -neg_parity
    return tuple([-c for c in ab[:8]] + [neg_parity * ab[8]])


def d9_dom_p(p):
    return d9_y_to_p(d9_dom_y(d9_p_to_y(p)))


def d9_anti_p(p):
    return d9_y_to_p(d9_anti_y(d9_p_to_y(p)))


def d9_weyl_orbit_y(y_dom):
    """All distinct vectors in W(D_9) orbit of dominant y_dom (even sign flips)."""
    ab_perms = distinct_permutations([abs(c) for c in y_dom])
    target_prod = 1
    has_zero = any(c == 0 for c in y_dom)
    if not has_zero:
        for c in y_dom:
            if c < 0:
                target_prod = -target_prod
    out = set()
    for perm in ab_perms:
        nz_idx = [i for i, v in enumerate(perm) if v != 0]
        k = len(nz_idx)
        for mask in range(1 << k):
            if not has_zero:
                par = -1 if (bin(mask).count("1") % 2 == 1) else 1
                if par != target_prod:
                    continue
            cur = list(perm)
            for bit_pos, idx in enumerate(nz_idx):
                if (mask >> bit_pos) & 1:
                    cur[idx] = -cur[idx]
            out.add(tuple(cur))
    return sorted(out)


def d9_orbit_size_dom_y(y_dom):
    counts = Counter(abs(c) for c in y_dom)
    z = counts.pop(0, 0)
    den = math.factorial(z)
    for c in counts.values():
        den *= math.factorial(c)
    multinom = math.factorial(9) // den
    if z > 0:
        return multinom * (1 << (9 - z))
    return multinom * (1 << 8)


def weyl_dim_d9(p):
    yp = d9_p_to_y(p)
    yr = [yp[i] + D9_RHO_Y[i] for i in range(9)]
    num = 1
    den = 1
    for i in range(9):
        for j in range(i + 1, 9):
            num *= (yr[i] - yr[j]) * (yr[i] + yr[j])
            den *= (D9_RHO_Y[i] - D9_RHO_Y[j]) * (D9_RHO_Y[i] + D9_RHO_Y[j])
    assert num % den == 0
    return num // den


def d9_to_v10(l, p):
    rhs = [p[j] + (l if j == 7 else 0) for j in range(9)]
    v_list = [0] * 10
    v_list[D9_DEL] = l
    for i in range(9):
        num = sum(INV_CD9_4[i][j] * rhs[j] for j in range(9))
        if num % 4 != 0:
            return None
        v_list[D9_NODES[i]] = num // 4
    v10 = tuple(v_list)
    for i in range(9):
        chk = sum(C10[D9_NODES[i]][j] * v10[j] for j in range(10))
        assert chk == p[i]
    return v10


def enumerate_dominant_d9_y_bound(bound_y2, parity_mod2, sum_mod4):
    """Enumerate all dominant y in Z^9 (y_1>=..>=y_8>=|y_9|>=0, all == parity_mod2 mod 2,
    sum(y) == sum_mod4 mod 4, sum y_i^2 <= bound_y2)."""
    out = []
    y = [0] * 9

    def rec(idx, cur_sq, cur_sum, upper):
        if idx == 8:
            # |y_8| <= upper, y_8 == parity_mod2 (mod 2)
            max_abs = min(upper, math.isqrt(bound_y2 - cur_sq))
            for val in range(-max_abs, max_abs + 1):
                if (val & 1) != parity_mod2:
                    continue
                if cur_sq + val * val > bound_y2:
                    continue
                if (cur_sum + val) % 4 != sum_mod4:
                    continue
                y[8] = val
                out.append(tuple(y))
            return
        max_v = min(upper, math.isqrt(bound_y2 - cur_sq))
        start_v = 0 if parity_mod2 == 0 else 1
        for val in range(start_v, max_v + 1, 2):
            y[idx] = val
            rec(idx + 1, cur_sq + val * val, cur_sum + val, val)

    rec(0, 0, 0, math.isqrt(bound_y2) + 2)
    return out


_D9_FREUD_CACHE = {}


def freudenthal_d9_dominant(p):
    if p in _D9_FREUD_CACHE:
        return _D9_FREUD_CACHE[p]
    yp = d9_p_to_y(p)
    bound_y2 = sum(c * c for c in yp)
    par = yp[0] & 1
    smod4 = sum(yp) % 4
    dom_ys = enumerate_dominant_d9_y_bound(bound_y2, par, smod4)

    valid_q = []
    for yq in dom_ys:
        q = d9_y_to_p(yq)
        diff = [p[j] - q[j] for j in range(9)]
        coeffs4 = [sum(INV_CD9_4[i][j] * diff[j] for j in range(9)) for i in range(9)]
        if all(c >= 0 and c % 4 == 0 for c in coeffs4):
            valid_q.append((sum(c // 4 for c in coeffs4), q, yq))
    valid_q.sort(key=lambda item: item[0])

    mults = {p: 1}
    yr_p = [yp[i] + D9_RHO_Y[i] for i in range(9)]
    pr_sq = sum(c * c for c in yr_p)

    for _, q, yq in valid_q:
        if q == p:
            continue
        yr_q = [yq[i] + D9_RHO_Y[i] for i in range(9)]
        denom = pr_sq - sum(c * c for c in yr_q)
        assert denom > 0
        rhs = 0
        for r in D9_POS_ROOTS_Y:
            k = 1
            while True:
                yk = tuple(yq[i] + k * r[i] for i in range(9))
                wk_dom = d9_y_to_p(d9_dom_y(yk))
                m_wk = mults.get(wk_dom, 0)
                if m_wk == 0:
                    break
                # 4 * (yk/2, r/2) = sum yk[i] * r[i]
                rhs += 2 * sum(yk[i] * r[i] for i in range(9)) * m_wk
                k += 1
        assert rhs % denom == 0
        val = rhs // denom
        if val > 0:
            mults[q] = val

    dim_sum = sum(mq * d9_orbit_size_dom_y(d9_p_to_y(q)) for q, mq in mults.items())
    wdim = weyl_dim_d9(p)
    assert dim_sum == wdim, f"D_9 Weyl dim mismatch for {p}: {dim_sum} != {wdim}"
    _D9_FREUD_CACHE[p] = (mults, wdim)
    return mults, wdim


def run_part2_d9(max_level=4):
    print(f"\n=== PART 2: E_10 D_9 (SO(18), deleting node 1) Level Decomposition (l = 0..{max_level}) ===")
    c_dict = {l: {} for l in range(max_level + 1)}
    mult_vec = {l: {} for l in range(max_level + 1)}
    mult_dom = {l: {} for l in range(max_level + 1)}
    level_irreps = {}
    level_timings = {}

    # l = 0: 72 positive roots of D_9
    t0 = time.time()
    # Generate all 72 positive roots of D_9 via closure of simple roots
    d9_pos = set()
    for i in range(9):
        v = [0] * 10
        v[D9_NODES[i]] = 1
        d9_pos.add(tuple(v))
    frontier = list(d9_pos)
    while frontier:
        cur = frontier.pop()
        for i in range(9):
            ni = D9_NODES[i]
            c = sum(C10[ni][k] * cur[k] for k in range(10))
            nxt = list(cur)
            nxt[ni] -= c
            nxt = tuple(nxt)
            if sum(nxt) > 0 and nxt not in d9_pos:
                assert nrm10(nxt) == 2
                d9_pos.add(nxt)
                frontier.append(nxt)
    assert len(d9_pos) == 72
    for v in d9_pos:
        c_dict[0][v] = F(1)
        mult_vec[0][v] = 1
        for d in range(2, 16):
            c_dict[0][tuple(d * c for c in v)] = F(1, d)
    level_timings[0] = round(time.time() - t0, 4)
    print(f"l_D9 = 0: {len(d9_pos)} D_9 positive roots (all nrm=2, mult=1) [{level_timings[0]:.3f}s]")

    for l in range(1, max_level + 1):
        tl = time.time()
        # Congruences: y_dom == -l * (1,1,1,1,1,1,1,1,-1) mod Q(D9)
        # In doubled coords, (-l)*(1,1,1,1,1,1,1,1,-1) has parity = l%2, sum = -7*l == l (mod 4)
        # Wait: -l*(8 - 1) = -7*l, and Q(D9) shifts by 2*e_i +/- 2*e_j whose sum is 0 or +-4 (== 0 mod 4)!
        # Let's check: (-7*l) % 4 == (l % 4)!
        bound_y2 = 8 + l * l
        par = l % 2
        smod4 = (-7 * l) % 4
        dom_ys = enumerate_dominant_d9_y_bound(bound_y2, par, smod4)

        cand_info = []
        for y_dom in dom_ys:
            p = d9_y_to_p(y_dom)
            p_anti = d9_anti_p(p)
            v_anti = d9_to_v10(l, p_anti)
            assert v_anti is not None and all(x >= 0 for x in v_anti)
            nv = nrm10(v_anti)
            assert nv <= 2 and nv % 2 == 0
            assert 4 * nv == sum(c * c for c in y_dom) - l * l
            cand_info.append((sum(v_anti), -nv, p, v_anti, nv))

        cand_info.sort()

        for d in range(2, l + 1):
            if l % d == 0:
                l_sub = l // d
                for u in mult_vec[l_sub]:
                    if nrm10(u) == 2:
                        c_dict[l][tuple(d * c for c in u)] = F(1, d)

        for h_anti, _, p, v_anti, nv in cand_info:
            if v_anti == (1, 0, 0, 0, 0, 0, 0, 0, 0, 0):
                c_val = F(1)
                m_val = 1
            else:
                denom = F(nv - 2 * h_anti)
                assert denom < 0
                rhs = peterson_rhs_generic(l, v_anti, c_dict)
                c_val = rhs / denom
                sub = F(0)
                for d in range(2, l + 1):
                    if l % d == 0 and all(v_anti[k] % d == 0 for k in range(10)):
                        u_sub = tuple(v_anti[k] // d for k in range(10))
                        m_sub = mult_vec[l // d].get(u_sub, 0)
                        if m_sub:
                            sub += F(m_sub, d)
                m_exact = c_val - sub
                assert m_exact.denominator == 1 and m_exact >= 0, (
                    f"Bad D9 mult {m_exact} at l={l}, p={p}"
                )
                m_val = int(m_exact)

            mult_dom[l][p] = m_val
            if c_val != 0 or m_val > 0:
                y_dom = d9_p_to_y(p)
                for yw in d9_weyl_orbit_y(y_dom):
                    pw = d9_y_to_p(yw)
                    vw = d9_to_v10(l, pw)
                    assert vw is not None
                    if c_val != 0:
                        c_dict[l][vw] = c_val
                    if m_val > 0:
                        mult_vec[l][vw] = m_val

        rem = Counter(mult_dom[l])
        ordered_p = sorted(
            [d9_y_to_p(yd) for yd in dom_ys if rem[d9_y_to_p(yd)] > 0],
            key=lambda p: (sum(d9_to_v10(l, p)), p),
            reverse=True,
        )
        irreps = []
        for p in ordered_p:
            outer = rem[p]
            if outer == 0:
                continue
            irr_mults, wdim = freudenthal_d9_dominant(p)
            for q, inner_m in irr_mults.items():
                rem[q] -= outer * inner_m
                assert rem[q] >= 0
            v_dom = d9_to_v10(l, p)
            nv = nrm10(v_dom)
            pf_plus = 0
            pf_minus = 0
            dom_weights_info = []
            for q, im in sorted(irr_mults.items(), key=lambda kv: (-nrm10(d9_to_v10(l, kv[0])), kv[0])):
                yq = d9_p_to_y(q)
                orb_y = d9_weyl_orbit_y(yq)
                orb_v = [d9_to_v10(l, d9_y_to_p(yw)) for yw in orb_y]
                nq = nrm10(orb_v[0])
                q_k10 = k10_orbit_label(orb_v[0])[0] if nq <= 0 else None
                q_pf_p = sum(1 for w in orb_v if pf_parity(w) == 1)
                q_pf_m = len(orb_v) - q_pf_p
                pf_plus += im * q_pf_p
                pf_minus += im * q_pf_m
                dom_weights_info.append({
                    "q_D9": list(q),
                    "inner_mult": im,
                    "orbit_size": len(orb_y),
                    "nrm": nq,
                    "M2": -nq,
                    "K10_orbit": q_k10,
                    "P_F_orbit_split": {"+1": q_pf_p, "-1": q_pf_m},
                    "root_mult_total": mult_dom[l].get(q, 0),
                })
            irreps.append({
                "p_D9": list(p),
                "dim": wdim,
                "outer_mult": outer,
                "nrm_hw": nv,
                "M2_hw": -nv,
                "K10_orbit_hw": k10_orbit_label(v_dom)[0] if nv <= 0 else None,
                "P_F_irrep_split_per_copy": {"+1": pf_plus, "-1": pf_minus},
                "dominant_weights": dom_weights_info,
            })
        assert all(val == 0 for val in rem.values())
        level_irreps[l] = irreps
        level_timings[l] = round(time.time() - tl, 4)
        total_dim = sum(ir["dim"] * ir["outer_mult"] for ir in irreps)
        summary = ", ".join(
            f"{ir['outer_mult']}*{ir['dim']}{ir['p_D9']}(nrm={ir['nrm_hw']})"
            for ir in irreps
        )
        print(
            f"l_D9 = {l}: cands={len(dom_ys)}, distinct={len(mult_vec[l])}, "
            f"dim={total_dim}, irreps=[{summary}] [{level_timings[l]:.3f}s]"
        )

    # Map EVERY nrm <= 0 orbit at l_D9 = 0..max_level to K_{10} and (L, f, P_F)
    imag_by_l = {}
    for l in range(0, max_level + 1):
        k10_cnt = Counter()
        web_cnt = Counter()
        for v, m in mult_vec[l].items():
            nv = nrm10(v)
            if nv <= 0:
                lbl, _, _, _ = k10_orbit_label(v)
                pf = pf_parity_checked(v)
                x, L, f = to_web(v)
                hx = half_sq8(x)
                k10_cnt[(nv, lbl, m, pf)] += 1
                web_cnt[(nv, L, f, hx, m, pf)] += 1
        if k10_cnt:
            imag_by_l[str(l)] = {
                "k10_orbits": [
                    {"nrm": nv, "M2": -nv, "K10_orbit": lbl, "mult_each": m, "P_F": pf, "vec_count": cnt}
                    for (nv, lbl, m, pf), cnt in sorted(k10_cnt.items())
                ],
                "web_slices": [
                    {"nrm": nv, "M2": -nv, "L": L, "f": f, "h_x": hx, "mult_each": m, "P_F": pf, "vec_count": cnt}
                    for (nv, L, f, hx, m, pf), cnt in sorted(web_cnt.items())
                ],
            }
            print(f"  l_D9 = {l} imag K10: {imag_by_l[str(l)]['k10_orbits']}")

    # Slice E_8 (L = 0, f = 0) and SM copies by l_D9 = v_1
    e8_slice, web_slice = slice_e8_and_web_by_level(mult_vec, max_level, "D_9 (v_1)")

    return {
        "levels": {
            str(l): {
                "timing_sec": level_timings[l],
                "distinct_root_vectors": len(mult_vec[l]),
                "total_root_space_dim": sum(mult_vec[l].values()),
                "irreps": level_irreps.get(l, []),
            }
            for l in range(0, max_level + 1)
        },
        "imag_k10_and_web": imag_by_l,
        "e8_slice": e8_slice,
        "web_slices": web_slice,
    }


# ---------------------------------------------------------------------------
# PART 3: E_6 x A_3 (deleting Bourbaki node 7, l = v_7)
# ---------------------------------------------------------------------------

E6A3_DEL = 6  # Bourbaki node 7 (alpha_7)
E6_NODES = [0, 1, 2, 3, 4, 5]   # alpha_7 attaches to E6[5] (alpha_6)
A3_NODES = [7, 8, 9]            # alpha_7 attaches to A3[0] (alpha_8)

C_E6 = [[C10[E6_NODES[i]][E6_NODES[j]] for j in range(6)] for i in range(6)]
C_A3 = [[C10[A3_NODES[i]][A3_NODES[j]] for j in range(3)] for i in range(3)]

INV_CE6_F, DET_CE6 = invert_matrix_exact(C_E6)
INV_CA3_F, DET_CA3 = invert_matrix_exact(C_A3)
assert DET_CE6 == F(3) and DET_CA3 == F(4)
assert INV_CE6_F[5][5] == F(4, 3) and INV_CA3_F[0][0] == F(3, 4)

INV_CE6_3 = [[int(3 * INV_CE6_F[i][j]) for j in range(6)] for i in range(6)]
INV_CA3_4 = [[int(4 * INV_CA3_F[i][j]) for j in range(3)] for i in range(3)]

for i in range(6):
    assert C10[E6A3_DEL][E6_NODES[i]] == (-1 if i == 5 else 0)
for i in range(3):
    assert C10[E6A3_DEL][A3_NODES[i]] == (-1 if i == 0 else 0)


def generate_pos_roots_sub(C_sub):
    r = len(C_sub)
    pos = set()
    for i in range(r):
        v = [0] * r
        v[i] = 1
        pos.add(tuple(v))
    frontier = list(pos)
    while frontier:
        cur = frontier.pop()
        for i in range(r):
            c = sum(C_sub[i][k] * cur[k] for k in range(r))
            nxt = list(cur)
            nxt[i] -= c
            nxt = tuple(nxt)
            if sum(nxt) > 0 and nxt not in pos:
                pos.add(nxt)
                frontier.append(nxt)
    return sorted(pos)


E6_POS_ROOTS = generate_pos_roots_sub(C_E6)
A3_POS_ROOTS = generate_pos_roots_sub(C_A3)
assert len(E6_POS_ROOTS) == 36 and len(A3_POS_ROOTS) == 6


def sub_reflect(C_sub, i, w):
    """Reflect Dynkin weight w in simple root i: s_i(w) = w - w[i] * C_sub[:, i]."""
    c = w[i]
    return tuple(w[k] - c * C_sub[k][i] for k in range(len(w)))


def sub_dom(C_sub, w):
    cur = w
    while True:
        idx = next((i for i, val in enumerate(cur) if val < 0), None)
        if idx is None:
            return cur
        cur = sub_reflect(C_sub, idx, cur)


def sub_anti(C_sub, w):
    cur = w
    while True:
        idx = next((i for i, val in enumerate(cur) if val > 0), None)
        if idx is None:
            return cur
        cur = sub_reflect(C_sub, idx, cur)


def sub_orbit(C_sub, w):
    seen = {w}
    todo = [w]
    r = len(C_sub)
    while todo:
        cur = todo.pop()
        for i in range(r):
            nxt = sub_reflect(C_sub, i, cur)
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return sorted(seen)


def weyl_dim_sub(pos_roots, p):
    num = 1
    den = 1
    r = len(p)
    for alpha in pos_roots:
        h = sum(alpha)
        p_rho = sum((p[i] + 1) * alpha[i] for i in range(r))
        num *= p_rho
        den *= h
    assert num % den == 0
    return num // den


def e6_norm3(u, v):
    return sum(u[i] * INV_CE6_3[i][j] * v[j] for i in range(6) for j in range(6))


def a3_norm4(u, v):
    return sum(u[i] * INV_CA3_4[i][j] * v[j] for i in range(3) for j in range(3))


def e6_to_v(l, p):
    rhs = [p[j] + (l if j == 5 else 0) for j in range(6)]
    out = []
    for i in range(6):
        num = sum(INV_CE6_3[i][j] * rhs[j] for j in range(6))
        if num % 3 != 0:
            return None
        out.append(num // 3)
    return tuple(out)


def a3_to_v(l, q):
    rhs = [q[j] + (l if j == 0 else 0) for j in range(3)]
    out = []
    for i in range(3):
        num = sum(INV_CA3_4[i][j] * rhs[j] for j in range(3))
        if num % 4 != 0:
            return None
        out.append(num // 4)
    return tuple(out)


def e6a3_to_v10(l, p, q):
    ve6 = e6_to_v(l, p)
    va3 = a3_to_v(l, q)
    if ve6 is None or va3 is None:
        return None
    v10 = ve6 + (l,) + va3
    for i in range(6):
        assert sum(C10[E6_NODES[i]][j] * v10[j] for j in range(10)) == p[i]
    for i in range(3):
        assert sum(C10[A3_NODES[i]][j] * v10[j] for j in range(10)) == q[i]
    return v10


def enumerate_dominant_sub_bound(inv_scaled, scale, bound_scaled, cong_rhs, pos_roots_dim=None):
    """Enumerate all p in Z_{>=0}^r with p^T inv_scaled p <= bound_scaled and inv_scaled * (p + cong_rhs) == 0 (mod scale)."""
    r = len(inv_scaled)
    out = []
    p = [0] * r

    # Precompute diagonal min eigenvalue / quick upper bounds per coordinate:
    # Since inv_scaled is positive definite, we can bound p[idx] using Schur or simple check:
    # Wait: (p, p) >= (p[idx])^2 / C_sub[idx][idx]? No, use exact incremental quadratic form?
    # Careful: inv_scaled has non-negative entries (all entries of C^{-1} for ADE are > 0!).
    # Because ALL entries of inv_scaled are POSITIVE, adding p[idx] >= 0 is MONOTONIC in every term!
    assert all(inv_scaled[i][j] > 0 for i in range(r) for j in range(r))

    def rec(idx, cur_q):
        if idx == r:
            for i in range(r):
                if sum(inv_scaled[i][j] * (p[j] + cong_rhs[j]) for j in range(r)) % scale != 0:
                    return
            out.append(tuple(p))
            return
        val = 0
        while True:
            cross = sum(p[i] * inv_scaled[i][idx] for i in range(idx))
            q_new = cur_q + val * val * inv_scaled[idx][idx] + 2 * val * cross
            if q_new > bound_scaled:
                break
            p[idx] = val
            rec(idx + 1, q_new)
            val += 1
        p[idx] = 0

    rec(0, 0)
    return out


_E6_FREUD_CACHE = {}
_A3_FREUD_CACHE = {}


def freudenthal_sub_dominant(C_sub, pos_roots, inv_scaled, scale, p, cache):
    if p in cache:
        return cache[p]
    r = len(C_sub)
    # Bound: (p, p) * scale
    bound_scaled = sum(p[i] * inv_scaled[i][j] * p[j] for i in range(r) for j in range(r))
    # Congruence: inv_scaled * (q - p) == 0 (mod scale) -> cong_rhs = -p
    cong_rhs = [-c for c in p]
    dom_cands = enumerate_dominant_sub_bound(inv_scaled, scale, bound_scaled, cong_rhs)
    valid_q = []
    for q in dom_cands:
        diff = [p[j] - q[j] for j in range(r)]
        coeffs_s = [sum(inv_scaled[i][j] * diff[j] for j in range(r)) for i in range(r)]
        if all(c >= 0 and c % scale == 0 for c in coeffs_s):
            valid_q.append((sum(c // scale for c in coeffs_s), q))
    valid_q.sort(key=lambda item: item[0])

    mults = {p: 1}
    p_rho = tuple(p[i] + 1 for i in range(r))
    pr_sq = sum(p_rho[i] * inv_scaled[i][j] * p_rho[j] for i in range(r) for j in range(r))

    for _, q in valid_q:
        if q == p:
            continue
        q_rho = tuple(q[i] + 1 for i in range(r))
        denom = pr_sq - sum(q_rho[i] * inv_scaled[i][j] * q_rho[j] for i in range(r) for j in range(r))
        assert denom > 0
        rhs = 0
        for alpha in pos_roots:
            # alpha in Dynkin basis: a_dyn[m] = sum_n C_sub[m][n] * alpha[n]
            a_dyn = [sum(C_sub[m][n] * alpha[n] for n in range(r)) for m in range(r)]
            k = 1
            while True:
                wk = tuple(q[m] + k * a_dyn[m] for m in range(r))
                wk_dom = sub_dom(C_sub, wk)
                m_wk = mults.get(wk_dom, 0)
                if m_wk == 0:
                    break
                # scale * (wk, alpha) = scale * sum_m wk[m] * alpha[m]
                pair_s = scale * sum(wk[m] * alpha[m] for m in range(r))
                rhs += 2 * pair_s * m_wk
                k += 1
        assert rhs % denom == 0
        val = rhs // denom
        if val > 0:
            mults[q] = val

    dim_sum = sum(mq * len(sub_orbit(C_sub, q)) for q, mq in mults.items())
    wdim = weyl_dim_sub(pos_roots, p)
    assert dim_sum == wdim, f"Weyl dim mismatch for {p}: {dim_sum} != {wdim}"
    cache[p] = (mults, wdim)
    return mults, wdim


def run_part3_e6a3(max_level=4):
    print(f"\n=== PART 3: E_10 E_6 x A_3 (deleting node 7) Level Decomposition (l = 0..{max_level}) ===")
    c_dict = {l: {} for l in range(max_level + 1)}
    mult_vec = {l: {} for l in range(max_level + 1)}
    mult_dom = {l: {} for l in range(max_level + 1)}
    level_irreps = {}
    level_timings = {}

    t0 = time.time()
    for alpha in E6_POS_ROOTS:
        v = alpha + (0, 0, 0, 0)
        assert nrm10(v) == 2
        c_dict[0][v] = F(1)
        mult_vec[0][v] = 1
        for d in range(2, 16):
            c_dict[0][tuple(d * c for c in v)] = F(1, d)
    for alpha in A3_POS_ROOTS:
        v = (0, 0, 0, 0, 0, 0, 0) + alpha
        assert nrm10(v) == 2
        c_dict[0][v] = F(1)
        mult_vec[0][v] = 1
        for d in range(2, 16):
            c_dict[0][tuple(d * c for c in v)] = F(1, d)
    level_timings[0] = round(time.time() - t0, 4)
    print(f"l_E6A3 = 0: 36 (E_6) + 6 (A_3) = {len(mult_vec[0])} positive roots [{level_timings[0]:.3f}s]")

    for l in range(1, max_level + 1):
        tl = time.time()
        # 12 * nrm10 = 4 * e6_norm3(p, p) + 3 * a3_norm4(q, q) - l^2 <= 24
        # => 4 * e6_norm3(p, p) + 3 * a3_norm4(q, q) <= 24 + l^2
        bound12 = 24 + l * l
        e6_cands = enumerate_dominant_sub_bound(INV_CE6_3, 3, bound12 // 4, [0, 0, 0, 0, 0, l])
        a3_cands = enumerate_dominant_sub_bound(INV_CA3_4, 4, bound12 // 3, [l, 0, 0])

        cand_info = []
        for p in e6_cands:
            n3 = e6_norm3(p, p)
            if 4 * n3 > bound12:
                continue
            p_anti = sub_anti(C_E6, p)
            for q in a3_cands:
                n4 = a3_norm4(q, q)
                if 4 * n3 + 3 * n4 > bound12:
                    continue
                q_anti = sub_anti(C_A3, q)
                v_anti = e6a3_to_v10(l, p_anti, q_anti)
                assert v_anti is not None and all(x >= 0 for x in v_anti)
                nv = nrm10(v_anti)
                assert nv <= 2 and nv % 2 == 0
                assert 12 * nv == 4 * n3 + 3 * n4 - l * l
                cand_info.append((sum(v_anti), -nv, p, q, v_anti, nv))

        cand_info.sort()

        for d in range(2, l + 1):
            if l % d == 0:
                l_sub = l // d
                for u in mult_vec[l_sub]:
                    if nrm10(u) == 2:
                        c_dict[l][tuple(d * c for c in u)] = F(1, d)

        for h_anti, _, p, q, v_anti, nv in cand_info:
            if v_anti == (0, 0, 0, 0, 0, 0, 1, 0, 0, 0):
                c_val = F(1)
                m_val = 1
            else:
                denom = F(nv - 2 * h_anti)
                assert denom < 0
                rhs = peterson_rhs_generic(l, v_anti, c_dict)
                c_val = rhs / denom
                sub = F(0)
                for d in range(2, l + 1):
                    if l % d == 0 and all(v_anti[k] % d == 0 for k in range(10)):
                        u_sub = tuple(v_anti[k] // d for k in range(10))
                        m_sub = mult_vec[l // d].get(u_sub, 0)
                        if m_sub:
                            sub += F(m_sub, d)
                m_exact = c_val - sub
                assert m_exact.denominator == 1 and m_exact >= 0, (
                    f"Bad E6xA3 mult {m_exact} at l={l}, p={p}, q={q}"
                )
                m_val = int(m_exact)

            mult_dom[l][(p, q)] = m_val
            if c_val != 0 or m_val > 0:
                orb_p = sub_orbit(C_E6, p)
                orb_q = sub_orbit(C_A3, q)
                for pw in orb_p:
                    for qw in orb_q:
                        vw = e6a3_to_v10(l, pw, qw)
                        assert vw is not None
                        if c_val != 0:
                            c_dict[l][vw] = c_val
                        if m_val > 0:
                            mult_vec[l][vw] = m_val

        rem = Counter(mult_dom[l])
        ordered_pq = sorted(
            [pq for pq in mult_dom[l] if rem[pq] > 0],
            key=lambda pq: (sum(e6a3_to_v10(l, pq[0], pq[1])), pq),
            reverse=True,
        )
        irreps = []
        for p, q in ordered_pq:
            outer = rem[(p, q)]
            if outer == 0:
                continue
            m_e6, d_e6 = freudenthal_sub_dominant(C_E6, E6_POS_ROOTS, INV_CE6_3, 3, p, _E6_FREUD_CACHE)
            m_a3, d_a3 = freudenthal_sub_dominant(C_A3, A3_POS_ROOTS, INV_CA3_4, 4, q, _A3_FREUD_CACHE)
            for p_sub, im_p in m_e6.items():
                for q_sub, im_q in m_a3.items():
                    rem[(p_sub, q_sub)] -= outer * im_p * im_q
                    assert rem[(p_sub, q_sub)] >= 0
            v_dom = e6a3_to_v10(l, p, q)
            nv = nrm10(v_dom)
            pf_plus = 0
            pf_minus = 0
            dom_weights_info = []
            for p_sub, im_p in m_e6.items():
                orb_p_sub = sub_orbit(C_E6, p_sub)
                for q_sub, im_q in m_a3.items():
                    orb_q_sub = sub_orbit(C_A3, q_sub)
                    orb_v = [e6a3_to_v10(l, pw, qw) for pw in orb_p_sub for qw in orb_q_sub]
                    ns = nrm10(orb_v[0])
                    q_pf_p = sum(1 for w in orb_v if pf_parity(w) == 1)
                    q_pf_m = len(orb_v) - q_pf_p
                    pf_plus += im_p * im_q * q_pf_p
                    pf_minus += im_p * im_q * q_pf_m
                    dom_weights_info.append({
                        "p_E6": list(p_sub),
                        "q_A3": list(q_sub),
                        "inner_mult": im_p * im_q,
                        "orbit_size": len(orb_v),
                        "nrm": ns,
                        "M2": -ns,
                        "K10_orbit": k10_orbit_label(orb_v[0])[0] if ns <= 0 else None,
                        "P_F_orbit_split": {"+1": q_pf_p, "-1": q_pf_m},
                        "root_mult_total": mult_dom[l].get((p_sub, q_sub), 0),
                    })
            dom_weights_info.sort(key=lambda d: (-d["nrm"], d["p_E6"], d["q_A3"]))
            irreps.append({
                "p_E6": list(p),
                "q_A3": list(q),
                "dim_E6": d_e6,
                "dim_A3": d_a3,
                "dim_total": d_e6 * d_a3,
                "outer_mult": outer,
                "nrm_hw": nv,
                "M2_hw": -nv,
                "K10_orbit_hw": k10_orbit_label(v_dom)[0] if nv <= 0 else None,
                "P_F_irrep_split_per_copy": {"+1": pf_plus, "-1": pf_minus},
                "dominant_weights": dom_weights_info,
            })
        assert all(val == 0 for val in rem.values())
        level_irreps[l] = irreps
        level_timings[l] = round(time.time() - tl, 4)
        total_dim = sum(ir["dim_total"] * ir["outer_mult"] for ir in irreps)
        summary = ", ".join(
            f"{ir['outer_mult']}*({ir['dim_E6']},{ir['dim_A3']})[{ir['p_E6']},{ir['q_A3']}](nrm={ir['nrm_hw']})"
            for ir in irreps
        )
        print(
            f"l_E6A3 = {l}: cands={len(cand_info)}, distinct={len(mult_vec[l])}, "
            f"dim={total_dim}, irreps=[{summary}] [{level_timings[l]:.3f}s]"
        )

    imag_by_l = {}
    for l in range(0, max_level + 1):
        k10_cnt = Counter()
        web_cnt = Counter()
        for v, m in mult_vec[l].items():
            nv = nrm10(v)
            if nv <= 0:
                lbl, _, _, _ = k10_orbit_label(v)
                pf = pf_parity_checked(v)
                x, L, f = to_web(v)
                hx = half_sq8(x)
                k10_cnt[(nv, lbl, m, pf)] += 1
                web_cnt[(nv, L, f, hx, m, pf)] += 1
        if k10_cnt:
            imag_by_l[str(l)] = {
                "k10_orbits": [
                    {"nrm": nv, "M2": -nv, "K10_orbit": lbl, "mult_each": m, "P_F": pf, "vec_count": cnt}
                    for (nv, lbl, m, pf), cnt in sorted(k10_cnt.items())
                ],
                "web_slices": [
                    {"nrm": nv, "M2": -nv, "L": L, "f": f, "h_x": hx, "mult_each": m, "P_F": pf, "vec_count": cnt}
                    for (nv, L, f, hx, m, pf), cnt in sorted(web_cnt.items())
                ],
            }
            print(f"  l_E6A3 = {l} imag K10: {imag_by_l[str(l)]['k10_orbits']}")

    e8_slice, web_slice = slice_e8_and_web_by_level(mult_vec, max_level, "E_6 x A_3 (v_7)")

    return {
        "levels": {
            str(l): {
                "timing_sec": level_timings[l],
                "distinct_root_vectors": len(mult_vec[l]),
                "total_root_space_dim": sum(mult_vec[l].values()),
                "irreps": level_irreps.get(l, []),
            }
            for l in range(0, max_level + 1)
        },
        "imag_k10_and_web": imag_by_l,
        "e8_slice": e8_slice,
        "web_slices": web_slice,
    }


# ---------------------------------------------------------------------------
# Shared E_8 SM & Web Slicing helper for Parts 2 and 3
# ---------------------------------------------------------------------------

_SM_BY_IDX = None


def get_sm_by_idx():
    global _SM_BY_IDX
    if _SM_BY_IDX is None:
        sm = standard_model.page_data()
        _SM_BY_IDX = {row["i"]: row for row in sm["rows"]}
    return _SM_BY_IDX


def slice_e8_and_web_by_level(mult_vec, max_level, label):
    sm_by_idx = get_sm_by_idx()
    e8_slice_counts = Counter()
    e8_sm_breakdown = defaultdict(lambda: defaultdict(Counter))
    web_slices = {}

    for l in range(0, max_level + 1):
        by_L = defaultdict(lambda: {"distinct": 0, "weighted_dim": 0, "pf_plus_dim": 0, "pf_minus_dim": 0})
        by_Lf_nrm = Counter()
        for v, m in mult_vec[l].items():
            x, L, f = to_web(v)
            nv = nrm10(v)
            pf = pf_parity_checked(v)
            hx = half_sq8(x)
            assert nv == 2 * hx - 2 * L * f
            by_L[L]["distinct"] += 1
            by_L[L]["weighted_dim"] += m
            if pf == 1:
                by_L[L]["pf_plus_dim"] += m
            else:
                by_L[L]["pf_minus_dim"] += m
            by_Lf_nrm[(L, f, hx, nv, pf)] += m

            if L == 0 and f == 0:
                assert m == 1 and nv == 2
                v8 = v[:8]
                assert v8 == x and e8.is_root(v8) and sum(v8) > 0
                row = sm_by_idx[e8.INDEX[v8]]
                e8_slice_counts[l] += 1
                grp = row["g"]
                c_lab = tuple(row["cp"]) if row["cp"] is not None else None
                c_kind = (f"{row['ck']}:{c_lab}") if c_lab is not None else "non_copy"
                e8_sm_breakdown[l]["group"][grp] += 1
                e8_sm_breakdown[l]["copy_kind"][c_kind] += 1
                e8_sm_breakdown[l]["P_F"][pf] += 1
                e8_sm_breakdown[l]["storey"][row["st"]] += 1
                e8_sm_breakdown[l]["block"][row["blk"]] += 1
                if row["mem"] is not None:
                    e8_sm_breakdown[l]["member"][row["mem"]] += 1
                    e8_sm_breakdown[l]["copy_member"][f"{c_kind}:{row['mem']}"] += 1

        web_slices[str(l)] = {
            "by_L": {str(k): dict(v) for k, v in sorted(by_L.items())},
            "by_Lf_hx_nrm_pf": [
                {"L": L, "f": f, "h_x": hx, "nrm": nv, "M2": -nv, "P_F": pf, "weighted_dim": cnt}
                for (L, f, hx, nv, pf), cnt in sorted(by_Lf_nrm.items())
            ],
        }

    assert sum(e8_slice_counts.values()) == 120, f"{label}: {sum(e8_slice_counts.values())} != 120"
    print(f"  {label} E_8 (L=0,f=0) slice: {dict(sorted(e8_slice_counts.items()))} (sum=120)")
    for l in sorted(e8_sm_breakdown.keys()):
        print(f"    l={l}: groups={dict(e8_sm_breakdown[l]['group'])}, copies={dict(e8_sm_breakdown[l]['copy_kind'])}")

    return {
        "counts_by_l": {str(k): v for k, v in sorted(e8_slice_counts.items())},
        "sm_breakdown_by_l": {
            str(l): {
                field: {str(k): v for k, v in sorted(cnt.items(), key=lambda kv: str(kv[0]))}
                for field, cnt in fields.items()
            }
            for l, fields in sorted(e8_sm_breakdown.items())
        },
    }, web_slices


def k10_coweights_table():
    inv_c10, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    coweights = [tuple(int(-inv_c10[r][i]) for r in range(10)) for i in range(10)]
    rows = []
    for i, w in enumerate(coweights):
        x, L, f = to_web(w)
        nv = nrm10(w)
        rows.append({
            "name": f"w_{i + 1}",
            "v10": list(w),
            "nrm": nv,
            "M2": -nv,
            "v_2_A9": w[1],
            "v_1_D9": w[0],
            "v_7_E6A3": w[6],
            "L": L,
            "f": f,
            "h_x": half_sq8(x),
            "P_F": pf_parity_checked(w),
        })
    w9_w10 = tuple(coweights[8][r] + coweights[9][r] for r in range(10))
    x, L, f = to_web(w9_w10)
    nv = nrm10(w9_w10)
    rows.append({
        "name": "w_9 + w_10",
        "v10": list(w9_w10),
        "nrm": nv,
        "M2": -nv,
        "v_2_A9": w9_w10[1],
        "v_1_D9": w9_w10[0],
        "v_7_E6A3": w9_w10[6],
        "L": L,
        "f": f,
        "h_x": half_sq8(x),
        "P_F": pf_parity_checked(w9_w10),
    })
    return rows


def main():
    t_start = time.time()
    part1 = run_part1_a9(max_level_target=8)
    part2 = run_part2_d9(max_level=4)
    part3 = run_part3_e6a3(max_level=6)
    k10_table = k10_coweights_table()
    total_time = round(time.time() - t_start, 3)
    print(f"\nCompleted Run 1547 in {total_time:.3f}s.")

    results = {
        "meta": {
            "run": 1547,
            "date": "2026-11-28",
            "runtime_sec": total_time,
        },
        "k10_coweights_table": k10_table,
        "part1_a9": part1,
        "part2_d9": part2,
        "part3_e6a3": part3,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
