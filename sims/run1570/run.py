"""Run 1570: Wave 20B exploration on the clean crystal ONLY.

Parts:
  1. Push L = 3 Conductor-11 Jacobi Triple Product Identity to m = 107 (37 terms of x_3 = q^3)
     and prove lam3[(4, m)] == lam3[(1, m)] and chi12(4-1)*phi^9 == (theta_4 - phi)/x_3 via
     M_4(Gamma_0(9)) and 3 E_8 square-completion. Probe all 10 pairwise R_3 differences and
     all 5 string functions c^{omega_7}_o(x_3) against M(11, 12) and mod-11 theta forms.
  2. Level L = 4 Weyl-Kac decomposition R_4 = ch(V_4(omega_6)) up to m = 36:
     - Verify omega_6 ground-state Weyl dimension and exact shell/orbit counts at f = -1.
     - Compute R_4 = (chi_1 * chi_3 - Lambda^2(V_1) * chi_2 + Lambda^2(chi_2) + Lambda^4(V_1)) - chi_4
       across all 10 Q(E_8)/4Q(E_8) orbits.
     - Hunt for Conductor-17 Jacobi triple products across all pairwise differences (R_4(o_a) - R_4(o_b)).

Pure Python 3.9 stdlib + tower/ ONLY.
Exact integers and Fractions throughout (zero long dashes anywhere).
"""
import json
import math
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, wires  # noqa: E402


C8 = e8.CARTAN
C10 = stack.C10
ROOTS = e8.ROOTS
POS_ROOTS = [r for r in ROOTS if sum(r) > 0]
assert len(POS_ROOTS) == 120
R_CARTAN = [tuple(sum(C8[i][j] * r[j] for j in range(8)) for i in range(8)) for r in ROOTS]
ROOT_PAIRS = list(zip(ROOTS, R_CARTAN))
POS_ROOT_PAIRS = [(r, rc) for r, rc in ROOT_PAIRS if sum(r) > 0]


def pair_e8(v, w):
    return sum(v[i] * C8[i][j] * w[j] for i in range(8) for j in range(8))


def dot_rc(v, rc):
    return (
        v[0] * rc[0] + v[1] * rc[1] + v[2] * rc[2] + v[3] * rc[3]
        + v[4] * rc[4] + v[5] * rc[5] + v[6] * rc[6] + v[7] * rc[7]
    )


def pair_c10(v, w):
    return sum(v[i] * C10[i][j] * w[j] for i in range(10) for j in range(10))


def solve_linear_exact(A, b):
    n = len(b)
    M = [[F(A[i][j]) for j in range(n)] + [F(b[i])] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv_p = F(1) / M[col][col]
        for j in range(col, n + 1):
            M[col][j] *= inv_p
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return tuple(M[i][n] for i in range(n))


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def to_ten(x, L, f):
    fl = f + L
    return tuple(x[i] + fl * stack.DELTA[i] for i in range(8)) + (fl, L)


def is_antidominant(x):
    return all(pair_e8(x, e8.node(i)) <= 0 for i in range(8))


def series_mul(a, b, deg):
    out = [0] * (deg + 1)
    la = min(len(a), deg + 1)
    lb = min(len(b), deg + 1)
    for i in range(la):
        ai = a[i]
        if ai == 0:
            continue
        lim = min(lb, deg + 1 - i)
        for j in range(lim):
            out[i + j] += ai * b[j]
    return out


def series_pow(a, p, deg):
    res = [1] + [0] * deg
    base = list(a[:deg + 1]) + [0] * max(0, deg + 1 - len(a))
    e = p
    while e > 0:
        if e & 1:
            res = series_mul(res, base, deg)
        e >>= 1
        if e:
            base = series_mul(base, base, deg)
    return res


def series_inv(a, deg):
    assert a[0] == 1
    out = [1] + [0] * deg
    la = len(a)
    for n in range(1, deg + 1):
        out[n] = -sum(a[k] * out[n - k] for k in range(1, min(n + 1, la)))
    return out


def series_dilate(a, k, deg):
    out = [0] * (deg + 1)
    for i in range(len(a)):
        if i * k <= deg:
            out[i * k] = a[i]
    return out


def series_alt(a):
    return [a[i] if i % 2 == 0 else -a[i] for i in range(len(a))]


def build_phi(deg, step=1):
    phi = [1] + [0] * deg
    for k in range(step, deg + 1, step):
        for i in range(deg, k - 1, -1):
            phi[i] -= phi[i - k]
    return phi


def build_shells_small(hmax, verify=True):
    """Build exact E_8 shells H[0..hmax] via wire coordinates."""
    UP = wires.UP
    shells = [[] for _ in range(hmax + 1)]
    shells[0].append((0,) * 8)

    def gen_d8(target, idx, max_val, cur, out):
        if idx == 8:
            if target == 0:
                out.append(tuple(cur))
            return
        if target > (8 - idx) * max_val * max_val:
            return
        hi = min(max_val, math.isqrt(target))
        for v in range(hi, -1, -1):
            cur.append(v)
            gen_d8(target - v * v, idx + 1, v, cur, out)
            cur.pop()

    def gen_half(target, idx, max_val, cur, out):
        if idx == 8:
            if target == 0:
                out.append(tuple(cur))
            return
        rem = 8 - idx
        if target < rem or target > rem * max_val * max_val:
            return
        hi = min(max_val, math.isqrt(target))
        if hi % 2 == 0:
            hi -= 1
        for v in range(hi, 0, -2):
            cur.append(v)
            gen_half(target - v * v, idx + 1, v, cur, out)
            cur.pop()

    def unique_perms(tup):
        c = Counter(tup)
        res = []
        cur = [0] * 8
        keys = sorted(c.keys())

        def bt(pos):
            if pos == 8:
                res.append(tuple(cur))
                return
            for k in keys:
                if c[k] > 0:
                    c[k] -= 1
                    cur[pos] = k
                    bt(pos + 1)
                    c[k] += 1

        bt(0)
        return res

    up0, up1, up2, up3, up4, up5, up6, up7 = UP
    for h in range(1, hmax + 1):
        sh = shells[h]
        d8_base = []
        gen_d8(2 * h, 0, 2 * h, [], d8_base)
        for base in d8_base:
            if sum(base) & 1:
                continue
            for p in unique_perms(base):
                nz = [i for i, v in enumerate(p) if v != 0]
                for mask in range(1 << len(nz)):
                    w = list(p)
                    for b_i, idx in enumerate(nz):
                        if (mask >> b_i) & 1:
                            w[idx] = -w[idx]
                    w0, w1, w2, w3, w4, w5, w6, w7 = w
                    sh.append((
                        (w0 * up0[0] + w1 * up1[0] + w2 * up2[0] + w3 * up3[0] + w4 * up4[0] + w5 * up5[0] + w6 * up6[0] + w7 * up7[0]) >> 1,
                        (w0 * up0[1] + w1 * up1[1] + w2 * up2[1] + w3 * up3[1] + w4 * up4[1] + w5 * up5[1] + w6 * up6[1] + w7 * up7[1]) >> 1,
                        (w0 * up0[2] + w1 * up1[2] + w2 * up2[2] + w3 * up3[2] + w4 * up4[2] + w5 * up5[2] + w6 * up6[2] + w7 * up7[2]) >> 1,
                        (w0 * up0[3] + w1 * up1[3] + w2 * up2[3] + w3 * up3[3] + w4 * up4[3] + w5 * up5[3] + w6 * up6[3] + w7 * up7[3]) >> 1,
                        (w0 * up0[4] + w1 * up1[4] + w2 * up2[4] + w3 * up3[4] + w4 * up4[4] + w5 * up5[4] + w6 * up6[4] + w7 * up7[4]) >> 1,
                        (w0 * up0[5] + w1 * up1[5] + w2 * up2[5] + w3 * up3[5] + w4 * up4[5] + w5 * up5[5] + w6 * up6[5] + w7 * up7[5]) >> 1,
                        (w0 * up0[6] + w1 * up1[6] + w2 * up2[6] + w3 * up3[6] + w4 * up4[6] + w5 * up5[6] + w6 * up6[6] + w7 * up7[6]) >> 1,
                        (w0 * up0[7] + w1 * up1[7] + w2 * up2[7] + w3 * up3[7] + w4 * up4[7] + w5 * up5[7] + w6 * up6[7] + w7 * up7[7]) >> 1,
                    ))
        h_base = []
        gen_half(8 * h, 0, 8 * h, [], h_base)
        for base in h_base:
            for p in unique_perms(base):
                need_odd = 1 if (sum(p) & 3) == 2 else 0
                for mask in range(256):
                    if (bin(mask).count("1") & 1) != need_odd:
                        continue
                    w0 = -p[0] if (mask & 1) else p[0]
                    w1 = -p[1] if (mask & 2) else p[1]
                    w2 = -p[2] if (mask & 4) else p[2]
                    w3 = -p[3] if (mask & 8) else p[3]
                    w4 = -p[4] if (mask & 16) else p[4]
                    w5 = -p[5] if (mask & 32) else p[5]
                    w6 = -p[6] if (mask & 64) else p[6]
                    w7 = -p[7] if (mask & 128) else p[7]
                    sh.append((
                        (w0 * up0[0] + w1 * up1[0] + w2 * up2[0] + w3 * up3[0] + w4 * up4[0] + w5 * up5[0] + w6 * up6[0] + w7 * up7[0]) >> 2,
                        (w0 * up0[1] + w1 * up1[1] + w2 * up2[1] + w3 * up3[1] + w4 * up4[1] + w5 * up5[1] + w6 * up6[1] + w7 * up7[1]) >> 2,
                        (w0 * up0[2] + w1 * up1[2] + w2 * up2[2] + w3 * up3[2] + w4 * up4[2] + w5 * up5[2] + w6 * up6[2] + w7 * up7[2]) >> 2,
                        (w0 * up0[3] + w1 * up1[3] + w2 * up2[3] + w3 * up3[3] + w4 * up4[3] + w5 * up5[3] + w6 * up6[3] + w7 * up7[3]) >> 2,
                        (w0 * up0[4] + w1 * up1[4] + w2 * up2[4] + w3 * up3[4] + w4 * up4[4] + w5 * up5[4] + w6 * up6[4] + w7 * up7[4]) >> 2,
                        (w0 * up0[5] + w1 * up1[5] + w2 * up2[5] + w3 * up3[5] + w4 * up4[5] + w5 * up5[5] + w6 * up6[5] + w7 * up7[5]) >> 2,
                        (w0 * up0[6] + w1 * up1[6] + w2 * up2[6] + w3 * up3[6] + w4 * up4[6] + w5 * up5[6] + w6 * up6[6] + w7 * up7[6]) >> 2,
                        (w0 * up0[7] + w1 * up1[7] + w2 * up2[7] + w3 * up3[7] + w4 * up4[7] + w5 * up5[7] + w6 * up6[7] + w7 * up7[7]) >> 2,
                    ))
        expected = 240 * stack.sigma3(h)
        assert len(sh) == expected
        if verify:
            assert len(set(sh)) == expected
            sh.sort()
    return shells


def convolve_bivar_h(poly_a, poly_b, h_max):
    out = {}
    for (ha, ka), ca in poly_a.items():
        if ca == 0:
            continue
        for (hb, kb), cb in poly_b.items():
            hs = ha + hb
            if hs <= h_max:
                key = (hs, ka + kb)
                out[key] = out.get(key, 0) + ca * cb
    return {k: v for k, v in out.items() if v != 0}


def build_jacobi_counts_from_wires(w_vec, h_max):
    """Exact counts N_x[h][k] = #{y in E_8 : h(y) = h, (x, y) = k} for h = 0..h_max."""
    u2 = []
    for wi in w_vec:
        tw = 2 * wi
        assert tw.denominator == 1
        u2.append(int(tw))

    h2_max = 2 * h_max
    n_lim = math.isqrt(h2_max)
    d8_plus_cache = {}
    d8_minus_cache = {}
    for u_val in set(u2):
        pp = {}
        pm = {}
        for n in range(-n_lim, n_lim + 1):
            key = (n * n, u_val * n)
            pp[key] = pp.get(key, 0) + 1
            pm[key] = pm.get(key, 0) + (1 if (n & 1) == 0 else -1)
        d8_plus_cache[u_val] = {k: v for k, v in pp.items() if v != 0}
        d8_minus_cache[u_val] = {k: v for k, v in pm.items() if v != 0}

    cur_p = {(0, 0): 1}
    cur_m = {(0, 0): 1}
    for u_val in u2:
        cur_p = convolve_bivar_h(cur_p, d8_plus_cache[u_val], h2_max)
        cur_m = convolve_bivar_h(cur_m, d8_minus_cache[u_val], h2_max)

    counts = [{} for _ in range(h_max + 1)]
    for (h2, k2) in set(cur_p.keys()) | set(cur_m.keys()):
        val2 = cur_p.get((h2, k2), 0) + cur_m.get((h2, k2), 0)
        if val2 != 0:
            assert val2 % 2 == 0 and h2 % 2 == 0 and k2 % 2 == 0
            h = h2 // 2
            k = k2 // 2
            counts[h][k] = counts[h].get(k, 0) + val2 // 2

    h8_max = 8 * h_max
    m_lim = math.isqrt(h8_max)
    odd_ms = [m for m in range(-m_lim, m_lim + 1) if m & 1]
    s0_plus_cache = {}
    s0_minus_cache = {}
    for u_val in set(u2):
        qp = {}
        qm = {}
        for m in odd_ms:
            key = (m * m, u_val * m)
            qp[key] = qp.get(key, 0) + 1
            qm[key] = qm.get(key, 0) + (1 if (m & 3) == 1 else -1)
        s0_plus_cache[u_val] = {k: v for k, v in qp.items() if v != 0}
        s0_minus_cache[u_val] = {k: v for k, v in qm.items() if v != 0}

    cur_qp = {(0, 0): 1}
    cur_qm = {(0, 0): 1}
    for idx, u_val in enumerate(u2):
        rem_min = 7 - idx
        cur_qp = convolve_bivar_h(cur_qp, s0_plus_cache[u_val], h8_max - rem_min)
        cur_qm = convolve_bivar_h(cur_qm, s0_minus_cache[u_val], h8_max - rem_min)

    for (h8, k4) in set(cur_qp.keys()) | set(cur_qm.keys()):
        val2 = cur_qp.get((h8, k4), 0) + cur_qm.get((h8, k4), 0)
        if val2 != 0:
            assert val2 % 2 == 0 and h8 % 8 == 0 and k4 % 4 == 0
            h = h8 // 8
            k = k4 // 4
            counts[h][k] = counts[h].get(k, 0) + val2 // 2

    assert sum(counts[0].values()) == 1 and counts[0].get(0, 0) == 1
    for h in range(1, h_max + 1):
        assert sum(counts[h].values()) == 240 * stack.sigma3(h)
    return [sorted(c.items()) for c in counts]


def weyl_dim_e8(dynkin):
    """Exact Weyl dimension of E_8 irrep with given Dynkin labels."""
    rho8 = tuple(F(sum(r[i] for r in POS_ROOTS), 2) for i in range(8))
    lam = solve_linear_exact(C8, dynkin)
    lam_rho = tuple(lam[i] + rho8[i] for i in range(8))
    num = F(1)
    den = F(1)
    for r in POS_ROOTS:
        num *= sum(lam_rho[i] * C8[i][j] * r[j] for i in range(8) for j in range(8))
        den *= sum(rho8[i] * C8[i][j] * r[j] for i in range(8) for j in range(8))
    res = num / den
    assert res.denominator == 1
    return int(res)


def e8_irrep_weights(dynkin, shells_pre=None):
    """Exact dominant weights and Freudenthal multiplicities of finite E_8 irrep."""
    rho8 = tuple(F(sum(r[i] for r in POS_ROOTS), 2) for i in range(8))
    lam_dom = solve_linear_exact(C8, dynkin)
    assert all(x.denominator == 1 for x in lam_dom)
    lam_dom = tuple(int(x) for x in lam_dom)

    def orbit_of(v):
        seen = {v}
        q = deque([v])
        while q:
            u = q.popleft()
            for j in range(8):
                w = e8.mirror_node(j, u)
                if w not in seen:
                    seen.add(w)
                    q.append(w)
        return seen

    h_top = pair_e8(lam_dom, lam_dom) // 2
    shells = shells_pre[:h_top + 1] if shells_pre is not None else build_shells_small(h_top)
    dom_weights = []
    for h in range(h_top + 1):
        for x in shells[h]:
            if all(pair_e8(x, e8.node(i)) >= 0 for i in range(8)):
                if all(lam_dom[i] - x[i] >= 0 for i in range(8)):
                    dom_weights.append((h, x))
    dom_weights.sort(key=lambda t: -t[0])

    mult = {lam_dom: 1}
    orbit_cache = {dw: orbit_of(dw) for _, dw in dom_weights}

    lam_rho_norm = sum((lam_dom[i] + rho8[i]) * C8[i][j] * (lam_dom[j] + rho8[j]) for i in range(8) for j in range(8))
    all_weight_mult = {w: 1 for w in orbit_cache[lam_dom]}

    for _, mu in dom_weights:
        if mu == lam_dom:
            continue
        mu_rho_norm = sum((mu[i] + rho8[i]) * C8[i][j] * (mu[j] + rho8[j]) for i in range(8) for j in range(8))
        denom = lam_rho_norm - mu_rho_norm
        assert denom > 0
        num = F(0)
        for r in POS_ROOTS:
            k = 1
            while True:
                shifted = tuple(mu[i] + k * r[i] for i in range(8))
                m_sh = all_weight_mult.get(shifted, 0)
                if m_sh == 0:
                    if any(shifted[i] > lam_dom[i] for i in range(8)):
                        break
                    if pair_e8(shifted, shifted) // 2 > h_top:
                        break
                else:
                    num += 2 * pair_e8(shifted, r) * m_sh
                k += 1
        m_mu = num / denom
        assert m_mu.denominator == 1
        m_int = int(m_mu)
        mult[mu] = m_int
        if m_int > 0:
            for w in orbit_cache[mu]:
                all_weight_mult[w] = m_int

    total_dim = sum(all_weight_mult.values())
    by_h = Counter()
    for w, m_val in all_weight_mult.items():
        by_h[pair_e8(w, w) // 2] += m_val
    return total_dim, {dw: mult[dw] for _, dw in dom_weights}, dict(sorted(by_h.items())), all_weight_mult


def match_jtp_or_sparse(seq, conductors):
    """Check if seq matches sum_{k in Z} (-1)^k x^{(c k^2 - b k)/2} for any (c, b)."""
    n = len(seq)
    hits = []
    for c in conductors:
        for b in range(-2 * c, 2 * c + 1):
            # Require (c - b) even so exponent is integer
            if (c - b) % 2 != 0:
                continue
            cand = [0] * n
            k = 0
            while True:
                ok_any = False
                for ks in ((0,) if k == 0 else (k, -k)):
                    e = (c * ks * ks - b * ks) // 2
                    if 0 <= e < n:
                        cand[e] += 1 if (ks % 2 == 0) else -1
                        ok_any = True
                if not ok_any and (c * k * k - abs(b) * k) // 2 >= n:
                    break
                k += 1
            if cand == seq:
                hits.append((c, b))
    return hits


def rocha_caridi(p, pp, r, s, deg):
    num = [0] * (deg + 1)
    lim = int(math.sqrt(deg / (p * pp))) + 5
    for k in range(-lim, lim + 1):
        e1 = k * (p * pp * k + pp * r - p * s)
        e2 = (p * k + r) * (pp * k + s)
        if 0 <= e1 <= deg:
            num[e1] += 1
        if 0 <= e2 <= deg:
            num[e2] -= 1
    return series_mul(num, series_inv(build_phi(deg, 1), deg), deg)


def main():
    t0 = time.perf_counter()

    # =========================================================================
    # Setup: Shells H[0..10], Q(E_8)/2,3,4 orbits, and base L = 0, 1, 2 series
    # =========================================================================
    print("[Setup] Building H[0..10] and Q(E_8)/2,3,4 orbit maps...")
    t_s = time.perf_counter()
    shells10 = build_shells_small(10, verify=False)
    # Sort and verify H[0..6] (needed for small tests and Freudenthal)
    for h_v in range(7):
        assert len(set(shells10[h_v])) == len(shells10[h_v])
        shells10[h_v].sort()
    shells6 = shells10[:7]
    shells4 = shells10[:5]

    shells_fast = []
    for s in shells4:
        lst = []
        for x in s:
            b2 = sum(((x[i] & 1) << i) for i in range(8))
            m3 = tuple(x[i] % 3 for i in range(8))
            lst.append((x, b2, m3))
        shells_fast.append(lst)

    cmap2_int = [-1] * 256
    for orb, h in ((0, 0), (1, 1), (2, 2)):
        for _, b2, _ in shells_fast[h]:
            if cmap2_int[b2] == -1:
                cmap2_int[b2] = orb
    assert all(v != -1 for v in cmap2_int) and dict(Counter(cmap2_int)) == {0: 1, 1: 120, 2: 135}

    cmap3 = {}
    for orb in range(5):
        for _, _, m3 in shells_fast[orb]:
            if m3 not in cmap3:
                cmap3[m3] = orb
    orb3_sizes = {0: 1, 1: 240, 2: 2160, 3: 2240, 4: 1920}
    assert len(cmap3) == 6561 and dict(Counter(cmap3.values())) == orb3_sizes

    reps3 = {}
    for orb in range(5):
        cand = [x for x, _, m3 in shells_fast[orb] if is_antidominant(x) and cmap3[m3] == orb]
        assert len(cand) == 1
        reps3[orb] = (cand[0], orb)

    print(f"  Setup shells H[0..10] and orb2/orb3 maps built in {time.perf_counter() - t_s:.3f}s")

    # =========================================================================
    # Base L = 0, 1, 2 series up to m = 115
    # =========================================================================
    m_base_max = 115
    c0_delta = {}
    mult0_delta = {}
    for k in range(1, m_base_max + 5):
        rhs = sum(F(-2) * 240 * (k // d) for d in divisors(k))
        c0_delta[k] = rhs / F(-60 * k)
        sub = sum(F(1, d) * mult0_delta[k // d] for d in divisors(k) if d > 1)
        mval = c0_delta[k] - sub
        assert mval.denominator == 1 and int(mval) == 8
        mult0_delta[k] = int(mval)

    phi_base = build_phi(m_base_max + 5, 1)
    phi8_base = series_pow(phi_base, 8, m_base_max + 5)
    inv_phi8_base = series_inv(phi8_base, m_base_max + 5)

    # Verify Peterson L = 1 on m = -1..40, then extend via exact phi(q)^{-8}
    c1 = {-1: F(1)}
    mult1 = {-1: 1}
    for m in range(0, m_base_max + 1):
        if m <= 40:
            v = to_ten((0,) * 8, 1, m)
            denom = F(-2 * m - 2 * sum(v))
            rhs = sum(2 * F(-k) * c0_delta[k] * c1[m - k] for k in range(1, m + 2))
            d = 1
            while d * d <= m + 1:
                r = 0
                while d * d + d * r <= m + 1:
                    m_rem = m - d * r - d * d
                    count = 120 if r == 0 else 240
                    rhs += 2 * count * F(-2 * d * d - d * r, d) * c1[m_rem]
                    r += 1
                d += 1
            c1[m] = rhs / denom
            assert c1[m].denominator == 1 and int(c1[m]) == inv_phi8_base[m + 1]
        mult1[m] = inv_phi8_base[m + 1]
        c1[m] = F(mult1[m])

    # L = 2 exact closed form F_L2(q) = (1 - phi(q^2)/phi(q^4)) / (q^2 * phi(q)^8)
    phi2_base = series_dilate(phi_base, 2, m_base_max + 5)
    phi4_base = series_dilate(phi_base, 4, m_base_max + 5)
    ratio_24 = series_mul(phi2_base, series_inv(phi4_base, m_base_max + 5), m_base_max + 5)
    one_minus_shift = [-ratio_24[i + 2] for i in range(m_base_max + 2)]
    F_L2_seq = series_mul(one_minus_shift, inv_phi8_base, m_base_max + 1)
    mult_L2 = {m: F_L2_seq[m + 1] for m in range(-1, m_base_max + 1)}
    c2 = {(1, -1): F(1), (0, -4): F(1, 2)}
    for m in range(0, m_base_max + 1):
        for o2 in range(3):
            if (m + o2) % 2 == 0:
                c2[(o2, m)] = F(mult_L2[m]) + (F(1, 2) * mult1[m // 4] if o2 == 0 and m % 4 == 0 else F(0))
    assert mult_L2[18] == 547655840 and mult_L2[29] == 604719831341

    def m1_fn(m):
        return 0 if m < -1 else mult1[m]

    def m2_fn(m):
        return 0 if m < -1 else mult_L2[m]

    # =========================================================================
    # PART 1: Push L = 3 to m = 107 (f <= 37, 37 terms of x_3 for (4,1))
    # =========================================================================
    print("\n[Part 1] Pushing L = 3 to m = 107 (37 terms of x_3) & proving Gamma_0(9) / mod-11 identities...")
    t_p1 = time.perf_counter()

    m3_max = 107
    f3_lim = 37  # 3*37 - 4 = 107, 3*37 - 3 = 108 (skip m > 107)
    h3_lim = f3_lim + 3  # max h1 needed in (1, 2) sums is f1 + 1 <= f + 2
    jacobi_l3 = {
        orb: build_jacobi_counts_from_wires(wires.to_wires(reps3[orb][0]), h3_lim)
        for orb in range(5)
    }

    c3 = {(1, -1): F(1), (0, -9): F(1, 3)}
    mult3 = {(1, -1): 1, (0, -9): 0}
    targets3 = []
    for orb, (x, h) in reps3.items():
        for f in range(0, f3_lim + 1):
            m = 3 * f - h
            if -1 <= m <= m3_max:
                targets3.append((f, m, orb, x, h))
    targets3.sort(key=lambda t: (t[0], t[1], t[2]))

    for f, m, orb, x, h in targets3:
        if (orb, m) in c3:
            continue
        v = to_ten(x, 3, f)
        denom = F(-2 * m - 2 * sum(v))
        rhs = F(0)

        k = 1
        while m - 3 * k >= -9:
            mp = m - 3 * k
            if mp >= -1 or (orb == 0 and mp == -9):
                rhs += 2 * F(-3 * k) * c0_delta[k] * c3[(orb, mp)]
            k += 1

        d = 1
        while d * d - 4 * d <= 3 * f + 9:
            r = 0
            while f - d * r >= -3:
                rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
                f2 = f - d * r
                d2_base = h + d * d
                for a, ac in rpairs:
                    h2 = d2_base - d * dot_rc(x, ac)
                    mp = 3 * f2 - h2
                    if mp >= -1 or mp == -9:
                        orb2 = cmap3[tuple((x[i] - d * a[i]) % 3 for i in range(8))]
                        if mp >= -1 or orb2 == 0:
                            pairing = d * (dot_rc(x, ac) - 2 * d) - 3 * d * r
                            rhs += 2 * F(pairing, d) * c3[(orb2, mp)]
                r += 1
            d += 1

        f1_sp = f + 2
        m1_sp = f1_sp - h
        if m1_sp >= -1:
            rhs += 2 * F(-2 * f1_sp + 2) * c1[m1_sp] * c2[(0, -4)]

        jc = jacobi_l3[orb]
        rhs_12 = 0
        for f1 in range(-1, f + 1):
            f2 = f - f1
            h1_max = f1 + 1
            h2_max = 2 * f2 + 1
            for h1 in range(0, h1_max + 1):
                c1_v = mult1[f1 - h1]
                for dot, cnt in jc[h1]:
                    h2 = h - dot + h1
                    if h2 <= h2_max:
                        pairing = dot - 2 * h1 - 2 * f1 - f2
                        rhs_12 += 2 * cnt * pairing * c1_v * mult_L2[2 * f2 - h2]
            if f2 % 2 == 0:
                g2 = f2 // 2
                hy_max = g2 + 1
                for hy in range(0, hy_max + 1):
                    c1_sub = mult1[g2 - hy]
                    for dot_y, cnt in jc[hy]:
                        h1 = h - 2 * dot_y + 4 * hy
                        if h1 <= h1_max:
                            dot_x_x1 = 2 * h - 2 * dot_y
                            pairing = dot_x_x1 - 2 * h1 - 2 * f1 - f2
                            rhs_12 += cnt * pairing * mult1[f1 - h1] * c1_sub
        rhs += F(rhs_12)

        c3[(orb, m)] = rhs / denom
        mval = c3[(orb, m)] - (F(1, 3) * mult1[m // 9] if orb == 0 and m % 9 == 0 else F(0))
        assert mval.denominator == 1
        mult3[(orb, m)] = int(mval)

    assert mult3[(0, 3)] == 726 and mult3[(3, 3)] == 727 and mult3[(0, 18)] == 553980032
    print(f"  Peterson L = 3 through m = {m3_max} done in {time.perf_counter() - t_p1:.3f}s")

    # Compute chi12, lam3, R3 across all 5 orb_3 cosets for f = -3..37 (m <= 107)
    t_r3 = time.perf_counter()
    chi12 = {}
    lam3 = {}
    R3 = {}
    for orb, (x, h) in reps3.items():
        jc = jacobi_l3[orb]
        for f in range(-3, f3_lim + 1):
            m = 3 * f - h
            if m > m3_max:
                continue
            s12 = 0
            for f1 in range(-1, f + 2):
                f2 = f - f1
                h1_max = f1 + 1
                h2_max = 2 * f2 + 1
                if h1_max < 0 or h2_max < 0:
                    continue
                for h1 in range(0, h1_max + 1):
                    c1_v = m1_fn(f1 - h1)
                    if c1_v == 0:
                        continue
                    for dot, cnt in jc[h1]:
                        h2 = h - dot + h1
                        if 0 <= h2 <= h2_max:
                            s12 += cnt * c1_v * m2_fn(2 * f2 - h2)
            chi12[(orb, m)] = s12

            s_a_l2 = 0
            for f1 in range(-1, f + 3):
                f2 = f - f1
                h1_max = f1 + 1
                h2_max = 2 * f2 + 3
                if h1_max < 0 or h2_max < 0:
                    continue
                for h1 in range(0, h1_max + 1):
                    c1_v = m1_fn(f1 - h1)
                    if c1_v == 0:
                        continue
                    for dot, cnt in jc[h1]:
                        h2 = h - dot + h1
                        if 0 <= h2 <= h2_max:
                            s_a_l2 += cnt * c1_v * m1_fn(2 * f2 - h2 + 2)

            s_ab = 0
            for g in range(-1, (f + 1) // 2 + 1):
                f1 = f - 2 * g
                if f1 < -1:
                    continue
                hy_max = g + 1
                h1_max = f1 + 1
                for hy in range(0, hy_max + 1):
                    cg_v = m1_fn(g - hy)
                    if cg_v == 0:
                        continue
                    for dot_y, cnt in jc[hy]:
                        h1 = h - 2 * dot_y + 4 * hy
                        if 0 <= h1 <= h1_max:
                            s_ab += cnt * m1_fn(f1 - h1) * cg_v

            s_c = m1_fn(f // 3) if (orb == 0 and f % 3 == 0) else 0
            num_l3 = s_a_l2 - s_ab + s_c
            assert num_l3 % 3 == 0
            l3_val = num_l3 // 3
            lam3[(orb, m)] = l3_val
            m3_val = mult3.get((orb, m), 0) if m >= -1 else 0
            r3_val = m3_val - (s12 - l3_val)
            assert r3_val >= 0, (orb, f, m, r3_val)
            R3[(orb, m)] = r3_val

    print(f"  chi12, lam3, R3 computed through m = {m3_max} in {time.perf_counter() - t_r3:.3f}s")

    # Verify 37-term identities for (4, 1) and check (3, 0)
    n_terms_41 = (m3_max + 4) // 3 + 1  # 37 (m = -4, -1, ..., 104 -> x_3^0 .. x_3^36)
    n_terms_30 = (m3_max + 6) // 3 + 1  # 38 (m = -6, -3, ..., 105 -> x_3^0 .. x_3^37)
    r3_41_full = [R3[(4, -4 + 3 * k)] - R3[(1, -4 + 3 * k)] for k in range(n_terms_41)]
    r3_30_full = [R3[(3, -6 + 3 * k)] - R3[(0, -6 + 3 * k)] for k in range(n_terms_30)]
    c12_41_full = [chi12[(4, -4 + 3 * k)] - chi12[(1, -4 + 3 * k)] for k in range(n_terms_41)]
    l3_41_full = [lam3[(4, -4 + 3 * k)] - lam3[(1, -4 + 3 * k)] for k in range(n_terms_41)]

    assert all(v == 0 for v in l3_41_full), l3_41_full

    deg_x3 = max(n_terms_41, n_terms_30) + 2
    phi_x3 = build_phi(deg_x3, 1)
    phi2_x3 = series_dilate(phi_x3, 2, deg_x3)
    phi8_x3 = series_pow(phi_x3, 8, deg_x3)
    phi9_x3 = series_mul(phi8_x3, phi_x3, deg_x3)

    r3_41_mul_phi9 = series_mul(r3_41_full, phi9_x3, n_terms_41 - 1)
    r3_41_mul_phi8 = series_mul(r3_41_full, phi8_x3, n_terms_41 - 1)
    r3_30_mul_phi9 = series_mul(r3_30_full, phi9_x3, n_terms_30 - 1)
    c12_41_mul_phi9 = series_mul(c12_41_full, phi9_x3, n_terms_41 - 1)

    jtp_mod11 = [0] * n_terms_41
    for k_j in range(-10, 11):
        e_j = (11 * k_j * k_j - 9 * k_j) // 2
        if 0 <= e_j < n_terms_41:
            jtp_mod11[e_j] += 1 if (k_j % 2 == 0) else -1
    assert r3_41_mul_phi9 == jtp_mod11, (r3_41_mul_phi9, jtp_mod11)

    # Verify chi12(4-1) * phi(x_3)^9 == (theta_4(x_3) - phi(x_3)) / x_3
    theta4_x3 = series_mul(series_pow(phi_x3, 2, deg_x3), series_inv(phi2_x3, deg_x3), deg_x3)
    chi12_41_closed = [theta4_x3[i + 1] - phi_x3[i + 1] for i in range(n_terms_41)]
    assert c12_41_mul_phi9 == chi12_41_closed

    print(f"  Verified across ALL {n_terms_41} terms (x_3^0..x_3^{n_terms_41 - 1}, m=-4..{3*(n_terms_41-1)-4}):")
    print(f"    lam3(4-1) == 0: True")
    print(f"    (R3(4) - R3(1)) * phi^9 == sum (-1)^k x_3^((11k^2 - 9k)/2): True (hits k=-2 at x^31 and k=3 at x^36!)")
    print(f"    (chi1*chi2(4-1)) * phi^9 == (theta_4 - phi)/x_3: True")
    print(f"    r3_41_mul_phi9 = {r3_41_mul_phi9}")

    # 1B: Modular proof via single-coset Theta^{(3)}_o(q) in M_4(Gamma_0(9))
    q_deg_mod = 30
    t_deg_m = 2 * q_deg_mod
    u_deg_m = 8 * q_deg_mod
    cmap3_wire = {}
    for orb in range(5):
        for x, _, _ in shells_fast[orb]:
            w = wires.to_wires(x)
            w2_m3 = tuple(int(2 * wi) % 3 for wi in w)
            if w2_m3 not in cmap3_wire:
                cmap3_wire[w2_m3] = orb
    assert len(cmap3_wire) == 6561

    S1_3 = {r: [0] * (t_deg_m + 1) for r in range(3)}
    S1_3_alt = {r: [0] * (t_deg_m + 1) for r in range(3)}
    for n in range(-math.isqrt(t_deg_m), math.isqrt(t_deg_m) + 1):
        S1_3[n % 3][n * n] += 1
        S1_3_alt[n % 3][n * n] += 1 if (n & 1) == 0 else -1
    H1_3 = {r: [0] * (u_deg_m + 1) for r in range(3)}
    H1_3_alt = {r: [0] * (u_deg_m + 1) for r in range(3)}
    for n in range(-math.isqrt(u_deg_m) - 1, math.isqrt(u_deg_m) + 2):
        val = (2 * n + 1) ** 2
        if val <= u_deg_m:
            H1_3[(2 * n + 1) % 3][val] += 1
            H1_3_alt[(2 * n + 1) % 3][val] += 1 if (n & 1) == 0 else -1

    Sp_pows = [[series_pow(S1_3[r], k, t_deg_m) for k in range(9)] for r in range(2)]
    Sm_pows = [[series_pow(S1_3_alt[r], k, t_deg_m) for k in range(9)] for r in range(2)]
    Hp_pows = [[series_pow(H1_3[r], k, u_deg_m) for k in range(9)] for r in range(2)]
    Hm_pows = [[series_pow(H1_3_alt[r], k, u_deg_m) for k in range(9)] for r in range(2)]

    d8_c0 = {}
    d8s_c0_p = {}
    for c0 in range(9):
        pp = series_mul(Sp_pows[0][c0], Sp_pows[1][8 - c0], t_deg_m)
        mm = series_mul(Sm_pows[0][c0], Sm_pows[1][8 - c0], t_deg_m)
        d8_c0[c0] = [(pp[2 * q] + mm[2 * q]) // 2 for q in range(q_deg_mod + 1)]
        hp = series_mul(Hp_pows[0][c0], Hp_pows[1][8 - c0], u_deg_m)
        hm = series_mul(Hm_pows[0][c0], Hm_pows[1][8 - c0], u_deg_m)
        for p2 in (0, 1):
            sgn = 1 if p2 == 0 else -1
            d8s_c0_p[(c0, p2)] = [(hp[8 * q] + sgn * hm[8 * q]) // 2 for q in range(q_deg_mod + 1)]

    theta_orb3_dim = {o: [0] * (q_deg_mod + 1) for o in range(5)}
    for v_tup, o in cmap3_wire.items():
        c0 = sum(1 for vi in v_tup if vi == 0)
        n2_all = sum(1 for vi in v_tup if vi == 2) & 1
        s1 = d8_c0[c0]
        s2 = d8s_c0_p[(c0, n2_all)]
        td = theta_orb3_dim[o]
        for q in range(q_deg_mod + 1):
            td[q] += s1[q] + s2[q]

    theta3_single = {}
    for o in range(5):
        sz = orb3_sizes[o]
        assert all(v % sz == 0 for v in theta_orb3_dim[o])
        theta3_single[o] = [v // sz for v in theta_orb3_dim[o]]

    # Check Theta^{(3)}_4(q) - Theta^{(3)}_1(q) == -q * phi(q^3)^8 = -eta(3 tau)^8
    phi_30 = build_phi(q_deg_mod, 1)
    phi_q3_30 = series_dilate(phi_30, 3, q_deg_mod)
    eta3_8 = [0] + series_pow(phi_q3_30, 8, q_deg_mod - 1)
    diff_41_theta = [theta3_single[4][q] - theta3_single[1][q] for q in range(q_deg_mod + 1)]
    assert diff_41_theta == [-v for v in eta3_8]

    # Express all 5 single-coset theta series in M_4(Gamma_0(9)) basis:
    # {E4(q), E4(q^3), E4(q^9), E4_{chi3,chi3}(q), eta(3 tau)^8}
    E4_q = [1] + [240 * stack.sigma3(n) for n in range(1, q_deg_mod + 1)]
    E4_q3 = series_dilate(E4_q, 3, q_deg_mod)
    E4_q9 = series_dilate(E4_q, 9, q_deg_mod)

    def chi3_leg(n):
        r = n % 3
        return 0 if r == 0 else (1 if r == 1 else -1)

    E4_chi3 = [0] + [chi3_leg(n) * stack.sigma3(n) for n in range(1, q_deg_mod + 1)]
    basis_g0_9 = [E4_q, E4_q3, E4_q9, E4_chi3, eta3_8]
    # Check basis is independent on q = 0, 1, 2, 3, 4
    M_b = [[basis_g0_9[j][i] for j in range(5)] for i in range(5)]
    theta3_in_M4_Gamma0_9 = {}
    for o in range(5):
        coeffs = solve_linear_exact(M_b, [theta3_single[o][i] for i in range(5)])
        reconstructed = [sum(coeffs[j] * basis_g0_9[j][q] for j in range(5)) for q in range(q_deg_mod + 1)]
        assert all(reconstructed[q] == theta3_single[o][q] for q in range(q_deg_mod + 1))
        theta3_in_M4_Gamma0_9[o] = [str(c) for c in coeffs]

    # Check Hecke T_3 / projection on E4: (E4(q) + E4(w q) + E4(w^2 q))/3 == 28 E4(q^3) - 27 E4(q^9)
    E4_proj3 = [E4_q[n] if n % 3 == 0 else 0 for n in range(q_deg_mod + 1)]
    assert E4_proj3 == [28 * E4_q3[n] - 27 * E4_q9[n] for n in range(q_deg_mod + 1)]

    print("  Verified Theta^{(3)}_4(q) - Theta^{(3)}_1(q) == -q * phi(q^3)^8 through q^30!")
    print("  All 5 Theta^{(3)}_o(q) lie identically in M_4(Gamma_0(9)) through q^30!")

    # 1C: Probe all 10 pairwise differences (R3(o_a) - R3(o_b)) * phi(x_3)^9
    # Align by f (starting at f = -1 -> 37 terms) AND check m-aligned for (3,0), (4,1)
    r3_by_f = {
        o: [R3.get((o, 3 * f - o), 0) for f in range(-1, 36)]
        for o in range(5)
    }
    pair_jtp_hits_l3 = {}
    for oa in range(5):
        for ob in range(oa + 1, 5):
            # f-aligned
            diff_f = [r3_by_f[ob][k] - r3_by_f[oa][k] for k in range(len(r3_by_f[oa]))]
            prod9_f = series_mul(diff_f, phi9_x3, len(diff_f) - 1)
            hits_f = match_jtp_or_sparse(prod9_f, [11, 22, 33])
            # Also normalize sign so first nonzero entry is +1
            nz = next((i for i, v in enumerate(prod9_f) if v != 0), None)
            norm_f = [v // prod9_f[nz] for v in prod9_f[nz:]] if (nz is not None and abs(prod9_f[nz]) == 1) else []
            hits_f_norm = match_jtp_or_sparse(norm_f, [11, 22, 33]) if norm_f else []
            pair_jtp_hits_l3[f"({ob},{oa})_f_aligned"] = {
                "first_14_times_phi9": prod9_f[:14],
                "hits_raw": hits_f,
                "hits_norm": hits_f_norm,
            }

    # Check string functions c^{omega_7}_o(x_3) * phi^8 and * phi^9, plus M(11, 12) characters
    str3_mul_phi8 = {}
    str3_mul_phi9 = {}
    for o in range(5):
        seq = [R3.get((o, 3 * f - o), 0) for f in range(-1, 36)]
        # Shift so leading nonzero term is at index 0 (for o=4, f=-1 is 0 and f=0 is 36)
        nz = next(i for i, v in enumerate(seq) if v != 0)
        s_trim = seq[nz:]
        str3_mul_phi8[o] = series_mul(s_trim, phi8_x3, 18)
        str3_mul_phi9[o] = series_mul(s_trim, phi9_x3, 18)

    # Check conformal weight Delta(omega_7) and c_248/11
    rho8 = tuple(F(sum(r[i] for r in POS_ROOTS), 2) for i in range(8))
    om7_v = solve_linear_exact(C8, (0, 0, 0, 0, 0, 0, 1, 0))
    delta_om7 = F(sum((om7_v[i] + 2 * rho8[i]) * C8[i][j] * om7_v[j] for i in range(8) for j in range(8)), 2 * 33)

    # Check if R3_30_mul_phi9 is a linear combination of mod-11 Jacobi triple products
    jtp_11_basis = {}
    for b in range(1, 12, 2):
        seq_b = [0] * n_terms_30
        for kj in range(-8, 9):
            e = (11 * kj * kj - b * kj) // 2
            if 0 <= e < n_terms_30:
                seq_b[e] += 1 if (kj % 2 == 0) else -1
        jtp_11_basis[b] = seq_b

    # =========================================================================
    # PART 2: Level L = 4 Weyl-Kac Decomposition R_4 = ch(V_4(omega_6)) & Conductor-17 Hunt
    # =========================================================================
    print("\n[Part 2] Level L = 4 Weyl-Kac R_4 = ch(V_4(omega_6)) & Conductor-17 Hunt (m <= 36)...")
    t_p2 = time.perf_counter()

    # 2A. Ground state omega_6 = (0,0,0,0,0,1,0,0)
    omega6_dynkin = (0, 0, 0, 0, 0, 1, 0, 0)
    dim_omega6 = weyl_dim_e8(omega6_dynkin)
    dim_chk6, dom_mults_omega6, by_h_omega6, all_w_mult_omega6 = e8_irrep_weights(omega6_dynkin, shells6)
    assert dim_chk6 == dim_omega6
    print(f"  V(omega_6) Weyl dim = {dim_omega6}, by_h = {by_h_omega6}")

    # 2B. Classify Q(E_8)/4Q(E_8) orbits (exact same ordering as run 1566)
    def refl_mod4(j, v):
        c = sum(C8[j][k] * v[k] for k in range(8))
        res = list(v)
        res[j] = (res[j] - c) & 3
        return tuple(res)

    cmap4 = {}
    orb4_sizes = []
    orb4_rep_mod4 = []
    for v0 in range(65536):
        vt = tuple((v0 >> (2 * i)) & 3 for i in range(8))
        if vt in cmap4:
            continue
        oid = len(orb4_sizes)
        q_bfs = deque([vt])
        cmap4[vt] = oid
        cnt = 0
        while q_bfs:
            u = q_bfs.popleft()
            cnt += 1
            for j in range(8):
                w = refl_mod4(j, u)
                if w not in cmap4:
                    cmap4[w] = oid
                    q_bfs.append(w)
        orb4_sizes.append(cnt)
        orb4_rep_mod4.append(vt)
    assert len(cmap4) == 65536

    orb4_reps = {}
    for h_s in range(7):
        for x in shells6[h_s]:
            m4 = tuple(xi & 3 for xi in x)
            oid = cmap4[m4]
            if oid not in orb4_reps and is_antidominant(x):
                orb4_reps[oid] = (x, h_s)
    # Shells 7..8 for remaining reps
    for h_s in (7, 8):
        for x in shells10[h_s]:
            m4 = tuple(xi & 3 for xi in x)
            oid = cmap4[m4]
            if oid not in orb4_reps and is_antidominant(x):
                orb4_reps[oid] = (x, h_s)
    assert len(orb4_reps) == len(orb4_sizes) == 10

    old_to_new = {old: new for new, old in enumerate(sorted(orb4_reps.keys(), key=lambda o: (orb4_reps[o][1], orb4_sizes[o])))}
    cmap4 = {k: old_to_new[v] for k, v in cmap4.items()}
    reps4 = {old_to_new[old]: orb4_reps[old] for old in orb4_reps}
    orb4_sizes_sorted = [orb4_sizes[old] for old in sorted(orb4_reps.keys(), key=lambda o: (orb4_reps[o][1], orb4_sizes[o]))]
    num_orb4 = len(reps4)
    orb4_parent2 = {o4: cmap2_int[sum(((reps4[o4][0][i] & 1) << i) for i in range(8))] for o4 in range(num_orb4)}

    # Verify V(omega_6) counts by orb4 at f = -1 (counting weights in H[0..6] per orb4)
    shell_vecs_by_orb4 = Counter()
    for h_v in range(7):
        for w_v in shells6[h_v]:
            o4 = cmap4[tuple(wi & 3 for wi in w_v)]
            shell_vecs_by_orb4[o4] += 1
    omega6_by_orb4 = Counter()
    for w_v, m_v in all_w_mult_omega6.items():
        o4 = cmap4[tuple(wi & 3 for wi in w_v)]
        omega6_by_orb4[o4] += m_v
    omega6_per_weight = {}
    for o4 in range(num_orb4):
        if shell_vecs_by_orb4[o4] > 0:
            assert omega6_by_orb4[o4] % shell_vecs_by_orb4[o4] == 0
            omega6_per_weight[o4] = omega6_by_orb4[o4] // shell_vecs_by_orb4[o4]
        else:
            assert omega6_by_orb4[o4] == 0
            omega6_per_weight[o4] = 0

    # 2C. Run L = 4 Peterson recursion up to m4_max = 36
    m4_max = 36
    max_f_for_rep = {o4: (m4_max + reps4[o4][1]) // 4 for o4 in range(num_orb4)}
    jacobi_l4 = {
        o4: build_jacobi_counts_from_wires(wires.to_wires(reps4[o4][0]), 2 * max_f_for_rep[o4] + 4)
        for o4 in range(num_orb4)
    }

    mult3_base = {}
    delta_mult3 = {}
    lam3_base = {}
    delta_lam3 = {}
    for m3 in range(-9, m4_max + 5):
        if m3 % 3 == 0:
            if m3 >= -1:
                mult3_base[m3] = mult3[(0, m3)]
                if mult3[(3, m3)] != mult3[(0, m3)]:
                    delta_mult3[(3, m3)] = mult3[(3, m3)] - mult3[(0, m3)]
            lam3_base[m3] = lam3[(0, m3)]
            if lam3[(3, m3)] != lam3[(0, m3)]:
                delta_lam3[(3, m3)] = lam3[(3, m3)] - lam3[(0, m3)]
        elif m3 % 3 == 2:
            if m3 >= -1:
                mult3_base[m3] = mult3[(1, m3)]
                if mult3[(4, m3)] != mult3[(1, m3)]:
                    delta_mult3[(4, m3)] = mult3[(4, m3)] - mult3[(1, m3)]
            lam3_base[m3] = lam3[(1, m3)]
            assert lam3[(4, m3)] == lam3[(1, m3)]
        else:
            if m3 >= -1:
                mult3_base[m3] = mult3[(2, m3)]
            lam3_base[m3] = lam3[(2, m3)]

    # Precompute N_{x, o3}(h1, dot) for h1 = 0..10 from shells10 (covers all delta_mult3 up to m4_max = 36!)
    shells10_m3 = [
        [(y, tuple(y[i] % 3 for i in range(8))) for y in shells10[h1]]
        for h1 in range(11)
    ]
    jacobi_l4_delta3 = {}
    for o4 in range(num_orb4):
        x, h = reps4[o4]
        x_m3 = tuple(xi % 3 for xi in x)
        h1_needed = max_f_for_rep[o4] - 1  # delta_mult3 needs f3 >= 2 -> f1 <= f_max - 2 -> h1 <= f_max - 1 <= 10!
        assert h1_needed <= 10
        by_h1 = [{} for _ in range(h1_needed + 1)]
        for h1 in range(0, h1_needed + 1):
            dmap = {}
            for y, y_m3 in shells10_m3[h1]:
                o3 = cmap3[tuple((x_m3[i] - y_m3[i]) % 3 for i in range(8))]
                if o3 in (3, 4):
                    dot = pair_e8(x, y)
                    key = (o3, dot)
                    dmap[key] = dmap.get(key, 0) + 1
            by_h1[h1] = sorted(dmap.items())
        jacobi_l4_delta3[o4] = by_h1

    # Also precompute N_{x, o3=0}(h1, dot) for h1 = 0..max_f+2 using z in H[0..4] (exact!)
    h1_lam_max = max(max_f_for_rep.values()) + 2
    jacobi_l4_o3_0 = {}
    for o4 in range(num_orb4):
        x, h = reps4[o4]
        by_h1_0 = [{} for _ in range(h1_lam_max + 1)]
        for hz in range(5):
            for z in shells4[hz]:
                xz = pair_e8(x, z)
                h1 = h - 3 * xz + 9 * hz
                if 0 <= h1 <= h1_lam_max:
                    dot_xy = 2 * h - 3 * xz
                    by_h1_0[h1][dot_xy] = by_h1_0[h1].get(dot_xy, 0) + 1
        jacobi_l4_o3_0[o4] = by_h1_0

    # Cross-check jacobi_l4_o3_0 against explicit shells10[0..7]
    for o4 in range(num_orb4):
        x, h = reps4[o4]
        x_m3 = tuple(xi % 3 for xi in x)
        for h1 in range(8):
            direct_0 = Counter()
            for y, y_m3 in shells10_m3[h1]:
                if cmap3[tuple((x_m3[i] - y_m3[i]) % 3 for i in range(8))] == 0:
                    direct_0[pair_e8(x, y)] += 1
            assert dict(direct_0) == jacobi_l4_o3_0[o4][h1], (o4, h1)

    c4 = {(1, -1): F(1), (4, -4): F(1, 2), (0, -16): F(1, 4)}
    mult4 = {(1, -1): 1, (4, -4): 0, (0, -16): 0}
    targets4 = []
    for o4, (x, h) in reps4.items():
        for f in range(0, max_f_for_rep[o4] + 1):
            m = 4 * f - h
            if -1 <= m <= m4_max:
                targets4.append((f, m, o4, x, h))
    targets4.sort(key=lambda t: (t[0], t[1], t[2]))

    for f, m, o4, x, h in targets4:
        if (o4, m) in c4:
            continue
        v = to_ten(x, 4, f)
        denom = F(-2 * m - 2 * sum(v))
        rhs = F(0)

        k = 1
        while m - 4 * k >= -16:
            mp = m - 4 * k
            if mp >= -1 or (o4 == 4 and mp == -4) or (o4 == 0 and mp == -16):
                rhs += 2 * F(-4 * k) * c0_delta[k] * c4[(o4, mp)]
            k += 1

        d = 1
        while d * d - 5 * d <= 4 * f + 16:
            r = 0
            while f - d * r >= -4:
                rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
                f2 = f - d * r
                d2_base = h + d * d
                for a, ac in rpairs:
                    h2 = d2_base - d * dot_rc(x, ac)
                    mp = 4 * f2 - h2
                    if mp >= -1 or mp == -4 or mp == -16:
                        o4_next = cmap4[tuple((x[i] - d * a[i]) & 3 for i in range(8))]
                        if mp >= -1 or (mp == -4 and o4_next == 4) or (mp == -16 and o4_next == 0):
                            pairing = d * (dot_rc(x, ac) - 2 * d) - 4 * d * r
                            rhs += 2 * F(pairing, d) * c4[(o4_next, mp)]
                r += 1
            d += 1

        f1_sp3 = f + 3
        if f1_sp3 - h >= -1:
            rhs += 2 * F(3 * (1 - f1_sp3)) * c1[f1_sp3 - h] * c3[(0, -9)]

        f1_sp2 = f + 2
        if 2 * f1_sp2 - h >= -1:
            rhs += 2 * F(2 * (2 - f1_sp2)) * F(mult_L2[2 * f1_sp2 - h]) * c2[(0, -4)]

        jc = jacobi_l4[o4]
        rhs_13_int = 0
        for f1 in range(-1, f + 1):
            f3 = f - f1
            h1_max = f1 + 1
            h3_max = 3 * f3 + 1
            if h3_max < 0:
                continue
            for h1 in range(0, h1_max + 1):
                c1_v = mult1[f1 - h1]
                for dot, cnt in jc[h1]:
                    h3 = h - dot + h1
                    if 0 <= h3 <= h3_max:
                        pairing = dot - 2 * h1 - 3 * f1 - f3
                        rhs_13_int += 2 * cnt * pairing * c1_v * mult3_base[3 * f3 - h3]

        jd3 = jacobi_l4_delta3[o4]
        for f1 in range(-1, f - 1):
            f3 = f - f1
            h1_max = f1 + 1
            h3_max = 3 * f3 - 3
            if h1_max >= len(jd3) or h3_max < 3:
                continue
            for h1 in range(0, h1_max + 1):
                c1_v = mult1[f1 - h1]
                for (o3, dot), cnt in jd3[h1]:
                    h3 = h - dot + h1
                    if 3 <= h3 <= h3_max:
                        dm3 = delta_mult3.get((o3, 3 * f3 - h3), 0)
                        if dm3 != 0:
                            pairing = dot - 2 * h1 - 3 * f1 - f3
                            rhs_13_int += 2 * cnt * pairing * c1_v * dm3
        rhs += F(rhs_13_int)

        rhs_13_div = 0
        for f1 in range(-1, f + 1):
            f3 = f - f1
            if f3 % 3 != 0:
                continue
            g3 = f3 // 3
            hy_max = g3 + 1
            h1_max = f1 + 1
            if hy_max < 0:
                continue
            for hy in range(0, hy_max + 1):
                c1_sub = mult1[g3 - hy]
                for dot_y, cnt in jc[hy]:
                    h1 = h - 3 * dot_y + 9 * hy
                    if 0 <= h1 <= h1_max:
                        dot_x_x1 = 2 * h - 3 * dot_y
                        pairing = dot_x_x1 - 2 * h1 - 3 * f1 - f3
                        rhs_13_div += cnt * pairing * mult1[f1 - h1] * c1_sub
        rhs += F(2 * rhs_13_div, 3)

        rhs_22_aa = 0
        for f1 in range(0, f + 1):
            f2 = f - f1
            h1_max = 2 * f1 + 1
            h2_max = 2 * f2 + 1
            for h1 in range(0, h1_max + 1):
                for dot, cnt in jc[h1]:
                    h2 = h - dot + h1
                    if 0 <= h2 <= h2_max:
                        pairing = dot - 2 * h1 - 2 * f
                        rhs_22_aa += cnt * pairing * mult_L2[2 * f1 - h1] * mult_L2[2 * f2 - h2]
        rhs += F(rhs_22_aa)

        rhs_22_ab = 0
        for f1 in range(0, f + 1):
            f2 = f - f1
            if f2 % 2 != 0:
                continue
            g2 = f2 // 2
            hy_max = g2 + 1
            h1_max = 2 * f1 + 1
            for hy in range(0, hy_max + 1):
                c1_sub = mult1[g2 - hy]
                for dot_y, cnt in jc[hy]:
                    h1 = h - 2 * dot_y + 4 * hy
                    if 0 <= h1 <= h1_max:
                        dot_x_x1 = 2 * h - 2 * dot_y
                        pairing = dot_x_x1 - 2 * h1 - 2 * f
                        rhs_22_ab += cnt * pairing * mult_L2[2 * f1 - h1] * c1_sub
        rhs += F(rhs_22_ab)

        if orb4_parent2[o4] == 0 and f % 2 == 0:
            x_half = tuple(xi // 2 for xi in x)
            h_half = h // 4
            jc_xh = jacobi_l4[0] if o4 == 0 else jacobi_l4[cmap4[tuple(xi & 3 for xi in x_half)]]
            g_tot = f // 2
            rhs_22_bb = 0
            for g1 in range(-1, g_tot + 2):
                g2 = g_tot - g1
                if g2 < -1:
                    continue
                hz1_max = g1 + 1
                hz2_max = g2 + 1
                for hz1 in range(0, hz1_max + 1):
                    c1_a = mult1[g1 - hz1]
                    for dot_z, cnt in jc_xh[hz1]:
                        hz2 = h_half - dot_z + hz1
                        if 0 <= hz2 <= hz2_max:
                            pairing = 4 * (dot_z - 2 * hz1 - g_tot)
                            rhs_22_bb += cnt * pairing * c1_a * mult1[g2 - hz2]
            rhs += F(rhs_22_bb, 4)

        c4[(o4, m)] = rhs / denom
        sub = F(0)
        if orb4_parent2[o4] == 0 and f % 2 == 0:
            sub += F(1, 2) * mult_L2[m // 4]
        if o4 == 0 and f % 4 == 0:
            sub += F(1, 4) * mult1[m // 16]
        mval = c4[(o4, m)] - sub
        assert mval.denominator == 1
        mult4[(o4, m)] = int(mval)

    # Check run 1566 values at m <= 24
    assert mult4[(1, 3)] == 726 and mult4[(6, 3)] == 727
    assert mult4[(0, 8)] == 166840 and mult4[(4, 8)] == 167099 and mult4[(5, 8)] == 167116 and mult4[(9, 8)] == 167133
    print(f"  Peterson L = 4 through m = {m4_max} done in {time.perf_counter() - t_p2:.3f}s")

    # 2D. Compute R_4 = (chi_1 * chi_3 - Lambda^2(V_1) * chi_2 + Lambda^2(chi_2) + Lambda^4(V_1)) - chi_4
    t_r4 = time.perf_counter()
    chi13 = {}
    lam2_chi2 = {}
    lam2_of_chi2 = {}
    lam4 = {}
    R4 = {}

    for o4, (x, h) in reps4.items():
        jc = jacobi_l4[o4]
        jd3 = jacobi_l4_delta3[o4]
        jo3_0 = jacobi_l4_o3_0[o4]
        for f in range(-3, max_f_for_rep[o4] + 1):
            m = 4 * f - h
            if m > m4_max:
                continue

            # 1) chi_1 * chi_3
            s13 = 0
            for f1 in range(-1, f + 1):
                f3 = f - f1
                h1_max = f1 + 1
                h3_max = 3 * f3 + 1
                if h1_max < 0 or h3_max < 0:
                    continue
                for h1 in range(0, h1_max + 1):
                    c1_v = m1_fn(f1 - h1)
                    if c1_v == 0:
                        continue
                    for dot, cnt in jc[h1]:
                        h3 = h - dot + h1
                        if 0 <= h3 <= h3_max:
                            s13 += cnt * c1_v * mult3_base.get(3 * f3 - h3, 0)
            for f1 in range(-1, f - 1):
                f3 = f - f1
                h1_max = f1 + 1
                h3_max = 3 * f3 - 3
                if h1_max < 0 or h3_max < 3 or h1_max >= len(jd3):
                    continue
                for h1 in range(0, h1_max + 1):
                    c1_v = m1_fn(f1 - h1)
                    if c1_v == 0:
                        continue
                    for (o3, dot), cnt in jd3[h1]:
                        h3 = h - dot + h1
                        if 3 <= h3 <= h3_max:
                            dm3 = delta_mult3.get((o3, 3 * f3 - h3), 0)
                            if dm3 != 0:
                                s13 += cnt * c1_v * dm3
            chi13[(o4, m)] = s13

            # 2) ch(Lambda^2 V_1) * chi_2
            s_l2_c2 = 0
            for fa in range(-1, f + 1):
                fb = f - fa
                ha_max = 2 * fa + 3
                hb_max = 2 * fb + 1
                if ha_max < 0 or hb_max < 0:
                    continue
                for ha in range(0, ha_max + 1):
                    v_l2 = m1_fn(2 * fa - ha + 2)
                    if v_l2 == 0:
                        continue
                    for dot, cnt in jc[ha]:
                        hb = h - dot + ha
                        if 0 <= hb <= hb_max:
                            s_l2_c2 += cnt * v_l2 * m2_fn(2 * fb - hb)
            lam2_chi2[(o4, m)] = s_l2_c2

            # 3) ch(Lambda^2 chi_2) = (chi_2^2 - psi^2(chi_2)) / 2
            s_c2_sq = 0
            for f1 in range(0, f + 1):
                f2 = f - f1
                h1_max = 2 * f1 + 1
                h2_max = 2 * f2 + 1
                for h1 in range(0, h1_max + 1):
                    v1 = m2_fn(2 * f1 - h1)
                    if v1 == 0:
                        continue
                    for dot, cnt in jc[h1]:
                        h2 = h - dot + h1
                        if 0 <= h2 <= h2_max:
                            s_c2_sq += cnt * v1 * m2_fn(2 * f2 - h2)
            s_psi2_c2 = m2_fn(m // 4) if (orb4_parent2[o4] == 0 and f % 2 == 0) else 0
            assert (s_c2_sq - s_psi2_c2) % 2 == 0
            l2_c2_val = (s_c2_sq - s_psi2_c2) // 2
            lam2_of_chi2[(o4, m)] = l2_c2_val

            # 4) ch(Lambda^4 V_1) = (e3*p1 - e2*p2 + e1*p3 - p4) / 4
            # 4a) e3 * p1: f = f1 + f3, f1 >= -1, f3 >= -1
            s_e3_p1 = 0
            for f1 in range(-1, f + 2):
                f3 = f - f1
                h1_max = f1 + 1
                h3_max = 3 * f3 + 7
                if h1_max < 0 or h3_max < 0:
                    continue
                d0_h1 = jo3_0[h1_max] if h1_max < len(jo3_0) else {}
                for h1 in range(0, h1_max + 1):
                    c1_v = m1_fn(f1 - h1)
                    if c1_v == 0:
                        continue
                    d0_map = jo3_0[h1]
                    for dot, cnt in jc[h1]:
                        h3 = h - dot + h1
                        if 0 <= h3 <= h3_max:
                            m3 = 3 * f3 - h3
                            s_e3_p1 += cnt * c1_v * lam3_base.get(m3, 0)
                            if h3 >= 3 and h3 % 3 == 0:
                                dl3 = delta_lam3.get((3, m3), 0)
                                if dl3 != 0:
                                    cnt3 = cnt - d0_map.get(dot, 0)
                                    if cnt3 != 0:
                                        s_e3_p1 += cnt3 * c1_v * dl3

            # 4b) e2 * psi^2(A): f = f2 + 2*g, g >= -1, f2 >= -1
            s_e2_p2 = 0
            for g in range(-1, (f + 1) // 2 + 1):
                f2 = f - 2 * g
                if f2 < -1:
                    continue
                hy_max = g + 1
                h2_max = 2 * f2 + 3
                for hy in range(0, hy_max + 1):
                    cg_v = m1_fn(g - hy)
                    if cg_v == 0:
                        continue
                    for dot_y, cnt in jc[hy]:
                        h2 = h - 2 * dot_y + 4 * hy
                        if 0 <= h2 <= h2_max:
                            s_e2_p2 += cnt * m1_fn(2 * f2 - h2 + 2) * cg_v

            # 4c) e1 * psi^3(A): f = f1 + 3*g, g >= -1, f1 >= -1
            s_e1_p3 = 0
            for g in range(-1, (f + 1) // 3 + 1):
                f1 = f - 3 * g
                if f1 < -1:
                    continue
                hy_max = g + 1
                h1_max = f1 + 1
                for hy in range(0, hy_max + 1):
                    cg_v = m1_fn(g - hy)
                    if cg_v == 0:
                        continue
                    for dot_y, cnt in jc[hy]:
                        h1 = h - 3 * dot_y + 9 * hy
                        if 0 <= h1 <= h1_max:
                            s_e1_p3 += cnt * m1_fn(f1 - h1) * cg_v

            # 4d) psi^4(A): o4 == 0 and f % 4 == 0
            s_p4 = m1_fn(m // 16) if (o4 == 0 and f % 4 == 0) else 0

            num_l4 = s_e3_p1 - s_e2_p2 + s_e1_p3 - s_p4
            assert num_l4 % 4 == 0, (o4, f, m, s_e3_p1, s_e2_p2, s_e1_p3, s_p4)
            l4_val = num_l4 // 4
            lam4[(o4, m)] = l4_val

            m4_val = mult4.get((o4, m), 0) if m >= -1 else 0
            r4_val = (s13 - s_l2_c2 + l2_c2_val + l4_val) - m4_val
            assert r4_val >= 0, (o4, f, m, r4_val)
            R4[(o4, m)] = r4_val

    print(f"  R_4 and all decomposition pieces computed through m = {m4_max} in {time.perf_counter() - t_r4:.3f}s")

    # Verify R_4 at f <= -2 (all 0) and f = -1 against V(omega_6)!
    for o4 in range(num_orb4):
        for f in (-3, -2):
            m = 4 * f - reps4[o4][1]
            if (o4, m) in R4:
                assert R4[(o4, m)] == 0, (o4, f, R4[(o4, m)])
        m_gs = -4 - reps4[o4][1]
        assert R4[(o4, m_gs)] == omega6_per_weight[o4], (o4, R4[(o4, m_gs)], omega6_per_weight[o4])
    gs_dim_r4 = sum(R4[(o4, -4 - reps4[o4][1])] * shell_vecs_by_orb4[o4] for o4 in range(num_orb4))
    assert gs_dim_r4 == dim_omega6
    print(f"  Verified R_4 == 0 for f <= -2, and at f = -1 matches V(omega_6) across ALL 10 orb_4 orbits (sum = {gs_dim_r4} == {dim_omega6})!")

    # 2E. Conductor-17 Hunt across ALL same-residue pairs AND all 45 f-aligned pairs!
    deg_x4 = 15
    phi_x4 = build_phi(deg_x4, 1)
    phi8_x4 = series_pow(phi_x4, 8, deg_x4)
    phi9_x4 = series_mul(phi8_x4, phi_x4, deg_x4)
    phi10_x4 = series_mul(phi9_x4, phi_x4, deg_x4)

    # Group orb4 by m mod 4 == (-min_h) mod 4
    by_mod4 = {}
    for o4 in range(num_orb4):
        res = (-reps4[o4][1]) % 4
        by_mod4.setdefault(res, []).append(o4)

    same_res_probes = {}
    jtp17_hits = []
    for res, orbs in sorted(by_mod4.items()):
        for idx_a in range(len(orbs)):
            for idx_b in range(idx_a + 1, len(orbs)):
                oa, ob = orbs[idx_a], orbs[idx_b]  # ob has larger min_h
                m_start = -4 - reps4[oa][1]
                # Make sure we include f = -1 for ob if min_h(ob) - min_h(oa) == 4
                m0 = min(-4 - reps4[oa][1], -4 - reps4[ob][1])
                #Wait: if oa has min_h=0 (m0=-4) and ob has min_h=4 (m0=-8), at m=-8 oa has f=-2 (0)!
                # So start at m0 = -4 - reps4[ob][1] (or first nonzero of R4(ob) - R4(oa))!
                diff_r4 = [R4.get((ob, m0 + 4 * k), 0) - R4.get((oa, m0 + 4 * k), 0) for k in range((m4_max - m0) // 4 + 1)]
                nz = next((i for i, v in enumerate(diff_r4) if v != 0), None)
                diff_r4_trim = diff_r4[nz:] if nz is not None else diff_r4
                diff_l4 = [lam4.get((ob, m0 + 4 * k), 0) - lam4.get((oa, m0 + 4 * k), 0) for k in range((m4_max - m0) // 4 + 1)]
                diff_13 = [chi13.get((ob, m0 + 4 * k), 0) - chi13.get((oa, m0 + 4 * k), 0) for k in range((m4_max - m0) // 4 + 1)]
                diff_l2c2 = [lam2_chi2.get((ob, m0 + 4 * k), 0) - lam2_chi2.get((oa, m0 + 4 * k), 0) for k in range((m4_max - m0) // 4 + 1)]
                diff_l2ofc2 = [lam2_of_chi2.get((ob, m0 + 4 * k), 0) - lam2_of_chi2.get((oa, m0 + 4 * k), 0) for k in range((m4_max - m0) // 4 + 1)]

                n_t = len(diff_r4_trim)
                p8 = series_mul(diff_r4_trim, phi8_x4, n_t - 1)
                p9 = series_mul(diff_r4_trim, phi9_x4, n_t - 1)
                p10 = series_mul(diff_r4_trim, phi10_x4, n_t - 1)

                # Normalize sign if leading is +-1
                hits_9 = []
                hits_8 = []
                hits_10 = []
                if diff_r4_trim and abs(diff_r4_trim[0]) == 1:
                    sgn = diff_r4_trim[0]
                    hits_8 = match_jtp_or_sparse([sgn * v for v in p8], [17, 34])
                    hits_9 = match_jtp_or_sparse([sgn * v for v in p9], [17, 34])
                    hits_10 = match_jtp_or_sparse([sgn * v for v in p10], [17, 34])

                label = f"({ob},{oa})"
                same_res_probes[label] = {
                    "m_start": m0 + 4 * (nz if nz is not None else 0),
                    "len": n_t,
                    "diff_R4": diff_r4_trim,
                    "diff_R4_mul_phi8": p8,
                    "diff_R4_mul_phi9": p9,
                    "diff_R4_mul_phi10": p10,
                    "diff_lam4_all_zero": all(v == 0 for v in diff_l4),
                    "diff_lam4": diff_l4,
                    "diff_chi13_mul_phi9": series_mul(diff_13[nz:] if nz is not None else diff_13, phi9_x4, n_t - 1),
                    "hits_phi8": hits_8,
                    "hits_phi9": hits_9,
                    "hits_phi10": hits_10,
                }
                if hits_8 or hits_9 or hits_10:
                    jtp17_hits.append((label, hits_8, hits_9, hits_10))

    # Also check ALL 45 f-aligned differences (R4(ob, 4f - h_b) - R4(oa, 4f - h_a)) * phi^9 (and aligned by leading nonzero term!)
    cross_res_probes = {}
    r4_trim_by_o4 = {}
    for o4 in range(num_orb4):
        seq = [R4.get((o4, 4 * f - reps4[o4][1]), 0) for f in range(-1, max_f_for_rep[o4] + 1)]
        nz = next(i for i, v in enumerate(seq) if v != 0)
        r4_trim_by_o4[o4] = seq[nz:]

    for oa in range(num_orb4):
        for ob in range(oa + 1, num_orb4):
            # Leading-aligned difference
            la = min(len(r4_trim_by_o4[oa]), len(r4_trim_by_o4[ob]))
            diff_lead = [r4_trim_by_o4[ob][k] - r4_trim_by_o4[oa][k] for k in range(la)]
            nz = next((i for i, v in enumerate(diff_lead) if v != 0), None)
            if nz is not None:
                dl = diff_lead[nz:]
                p9_l = series_mul(dl, phi9_x4, len(dl) - 1)
                hits_l = match_jtp_or_sparse([v // dl[0] for v in p9_l], [17, 34]) if abs(dl[0]) == 1 else []
                if hits_l or (len(p9_l) >= 6 and sum(1 for v in p9_l if v != 0) <= 4):
                    cross_res_probes[f"({ob},{oa})_lead"] = {"diff": dl, "mul_phi9": p9_l, "hits": hits_l}

    print("\n  L = 4 Same-residue pair probes (ob - oa):")
    for lbl, info in same_res_probes.items():
        print(f"    {lbl:6s} (m0={info['m_start']:3d}, len={info['len']:2d}): R4_diff={info['diff_R4'][:7]}")
        print(f"           *phi^8={info['diff_R4_mul_phi8']}")
        print(f"           *phi^9={info['diff_R4_mul_phi9']}")
        print(f"           lam4_zero={info['diff_lam4_all_zero']}, hits_phi8={info['hits_phi8']}, hits_phi9={info['hits_phi9']}, hits_phi10={info['hits_phi10']}")

    if cross_res_probes:
        print("  Sparse/hit leading-aligned cross-residue probes:", cross_res_probes)

    # 2F. Verify 3-orbit relation on {4, 5, 9}:
    #     2*lam4(5) - lam4(4) - lam4(9) == 0,
    #     2*l2c2(5) - l2c2(4) - l2c2(9) * phi^9 == (theta_4 - phi)/x_4,
    #     2*Theta4[5] - Theta4[4] - Theta4[9] == 0,
    #     and 2*R4(5) - R4(4) - R4(9) collapse!
    ms_954 = list(range(-8, m4_max + 1, 4))
    lam4_954 = [2 * lam4[(5, m)] - lam4[(4, m)] - lam4[(9, m)] for m in ms_954]
    assert all(v == 0 for v in lam4_954), lam4_954
    l2c2_954 = [2 * lam2_chi2[(5, m)] - lam2_chi2[(4, m)] - lam2_chi2[(9, m)] for m in ms_954]
    l2c2_954_mul_phi9 = series_mul(l2c2_954, phi9_x4, len(ms_954) - 1)
    theta4_x4 = series_mul(series_pow(phi_x4, 2, deg_x4), series_inv(build_phi(deg_x4, 2), deg_x4), deg_x4)
    assert l2c2_954_mul_phi9 == [theta4_x4[i + 1] - phi_x4[i + 1] for i in range(len(ms_954))]

    comb954_raw = [2 * R4[(5, m)] - R4[(4, m)] - R4[(9, m)] for m in ms_954]
    comb954_phi8 = series_mul(comb954_raw, phi8_x4, len(ms_954) - 1)
    comb954_phi9 = series_mul(comb954_raw, phi9_x4, len(ms_954) - 1)
    comb954_phi10 = series_mul(comb954_raw, phi10_x4, len(ms_954) - 1)

    chi13_954_raw = [2 * chi13[(5, m)] - chi13[(4, m)] - chi13[(9, m)] for m in ms_954]
    chi13_954_phi9 = series_mul(chi13_954_raw, phi9_x4, len(ms_954) - 1)
    l2ofc2_954_raw = [2 * lam2_of_chi2[(5, m)] - lam2_of_chi2[(4, m)] - lam2_of_chi2[(9, m)] for m in ms_954]
    l2ofc2_954_phi9 = series_mul(l2ofc2_954_raw, phi9_x4, len(ms_954) - 1)
    mult4_954_raw = [2 * mult4.get((5, m), 0) - mult4.get((4, m), 0) - mult4.get((9, m), 0) for m in ms_954]
    mult4_954_phi9 = series_mul(mult4_954_raw, phi9_x4, len(ms_954) - 1)

    # Single-coset Theta^{(4)}_o(q) for o = 0..9 up to q^{20}
    q_deg_t4 = 20
    t_deg_t4 = 2 * q_deg_t4
    u_deg_t4 = 8 * q_deg_t4
    S4_1d = {(r, qp): [0] * (t_deg_t4 + 1) for r in range(4) for qp in (0, 1)}
    for n in range(-math.isqrt(t_deg_t4), math.isqrt(t_deg_t4) + 1):
        S4_1d[(n & 3, (n >> 2) & 1)][n * n] += 1
    S4_p = {r: [S4_1d[(r, 0)][i] + S4_1d[(r, 1)][i] for i in range(t_deg_t4 + 1)] for r in range(4)}
    S4_m = {r: [S4_1d[(r, 0)][i] - S4_1d[(r, 1)][i] for i in range(t_deg_t4 + 1)] for r in range(4)}
    H4_1d = {(r, qp): [0] * (u_deg_t4 + 1) for r in range(4) for qp in (0, 1)}
    for n in range(-math.isqrt(u_deg_t4) - 1, math.isqrt(u_deg_t4) + 2):
        val = (2 * n + 1) ** 2
        if val <= u_deg_t4:
            H4_1d[(n & 3, (n >> 2) & 1)][val] += 1
    H4_p = {r: [H4_1d[(r, 0)][i] + H4_1d[(r, 1)][i] for i in range(u_deg_t4 + 1)] for r in range(4)}
    H4_m = {r: [H4_1d[(r, 0)][i] - H4_1d[(r, 1)][i] for i in range(u_deg_t4 + 1)] for r in range(4)}

    d8_q0, d8_q1, d8s_q0, d8s_q1 = {}, {}, {}, {}
    for c0 in range(9):
        for c2 in range(9 - c0):
            c13_c = 8 - c0 - c2
            key = (c0, c13_c, c2)
            sp = series_mul(series_pow(S4_p[0], c0, t_deg_t4), series_mul(series_pow(S4_p[1], c13_c, t_deg_t4), series_pow(S4_p[2], c2, t_deg_t4), t_deg_t4), t_deg_t4)
            sm = series_mul(series_pow(S4_m[0], c0, t_deg_t4), series_mul(series_pow(S4_m[1], c13_c, t_deg_t4), series_pow(S4_m[2], c2, t_deg_t4), t_deg_t4), t_deg_t4)
            d8_q0[key] = [(sp[2 * q] + sm[2 * q]) // 2 for q in range(q_deg_t4 + 1)]
            d8_q1[key] = [(sp[2 * q] - sm[2 * q]) // 2 for q in range(q_deg_t4 + 1)]
    for c03 in range(9):
        hp = series_mul(series_pow(H4_p[0], c03, u_deg_t4), series_pow(H4_p[1], 8 - c03, u_deg_t4), u_deg_t4)
        hm = series_mul(series_pow(H4_m[0], c03, u_deg_t4), series_pow(H4_m[1], 8 - c03, u_deg_t4), u_deg_t4)
        d8s_q0[c03] = [(hp[8 * q] + hm[8 * q]) // 2 for q in range(q_deg_t4 + 1)]
        d8s_q1[c03] = [(hp[8 * q] - hm[8 * q]) // 2 for q in range(q_deg_t4 + 1)]

    UP_m8 = [[v & 7 for v in row] for row in wires.UP]
    UP_m16 = [[v & 15 for v in row] for row in wires.UP]
    th4_sum = {o: [0] * (q_deg_t4 + 1) for o in range(num_orb4)}
    for r_int in range(65536):
        r = [(r_int >> (2 * i)) & 3 for i in range(8)]
        if sum(r) & 1:
            continue
        c0, c1_c, c2_c, c3_c = r.count(0), r.count(1), r.count(2), r.count(3)
        key = (c0, c1_c + c3_c, c2_c)
        c03 = c0 + c3_c
        bd8 = [sum(r[k] * UP_m8[k][i] for k in range(8)) & 7 for i in range(8)]
        o0 = cmap4[tuple((b >> 1) & 3 for b in bd8)]
        o1 = cmap4[tuple(((bd8[i] + 4 * UP_m8[0][i]) & 7) >> 1 for i in range(8))]
        s0 = d8_q0[key] if (c3_c & 1) == 0 else d8_q1[key]
        s1 = d8_q1[key] if (c3_c & 1) == 0 else d8_q0[key]
        for q in range(q_deg_t4 + 1):
            th4_sum[o0][q] += s0[q]
            th4_sum[o1][q] += s1[q]
        bs0 = [sum((2 * r[k] + 1) * UP_m16[k][i] for k in range(8)) & 15 for i in range(8)]
        os0 = cmap4[tuple((b >> 2) & 3 for b in bs0)]
        os1 = cmap4[tuple(((bs0[i] + 8 * UP_m16[0][i]) & 15) >> 2 for i in range(8))]
        fl = (c2_c + c3_c) & 1
        ss0 = d8s_q0[c03] if fl == 0 else d8s_q1[c03]
        ss1 = d8s_q1[c03] if fl == 0 else d8s_q0[c03]
        for q in range(q_deg_t4 + 1):
            th4_sum[os0][q] += ss0[q]
            th4_sum[os1][q] += ss1[q]

    theta4_single = {o: [v // orb4_sizes_sorted[o] for v in th4_sum[o]] for o in range(num_orb4)}
    assert [2 * theta4_single[5][q] - theta4_single[4][q] - theta4_single[9][q] for q in range(q_deg_t4 + 1)] == [0] * (q_deg_t4 + 1)
    phi_q4_20 = build_phi(q_deg_t4, 4)
    phi_q8_20 = build_phi(q_deg_t4, 8)
    rhs_th5 = [0, 0, 0, 0] + series_mul(series_pow(phi_q8_20, 16, q_deg_t4 - 4), series_inv(series_pow(phi_q4_20, 8, q_deg_t4 - 4), q_deg_t4 - 4), q_deg_t4 - 4)
    assert theta4_single[5] == rhs_th5
    print("\n  Verified 3-orbit collapse on {4, 5, 9}:")
    print("    2*Theta4[5] - Theta4[4] - Theta4[9] == 0 (q^0..q^20): True")
    print("    2*lam4(5) - lam4(4) - lam4(9) == 0 (m=-8..36): True")
    print("    (2*l2c2(5) - l2c2(4) - l2c2(9)) * phi^9 == (theta_4 - phi)/x_4: True")
    print(f"    (2*R4(5) - R4(4) - R4(9)) * phi^8  = {comb954_phi8}")
    print(f"    (2*R4(5) - R4(4) - R4(9)) * phi^9  = {comb954_phi9}")
    print(f"    (2*R4(5) - R4(4) - R4(9)) * phi^10 = {comb954_phi10}")

    total_el = round(time.perf_counter() - t0, 4)
    print(f"\nTotal runtime: {total_el:.3f}s")

    # Save JSON
    out = {
        "runtime_sec": total_el,
        "part1_L3_push": {
            "m3_max": m3_max,
            "n_terms_41": n_terms_41,
            "n_terms_30": n_terms_30,
            "lam3_41_all_zero": True,
            "R3_41_mul_phi9_matches_jtp_mod11": True,
            "chi12_41_mul_phi9_matches_theta4_minus_phi_div_x": True,
            "R3_41_full": r3_41_full,
            "R3_41_mul_phi8": r3_41_mul_phi8,
            "R3_41_mul_phi9": r3_41_mul_phi9,
            "R3_30_full": r3_30_full,
            "R3_30_mul_phi9": r3_30_mul_phi9,
            "chi12_41_mul_phi9": c12_41_mul_phi9,
            "theta3_single_q0_to_q30": {str(k): v for k, v in theta3_single.items()},
            "theta3_in_M4_Gamma0_9_coeffs": {str(k): v for k, v in theta3_in_M4_Gamma0_9.items()},
            "pair_jtp_hits_l3": pair_jtp_hits_l3,
            "str3_mul_phi8": {str(k): v for k, v in str3_mul_phi8.items()},
            "str3_mul_phi9": {str(k): v for k, v in str3_mul_phi9.items()},
            "delta_omega7": str(delta_om7),
        },
        "part2_L4_WK": {
            "m4_max": m4_max,
            "omega6_weyl_dim": dim_omega6,
            "omega6_by_h": {str(k): v for k, v in by_h_omega6.items()},
            "omega6_per_orb4_weight": {str(k): v for k, v in omega6_per_weight.items()},
            "orb4_info": [
                {"orb4": o4, "min_h": reps4[o4][1], "size": orb4_sizes_sorted[o4], "parent_orb2": orb4_parent2[o4]}
                for o4 in range(num_orb4)
            ],
            "R4_by_orb_m_minus10_to_20": {
                str(o4): [R4.get((o4, m), 0) for m in range(-10, 21)]
                for o4 in range(num_orb4)
            },
            "same_res_probes": same_res_probes,
            "cross_res_sparse_or_hits": cross_res_probes,
            "jtp17_hits": jtp17_hits,
            "collapse_954": {
                "lam4_954_all_zero": True,
                "l2c2_954_mul_phi9_matches_theta4_minus_phi_div_x": True,
                "theta4_single_q0_to_q20": {str(k): v for k, v in theta4_single.items()},
                "comb954_raw": comb954_raw,
                "comb954_phi8": comb954_phi8,
                "comb954_phi9": comb954_phi9,
                "comb954_phi10": comb954_phi10,
                "chi13_954_phi9": chi13_954_phi9,
                "l2ofc2_954_phi9": l2ofc2_954_phi9,
                "mult4_954_raw": mult4_954_raw,
                "mult4_954_phi9": mult4_954_phi9,
            },
        },
    }
    with open("<local-path>", "w") as fp:
        json.dump(out, fp, indent=2)


if __name__ == "__main__":
    main()
