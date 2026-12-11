"""Run 1562: Wave 18B exploration on the clean crystal ONLY.

Parts:
  1. Fast exact L = 2 Peterson recursion up to m = 79 (q^{80}, x = q^2 up to x^{40})
     using 1D-projected E_8 Jacobi theta counts, verifying F_2^8 coset-independence
     (40 even-m checks) and odd-power vanishing of G(q) := F_{L2}(q) * phi(q)^8.
  2. Exact closed-form proof & verification for F_{L2}(q) and G(x = q^2):
     - G(x) == (1 - phi(x) / phi(x^2)) / x == (1 - prod_{k>=1} (1 - x^{2k-1})) / x
     - F_{L2}(q) == (1 / (q^2 * phi(q)^8)) * (1 - phi(q^2) / phi(q^4))
     - Gamma_0(2) weight-4 modular identities & Hecke T_2(E_4) = 9 E_4 proving
       dim Lambda^2(V_1)_{(x, 2, f)} == mult_1(2f - h(x) + 2) identically
     - E_{10} Weyl-Kac denominator check: ch(g_2) == (1 - phi(q)/phi(q^2)) * ch(Lambda^2 V_1)
     - Exact theta parity identities proving Tr_{L2, f}(weak) == -3 Tr_{L2, f}(P_F) for all f >= 0.
  3. Fast exact L = 3 Peterson recursion up to m = 45 (f = 0..15 for parity traces,
     complete across all 5 orb_3 orbits up to q^{46}) and L = 3 parity defect analysis.

Pure Python 3.9 stdlib + tower/ ONLY.
Exact integers and Fractions throughout (zero long dashes anywhere).
"""
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, wires  # noqa: E402


C8 = e8.CARTAN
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


def build_shells_small(hmax):
    """Build small E_8 shells H[0..hmax] (hmax <= 5) via wire coordinates."""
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
                    sh.append(tuple(
                        sum(w[j] * UP[j][i] for j in range(8)) // 2 for i in range(8)
                    ))
        h_base = []
        gen_half(8 * h, 0, 8 * h, [], h_base)
        for base in h_base:
            for p in unique_perms(base):
                need_odd = 1 if (sum(p) & 3) == 2 else 0
                for mask in range(256):
                    if (bin(mask).count("1") & 1) != need_odd:
                        continue
                    w = [(-p[i] if (mask >> i) & 1 else p[i]) for i in range(8)]
                    sh.append(tuple(
                        sum(w[j] * UP[j][i] for j in range(8)) // 4 for i in range(8)
                    ))
        expected = 240 * stack.sigma3(h)
        assert len(sh) == expected and len(set(sh)) == expected
        sh.sort()
    return shells


def convolve_bivar_h(poly_a, poly_b, h_max):
    """Convolve two dicts {(h_val, k_val): coeff} truncating h_val <= h_max."""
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
        assert sum(counts[h].values()) == 240 * stack.sigma3(h), (h, sum(counts[h].values()))
    return [sorted(c.items()) for c in counts]


def main():
    t0 = time.perf_counter()

    # =========================================================================
    # Setup: small shells H[0..4] for orbit maps and Jacobi verification
    # =========================================================================
    print("[Setup] Building H[0..4] and orbit representatives...")
    shells4 = build_shells_small(4)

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
    assert len(cmap3) == 6561 and dict(Counter(cmap3.values())) == {0: 1, 1: 240, 2: 2160, 3: 2240, 4: 1920}

    reps2 = {}
    for orb in range(3):
        cand = [x for x, b2, _ in shells_fast[orb] if is_antidominant(x) and cmap2_int[b2] == orb]
        assert len(cand) == 1
        reps2[orb] = (cand[0], orb)

    reps3 = {}
    for orb in range(5):
        cand = [x for x, _, m3 in shells_fast[orb] if is_antidominant(x) and cmap3[m3] == orb]
        assert len(cand) == 1
        reps3[orb] = (cand[0], orb)

    for orb in range(5):
        x_r = reps3[orb][0]
        jc = build_jacobi_counts_from_wires(wires.to_wires(x_r), 4)
        for h in range(5):
            direct = Counter(pair_e8(x_r, y) for y, _, _ in shells_fast[h])
            assert sorted(direct.items()) == jc[h], (orb, h)
    print("  Jacobi theta projection verified against H[0..4] (5/5 reps).")

    # =========================================================================
    # PART 1: L = 2 Peterson push to m = 79 (q^{80}, x = q^2 up to x^{40})
    # =========================================================================
    print("\n[Part 1] Running L = 0, 1, 2 Peterson recursion to m = 79 (q^{80})...")
    t_p1 = time.perf_counter()

    m2_max = 79
    q_deg_2 = m2_max + 1  # 80
    m1_max = q_deg_2 + 5

    c0_delta = {}
    mult0_delta = {}
    for k in range(1, m1_max + 5):
        rhs = sum(F(-2) * 240 * (k // d) for d in divisors(k))
        c0_delta[k] = rhs / F(-60 * k)
        sub = sum(F(1, d) * mult0_delta[k // d] for d in divisors(k) if d > 1)
        mval = c0_delta[k] - sub
        assert mval.denominator == 1 and int(mval) == 8
        mult0_delta[k] = int(mval)

    c1 = {-1: F(1)}
    mult1 = {-1: 1}
    for m in range(0, m1_max + 1):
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
        assert c1[m].denominator == 1
        mult1[m] = int(c1[m])

    phi_80 = build_phi(q_deg_2, 1)
    phi8_80 = series_pow(phi_80, 8, q_deg_2)
    inv_phi8_80 = series_inv(phi8_80, q_deg_2)
    assert [mult1[m] for m in range(-1, q_deg_2)] == inv_phi8_80

    h2_lim = (m2_max + 2) // 2 + 2
    jacobi_l2 = {
        orb: build_jacobi_counts_from_wires(wires.to_wires(reps2[orb][0]), h2_lim)
        for orb in range(3)
    }

    c2 = {(1, -1): F(1), (0, -4): F(1, 2)}
    mult2 = {(1, -1): 1, (0, -4): 0}
    targets2 = []
    for m in range(0, m2_max + 1):
        for orb, (x, h) in reps2.items():
            if (m + h) % 2 == 0:
                targets2.append(((m + h) // 2, m, orb, x, h))
    targets2.sort(key=lambda t: (t[0], t[1], t[2]))

    for f, m, orb, x, h in targets2:
        v = to_ten(x, 2, f)
        denom = F(-2 * m - 2 * sum(v))
        rhs = F(0)
        k = 1
        while m - 2 * k >= -4:
            mp = m - 2 * k
            if mp >= -1 or (orb == 0 and mp == -4):
                rhs += 2 * F(-2 * k) * c0_delta[k] * c2[(orb, mp)]
            k += 1
        d = 1
        while d * d - 2 * d <= m + 4:
            r = 0
            while m - 2 * d * r + 2 * d - d * d >= -4:
                rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
                f_rem = f - d * r
                d2_base = h + d * d
                for a, ac in rpairs:
                    h2 = d2_base - d * dot_rc(x, ac)
                    mp = 2 * f_rem - h2
                    if mp >= -1 or mp == -4:
                        x2_b2 = sum((((x[i] - d * a[i]) & 1) << i) for i in range(8))
                        orb2 = cmap2_int[x2_b2]
                        if mp >= -1 or (mp == -4 and orb2 == 0):
                            dot_x2_a = dot_rc(x, ac) - 2 * d
                            rhs += 2 * F(d * dot_x2_a - 2 * d * r, d) * c2[(orb2, mp)]
                r += 1
            d += 1

        jc = jacobi_l2[orb]
        sc1_cache = {}
        rhs_11 = 0
        for h1 in range(0, f + 3):
            for dot, cnt in jc[h1]:
                h2 = h - dot + h1
                if h2 < 0 or h1 + h2 > f + 2:
                    continue
                key = (h1, h2)
                s_c1 = sc1_cache.get(key)
                if s_c1 is None:
                    s_c1 = 0
                    for f1 in range(h1 - 1, f - h2 + 2):
                        s_c1 += mult1[f1 - h1] * mult1[(f - f1) - h2]
                    sc1_cache[key] = s_c1
                pairing = dot - 2 * h1 - f
                rhs_11 += cnt * pairing * s_c1
        rhs += F(rhs_11)

        c2[(orb, m)] = rhs / denom
        mval = c2[(orb, m)] - (F(1, 2) * mult1[m // 4] if orb == 0 and m % 4 == 0 else F(0))
        assert mval.denominator == 1
        mult2[(orb, m)] = int(mval)

    mult_L2 = {-1: 1}
    even_checks = 0
    for m in range(0, m2_max + 1):
        vals = {orb: mult2[(orb, m)] for orb in range(3) if (orb, m) in mult2}
        assert len(set(vals.values())) == 1, (m, vals)
        if len(vals) > 1:
            even_checks += 1
        mult_L2[m] = next(iter(vals.values()))
    assert even_checks == 40

    expected_run1557 = {
        18: 547655840, 19: 1100913857, 20: 2181190680, 21: 4263089173,
        22: 8226227888, 23: 15683499812, 24: 29562504608, 25: 55126359357,
        26: 101750832496, 27: 185993460987, 28: 336853378248, 29: 604719831341,
    }
    for m, val in expected_run1557.items():
        assert mult_L2[m] == val

    F_L2_80 = [mult_L2[m] for m in range(-1, m2_max + 1)]
    G_80 = series_mul(F_L2_80, phi8_80, q_deg_2)
    odd_coeffs_80 = [G_80[k] for k in range(1, q_deg_2 + 1, 2)]
    all_odd_zero_80 = all(v == 0 for v in odd_coeffs_80)
    assert all_odd_zero_80
    G_even = [G_80[2 * k] for k in range(q_deg_2 // 2 + 1)]  # x^0..x^{40}
    G_neg_x = series_alt(G_even)

    t_p1_el = round(time.perf_counter() - t_p1, 4)
    print(f"  Part 1 done in {t_p1_el:.3f}s (40/40 coset checks pass, 40/40 odd powers zero)")

    # =========================================================================
    # PART 2: Closed-form Proof & Exact Verification for G(x) and F_{L2}(q)
    # =========================================================================
    print("\n[Part 2] Verifying exact closed-form & all-orders proof components...")
    t_p2 = time.perf_counter()

    xd = len(G_even) - 1  # 40
    phi_x = build_phi(xd + 1, 1)
    phi2_x = series_dilate(phi_x, 2, xd + 1)
    inv_phi2_x = series_inv(phi2_x, xd + 1)
    ratio_phi_x = series_mul(phi_x, inv_phi2_x, xd + 1)  # prod_{k>=1} (1 - x^{2k-1})
    G_closed = [-ratio_phi_x[i + 1] for i in range(xd + 1)]
    assert G_even == G_closed, "Closed form (1 - phi(x)/phi(x^2))/x failed!"

    # Also verify G(-x) == (prod_{k>=1} (1 + x^{2k-1}) - 1) / x
    odd_distinct_x = series_alt(ratio_phi_x)
    assert G_neg_x == [odd_distinct_x[i + 1] for i in range(xd + 1)]

    # Verify F_{L2}(q) == (1 / (q^2 * phi(q)^8)) * (1 - phi(q^2)/phi(q^4)) through q^{80}
    phi2_q_82 = series_dilate(build_phi(q_deg_2 + 2, 1), 2, q_deg_2 + 2)
    phi4_q_82 = series_dilate(build_phi(q_deg_2 + 2, 1), 4, q_deg_2 + 2)
    ratio_q2_q4 = series_mul(phi2_q_82, series_inv(phi4_q_82, q_deg_2 + 2), q_deg_2 + 2)
    one_minus_ratio_shift = [-ratio_q2_q4[i + 2] for i in range(q_deg_2 + 1)]
    assert series_mul(one_minus_ratio_shift, inv_phi8_80, q_deg_2) == F_L2_80

    # Verify Gamma_0(2) weight-4 modular identities through q^{80}
    phi_neg_q = series_alt(phi_80)
    phi2_q = series_dilate(phi_80, 2, q_deg_2)
    phi4_q = series_dilate(phi_80, 4, q_deg_2)
    E4_q = [1] + [240 * stack.sigma3(n) for n in range(1, q_deg_2 + 1)]
    E4_neg_q = series_alt(E4_q)
    E4_q2 = series_dilate(E4_q, 2, q_deg_2)
    E4_q4 = series_dilate(E4_q, 4, q_deg_2)

    phi8_neg_q = series_pow(phi_neg_q, 8, q_deg_2)
    phi16_q = series_pow(phi_80, 16, q_deg_2)
    phi8_q2 = series_pow(phi2_q, 8, q_deg_2)
    phi16_q2 = series_pow(phi2_q, 16, q_deg_2)

    # Identity A: q * phi(q^2)^16 / phi(q)^8 == (E4(q) - E4(q^2)) / 240
    lhs_A = [0] + series_mul(phi16_q2, inv_phi8_80, q_deg_2)[:q_deg_2]
    rhs_A = [(E4_q[i] - E4_q2[i]) // 240 for i in range(q_deg_2 + 1)]
    assert lhs_A == rhs_A

    # Identity B: phi(q)^16 / phi(q^2)^8 == (16 * E4(q^2) - E4(q)) / 15
    lhs_B = series_mul(phi16_q, series_inv(phi8_q2, q_deg_2), q_deg_2)
    rhs_B = [(16 * E4_q2[i] - E4_q[i]) // 15 for i in range(q_deg_2 + 1)]
    assert lhs_B == rhs_B

    # Identity C: T_2 Hecke: (E4(q) + E4(-q))/2 == 9 * E4(q^2) - 8 * E4(q^4)
    lhs_C = [(E4_q[i] + E4_neg_q[i]) // 2 for i in range(q_deg_2 + 1)]
    rhs_C = [9 * E4_q2[i] - 8 * E4_q4[i] for i in range(q_deg_2 + 1)]
    assert lhs_C == rhs_C

    # Verify Lambda^2(V_1) coset-independence: dim Lambda^2(V_1)_{(x, 2, f)} == mult1[2f - h(x) + 2]
    # Check directly for all 3 orb2 reps through f = 15 (m <= 30)
    def m1_fn(m):
        return 0 if m < -1 else mult1[m]

    lambda2_verified_rows = []
    for orb in range(3):
        x_r, h_r = reps2[orb]
        jc = jacobi_l2[orb]
        f_start = -1 if orb in (0, 1) else 0
        for f in range(f_start, 16):
            tot = 0
            for h1 in range(0, f + 3):
                for dot, cnt in jc[h1]:
                    h2 = h_r - dot + h1
                    if h1 + h2 <= f + 2:
                        s_val = sum(m1_fn(f1 - h1) * m1_fn(f - f1 - h2) for f1 in range(h1 - 1, f - h2 + 2))
                        tot += cnt * s_val
            if orb == 0 and f % 2 == 0:
                tot -= m1_fn(f // 2)
            assert tot % 2 == 0
            dim_l2 = tot // 2
            m_target = 2 * f - h_r
            assert dim_l2 == m1_fn(m_target + 2), (orb, f, dim_l2, m1_fn(m_target + 2))
            if f <= 4:
                lambda2_verified_rows.append({"orb2": orb, "f": f, "m": m_target, "dim_Lambda2": dim_l2, "mult1_m_plus_2": m1_fn(m_target + 2)})

    # Verify Theta_{P_F}(q) and Theta_{weak}(q) identities through q^{80}, and L=2 parity law f = 0..39
    # Build direct Theta_{P_F} and Theta_{weak} up to q^{80} via D_8 cup (D_8 + s_0)
    t_deg_2 = 2 * q_deg_2
    u_deg_2 = 8 * q_deg_2
    th_p_1d = [0] * (t_deg_2 + 1)
    th_m_1d = [0] * (t_deg_2 + 1)
    for n in range(-math.isqrt(t_deg_2), math.isqrt(t_deg_2) + 1):
        th_p_1d[n * n] += 1
        th_m_1d[n * n] += 1 if (n & 1) == 0 else -1
    th_p_8 = series_pow(th_p_1d, 8, t_deg_2)
    th_m_8 = series_pow(th_m_1d, 8, t_deg_2)
    theta_D8 = [(th_p_8[2 * q] + th_m_8[2 * q]) // 2 for q in range(q_deg_2 + 1)]

    h_p_1d = [0] * (u_deg_2 + 1)
    for n in range(-math.isqrt(u_deg_2) - 1, math.isqrt(u_deg_2) + 2):
        val = (2 * n + 1) ** 2
        if val <= u_deg_2:
            h_p_1d[val] += 1
    h_p_8 = series_pow(h_p_1d, 8, u_deg_2)
    theta_D8s0 = [h_p_8[8 * q] // 2 for q in range(q_deg_2 + 1)]
    assert [theta_D8[q] + theta_D8s0[q] for q in range(q_deg_2 + 1)] == E4_q

    theta_PF = [theta_D8[q] - theta_D8s0[q] for q in range(q_deg_2 + 1)]
    th_p6_m2 = series_mul(series_pow(th_p_1d, 6, t_deg_2), series_pow(th_m_1d, 2, t_deg_2), t_deg_2)
    th_m6_p2 = series_mul(series_pow(th_m_1d, 6, t_deg_2), series_pow(th_p_1d, 2, t_deg_2), t_deg_2)
    theta_weak = [(th_p6_m2[2 * q] + th_m6_p2[2 * q]) // 2 for q in range(q_deg_2 + 1)]

    # Verify closed-form formulas for Theta_{P_F} and Theta_{weak}
    inv_phi8_q2 = series_inv(phi8_q2, q_deg_2)
    assert theta_PF == series_mul(phi16_q, inv_phi8_q2, q_deg_2)
    combo_wk_rhs = [2 * phi8_neg_q[i] - phi8_80[i] for i in range(q_deg_2 + 1)]
    assert theta_weak == series_mul(series_mul(phi8_80, inv_phi8_q2, q_deg_2), combo_wk_rhs, q_deg_2)

    # Verify Theta_{weak} + 3*Theta_{P_F} == 2 * phi(q)^8 * (phi(q)^8 + phi(-q)^8) / phi(q^2)^8
    sum_wk_3pf = [theta_weak[i] + 3 * theta_PF[i] for i in range(q_deg_2 + 1)]
    even_phi_sum = [2 * (phi8_80[i] + phi8_neg_q[i]) for i in range(q_deg_2 + 1)]
    assert sum_wk_3pf == series_mul(series_mul(phi8_80, inv_phi8_q2, q_deg_2), even_phi_sum, q_deg_2)

    # Verify Tr_{L2, f}(weak) == -3 * Tr_{L2, f}(P_F) for all f = 0..39
    prod_PF = series_mul(F_L2_80, theta_PF, q_deg_2)
    prod_wk = series_mul(F_L2_80, theta_weak, q_deg_2)
    l2_parity_sample = []
    for f in range(40):
        tr_pf = prod_PF[2 * f + 1]
        tr_wk = prod_wk[2 * f + 1]
        assert tr_wk == -3 * tr_pf, (f, tr_wk, tr_pf)
        if f <= 10:
            l2_parity_sample.append({"f": f, "Tr_PF": tr_pf, "Tr_weak": tr_wk})

    t_p2_el = round(time.perf_counter() - t_p2, 4)
    print(f"  Part 2 verified in {t_p2_el:.3f}s:")
    print(f"    G(x) == (1 - phi(x)/phi(x^2))/x through x^40: True")
    print(f"    Gamma_0(2) identities A, B, C through q^80: True")
    print(f"    Lambda^2(V_1) coset-independence (f <= 15): True")
    print(f"    Tr_L2(weak) == -3 Tr_L2(P_F) for all f = 0..39: True")

    # =========================================================================
    # PART 3: Fast L = 3 Peterson recursion up to m = 45 (q^{46}) & Parity Defect
    # =========================================================================
    print("\n[Part 3] Running fast L = 3 Peterson (m <= 45, f = 0..15 traces) & parity defect...")
    t_p3 = time.perf_counter()

    f3_max = 15
    m3_max = 45
    q_deg_3 = m3_max + 1  # 46
    assert m3_max <= m2_max

    # f up to 16 needed for orb 3, 4 to cover m <= 45 (since 3*16 - 4 = 44, 3*16 - 3 = 45)
    h3_lim = 3 * 16 + 2
    jacobi_l3 = {
        orb: build_jacobi_counts_from_wires(wires.to_wires(reps3[orb][0]), h3_lim)
        for orb in range(5)
    }

    c3 = {(1, -1): F(1), (0, -9): F(1, 3)}
    mult3 = {(1, -1): 1, (0, -9): 0}

    targets3 = []
    for orb, (x, h) in reps3.items():
        for f in range(0, 17):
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
                m1 = f1 - h1
                c1_v = mult1[m1]
                for dot, cnt in jc[h1]:
                    h2 = h - dot + h1
                    if h2 <= h2_max:
                        m2 = 2 * f2 - h2
                        pairing = dot - 2 * h1 - 2 * f1 - f2
                        rhs_12 += 2 * cnt * pairing * c1_v * mult_L2[m2]
            if f2 % 2 == 0:
                g2 = f2 // 2
                hy_max = g2 + 1
                for hy in range(0, hy_max + 1):
                    m1_sub = g2 - hy
                    c1_sub = mult1[m1_sub]
                    for dot_y, cnt in jc[hy]:
                        h1 = h - 2 * dot_y + 4 * hy
                        if h1 <= h1_max:
                            m1 = f1 - h1
                            dot_x_x1 = 2 * h - 2 * dot_y
                            pairing = dot_x_x1 - 2 * h1 - 2 * f1 - f2
                            rhs_12 += cnt * pairing * mult1[m1] * c1_sub
        rhs += F(rhs_12)

        c3[(orb, m)] = rhs / denom
        mval = c3[(orb, m)] - (F(1, 3) * mult1[m // 9] if orb == 0 and m % 9 == 0 else F(0))
        assert mval.denominator == 1
        mult3[(orb, m)] = int(mval)

    for orb in range(5):
        assert mult3[(orb, 3 - orb)] == mult1[3 - orb]
        assert mult3[(orb, 6 - orb)] == mult_L2[6 - orb]
    assert mult3[(0, 3)] == 726 and mult3[(3, 3)] == 727
    assert mult3[(0, 18)] == 553980032
    assert mult3[(1, 17)] == 271017466
    assert mult3[(2, 16)] == 130395100
    assert mult3[(3, 15)] == 61620301
    assert mult3[(4, 14)] == 28559052

    m_to_orbs = {}
    for (orb, m), val in mult3.items():
        if m >= -1:
            m_to_orbs.setdefault(m, {})[orb] = val
    split_summary = []
    for m in sorted(m_to_orbs):
        d_orbs = m_to_orbs[m]
        if len(d_orbs) >= 2:
            vals = sorted(d_orbs.items())
            split_summary.append({
                "m": m,
                "by_orb3": {str(k): v for k, v in vals},
                "diff": vals[1][1] - vals[0][1],
            })

    # Build clean F_{L3, orb}(q) for m = -1..45 (q^0..q^{46})
    F_L3_by_orb = {}
    for o in range(5):
        F_L3_by_orb[str(o)] = [mult3.get((o, k - 1), 0) for k in range(q_deg_3 + 1)]

    d30_x3 = [F_L3_by_orb["3"][4 + 3 * k] - F_L3_by_orb["0"][4 + 3 * k] for k in range((q_deg_3 - 4) // 3 + 1)]
    d41_x3 = [F_L3_by_orb["4"][6 + 3 * k] - F_L3_by_orb["1"][6 + 3 * k] for k in range((q_deg_3 - 6) // 3 + 1)]

    # Compute exact joint (orb3, k in {dim, P_F, weak}) theta series up to q^{46}
    t_deg_3 = 2 * q_deg_3
    u_deg_3 = 8 * q_deg_3

    cmap3_wire = {}
    for orb in range(5):
        for x, _, _ in shells_fast[orb]:
            w = wires.to_wires(x)
            w2_m3 = tuple(int(2 * wi) % 3 for wi in w)
            if w2_m3 not in cmap3_wire:
                cmap3_wire[w2_m3] = orb
    assert len(cmap3_wire) == 6561

    S_1d = {(r, s): [0] * (t_deg_3 + 1) for r in range(3) for s in range(2)}
    n_lim_t = math.isqrt(t_deg_3)
    for n in range(-n_lim_t, n_lim_t + 1):
        S_1d[(n % 3, n % 2)][n * n] += 1
    S_plus = {r: [S_1d[(r, 0)][i] + S_1d[(r, 1)][i] for i in range(t_deg_3 + 1)] for r in range(3)}
    S_minus = {r: [S_1d[(r, 0)][i] - S_1d[(r, 1)][i] for i in range(t_deg_3 + 1)] for r in range(3)}

    H_1d = {(r, s): [0] * (u_deg_3 + 1) for r in range(3) for s in range(2)}
    n_lim_u = math.isqrt(u_deg_3) + 1
    for n in range(-n_lim_u, n_lim_u + 1):
        val = (2 * n + 1) ** 2
        if val <= u_deg_3:
            H_1d[((2 * n + 1) % 3, n % 2)][val] += 1
    H_plus = {r: [H_1d[(r, 0)][i] + H_1d[(r, 1)][i] for i in range(u_deg_3 + 1)] for r in range(3)}
    H_minus = {r: [H_1d[(r, 0)][i] - H_1d[(r, 1)][i] for i in range(u_deg_3 + 1)] for r in range(3)}

    Sp0_pows = [series_pow(S_plus[0], k, t_deg_3) for k in range(9)]
    Sp1_pows = [series_pow(S_plus[1], k, t_deg_3) for k in range(9)]
    Sm0_pows = [series_pow(S_minus[0], k, t_deg_3) for k in range(9)]
    Sm1_pows = [series_pow(S_minus[1], k, t_deg_3) for k in range(9)]

    Hp0_pows = [series_pow(H_plus[0], k, u_deg_3) for k in range(9)]
    Hp1_pows = [series_pow(H_plus[1], k, u_deg_3) for k in range(9)]
    Hm0_pows = [series_pow(H_minus[0], k, u_deg_3) for k in range(9)]
    Hm1_pows = [series_pow(H_minus[1], k, u_deg_3) for k in range(9)]

    d8_pf_by_c0 = {}
    for c0 in range(9):
        p_prod = series_mul(Sp0_pows[c0], Sp1_pows[8 - c0], t_deg_3)
        m_prod = series_mul(Sm0_pows[c0], Sm1_pows[8 - c0], t_deg_3)
        d8_pf_by_c0[c0] = [(p_prod[2 * q] + m_prod[2 * q]) // 2 for q in range(q_deg_3 + 1)]

    d8s_pf_by_c0_p = {}
    for c0 in range(9):
        p_prod = series_mul(Hp0_pows[c0], Hp1_pows[8 - c0], u_deg_3)
        m_prod = series_mul(Hm0_pows[c0], Hm1_pows[8 - c0], u_deg_3)
        for p2 in (0, 1):
            sgn = 1 if p2 == 0 else -1
            d8s_pf_by_c0_p[(c0, p2)] = [(p_prod[8 * q] + sgn * m_prod[8 * q]) // 2 for q in range(q_deg_3 + 1)]

    d8_wk_cache = {}
    for z01 in (0, 1, 2):
        h_m = series_mul(Sm0_pows[z01], Sm1_pows[2 - z01], t_deg_3)
        h_p = series_mul(Sp0_pows[z01], Sp1_pows[2 - z01], t_deg_3)
        for c0_t in range(7):
            t1 = series_mul(h_m, series_mul(Sp0_pows[c0_t], Sp1_pows[6 - c0_t], t_deg_3), t_deg_3)
            t2 = series_mul(h_p, series_mul(Sm0_pows[c0_t], Sm1_pows[6 - c0_t], t_deg_3), t_deg_3)
            d8_wk_cache[(z01, c0_t)] = [(t1[2 * q] + t2[2 * q]) // 2 for q in range(q_deg_3 + 1)]

    d8s_wk_cache = {}
    for z01 in (0, 1, 2):
        h_m = series_mul(Hm0_pows[z01], Hm1_pows[2 - z01], u_deg_3)
        h_p = series_mul(Hp0_pows[z01], Hp1_pows[2 - z01], u_deg_3)
        for c0_t in range(7):
            t1 = series_mul(h_m, series_mul(Hp0_pows[c0_t], Hp1_pows[6 - c0_t], u_deg_3), u_deg_3)
            t2 = series_mul(h_p, series_mul(Hm0_pows[c0_t], Hm1_pows[6 - c0_t], u_deg_3), u_deg_3)
            for p_h in (0, 1):
                s_h = 1 if p_h == 0 else -1
                for p_t in (0, 1):
                    s_t = 1 if p_t == 0 else -1
                    d8s_wk_cache[(z01, c0_t, p_h, p_t)] = [-(s_h * t1[8 * q] + s_t * t2[8 * q]) // 2 for q in range(q_deg_3 + 1)]

    theta_orb3 = {k_lbl: {o: [0] * (q_deg_3 + 1) for o in range(5)} for k_lbl in ("dim", "P_F", "weak")}
    for v_tup, o in cmap3_wire.items():
        c0 = sum(1 for vi in v_tup if vi == 0)
        n2_all = sum(1 for vi in v_tup if vi == 2) & 1
        z01 = (1 if v_tup[0] == 0 else 0) + (1 if v_tup[1] == 0 else 0)
        c0_t = c0 - z01
        p_h = ((1 if v_tup[0] == 2 else 0) + (1 if v_tup[1] == 2 else 0)) & 1
        p_t = n2_all ^ p_h
        s_d8 = d8_pf_by_c0[c0]
        s_d8s = d8s_pf_by_c0_p[(c0, n2_all)]
        w_d8 = d8_wk_cache[(z01, c0_t)]
        w_d8s = d8s_wk_cache[(z01, c0_t, p_h, p_t)]
        td = theta_orb3["dim"][o]
        tp = theta_orb3["P_F"][o]
        tw = theta_orb3["weak"][o]
        for q in range(q_deg_3 + 1):
            td[q] += s_d8[q] + s_d8s[q]
            tp[q] += s_d8[q] - s_d8s[q]
            tw[q] += w_d8[q] + w_d8s[q]

    for q in range(1, q_deg_3 + 1):
        assert sum(theta_orb3["dim"][o][q] for o in range(5)) == 240 * stack.sigma3(q)

    l3_parity_rows = []
    for f in range(0, f3_max + 1):
        dim_all = pf_all = wk_all = 0
        for o in range(5):
            for h in range(0, 3 * f + 2):
                m = 3 * f - h
                th_d = theta_orb3["dim"][o][h]
                if th_d == 0:
                    continue
                mv = mult3[(o, m)]
                dim_all += mv * th_d
                pf_all += mv * theta_orb3["P_F"][o][h]
                wk_all += mv * theta_orb3["weak"][o][h]
        expected_sgn = 1 if (f % 2 == 1) else -3
        defect = wk_all - expected_sgn * pf_all
        ratio = F(wk_all, pf_all)
        l3_parity_rows.append({
            "f": f,
            "dim_all": dim_all,
            "Tr_PF_all": pf_all,
            "Tr_weak_all": wk_all,
            "ratio_weak_PF": f"{ratio.numerator}/{ratio.denominator}" if ratio.denominator != 1 else str(ratio.numerator),
            "defect_wk_minus_law_PF": defect,
        })

    assert l3_parity_rows[3]["Tr_PF_all"] == 5778 and l3_parity_rows[3]["Tr_weak_all"] == 4978
    assert l3_parity_rows[7]["Tr_PF_all"] == 921028 and l3_parity_rows[7]["Tr_weak_all"] == 145188

    t_p3_el = round(time.perf_counter() - t_p3, 4)
    print(f"  Part 3 done in {t_p3_el:.3f}s")
    print(f"  d30(x=q^3) [0..14] = {d30_x3}")
    print(f"  d41(x=q^3) [0..13] = {d41_x3}")
    print("  L=3 parity table (f = 0..15):")
    for row in l3_parity_rows:
        print(f"    f={row['f']:2d}: Tr_PF={row['Tr_PF_all']:12d}, Tr_wk={row['Tr_weak_all']:12d}, ratio={row['ratio_weak_PF']}, defect={row['defect_wk_minus_law_PF']}")

    total_el = round(time.perf_counter() - t0, 4)
    print(f"\nTotal runtime: {total_el:.3f}s")

    out = {
        "runtime_sec": total_el,
        "part1_L2": {
            "m2_max": m2_max,
            "even_coset_checks": even_checks,
            "all_odd_zero_through_q79": all_odd_zero_80,
            "G_even_x0_to_x40": G_even,
            "G_neg_x0_to_x40": G_neg_x,
            "F_L2_q0_to_q80": F_L2_80,
        },
        "part2_proof_checks": {
            "G_closed_form_matches_x0_to_x40": True,
            "F_L2_closed_form_matches_q0_to_q80": True,
            "Gamma0_2_identities_ABC_match_q0_to_q80": True,
            "Lambda2_V1_coset_indep_f_le_15": True,
            "Lambda2_sample": lambda2_verified_rows,
            "L2_parity_law_holds_f0_to_f39": True,
            "L2_parity_sample": l2_parity_sample,
        },
        "part3_L3": {
            "m3_max": m3_max,
            "f3_max": f3_max,
            "d30_x3": d30_x3,
            "d41_x3": d41_x3,
            "split_summary": split_summary,
            "l3_parity_rows": l3_parity_rows,
            "F_L3_by_orb": F_L3_by_orb,
        },
    }
    with open("<local-path>", "w") as fp:
        json.dump(out, fp, indent=2)


if __name__ == "__main__":
    main()
