"""Run 1557: Wave 16D exploration on the clean crystal ONLY.

Parts:
  1. Level L = 2 F_{L2}(q) * phi(q)^8 exact push to q^{30} (m = -1..29, f <= 15),
     F_2^8 coset-independence verification, odd-power vanishing check, and
     closed-form modular identification of G(q) := F_{L2}(q) * phi(q)^8.
  2. Level L = 3 (f = 0..7) P_F vs weak modular parity test across all 5
     W(E_8) orbits of Q(E_8) / 3 Q(E_8), direct F_2^8 coset-independence check,
     exact orb_3 splitting onset, and joint (orb_3, k) theta series via D_8 cup (D_8 + s_0).
  3. E_{11} (det = -2) K_{11}^+ (y >= 0) vs 10D signed O^+(L_{E_{11}}) Siegel-Vinberg
     saturation test for m = 13, 14, 15, 16 (M^2 = 26..32), including div_v = 2 at m = 15
     and exact 2D genus class numbers h_{2D}.

Pure Python 3.9 stdlib + tower/ + clean-crystal sims helpers ONLY.
Exact integers and Fractions throughout (float only for clearly labelled approx summaries).
"""
import json
import math
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, wires  # noqa: E402
from sims.run1525.run import (  # noqa: E402
    cartan_N,
    invert_matrix_exact,
    sigma_k,
    stabilizer_info_N,
)
from sims.run1537.run import enumerate_K10_orbits_fast  # noqa: E402
from sims.run1540.run import (  # noqa: E402
    lattice_isometries_2d,
    prime_factorization,
)
from sims.run1544.run import (  # noqa: E402
    are_10d_isometric,
    enumerate_E11_positive_cone,
    exact_fund_disc,
    jordan_at_2,
    jordan_odd_p_clean,
    kronecker_symbol,
    L5_over_pi5_sqrt_f,
)
from sims.run1551.run import (  # noqa: E402
    B1_chi,
    analyze_EN_Lv_fast,
    are_10d_Op_equivalent,
    glue_choices_div1,
    siegel_mass_10d_div2,
)


C8 = e8.CARTAN
ROOTS = e8.ROOTS
ROOTSET = e8.ROOTSET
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


def half_sq(v):
    p = pair_e8(v, v)
    assert p % 2 == 0
    return p // 2


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def to_ten(x, L, f):
    fl = f + L
    return tuple(x[i] + fl * stack.DELTA[i] for i in range(8)) + (fl, L)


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


def build_shells_fast(hmax):
    """Build exact E_8 shells H[0..hmax] via wire coordinates D_8 cup (D_8 + s_0)."""
    UP = wires.UP
    shells = [[] for _ in range(hmax + 1)]
    shells[0].append((0,) * 8)

    def gen_d8_tuples(target, idx, max_val, cur, out):
        if idx == 8:
            if target == 0:
                out.append(tuple(cur))
            return
        if target > (8 - idx) * max_val * max_val:
            return
        hi = min(max_val, math.isqrt(target))
        for v in range(hi, -1, -1):
            cur.append(v)
            gen_d8_tuples(target - v * v, idx + 1, v, cur, out)
            cur.pop()

    def gen_half_tuples(target, idx, max_val, cur, out):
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
            gen_half_tuples(target - v * v, idx + 1, v, cur, out)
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
        gen_d8_tuples(2 * h, 0, 2 * h, [], d8_base)
        for base in d8_base:
            if sum(base) & 1:
                continue
            for p in unique_perms(base):
                nz = [i for i, v in enumerate(p) if v != 0]
                k = len(nz)
                for mask in range(1 << k):
                    w = list(p)
                    for b_i, idx in enumerate(nz):
                        if (mask >> b_i) & 1:
                            w[idx] = -w[idx]
                    sh.append(tuple(
                        (w[0] * UP[0][i] + w[1] * UP[1][i] + w[2] * UP[2][i] + w[3] * UP[3][i]
                         + w[4] * UP[4][i] + w[5] * UP[5][i] + w[6] * UP[6][i] + w[7] * UP[7][i]) // 2
                        for i in range(8)
                    ))
        h_base = []
        gen_half_tuples(8 * h, 0, 8 * h, [], h_base)
        for base in h_base:
            for p in unique_perms(base):
                need_odd = 1 if (sum(p) & 3) == 2 else 0
                for mask in range(256):
                    if (bin(mask).count("1") & 1) != need_odd:
                        continue
                    w = [(-p[i] if (mask >> i) & 1 else p[i]) for i in range(8)]
                    sh.append(tuple(
                        (w[0] * UP[0][i] + w[1] * UP[1][i] + w[2] * UP[2][i] + w[3] * UP[3][i]
                         + w[4] * UP[4][i] + w[5] * UP[5][i] + w[6] * UP[6][i] + w[7] * UP[7][i]) // 4
                        for i in range(8)
                    ))
        expected = 240 * stack.sigma3(h)
        assert len(sh) == expected and len(set(sh)) == expected, (h, len(sh), expected)
        sh.sort()
    return shells


def is_antidominant(x):
    return all(pair_e8(x, e8.node(i)) <= 0 for i in range(8))


def glue_choices_div2_sqfree(mw):
    """Valid glue vectors in D(L_v) = Z/mZ for odd squarefree mw == 3 (mod 4)."""
    assert mw % 4 == 3
    return [k for k in range(1, mw) if math.gcd(k, mw) == 1 and (k * k - 1) % mw == 0]


def are_2d_2adically_eq_diag(mw, G):
    """Exact Z_2-equivalence test between G0 = diag(2, 2*mw) and G = [[2a, b], [b, 2c]] of det 4*mw."""
    v2_det = 2
    t = mw
    while t % 2 == 0:
        v2_det += 1
        t //= 2
    mod_half = 1 << (v2_det + 2)
    a2, b, c2 = G[0][0], G[0][1], G[1][1]
    a, c = a2 // 2, c2 // 2
    assert b % 2 == 0
    b_half = (b // 2) % mod_half
    sq_map = {}
    for x in range(mod_half):
        sq_map.setdefault((x * x) % mod_half, []).append(x)
    v1s = [(x, y) for y in range(mod_half) for x in sq_map.get((a - mw * y * y) % mod_half, ())]
    v2s = [(x, y) for y in range(mod_half) for x in sq_map.get((c - mw * y * y) % mod_half, ())]
    for x1, y1 in v1s:
        for x2, y2 in v2s:
            if ((x1 * y2 - x2 * y1) & 1) == 1 and (x1 * x2 + mw * y1 * y2) % mod_half == b_half:
                return True
    return False


def exact_genus_2d_mass_fixed(mw):
    """Exact Siegel mass of the 2D even positive-definite genus of diag(2, 2*mw) using exact Z_2 equivalence."""
    G0 = [[2, 0], [0, 2 * mw]]
    odds = [p for p, _ in prime_factorization(mw) if p != 2]
    jp_0 = {p: jordan_odd_p_clean(G0, p) for p in odds}
    det_target = 4 * mw
    mass = F(0)
    forms = []
    amax = math.isqrt((4 * mw) // 3) + 1
    for a in range(1, amax + 1):
        for b in range(0, a + 1):
            num = det_target + b * b
            if num % (4 * a) != 0:
                continue
            c = num // (4 * a)
            if c < a:
                continue
            G = [[2 * a, b], [b, 2 * c]]
            if all(jordan_odd_p_clean(G, p) == jp_0[p] for p in odds) and are_2d_2adically_eq_diag(mw, G):
                aut = len(lattice_isometries_2d(G, G))
                forms.append({"G": G, "aut": aut})
                mass += F(1, aut)
    return mass, forms


def siegel_mass_10d_div1_fixed(mw, C_9, prod4_inv):
    """Exact 10D Siegel-Minkowski mass of genus(E_8 (+) diag(2, 2*mw)) using exact 2D genus mass."""
    G2d = [[2, 0], [0, 2 * mw]]
    mass_2d, forms_2d = exact_genus_2d_mass_fixed(mw)
    det2d = 4 * mw
    D0_2, _ = exact_fund_disc(-det2d)
    f2 = -D0_2
    b1_2 = B1_chi(D0_2)
    base_rat2 = 2 * abs(b1_2)
    sq_acc2 = F(1, f2)
    odd_corr2 = F(1)
    for p, _ in prime_factorization(det2d):
        if p == 2:
            continue
        jp = jordan_odd_p_clean(G2d, p)
        exps = sorted(jp.keys())
        prod_M = F(1) / (F(2) ** len(exps))
        cross_exp = sum(
            (exps[j] - exps[i]) * jp[exps[i]]["rank"] * jp[exps[j]]["rank"]
            for i in range(len(exps))
            for j in range(i + 1, len(exps))
        )
        if cross_exp % 2 == 1:
            sq_acc2 *= p
            cross_exp -= 1
        two_mp = 2 * prod_M * (F(p) ** (cross_exp // 2))
        std_p = F(1) / (1 - F(kronecker_symbol(D0_2, p), p))
        odd_corr2 *= two_mp / std_p
    j2_2 = jordan_at_2(G2d)
    exps2 = sorted(j2_2.keys())
    cross2_2 = sum(
        (exps2[j] - exps2[i]) * j2_2[exps2[i]]["rank"] * j2_2[exps2[j]]["rank"]
        for i in range(len(exps2))
        for j in range(i + 1, len(exps2))
    )
    if cross2_2 % 2 == 1:
        sq_acc2 *= 2
        cross2_2 -= 1
    sqrt_val2 = F(math.isqrt(sq_acc2.numerator), math.isqrt(sq_acc2.denominator))
    full_base2 = base_rat2 * odd_corr2 * sqrt_val2 * (F(2) ** (cross2_2 // 2))
    std2_2 = F(1) / (1 - F(kronecker_symbol(D0_2, 2), 2))
    pure2_2d = mass_2d / (full_base2 / std2_2)

    det10_m = 4 * mw
    D0_10, _ = exact_fund_disc(-det10_m)
    R5 = L5_over_pi5_sqrt_f(D0_10)
    base_10 = C_9 * 24 * R5
    sq_acc10 = F(-D0_10)
    G10 = [[0] * 10 for _ in range(10)]
    for i in range(8):
        for j in range(8):
            G10[i][j] = e8.CARTAN[i][j]
    G10[8][8] = 2
    G10[9][9] = 2 * mw
    odd_corr10 = F(1)
    for p, _ in prime_factorization(det10_m):
        if p == 2:
            continue
        jp = jordan_odd_p_clean(G10, p)
        exps = sorted(jp.keys())
        prod_M = F(1)
        for e_val in exps:
            rk = jp[e_val]["rank"]
            eps = jp[e_val]["legendre"]
            if rk % 2 == 1:
                sp = (rk - 1) // 2
                denom = F(2)
                for j in range(1, sp + 1):
                    denom *= (1 - F(1, p ** (2 * j)))
                prod_M /= denom
            else:
                sp = rk // 2
                eps_p = kronecker_symbol((-1) ** sp, p) * eps
                denom = F(2) * (1 - F(eps_p, p ** sp))
                for j in range(1, sp):
                    denom *= (1 - F(1, p ** (2 * j)))
                prod_M /= denom
        cross_exp = sum(
            (exps[j] - exps[i]) * jp[exps[i]]["rank"] * jp[exps[j]]["rank"]
            for i in range(len(exps))
            for j in range(i + 1, len(exps))
        )
        if cross_exp % 2 == 1:
            sq_acc10 *= p
            cross_exp -= 1
        two_mp = 2 * prod_M * (F(p) ** (cross_exp // 2))
        std_p = F(1)
        for j in range(1, 5):
            std_p /= (1 - F(1, p ** (2 * j)))
        std_p /= (1 - F(kronecker_symbol(D0_10, p), p ** 5))
        odd_corr10 *= two_mp / std_p

    j2_10 = jordan_at_2(G10)
    exps10 = sorted(j2_10.keys())
    cross2_10 = sum(
        (exps10[j] - exps10[i]) * j2_10[exps10[i]]["rank"] * j2_10[exps10[j]]["rank"]
        for i in range(len(exps10))
        for j in range(i + 1, len(exps10))
    )
    if cross2_10 % 2 == 1:
        sq_acc10 *= 2
        cross2_10 -= 1
    sqrt_val10 = F(math.isqrt(sq_acc10.numerator), math.isqrt(sq_acc10.denominator))
    std2_10 = prod4_inv / (1 - F(kronecker_symbol(D0_10, 2), 32))
    pure2_10 = prod4_inv * pure2_2d * F(1, 256)
    mass_10d = (base_10 / std2_10) * odd_corr10 * sqrt_val10 * (F(2) ** (cross2_10 // 2)) * pure2_10
    return mass_10d, len(forms_2d), mass_2d, forms_2d


def main():
    t0 = time.perf_counter()

    # =========================================================================
    # Build E_8 shells H[0..8] and F_2^8 / F_3^8 orbit maps
    # =========================================================================
    print("[Setup] Building E_8 shells H[0..8] and F_2^8 / F_3^8 orbit maps...")
    t_setup = time.perf_counter()
    shells = build_shells_fast(8)

    shells_fast = []
    for s in shells:
        lst = []
        for x in s:
            x0, x1, x2, x3, x4, x5, x6, x7 = x
            xc = (
                2 * x0 - x2,
                2 * x1 - x3,
                2 * x2 - x0 - x3,
                2 * x3 - x1 - x2 - x4,
                2 * x4 - x3 - x5,
                2 * x5 - x4 - x6,
                2 * x6 - x5 - x7,
                2 * x7 - x6,
            )
            b2 = (
                (x0 & 1) | ((x1 & 1) << 1) | ((x2 & 1) << 2) | ((x3 & 1) << 3)
                | ((x4 & 1) << 4) | ((x5 & 1) << 5) | ((x6 & 1) << 6) | ((x7 & 1) << 7)
            )
            m3_tup = (x0 % 3, x1 % 3, x2 % 3, x3 % 3, x4 % 3, x5 % 3, x6 % 3, x7 % 3)
            lst.append((x, xc, b2, m3_tup))
        shells_fast.append(lst)

    cmap2_int = [-1] * 256
    for orb, h in ((0, 0), (1, 1), (2, 2)):
        for _, _, b2, _ in shells_fast[h]:
            if cmap2_int[b2] == -1:
                cmap2_int[b2] = orb
    assert all(v != -1 for v in cmap2_int) and dict(Counter(cmap2_int)) == {0: 1, 1: 120, 2: 135}

    cmap3 = {}
    for orb in range(5):
        for _, _, _, m3_tup in shells_fast[orb]:
            if m3_tup not in cmap3:
                cmap3[m3_tup] = orb
    assert len(cmap3) == 6561 and dict(Counter(cmap3.values())) == {0: 1, 1: 240, 2: 2160, 3: 2240, 4: 1920}

    reps2 = {}
    for orb in range(3):
        cand = [x for x, _, b2, _ in shells_fast[orb] if is_antidominant(x) and cmap2_int[b2] == orb]
        assert len(cand) == 1
        reps2[orb] = (cand[0], orb)

    reps3 = {}
    for orb in range(5):
        cand = [x for x, _, _, m3_tup in shells_fast[orb] if is_antidominant(x) and cmap3[m3_tup] == orb]
        assert len(cand) == 1
        reps3[orb] = (cand[0], orb)

    t_setup_el = round(time.perf_counter() - t_setup, 4)
    print(f"  Setup done in {t_setup_el:.3f}s (H[0..8] total = {sum(len(s) for s in shells):,} vectors)")

    # =========================================================================
    # PART 1: Level L = 2 Peterson push to q^{30} (m = -1..29) & Modular ID
    # =========================================================================
    print("\n[Part 1] Running L = 0, 1, 2 Peterson recursion to m = 29 (q^{30})...")
    t_p1 = time.perf_counter()

    m1_max = 32
    m2_max = 29  # q^{m+1} up to q^{30}!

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

    # Cross-check mult1 against 1/phi(q)^8 up to q^{33}
    q_deg_1 = m2_max + 1  # 30
    phi_30 = [1] + [0] * q_deg_1
    for k in range(1, q_deg_1 + 1):
        fac = [0] * (q_deg_1 + 1)
        fac[0], fac[k] = 1, -1
        phi_30 = series_mul(phi_30, fac, q_deg_1)
    phi8_30 = series_pow(phi_30, 8, q_deg_1)
    inv_phi8_30 = series_inv(phi8_30, q_deg_1)
    assert [mult1[m] for m in range(-1, q_deg_1)] == inv_phi8_30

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
                        x2_b2 = (
                            ((x[0] - d * a[0]) & 1)
                            | (((x[1] - d * a[1]) & 1) << 1)
                            | (((x[2] - d * a[2]) & 1) << 2)
                            | (((x[3] - d * a[3]) & 1) << 3)
                            | (((x[4] - d * a[4]) & 1) << 4)
                            | (((x[5] - d * a[5]) & 1) << 5)
                            | (((x[6] - d * a[6]) & 1) << 6)
                            | (((x[7] - d * a[7]) & 1) << 7)
                        )
                        orb2 = cmap2_int[x2_b2]
                        if mp >= -1 or (mp == -4 and orb2 == 0):
                            # pair(x - d*a, a) = pair(x, a) - 2*d
                            dot_x2_a = dot_rc(x, ac) - 2 * d
                            rhs += 2 * F(d * dot_x2_a - 2 * d * r, d) * c2[(orb2, mp)]
                r += 1
            d += 1

        # Symmetric (1, 1) pair sum: exploit h1 <= h2, so h1 <= (f + 2) // 2 <= 8!
        h1_lim = (f + 2) // 2
        assert h1_lim <= 8
        sc1_cache = {}
        for h1 in range(0, h1_lim + 1):
            for x1, x1c, _, _ in shells_fast[h1]:
                dot = dot_rc(x, x1c)
                h2 = h - dot + h1
                if h2 < h1 or h1 + h2 > f + 2:
                    continue
                key = (h1, h2)
                s_c1 = sc1_cache.get(key)
                if s_c1 is None:
                    s_c1 = 0
                    for f1 in range(h1 - 1, f - h2 + 2):
                        s_c1 += mult1[f1 - h1] * mult1[(f - f1) - h2]
                    sc1_cache[key] = s_c1
                factor = 1 if h1 == h2 else 2
                pairing = dot - 2 * h1 - f
                rhs += factor * pairing * s_c1

        c2[(orb, m)] = rhs / denom
        mval = c2[(orb, m)] - (F(1, 2) * mult1[m // 4] if orb == 0 and m % 4 == 0 else F(0))
        assert mval.denominator == 1
        mult2[(orb, m)] = int(mval)

    # Verify F_2^8 coset-independence across all even m (orb0 == orb2)
    mult_L2 = {-1: 1}
    coset_eq_checks = []
    for m in range(0, m2_max + 1):
        vals = {orb: mult2[(orb, m)] for orb in range(3) if (orb, m) in mult2}
        assert len(set(vals.values())) == 1, (m, vals)
        if len(vals) > 1:
            coset_eq_checks.append({"m": m, "orbs": sorted(vals.keys()), "mult": list(vals.values())[0]})
        mult_L2[m] = next(iter(vals.values()))

    F_L2_30 = [mult_L2[m] for m in range(-1, m2_max + 1)]
    G_30 = series_mul(F_L2_30, phi8_30, q_deg_1)
    odd_coeffs_30 = [G_30[k] for k in range(1, q_deg_1 + 1, 2)]
    all_odd_zero_30 = all(v == 0 for v in odd_coeffs_30)
    G_even = [G_30[2 * k] for k in range(q_deg_1 // 2 + 1)]  # x = q^2, x^0..x^{15}

    # Test closed-form modular / q^2 expressions for G(q) = sum_{k=0}^{15} G_even[k] x^k (x = q^2)
    xd = len(G_even) - 1  # 15
    phi_x = phi_30[:xd + 1]
    phi2_x = [phi_x[i // 2] if i % 2 == 0 else 0 for i in range(xd + 1)]
    phi3_x = [phi_x[i // 3] if i % 3 == 0 else 0 for i in range(xd + 1)]
    phi4_x = [phi_x[i // 4] if i % 4 == 0 else 0 for i in range(xd + 1)]
    inv_phi_x = series_inv(phi_x, xd)
    inv_phi2_x = series_inv(phi2_x, xd)

    # Euler exponents G(x) = prod_{k>=1} (1 - x^k)^{a_k}
    euler_exps = [0] * (xd + 1)
    cur = list(G_even)
    for k in range(1, xd + 1):
        ak = -cur[k]
        euler_exps[k] = ak
        if ak != 0:
            fac = [0] * (xd + 1)
            fac[0], fac[k] = 1, -1
            if ak > 0:
                cur = series_mul(cur, series_inv(series_pow(fac, ak, xd), xd), xd)
            else:
                cur = series_mul(cur, series_pow(fac, -ak, xd), xd)

    # Test (1 + x) * G(x), (1 - x) * G(x), 1 / G(x), G(x) * phi(x), G(x) / phi(x), etc.
    one_plus_x_G = series_mul(G_even, [1, 1], xd)
    inv_G_x = series_inv(G_even, xd)
    G_mul_phi = series_mul(G_even, phi_x, xd)
    G_div_phi = series_mul(G_even, inv_phi_x, xd)
    G_mul_phi2 = series_mul(G_even, phi2_x, xd)
    G_div_phi2 = series_mul(G_even, inv_phi2_x, xd)

    # Also test Kac-Moody E_{10} L = 2 exact candidate formulas in q up to q^{30}!
    # Candidate A: 1 / phi(q^2) combinations, e.g., (1/2)*((1/phi(q)^8)^2 - ...) or V(Lambda_8) / Ising
    # Wait: check Ising characters and E_8 level-2 string functions, and check (1 + x) * G(x) = sum (-1)^... ?
    # Note: let us inspect G_even, one_plus_x_G, G_mul_phi, G_mul_phi2, inv_G_x, euler_exps!
    # Also compute (F_L2(q) - 1/phi(q)^8) and compare with 1/phi(q^2)^... or sum_{k>=1} ...
    F_diff = [F_L2_30[k] - inv_phi8_30[k] for k in range(q_deg_1 + 1)]
    # Test candidate: is G(x) related to sum_{n>=0} (-1)^n ... / (1 + x) or Lambert series or theta?
    # Check Lambert / divisor transforms of G_even and one_plus_x_G!
    # Check 1 / (1 + x) - G(x), and check x^k exponents in one_plus_x_G!
    t_p1_el = round(time.perf_counter() - t_p1, 4)
    print(f"  Part 1 done in {t_p1_el:.3f}s")
    print(f"  Odd powers q^1..q^29 all zero? {all_odd_zero_30}")
    print(f"  G(x=q^2) [x^0..x^15]       = {G_even}")
    print(f"  (1 + x) * G(x) [x^0..x^15] = {one_plus_x_G}")
    print(f"  1 / G(x) [x^0..x^15]       = {inv_G_x}")
    print(f"  G(x) * phi(x) [x^0..x^15]  = {G_mul_phi}")
    print(f"  G(x) / phi(x) [x^0..x^15]  = {G_div_phi}")
    print(f"  G(x) * phi(x^2) [0..15]    = {G_mul_phi2}")
    print(f"  Euler exponents a_1..a_15  = {euler_exps[1:]}")

    # =========================================================================
    # PART 2: Level L = 3 (f = 0..7) P_F vs weak modular parity test
    # =========================================================================
    print("\n[Part 2] Running L = 3 Peterson (f = 0..7) & joint (orb_3, k) parity traces...")
    t_p2 = time.perf_counter()

    double_roots_c = [(tuple(2 * t for t in r), tuple(2 * t for t in rc)) for r, rc in ROOT_PAIRS]
    double_h2_c = [(tuple(2 * t for t in x), tuple(2 * t for t in xc)) for x, xc, _, _ in shells_fast[2]]

    c2_2x = {}
    for k_c2, v_c2 in c2.items():
        v2 = 2 * v_c2
        assert v2.denominator == 1
        c2_2x[k_c2] = int(v2)

    c3 = {(1, -1): F(1), (0, -9): F(1, 3)}
    mult3 = {(1, -1): 1, (0, -9): 0}

    f3_max = 7
    targets3 = []
    for orb, (x, h) in reps3.items():
        for f in range(0, f3_max + 1):
            m = 3 * f - h
            if m >= -1:
                targets3.append((f, m, orb, x, h))
    targets3.sort(key=lambda t: (t[0], t[1], t[2]))

    for f, m, orb, x, h in targets3:
        if (orb, m) in c3:
            continue
        v = to_ten(x, 3, f)
        assert all(t >= 0 for t in v)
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
                        orb2 = cmap3[(
                            (x[0] - d * a[0]) % 3, (x[1] - d * a[1]) % 3,
                            (x[2] - d * a[2]) % 3, (x[3] - d * a[3]) % 3,
                            (x[4] - d * a[4]) % 3, (x[5] - d * a[5]) % 3,
                            (x[6] - d * a[6]) % 3, (x[7] - d * a[7]) % 3,
                        )]
                        if mp >= -1 or orb2 == 0:
                            pairing = d * (dot_rc(x, ac) - 2 * d) - 3 * d * r
                            rhs += 2 * F(pairing, d) * c3[(orb2, mp)]
                r += 1
            d += 1

        # (1, 2) + (2, 1): f2 = -2 (only m2 = -4, orb2 = 0 => x2 = 0)
        f1_sp = f + 2
        m1_sp = f1_sp - h
        if m1_sp >= -1:
            rhs += 2 * F(-2 * f1_sp + 2) * c1[m1_sp] * c2[(0, -4)]

        rhs_int = 0
        x0, x1_c, x2_c, x3_c, x4_c, x5_c, x6_c, x7_c = x
        for f1 in range(-1, f + 1):
            f2 = f - f1
            h1_max = f1 + 1
            if f2 == 0:
                for h2 in (0, 1):
                    for x2, x2c, b2, _ in shells_fast[h2]:
                        dot = dot_rc(x, x2c)
                        h1 = h - dot + h2
                        if h1 <= h1_max:
                            m1 = f1 - h1
                            orb2 = cmap2_int[b2]
                            pairing = dot - 2 * h2 - f1 * 2 - f2
                            rhs_int += pairing * mult1[m1] * c2_2x[(orb2, -h2)]
                for x2, x2c in double_roots_c:
                    dot = dot_rc(x, x2c)
                    h1 = h - dot + 4
                    if h1 <= h1_max:
                        m1 = f1 - h1
                        pairing = dot - 8 - f1 * 2 - f2
                        rhs_int += pairing * mult1[m1] * c2_2x[(0, -4)]
            elif f1 <= 4:
                h2_max = 2 * f2 + 1
                for h1 in range(0, h1_max + 1):
                    m1 = f1 - h1
                    c1_val = mult1[m1]
                    for x1, x1c, _, _ in shells_fast[h1]:
                        dot = dot_rc(x, x1c)
                        h2 = h - dot + h1
                        if h2 <= h2_max:
                            m2 = 2 * f2 - h2
                            b2 = (
                                ((x0 - x1[0]) & 1)
                                | (((x1_c - x1[1]) & 1) << 1)
                                | (((x2_c - x1[2]) & 1) << 2)
                                | (((x3_c - x1[3]) & 1) << 3)
                                | (((x4_c - x1[4]) & 1) << 4)
                                | (((x5_c - x1[5]) & 1) << 5)
                                | (((x6_c - x1[6]) & 1) << 6)
                                | (((x7_c - x1[7]) & 1) << 7)
                            )
                            orb2 = cmap2_int[b2]
                            pairing = dot - 2 * h1 - f1 * 2 - f2
                            rhs_int += pairing * c1_val * c2_2x[(orb2, m2)]
                        elif f2 % 2 == 0 and h2 == 2 * f2 + 4:
                            b2 = (
                                ((x0 - x1[0]) & 1)
                                | (((x1_c - x1[1]) & 1) << 1)
                                | (((x2_c - x1[2]) & 1) << 2)
                                | (((x3_c - x1[3]) & 1) << 3)
                                | (((x4_c - x1[4]) & 1) << 4)
                                | (((x5_c - x1[5]) & 1) << 5)
                                | (((x6_c - x1[6]) & 1) << 6)
                                | (((x7_c - x1[7]) & 1) << 7)
                            )
                            if cmap2_int[b2] == 0:
                                pairing = dot - 2 * h1 - f1 * 2 - f2
                                rhs_int += pairing * c1_val * c2_2x[(0, -4)]
            else:
                h2_max = 2 * f2 + 1
                assert h2_max <= 5
                for h2 in range(0, h2_max + 1):
                    m2 = 2 * f2 - h2
                    for x2, x2c, b2, _ in shells_fast[h2]:
                        orb2 = cmap2_int[b2]
                        c2v = c2_2x[(orb2, m2)]
                        dot = dot_rc(x, x2c)
                        h1 = h - dot + h2
                        if h1 <= h1_max:
                            m1 = f1 - h1
                            pairing = dot - 2 * h2 - f1 * 2 - f2
                            rhs_int += pairing * mult1[m1] * c2v
                if f2 % 2 == 0:
                    assert f2 == 2
                    for x2, x2c in double_h2_c:
                        dot = dot_rc(x, x2c)
                        h1 = h - dot + 8
                        if h1 <= h1_max:
                            m1 = f1 - h1
                            pairing = dot - 16 - f1 * 2 - f2
                            rhs_int += pairing * mult1[m1] * c2_2x[(0, -4)]
        rhs += F(rhs_int)

        c3[(orb, m)] = rhs / denom
        mval = c3[(orb, m)] - (F(1, 3) * mult1[m // 9] if orb == 0 and m % 9 == 0 else F(0))
        assert mval.denominator == 1
        mult3[(orb, m)] = int(mval)

    # Cross-checks from run 1536
    for orb in range(5):
        assert mult3[(orb, 3 - orb)] == mult1[3 - orb]
        assert mult3[(orb, 6 - orb)] == mult_L2[6 - orb]
    assert mult3[(0, 18)] == 553980032
    assert mult3[(1, 17)] == 271017466
    assert mult3[(2, 16)] == 130395100
    assert mult3[(3, 15)] == 61620301
    assert mult3[(4, 14)] == 28559052

    # Direct F_2^8 coset-independence check at L = 3 for f = 0..3 across all (orb_2, orb_3) pairs in H[0..8]!
    # Note: o2 = 0 (2*Q(E8)) has 4 | h, so (0, 3) starts at h = 12 (f >= 4) and (0, 4) starts at h = 16 (f >= 5),
    # while (1, 0), (2, 0), (2, 1) start at h = 9, 18, 10 respectively. All 10 classes with h_min <= 8 appear here.
    q6_reps = {}
    for h_s in range(0, 9):
        for x_s, _, b2_s, m3_s in shells_fast[h_s]:
            key = (cmap2_int[b2_s], cmap3[m3_s])
            if key not in q6_reps:
                q6_reps[key] = (x_s, h_s)
    print(f"  Found {len(q6_reps)} (orb_2, orb_3) classes in H[0..8]: {sorted(q6_reps.keys())}")
    assert len(q6_reps) == 10

    # Run direct L = 3 Peterson at f = 0..3 for all 13 (orb_2, orb_3) reps and verify mult3 depends ONLY on (orb_3, m)!
    c3_q6_checks = []
    for (o2, o3), (x_s, h_s) in sorted(q6_reps.items()):
        for f in range(0, 4):
            m = 3 * f - h_s
            if m < -1:
                continue
            v = to_ten(x_s, 3, f)
            denom = F(-2 * m - 2 * sum(v))
            rhs = F(0)
            k = 1
            while m - 3 * k >= -9:
                mp = m - 3 * k
                if mp >= -1 or (o3 == 0 and mp == -9):
                    rhs += 2 * F(-3 * k) * c0_delta[k] * c3[(o3, mp)]
                k += 1
            d = 1
            while d * d - 4 * d <= 3 * f + 9:
                r = 0
                while f - d * r >= -3:
                    rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
                    f2 = f - d * r
                    d2_base = h_s + d * d
                    for a, ac in rpairs:
                        h2 = d2_base - d * dot_rc(x_s, ac)
                        mp = 3 * f2 - h2
                        if mp >= -1 or mp == -9:
                            orb2 = cmap3[(
                                (x_s[0] - d * a[0]) % 3, (x_s[1] - d * a[1]) % 3,
                                (x_s[2] - d * a[2]) % 3, (x_s[3] - d * a[3]) % 3,
                                (x_s[4] - d * a[4]) % 3, (x_s[5] - d * a[5]) % 3,
                                (x_s[6] - d * a[6]) % 3, (x_s[7] - d * a[7]) % 3,
                            )]
                            if mp >= -1 or orb2 == 0:
                                pairing = d * (dot_rc(x_s, ac) - 2 * d) - 3 * d * r
                                rhs += 2 * F(pairing, d) * c3[(orb2, mp)]
                    r += 1
                d += 1
            f1_sp = f + 2
            m1_sp = f1_sp - h_s
            if m1_sp >= -1:
                rhs += 2 * F(-2 * f1_sp + 2) * c1[m1_sp] * c2[(0, -4)]
            for f1 in range(-1, f + 1):
                f2 = f - f1
                h1_max = f1 + 1
                if f2 == 0:
                    for h2 in (0, 1):
                        for x2, x2c, b2, _ in shells_fast[h2]:
                            dot = dot_rc(x_s, x2c)
                            h1 = h_s - dot + h2
                            if h1 <= h1_max:
                                m1 = f1 - h1
                                orb2 = cmap2_int[b2]
                                rhs += 2 * F(dot - 2 * h2 - f1 * 2 - f2) * c1[m1] * c2[(orb2, -h2)]
                    for x2, x2c in double_roots_c:
                        dot = dot_rc(x_s, x2c)
                        h1 = h_s - dot + 4
                        if h1 <= h1_max:
                            m1 = f1 - h1
                            rhs += 2 * F(dot - 8 - f1 * 2 - f2) * c1[m1] * c2[(0, -4)]
                else:
                    h2_max = 2 * f2 + 1
                    for h1 in range(0, h1_max + 1):
                        m1 = f1 - h1
                        c1_val = c1[m1]
                        for x1, x1c, _, _ in shells_fast[h1]:
                            dot = dot_rc(x_s, x1c)
                            h2 = h_s - dot + h1
                            if h2 <= h2_max:
                                m2 = 2 * f2 - h2
                                b2 = (
                                    ((x_s[0] - x1[0]) & 1)
                                    | (((x_s[1] - x1[1]) & 1) << 1)
                                    | (((x_s[2] - x1[2]) & 1) << 2)
                                    | (((x_s[3] - x1[3]) & 1) << 3)
                                    | (((x_s[4] - x1[4]) & 1) << 4)
                                    | (((x_s[5] - x1[5]) & 1) << 5)
                                    | (((x_s[6] - x1[6]) & 1) << 6)
                                    | (((x_s[7] - x1[7]) & 1) << 7)
                                )
                                orb2 = cmap2_int[b2]
                                rhs += 2 * F(dot - 2 * h1 - f1 * 2 - f2) * c1_val * c2[(orb2, m2)]
                            elif f2 % 2 == 0 and h2 == 2 * f2 + 4:
                                b2 = (
                                    ((x_s[0] - x1[0]) & 1)
                                    | (((x_s[1] - x1[1]) & 1) << 1)
                                    | (((x_s[2] - x1[2]) & 1) << 2)
                                    | (((x_s[3] - x1[3]) & 1) << 3)
                                    | (((x_s[4] - x1[4]) & 1) << 4)
                                    | (((x_s[5] - x1[5]) & 1) << 5)
                                    | (((x_s[6] - x1[6]) & 1) << 6)
                                    | (((x_s[7] - x1[7]) & 1) << 7)
                                )
                                if cmap2_int[b2] == 0:
                                    rhs += 2 * F(dot - 2 * h1 - f1 * 2 - f2) * c1_val * c2[(0, -4)]
            c_val = rhs / denom
            m_val = c_val - (F(1, 3) * mult1[m // 9] if o3 == 0 and m % 9 == 0 else F(0))
            assert m_val.denominator == 1 and int(m_val) == mult3[(o3, m)], (o2, o3, f, m, m_val, mult3[(o3, m)])
            c3_q6_checks.append((o2, o3, f, m, int(m_val)))

    # Identify exact m values where mult3 splits across orb_3!
    m_to_orbs = {}
    for (orb, m), val in mult3.items():
        if m >= -1:
            m_to_orbs.setdefault(m, {})[orb] = val
    orb3_split_table = []
    first_split_m = None
    for m in sorted(m_to_orbs):
        d_orbs = m_to_orbs[m]
        if len(d_orbs) >= 2:
            distinct_vals = set(d_orbs.values())
            splits = len(distinct_vals) > 1
            if splits and first_split_m is None:
                first_split_m = m
            orb3_split_table.append({
                "m": m,
                "by_orb3": {str(k): v for k, v in sorted(d_orbs.items())},
                "splits": splits,
            })

    # Compute exact joint (orb3=o, k in {0, weak, P_F}) theta series up to q^{22} via wire coordinates!
    q_deg_3 = 22  # covers f = 0..7 (3*7 + 1 = 22)!
    t_deg_3 = 2 * q_deg_3
    u_deg_3 = 8 * q_deg_3

    # Map wire mod-3 residue (2*w mod 3) -> orb3 using shells_fast[0..4]
    cmap3_wire = {}
    for orb in range(5):
        for x, _, _, m3_tup in shells_fast[orb]:
            w = wires.to_wires(x)
            w2_m3 = tuple(int(2 * wi) % 3 for wi in w)
            if w2_m3 not in cmap3_wire:
                cmap3_wire[w2_m3] = orb
    assert len(cmap3_wire) == 6561 and dict(Counter(cmap3_wire.values())) == {0: 1, 1: 240, 2: 2160, 3: 2240, 4: 1920}

    # 1D series for D_8: S[(r, s)] = sum_{n in Z, n==r(3), n==s(2)} t^{n^2}
    S_1d = {(r, s): [0] * (t_deg_3 + 1) for r in range(3) for s in range(2)}
    n = -10
    while n <= 10:
        if n * n <= t_deg_3:
            S_1d[(n % 3, n % 2)][n * n] += 1
        n += 1
    S_plus = {r: [S_1d[(r, 0)][i] + S_1d[(r, 1)][i] for i in range(t_deg_3 + 1)] for r in range(3)}
    S_minus = {r: [S_1d[(r, 0)][i] - S_1d[(r, 1)][i] for i in range(t_deg_3 + 1)] for r in range(3)}
    assert S_plus[1] == S_plus[2] and S_minus[1] == S_minus[2]

    # 1D series for D_8 + s_0: H[(r, s)] = sum_{n in Z, (2n+1)==r(3), n==s(2)} u^{(2n+1)^2}
    H_1d = {(r, s): [0] * (u_deg_3 + 1) for r in range(3) for s in range(2)}
    n = -10
    while n <= 10:
        val = (2 * n + 1) ** 2
        if val <= u_deg_3:
            H_1d[((2 * n + 1) % 3, n % 2)][val] += 1
        n += 1
    H_plus = {r: [H_1d[(r, 0)][i] + H_1d[(r, 1)][i] for i in range(u_deg_3 + 1)] for r in range(3)}
    H_minus = {r: [H_1d[(r, 0)][i] - H_1d[(r, 1)][i] for i in range(u_deg_3 + 1)] for r in range(3)}
    assert H_plus[1] == H_plus[2] and all(H_minus[1][i] == -H_minus[2][i] for i in range(u_deg_3 + 1))

    # Precompute powers for D_8 (0..8) and D_8 + s_0 (0..8)
    Sp0_pows = [series_pow(S_plus[0], k, t_deg_3) for k in range(9)]
    Sp1_pows = [series_pow(S_plus[1], k, t_deg_3) for k in range(9)]
    Sm0_pows = [series_pow(S_minus[0], k, t_deg_3) for k in range(9)]
    Sm1_pows = [series_pow(S_minus[1], k, t_deg_3) for k in range(9)]

    Hp0_pows = [series_pow(H_plus[0], k, u_deg_3) for k in range(9)]
    Hp1_pows = [series_pow(H_plus[1], k, u_deg_3) for k in range(9)]
    Hm0_pows = [series_pow(H_minus[0], k, u_deg_3) for k in range(9)]
    Hm1_pows = [series_pow(H_minus[1], k, u_deg_3) for k in range(9)]

    # D_8 contribution for (k=0 / P_F): depends only on c0 = #{i : v_i == 0}
    d8_pf_by_c0 = {}
    for c0 in range(9):
        p_prod = series_mul(Sp0_pows[c0], Sp1_pows[8 - c0], t_deg_3)
        m_prod = series_mul(Sm0_pows[c0], Sm1_pows[8 - c0], t_deg_3)
        d8_pf_by_c0[c0] = [(p_prod[2 * q] + m_prod[2 * q]) // 2 for q in range(q_deg_3 + 1)]

    # D_8 + s_0 contribution for (k=0 / P_F): depends on (c0, n2_parity)
    d8s_pf_by_c0_p = {}
    for c0 in range(9):
        p_prod = series_mul(Hp0_pows[c0], Hp1_pows[8 - c0], u_deg_3)
        m_prod = series_mul(Hm0_pows[c0], Hm1_pows[8 - c0], u_deg_3)
        for p2 in (0, 1):
            sgn = 1 if p2 == 0 else -1
            d8s_pf_by_c0_p[(c0, p2)] = [(p_prod[8 * q] + sgn * m_prod[8 * q]) // 2 for q in range(q_deg_3 + 1)]

    # D_8 and D_8 + s_0 contribution for weak (e_0 + e_1):
    # w_0, w_1 are distinguished from w_2..w_7; since S(1) == S(2) for D_8, D_8 depends on (z01, c0_tail) where z01 = #{i in {0,1} : v_i==0}
    # For D_8 + s_0, depends on (v0==0, v1==0, n2_head_p, c0_tail, n2_tail_p) -> actually just (z01, c0_tail, n2_all_p) wait:
    # Let's check: on D_8 + s_0, (-1)^{w0+w1} = -(-1)^{n0+n1}, and (H(v_i,0) +- H(v_i,1)) swaps + <-> - at i=0,1!
    # Wait: at i=0,1 in weak, we have (H(v_0,0) - H(v_0,1)) * (H(v_1,0) - H(v_1,1)) * prod_{i>=2} (H(v_i,0) + H(v_i,1))
    #                  + (H(v_0,0) + H(v_0,1)) * (H(v_1,0) + H(v_1,1)) * prod_{i>=2} (H(v_i,0) - H(v_i,1))!
    # Notice each H_minus(2) = -H_minus(1), H_plus(2) = H_plus(1)!
    # In the first term, H_minus appears at i=0,1 -> sign (-1)^{n2_head}; in the second term, H_minus appears at i=2..7 -> sign (-1)^{n2_tail}!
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
                    # Overall minus sign from (-1)^{w_0 + w_1} = - (-1)^{n_0 + n_1}
                    d8s_wk_cache[(z01, c0_t, p_h, p_t)] = [-(s_h * t1[8 * q] + s_t * t2[8 * q]) // 2 for q in range(q_deg_3 + 1)]

    # Sum over all 6561 vectors v in F_3^8 grouped by orb3(v)
    theta_orb3 = {
        k_lbl: {o: [0] * (q_deg_3 + 1) for o in range(5)}
        for k_lbl in ("dim", "P_F", "weak")
    }
    for v_tup, o in cmap3_wire.items():
        # Note: in D_8, 2*w == v (mod 3) => w == 2*v (mod 3), same c0 = #{i : v_i == 0}!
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

    # Cross-check theta_orb3 directly against H[0..8] (all 340,321 vectors)!
    b2_wk_ref = sum(((e8.node(1)[k] & 1) << k) for k in range(8))
    pf_vec = e8.add(e8.node(1), e8.node(4))
    b2_pf_ref = sum(((pf_vec[k] & 1) << k) for k in range(8))
    # Wait: (-1)^{pair(x, k)} uses C8 * k mod 2!
    c8_mod2_masks = [sum(((C8[i][j] & 1) << j) for j in range(8)) for i in range(8)]
    rk_wk = 0
    rk_pf = 0
    for i in range(8):
        if bin(c8_mod2_masks[i] & b2_wk_ref).count("1") & 1:
            rk_wk |= (1 << i)
        if bin(c8_mod2_masks[i] & b2_pf_ref).count("1") & 1:
            rk_pf |= (1 << i)

    for h in range(9):
        cnt_d = [0] * 5
        cnt_p = [0] * 5
        cnt_w = [0] * 5
        for _, _, b2, m3_tup in shells_fast[h]:
            o = cmap3[m3_tup]
            cnt_d[o] += 1
            cnt_p[o] += -1 if (bin(rk_pf & b2).count("1") & 1) else 1
            cnt_w[o] += -1 if (bin(rk_wk & b2).count("1") & 1) else 1
        for o in range(5):
            assert theta_orb3["dim"][o][h] == cnt_d[o], (h, o)
            assert theta_orb3["P_F"][o][h] == cnt_p[o], (h, o)
            assert theta_orb3["weak"][o][h] == cnt_w[o], (h, o)

    # Also verify total theta_dim[q] == 240 * sigma3(q) for q = 1..22
    for q in range(1, q_deg_3 + 1):
        assert sum(theta_orb3["dim"][o][q] for o in range(5)) == 240 * stack.sigma3(q)

    # Evaluate L = 3 traces for f = 0..7 (all roots m >= -1 and imag roots m >= 0)
    # Also compute theta_orb3 -> orb3 mapping for h -> orb3:
    # Note: EVERY h in Z_{>=0} can receive contributions from MULTIPLE orb3!
    l3_parity_rows = []
    for f in range(0, f3_max + 1):
        dim_all = pf_all = wk_all = 0
        dim_imag = pf_imag = wk_imag = 0
        by_orb_all = {}
        for o in range(5):
            d_o = p_o = w_o = 0
            for h in range(0, 3 * f + 2):
                m = 3 * f - h
                th_d = theta_orb3["dim"][o][h]
                if th_d == 0:
                    continue
                mult_val = mult3[(o, m)]
                th_p = theta_orb3["P_F"][o][h]
                th_w = theta_orb3["weak"][o][h]
                d_o += mult_val * th_d
                p_o += mult_val * th_p
                w_o += mult_val * th_w
                if m >= 0:
                    dim_imag += mult_val * th_d
                    pf_imag += mult_val * th_p
                    wk_imag += mult_val * th_w
            dim_all += d_o
            pf_all += p_o
            wk_all += w_o
            by_orb_all[str(o)] = {"dim": d_o, "Tr_PF": p_o, "Tr_weak": w_o}

        ratio_all = F(wk_all, pf_all)
        ratio_imag = F(wk_imag, pf_imag)
        l3_parity_rows.append({
            "f": f,
            "h_max_all": 3 * f + 1,
            "all_roots_m_ge_neg1": {
                "dim": dim_all,
                "Tr_PF": pf_all,
                "Tr_weak": wk_all,
                "diff_weak_minus_PF": wk_all - pf_all,
                "ratio_weak_over_PF": str(ratio_all),
                "matches_plus1_or_minus3": (ratio_all in (F(1), F(-3))),
                "by_orb3": by_orb_all,
            },
            "imag_roots_m_ge_0": {
                "dim": dim_imag,
                "Tr_PF": pf_imag,
                "Tr_weak": wk_imag,
                "ratio_weak_over_PF": str(ratio_imag),
            },
        })
        print(f"  L=3 f={f} (h<={3*f+1:2d}): dim={dim_all:13,d} Tr_PF={pf_all:11,d} Tr_weak={wk_all:11,d} ratio={ratio_all}")

    # Also check F_{L3, orb3}(q) * phi(q)^8 for each of the 5 orb3 orbits!
    # For each orb3 = o, m = 3f - o + 3*... wait: at orb3 = o, h == o (mod 3)?
    # Check if every x in orb3 = o has h(x) == h_min(o) (mod 3)?
    # Wait: let us check h(x) mod 3 for each orb3 in theta_orb3["dim"][o]!
    orb3_h_mod3 = {}
    for o in range(5):
        mods = {h % 3 for h in range(q_deg_3 + 1) if theta_orb3["dim"][o][h] != 0}
        orb3_h_mod3[o] = sorted(mods)
    # Wait: at orb3 = o, if h can be ANY residue mod 3 (Wait: let's check!), then m = 3f - h takes ALL values!
    # Wait: for x in Q(E8), h(x) = pair(x, x)/2. If x' = x + 3y, pair(x', x')/2 = pair(x, x)/2 + 3 pair(x, y) + 9 pair(y, y)/2.
    # Modulo 3, pair(x', x')/2 mod 3 IS INVARIANT!! Because 3*pair(x,y) + 9*h(y) is divisible by 3!!
    # So h(x) mod 3 IS FIXED for each orb3: 0 -> 0, 1 -> 1, 2 -> 2, 3 -> 0, 4 -> 1!
    # Thus for each orb3 = o, mult3[(o, m)] is defined at m == -(o % 3) (mod 3)!
    # Wait: what is F_{L3}(q) * phi(q)^8 if we compute it per orb3 (with 0s at other m) OR at m <= 17 (min across orbs)?
    # Wait: for m <= 16, let's check whether mult3[(o, m)] is STILL independent of o!
    # We'll inspect first_split_m from orb3_split_table!
    f_l3_common_deg = min(first_split_m, 21) if first_split_m is not None else 21
    F_L3_common = []
    for m in range(-1, f_l3_common_deg):
        vals = {mult3[(o, m)] for o in range(5) if (o, m) in mult3}
        assert len(vals) == 1
        F_L3_common.append(vals.pop())
    G_L3_common = series_mul(F_L3_common, phi8_30[:len(F_L3_common)], len(F_L3_common) - 1)

    t_p2_el = round(time.perf_counter() - t_p2, 4)
    print(f"  Part 2 done in {t_p2_el:.3f}s")
    print(f"  F_2^8 coset-independence on L=3 (f=0..3, {len(q6_reps)} (orb_2, orb_3) classes in H[0..8]): {len(c3_q6_checks)} checks passed!")
    print(f"  orb3 h(x) mod 3: {orb3_h_mod3}")
    print(f"  First m where mult3 splits across orb_3: {first_split_m}")
    print(f"  G_L3_common(q) = F_L3(q)*phi(q)^8 up to q^{len(G_L3_common)-1}: {G_L3_common}")

    mult3_vs_mult2 = []
    for m in range(-1, 22):
        by_o = {str(o): mult3[(o, m)] for o in range(5) if (o, m) in mult3}
        if by_o:
            mult3_vs_mult2.append({
                "m": m,
                "mult1": mult1.get(m),
                "mult_L2": mult_L2.get(m),
                "mult_L3_by_orb3": by_o,
            })

    # =========================================================================
    # PART 3: E_{11} y >= 0 Saturation Test for m = 13, 14, 15, 16 (and 1..12 check)
    # =========================================================================
    print("\n[Part 3] Running E_{11} y >= 0 vs 10D Siegel-Vinberg saturation for m = 1..16...")
    t_p3 = time.perf_counter()

    C10 = stack.C10
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    W10 = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights10 = [tuple(W10[r][i] for r in range(10)) for i in range(10)]

    # Need M^2 up to 32 + 2 * 4^2 = 64 for E_{11} max_m = 16!
    orbits_by_m2 = enumerate_K10_orbits_fast(W10, coweights10, 64)
    stab_cache_10 = {}
    for m2 in range(2, 65, 2):
        for e in orbits_by_m2[m2]:
            zkey = tuple(i for i in range(10) if e["a"][i] == 0)
            if zkey not in stab_cache_10:
                from sims.run1525.run import stabilizer_info_N
                stab_cache_10[zkey] = stabilizer_info_N(C10, list(zkey), verify_small_bfs=False)
            e["stab_order"] = stab_cache_10[zkey]["weyl_order"]

    C11 = cartan_N(11)
    C11_inv_F, det11 = invert_matrix_exact(C11)
    assert det11 == F(-2)
    W11 = [[-C11_inv_F[i][j] for j in range(11)] for i in range(11)]

    e11_by_m2 = enumerate_E11_positive_cone(orbits_by_m2, C11, W11, max_m=16)
    assert sum(len(e11_by_m2[2 * m]) for m in range(1, 13)) == 110

    WE8 = 696729600
    omega10_1 = F(1, 2 * WE8)
    gam_rat_9 = F(12 * 1 * 3 * 15 * 105, 1024)
    B_bern = {2: F(1, 6), 4: F(-1, 30), 6: F(1, 42), 8: F(-1, 30)}
    zeta_rat_4 = F(1)
    for j in range(1, 5):
        zeta_rat_4 *= F(2 ** (2 * j - 1)) * abs(B_bern[2 * j]) / math.factorial(2 * j)
    C_9 = 2 * gam_rat_9 * zeta_rat_4
    assert C_9 == F(16, WE8)
    prod4_inv = F(1)
    for j in range(1, 5):
        prod4_inv /= (1 - F(1, 2 ** (2 * j)))

    # Analyze m = 1..16 (keeping prim_mass for 1..12 so total Op mass for d^2 | m works cleanly!)
    lv_by_m = {}
    omega_E11_plus_by_m = {}
    omega_Op_prim_by_m = {}
    omega_Op_total_by_m = {}
    op_prim_count_by_m = {}
    op_total_count_by_m = {}
    e11_saturation_table = []

    for mw in range(1, 17):
        m2 = 2 * mw
        ents = e11_by_m2[m2]
        prim_list = []
        nonprim_list = []
        for e in ents:
            if e["gcd"] == 1:
                prim_list.append(analyze_EN_Lv_fast(C11, e, mw, expected_det_factor=2))
            else:
                nonprim_list.append({
                    "orbit_id": e["orbit_id"],
                    "gcd": e["gcd"],
                    "div_v": e["div_v"],
                    "k1": e["k1"],
                    "W_J_dynkin": e["dynkin"],
                    "W_J_order": e["stab_order"],
                })

        iso_classes_div1 = []
        iso_classes_div2 = []
        for pa in prim_list:
            target_lst = iso_classes_div1 if pa["div_v"] == 1 else iso_classes_div2
            placed = False
            for cls in target_lst:
                if are_10d_isometric(pa, cls["rep"]):
                    cls["orbits"].append(pa)
                    placed = True
                    break
            if not placed:
                target_lst.append({"rep": pa, "orbits": [pa]})

        distinct_Op_prim = []
        dup_Op_in_y_ge_0 = []
        for pa in prim_list:
            if any(are_10d_Op_equivalent(pa, ex_pa) for ex_pa in distinct_Op_prim):
                dup_Op_in_y_ge_0.append(pa["orbit_id"])
            else:
                distinct_Op_prim.append(pa)
        assert not dup_Op_in_y_ge_0, (mw, dup_Op_in_y_ge_0)

        lv_by_m[mw] = {
            "prim": prim_list,
            "nonprim": nonprim_list,
            "iso_classes_div1": iso_classes_div1,
            "iso_classes_div2": iso_classes_div2,
        }

        k0_ents = [e for e in ents if e["k1"] == 0]
        kpos_ents = [e for e in ents if e["k1"] > 0]
        om_WJ_k0 = sum((F(1, e["stab_order"]) for e in k0_ents), F(0))
        om_WJ_kpos = sum((F(1, e["stab_order"]) for e in kpos_ents), F(0))
        om_WJ_total = om_WJ_k0 + om_WJ_kpos
        omega_E11_plus_by_m[mw] = om_WJ_total
        assert om_WJ_k0 / omega10_1 == sigma_k(mw, 4)

        mass_div1, h_2d, mass_2d, forms_2d = siegel_mass_10d_div1_fixed(mw, C_9, prod4_inv)
        valid_glue_div1 = glue_choices_div1(mw)
        O_D_div1 = len(valid_glue_div1)
        mass_Op_div1 = O_D_div1 * mass_div1

        if mw % 4 == 3:
            mass_div2 = siegel_mass_10d_div2(mw, C_9)
            valid_glue_div2 = glue_choices_div2_sqfree(mw)
            O_D_div2 = len(valid_glue_div2)
            mass_Op_div2 = O_D_div2 * mass_div2
        else:
            mass_div2 = F(0)
            O_D_div2 = 0
            mass_Op_div2 = F(0)

        seen_div1_mass = sum((F(1, cls["rep"]["O_Lv_order"]) for cls in iso_classes_div1), F(0))
        seen_div2_mass = sum((F(1, cls["rep"]["O_Lv_order"]) for cls in iso_classes_div2), F(0))
        div1_saturated = (seen_div1_mass == mass_div1)
        div2_saturated = (seen_div2_mass == mass_div2)

        om_Op_prim_seen = sum((F(1, p["Stab_Op_order"]) for p in prim_list), F(0))
        exact_Op_prim_mass = mass_Op_div1 + mass_Op_div2
        saturated_100 = (om_Op_prim_seen == exact_Op_prim_mass) and div1_saturated and div2_saturated

        for p in prim_list:
            if p["k1"] == 0:
                assert p["index_StabOp_over_WJ"] == 2
            else:
                assert p["index_StabOp_over_WJ"] == 1
                assert sorted(p["R_Lv_dynkin"].split(" + ")) == sorted(p["W_J_dynkin"].split(" + "))

        omega_Op_prim_by_m[mw] = om_Op_prim_seen
        om_Op_tot = sum((omega_Op_prim_by_m[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0), F(0))
        omega_Op_total_by_m[mw] = om_Op_tot

        op_prim_cnt = len(prim_list)
        op_prim_count_by_m[mw] = op_prim_cnt
        op_tot_cnt = sum(op_prim_count_by_m[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0)
        op_total_count_by_m[mw] = op_tot_cnt

        excess_over_E10 = (om_WJ_total - om_Op_tot) / omega10_1
        excess_matches_half_sigma4 = (excess_over_E10 == F(sigma_k(mw, 4), 2))

        by_k1_counts = dict(sorted(Counter(e["k1"] for e in ents).items()))
        row = {
            "m": mw,
            "M2": m2,
            "k11_y_ge_0_total": len(ents),
            "k11_y_ge_0_k0": len(k0_ents),
            "k11_y_ge_0_kpos": len(kpos_ents),
            "k11_by_k1": {str(k): v for k, v in by_k1_counts.items()},
            "prim_orbits_y_ge_0": len(prim_list),
            "nonprim_orbits_y_ge_0": len(nonprim_list),
            "div1_classes": len(iso_classes_div1),
            "div2_classes": len(iso_classes_div2),
            "h_2d_genus": h_2d,
            "mass_2d_genus": str(mass_2d),
            "forms_2d_genus": forms_2d,
            "O_D_div1": O_D_div1,
            "O_D_div2": O_D_div2,
            "div1_saturated": div1_saturated,
            "div2_saturated": div2_saturated,
            "saturated_100pct": saturated_100,
            "dup_Op_in_y_ge_0": dup_Op_in_y_ge_0,
            "op_tot_cnt_matches_y_ge_0": (op_tot_cnt == len(ents)),
            "seen_Op_prim_mass_times_WE8": str(om_Op_prim_seen * WE8),
            "exact_Op_prim_mass_times_WE8": str(exact_Op_prim_mass * WE8),
            "missing_Op_prim_mass_times_WE8": str((exact_Op_prim_mass - om_Op_prim_seen) * WE8),
            "omega_E11_plus_over_E11_1": str(om_WJ_total / omega_E11_plus_by_m[1]),
            "omega_E11_plus_over_E10_1": str(om_WJ_total / omega10_1),
            "omega_10D_prim_over_E10_1": str(om_Op_prim_seen / omega10_1),
            "omega_10D_tot_over_E10_1": str(om_Op_tot / omega10_1),
            "excess_E11_plus_minus_10D_over_E10_1": str(excess_over_E10),
            "half_sigma_4": str(F(sigma_k(mw, 4), 2)),
            "excess_matches_half_sigma4": excess_matches_half_sigma4,
            "orbits_prim": [{k: v for k, v in d.items() if not k.startswith("_")} for d in prim_list] if mw >= 13 else None,
            "orbits_nonprim": nonprim_list if mw >= 13 else None,
        }
        e11_saturation_table.append(row)
        if mw >= 13:
            print(
                f"  m={mw:2d} M^2={m2:2d}: tot={len(ents):2d} (k0={len(k0_ents)}, k>0={len(kpos_ents)}) "
                f"prim={len(prim_list):2d} cls=({len(iso_classes_div1)},{len(iso_classes_div2)}) "
                f"h2D={h_2d} OD=({O_D_div1},{O_D_div2}) sat={saturated_100} "
                f"excess==s4/2? {excess_matches_half_sigma4}"
            )

    t_p3_el = round(time.perf_counter() - t_p3, 4)
    total_el = round(time.perf_counter() - t0, 4)
    print(f"  Part 3 done in {t_p3_el:.3f}s | Total runtime: {total_el:.3f}s")

    out = {
        "meta": {
            "run": 1557,
            "runtime_sec": total_el,
            "setup_sec": t_setup_el,
            "part1_sec": t_p1_el,
            "part2_sec": t_p2_el,
            "part3_sec": t_p3_el,
        },
        "part1": {
            "m2_max": m2_max,
            "q_deg": q_deg_1,
            "coset_eq_checks_orb0_vs_orb2": coset_eq_checks,
            "mult_L2_neg1_to_29": {str(m): mult_L2[m] for m in range(-1, m2_max + 1)},
            "F_L2_q0_to_q30": F_L2_30,
            "G_q_times_phi8_q0_to_q30": G_30,
            "all_odd_powers_zero": all_odd_zero_30,
            "G_even_x0_to_x15": G_even,
            "one_plus_x_times_G": one_plus_x_G,
            "inv_G_x": inv_G_x,
            "G_mul_phi_x": G_mul_phi,
            "G_div_phi_x": G_div_phi,
            "G_mul_phi_x2": G_mul_phi2,
            "G_div_phi_x2": G_div_phi2,
            "euler_exps_a1_to_a15": euler_exps[1:],
            "F_L2_minus_inv_phi8": F_diff,
        },
        "part2": {
            "f3_max": f3_max,
            "q3_deg": q_deg_3,
            "f2_coset_checks_f0_to_f3_count": len(c3_q6_checks),
            "orb3_h_mod3": {str(k): v for k, v in orb3_h_mod3.items()},
            "first_orb3_split_m": first_split_m,
            "orb3_split_table": orb3_split_table,
            "mult3_vs_mult2": mult3_vs_mult2,
            "mult3": {f"{o}_{m}": val for (o, m), val in sorted(mult3.items())},
            "G_L3_common_up_to_q_split": G_L3_common,
            "theta_orb3": {k: {str(o): v for o, v in d.items()} for k, d in theta_orb3.items()},
            "l3_parity_rows": l3_parity_rows,
        },
        "part3": {
            "m_range": [1, 16],
            "all_m13_16_saturated_100pct": all(r["saturated_100pct"] for r in e11_saturation_table[12:]),
            "all_m1_16_saturated_100pct": all(r["saturated_100pct"] for r in e11_saturation_table),
            "all_m1_16_excess_half_sigma4": all(r["excess_matches_half_sigma4"] for r in e11_saturation_table),
            "e11_m1_to_16_saturation": e11_saturation_table,
        },
    }

    with open("<local-path>", "w") as fp:
        json.dump(out, fp, indent=2)


if __name__ == "__main__":
    main()
