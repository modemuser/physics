"""Run 1566: Wave 19B exploration on the clean crystal ONLY.

Parts:
  1. Exact L = 3 Weyl-Kac decomposition and identification of V_3(Lambda_u):
     - u = s_10 s_9 s_8 action on rho in E_10, uniqueness at L <= 4, Lambda_u = omega_7 (dim 30,380).
     - Fast exact 1D Jacobi theta projection for the 5 Q(E_8)/3Q(E_8) orbits through f = 15 (m <= 45):
       compute chi_1 * chi_2, Lambda^3(V_1) (via exact Adams + Lambda^2(V_1) coset-independence),
       and R_3 := chi_3 - (chi_1 * chi_2 - ch(Lambda^3 V_1)).
     - Verify R_3 non-negativity, ground-state 30,380 at f = -1, and V_3(omega_7) character levels.
  2. Exact origin and closed-form modular probe of the L = 3 parity defect (-800, -6912, ...):
     - Decompose Tr_{L3, f}(weak) and Tr_{L3, f}(P_F) across chi_1 * chi_2, -Lambda^3(V_1), +R_3,
       and across F_base(q), q^4 d30(q^3), q^6 d41(q^3).
     - Probe Gamma_0(3) / Borwein cubic a(q), b(q), c(q) / phi(q^k) / c = 4/5 Potts relations
       for defect(q), d30(x_3), d41(x_3), R_3, and G_{L3, o}(q).
  3. Level L = 4 parity probe (f = 0..6, m = -1..24):
     - Classify all W(E_8)-orbits of Q(E_8)/4Q(E_8) via exact BFS.
     - Run exact L = 4 Peterson recursion through m = 24 (f <= 8 for h=8), find first m where mult_4 splits.
     - Compute exact Tr_{L4, f}(P_F) and Tr_{L4, f}(weak) for f = 0..6 via 1D Jacobi projection
       on Q(E_8)/4Q(E_8) and check where Tr(weak) == -3 * Tr(P_F) holds or breaks.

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


def build_shells_small(hmax):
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
    for i in range(8):
        assert sum(C8[i][j] * rho8[j] for j in range(8)) == 1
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


def e8_irrep_weights(dynkin):
    """Build exact dominant weights and Freudenthal multiplicities of finite E_8 irrep."""
    rho8 = tuple(F(sum(r[i] for r in POS_ROOTS), 2) for i in range(8))
    lam_dom = solve_linear_exact(C8, dynkin)
    assert all(x.denominator == 1 for x in lam_dom)
    lam_dom = tuple(int(x) for x in lam_dom)

    # Generate all W(E_8) orbits of weights <= lam_dom by subtracting simple roots from dominant weights
    # Using standard dominant weight closure: BFS dominant weights <= lam_dom and their W(E_8) orbits
    # Better: BFS all weights in the W(E_8) orbit of lam_dom, plus lower weights via string subtraction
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

    def to_dominant(v):
        cur = list(v)
        while True:
            changed = False
            for j in range(8):
                c = sum(C8[j][k] * cur[k] for k in range(8))
                if c < 0:
                    cur[j] -= c
                    changed = True
            if not changed:
                return tuple(cur)

    # For E_8 irreps of small norm (like omega_7 with h=3, dim 30380), dominant weights in V(omega_7)
    # have h(mu) <= h(omega_7) = 3!
    # In fact, for any dominant weight mu <= omega_7 in root lattice, h(mu) <= 3.
    # Let's collect all dominant weights with h <= h(lam_dom) that are <= lam_dom in root order,
    # and apply Freudenthal's multiplicity formula!
    h_top = pair_e8(lam_dom, lam_dom) // 2
    shells = build_shells_small(h_top)
    dom_weights = []
    for h in range(h_top + 1):
        for x in shells[h]:
            if all(pair_e8(x, e8.node(i)) >= 0 for i in range(8)):
                if all(lam_dom[i] - x[i] >= 0 for i in range(8)):
                    dom_weights.append((h, x))
    dom_weights.sort(key=lambda t: -t[0])

    # Precompute all weights in orbits of dom_weights
    mult = {lam_dom: 1}
    orbit_cache = {}
    for _, dw in dom_weights:
        orbit_cache[dw] = orbit_of(dw)

    # Freudenthal recursion on dominant weights in decreasing norm h
    lam_rho_norm = sum((lam_dom[i] + rho8[i]) * C8[i][j] * (lam_dom[j] + rho8[j]) for i in range(8) for j in range(8))
    all_weight_mult = {}
    for w in orbit_cache[lam_dom]:
        all_weight_mult[w] = 1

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
                    # Could higher k hit a weight? Only if shifted + r is <= lam_dom
                    if any(shifted[i] > lam_dom[i] for i in range(8)):
                        break
                    # Check norm bound: h(shifted) > h_top means outside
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
    return total_dim, {dw: mult[dw] for _, dw in dom_weights}, dict(sorted(by_h.items()))


def main():
    t0 = time.perf_counter()

    # =========================================================================
    # Setup: H[0..6] and orbit maps for orb_2, orb_3, orb_4
    # =========================================================================
    print("[Setup] Building H[0..6] and Q(E_8)/2,3,4 orbits...")
    t_setup = time.perf_counter()
    shells6 = build_shells_small(6)
    shells4 = shells6[:5]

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

    print(f"  H[0..6] and orb2/orb3 built in {time.perf_counter() - t_setup:.3f}s")

    # =========================================================================
    # Build L = 0, 1, 2 exact series up to m = 50 (covers L = 3 up to m = 45)
    # =========================================================================
    print("\n[Base L=0,1,2] Building c0_delta, mult1, mult_L2...")
    m_base_max = 55
    c0_delta = {}
    mult0_delta = {}
    for k in range(1, m_base_max + 5):
        rhs = sum(F(-2) * 240 * (k // d) for d in divisors(k))
        c0_delta[k] = rhs / F(-60 * k)
        sub = sum(F(1, d) * mult0_delta[k // d] for d in divisors(k) if d > 1)
        mval = c0_delta[k] - sub
        assert mval.denominator == 1 and int(mval) == 8
        mult0_delta[k] = int(mval)

    c1 = {-1: F(1)}
    mult1 = {-1: 1}
    for m in range(0, m_base_max + 1):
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

    phi_60 = build_phi(m_base_max + 5, 1)
    phi8_60 = series_pow(phi_60, 8, m_base_max + 5)
    inv_phi8_60 = series_inv(phi8_60, m_base_max + 5)
    assert [mult1[m] for m in range(-1, m_base_max)] == inv_phi8_60[:m_base_max + 1]

    # Use closed form for L = 2 (verified identically in run 1562 through q^80)
    phi2_60 = series_dilate(phi_60, 2, m_base_max + 5)
    phi4_60 = series_dilate(phi_60, 4, m_base_max + 5)
    ratio_24 = series_mul(phi2_60, series_inv(phi4_60, m_base_max + 5), m_base_max + 5)
    one_minus_shift = [-ratio_24[i + 2] for i in range(m_base_max + 2)]
    F_L2_seq = series_mul(one_minus_shift, inv_phi8_60, m_base_max + 1)
    mult_L2 = {m: F_L2_seq[m + 1] for m in range(-1, m_base_max + 1)}
    c2 = {(1, -1): F(1), (0, -4): F(1, 2)}
    for m in range(0, m_base_max + 1):
        for o2 in range(3):
            if (m + o2) % 2 == 0:
                c2[(o2, m)] = F(mult_L2[m]) + (F(1, 2) * mult1[m // 4] if o2 == 0 and m % 4 == 0 else F(0))
    assert mult_L2[18] == 547655840 and mult_L2[29] == 604719831341

    # =========================================================================
    # PART 1: L = 3 Weyl-Kac, u = s_10 s_9 s_8, Lambda_u = omega_7, R_3 == ch(V_3(omega_7))
    # =========================================================================
    print("\n[Part 1] E_10 Weyl-Kac u = s_10 s_9 s_8 and L = 3 decomposition (f <= 15)...")
    t_p1 = time.perf_counter()

    rho10 = solve_linear_exact(C10, [1] * 10)
    assert all(pair_c10(rho10, tuple(1 if j == i else 0 for j in range(10))) == 1 for i in range(10))

    # BFS minimal right coset representatives u in W(E_9) \ W(E_10) up to L(rho - u(rho)) <= 4
    def apply_s_word(word, vec):
        cur = vec
        for idx in reversed(word):
            cur = stack.mirror(C10, idx, cur)
        return cur

    minimal_reps_by_L = {L: [] for L in range(5)}
    start_v = stack.mirror(C10, 9, rho10)  # s_10(rho)
    visited_vecs = {rho10, start_v}
    q_wk = deque([( (9,), start_v, -1 )])  # (word_0idx, u(rho), det)
    while q_wk:
        word, vec, det_u = q_wk.popleft()
        diff = tuple(int(rho10[i] - vec[i]) for i in range(10))
        L_val = diff[9]
        if L_val <= 4:
            # Check E_9-dominant
            e9_pairs = [int(pair_c10(vec, tuple(1 if k == i else 0 for k in range(10)))) for i in range(9)]
            if all(p > 0 for p in e9_pairs):
                minimal_reps_by_L[L_val].append({
                    "word_1idx": [i + 1 for i in word],
                    "det": det_u,
                    "rho_minus_u_rho": list(diff),
                    "e9_dynkin_u_rho_minus_rho": [p - 1 for p in e9_pairs],
                })
            for j in range(10):
                # Multiply on right by s_j: u' = u s_j, u'(rho) = u(rho - alpha_j) = vec - u(alpha_j)
                # Easier: apply_s_word(word + (j,), rho10)
                nxt = apply_s_word(word + (j,), rho10)
                if nxt in visited_vecs:
                    continue
                nxt_diff_L = int(rho10[9] - nxt[9])
                if nxt_diff_L < L_val or nxt_diff_L > 4:
                    continue
                nxt_e9 = [int(pair_c10(nxt, tuple(1 if k == i else 0 for k in range(10)))) for i in range(9)]
                if all(p > 0 for p in nxt_e9):
                    visited_vecs.add(nxt)
                    q_wk.append((word + (j,), nxt, -det_u))

    for L_val in range(1, 5):
        assert len(minimal_reps_by_L[L_val]) == 1, (L_val, minimal_reps_by_L[L_val])
    rep_L3 = minimal_reps_by_L[3][0]
    assert rep_L3["word_1idx"] == [10, 9, 8] and rep_L3["det"] == -1
    assert rep_L3["rho_minus_u_rho"] == [0, 0, 0, 0, 0, 0, 0, 1, 2, 3]
    assert rep_L3["e9_dynkin_u_rho_minus_rho"] == [0, 0, 0, 0, 0, 0, 1, 0, 0]

    # Convert rho - u(rho) to web coordinates (x, L, f)
    v_u3 = rep_L3["rho_minus_u_rho"]
    L_u3 = v_u3[9]
    f_u3 = v_u3[8] - L_u3
    x_u3 = tuple(v_u3[i] - v_u3[8] * stack.DELTA[i] for i in range(8))
    h_u3 = pair_e8(x_u3, x_u3) // 2
    m_u3 = L_u3 * f_u3 - h_u3
    orb3_u3 = cmap3[tuple(xi % 3 for xi in x_u3)]
    assert (L_u3, f_u3, h_u3, m_u3, orb3_u3) == (3, -1, 3, -6, 3)

    omega7_dynkin = (0, 0, 0, 0, 0, 0, 1, 0)
    dim_omega7 = weyl_dim_e8(omega7_dynkin)
    assert dim_omega7 == 30380
    dim_chk, dom_mults_omega7, by_h_omega7 = e8_irrep_weights(omega7_dynkin)
    assert dim_chk == 30380
    print(f"  u = s_10 s_9 s_8 unique at L=3: Lambda_u = omega_7, Weyl dim = {dim_omega7}, by_h = {by_h_omega7}")

    # Run L = 3 Peterson recursion up to m = 45 (f <= 15 for traces, f <= 16 for orb 3, 4)
    f3_max = 15
    m3_max = 45
    q_deg_3 = m3_max + 1  # 46
    h3_lim = 3 * 16 + 4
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

    assert mult3[(0, 3)] == 726 and mult3[(3, 3)] == 727
    assert mult3[(0, 18)] == 553980032

    def m1_fn(m):
        return 0 if m < -1 else mult1[m]

    def m2_fn(m):
        return 0 if m < -1 else mult_L2[m]

    # Compute exact chi_1 * chi_2, Lambda^3(V_1), and R_3 across all 5 orb_3 cosets for f = -3..16 (m <= 45)
    # Using exact identity: ch(Lambda^3 V_1) = (A * ch(Lambda^2 V_1) - A * B + C) / 3
    # where A = ch(V_1)(q, z), B = ch(V_1)(q^2, z^2), C = ch(V_1)(q^3, z^3)
    # and dim Lambda^2(V_1)_{(z, 2, f2)} == mult1(2*f2 - h(z) + 2).
    chi12 = {}
    lam3 = {}
    R3 = {}
    for orb, (x, h) in reps3.items():
        jc = jacobi_l3[orb]
        for f in range(-3, 17):
            m = 3 * f - h
            if m > m3_max:
                continue
            # 1) chi_1 * chi_2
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

            # 2) A * ch(Lambda^2 V_1)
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

            # 3) A * B: x_1 + 2 y = x, f_1 + 2 g = f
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

            # 4) C: ch(V_1)(q^3, z^3)
            s_c = m1_fn(f // 3) if (orb == 0 and f % 3 == 0) else 0

            num_l3 = s_a_l2 - s_ab + s_c
            assert num_l3 % 3 == 0, (orb, f, m, s_a_l2, s_ab, s_c)
            l3_val = num_l3 // 3
            lam3[(orb, m)] = l3_val
            m3_val = mult3.get((orb, m), 0) if m >= -1 else 0
            r3_val = m3_val - (s12 - l3_val)
            assert r3_val >= 0, (orb, f, m, r3_val)
            R3[(orb, m)] = r3_val

    # Independent cross-check of lam3 and chi12 on f = -1 using explicit H[0..2]
    shells2_vecs = [(h, y) for h in range(3) for y in shells4[h]]
    for orb, (x, h) in reps3.items():
        f = -1
        m = 3 * f - h
        a3_direct = 0
        for h1, y1 in shells2_vecs:
            if h1 > f + 3:
                continue
            for h2, y2 in shells2_vecs:
                if h1 + h2 > f + 3:
                    continue
                y3 = tuple(x[i] - y1[i] - y2[i] for i in range(8))
                h3 = pair_e8(y3, y3) // 2
                if h1 + h2 + h3 <= f + 3:
                    for f1 in range(h1 - 1, f - h2 - h3 + 3):
                        for f2 in range(h2 - 1, f - f1 - h3 + 2):
                            f3 = f - f1 - f2
                            a3_direct += m1_fn(f1 - h1) * m1_fn(f2 - h2) * m1_fn(f3 - h3)
        ab_direct = 0
        for hy, y in shells2_vecs:
            if hy > (f + 1) // 2 + 1:
                continue
            x1 = tuple(x[i] - 2 * y[i] for i in range(8))
            h1 = pair_e8(x1, x1) // 2
            for g in range(hy - 1, (f + 1 - h1) // 2 + 1):
                f1 = f - 2 * g
                ab_direct += m1_fn(f1 - h1) * m1_fn(g - hy)
        c_direct = m1_fn(f // 3) if (orb == 0 and f % 3 == 0) else 0
        num_direct = a3_direct - 3 * ab_direct + 2 * c_direct
        assert num_direct % 6 == 0 and num_direct // 6 == lam3[(orb, m)], (orb, f, num_direct // 6, lam3[(orb, m)])

    print("  Adams Lambda^3(V_1) verified against brute-force 3-fold H[0..2] sum at f = -1 (5/5 orbits)!")

    # Check R_3 at f = -1 (ground state of V_3(omega_7))
    # Recall orb3_shells_count: number of vectors in H[h] belonging to orb_3 o
    r3_f_minus1 = {o: R3.get((o, -3 - o), 0) for o in range(5)}
    # Check against E_8 irrep omega_7 shell sums!
    for h_gs in range(4):
        assert R3[(h_gs, -3 - h_gs)] == (by_h_omega7[h_gs] // len(shells4[h_gs])) if h_gs <= 3 else True
        # Wait: H[3] has 6720 vectors, and omega_7 has how many in H[3]?
        # Wait: by_h_omega7[3] is TOTAL mult across H[3]! Let's check exact W(E_8) orbit!
    # Wait: in H[3], are ALL 6720 vectors in a single W(E_8) orbit?
    # Let's check: len(H[3]) = 6720, and in Q(E_8)/3Q(E_8), orb 3 has size 2240 (1/3 of 6720? Wait: x and -x are in distinct mod 3 cosets!).
    # Wait: let's check sum_{h=0..3} R3[(h, -3 - h)] * len(shells4[h])!
    gs_dim_from_r3 = sum(R3[(o, -3 - o)] * len(shells4[o]) for o in range(4))
    assert gs_dim_from_r3 == 30380, (gs_dim_from_r3, r3_f_minus1)
    assert all(R3.get((o, -3 - o), 0) == 0 for o in range(4, 5))
    assert all(R3.get((o, 3 * f - o), 0) == 0 for f in (-3, -2) for o in range(5))

    # Check whether chi_1 * chi_2 and Lambda^3(V_1) split across orb_3
    chi12_splits = []
    lam3_splits = []
    r3_splits = []
    for m in range(-6, m3_max + 1):
        vals_12 = {o: chi12[(o, m)] for o in range(5) if (o, m) in chi12}
        vals_l3 = {o: lam3[(o, m)] for o in range(5) if (o, m) in lam3}
        vals_r3 = {o: R3[(o, m)] for o in range(5) if (o, m) in R3}
        if len(set(vals_12.values())) > 1:
            chi12_splits.append((m, vals_12))
        if len(set(vals_l3.values())) > 1:
            lam3_splits.append((m, vals_l3))
        if len(set(vals_r3.values())) > 1:
            r3_splits.append((m, vals_r3))

    # Full-range R3, chi12, lam3 orb_3 splitting checks through m <= 45
    r3_30_full = [R3[(3, -6 + 3 * k)] - R3[(0, -6 + 3 * k)] for k in range((m3_max + 6) // 3 + 1)]
    r3_41_full = [R3[(4, -4 + 3 * k)] - R3[(1, -4 + 3 * k)] for k in range((m3_max + 4) // 3 + 1)]
    c12_30_full = [chi12[(3, -6 + 3 * k)] - chi12[(0, -6 + 3 * k)] for k in range((m3_max + 6) // 3 + 1)]
    c12_41_full = [chi12[(4, -4 + 3 * k)] - chi12[(1, -4 + 3 * k)] for k in range((m3_max + 4) // 3 + 1)]
    l3_30_full = [lam3[(3, -6 + 3 * k)] - lam3[(0, -6 + 3 * k)] for k in range((m3_max + 6) // 3 + 1)]
    l3_41_full = [lam3[(4, -4 + 3 * k)] - lam3[(1, -4 + 3 * k)] for k in range((m3_max + 4) // 3 + 1)]

    phi_20 = build_phi(20, 1)
    phi8_20 = series_pow(phi_20, 8, 20)
    phi9_20 = series_mul(phi8_20, phi_20, 20)
    r3_41_mul_phi9 = series_mul(r3_41_full, phi9_20, len(r3_41_full) - 1)
    r3_41_mul_phi8 = series_mul(r3_41_full, phi8_20, len(r3_41_full) - 1)
    r3_30_mul_phi9 = series_mul(r3_30_full, phi9_20, len(r3_30_full) - 1)
    r3_30_mul_phi8 = series_mul(r3_30_full, phi8_20, len(r3_30_full) - 1)
    c12_41_mul_phi9 = series_mul(c12_41_full, phi9_20, len(c12_41_full) - 1)
    l3_41_mul_phi9 = series_mul(l3_41_full, phi9_20, len(l3_41_full) - 1)
    c12_30_mul_phi9 = series_mul(c12_30_full, phi9_20, len(c12_30_full) - 1)
    l3_30_mul_phi9 = series_mul(l3_30_full, phi9_20, len(l3_30_full) - 1)

    # Verify exact mod-11 Jacobi triple product for R3(o=4) - R3(o=1) across all 17 terms!
    jtp_mod11 = [0] * len(r3_41_mul_phi9)
    for k_j in range(-5, 6):
        e_j = (11 * k_j * k_j - 9 * k_j) // 2
        if 0 <= e_j < len(jtp_mod11):
            jtp_mod11[e_j] += 1 if (k_j % 2 == 0) else -1
    assert r3_41_mul_phi9 == jtp_mod11, (r3_41_mul_phi9, jtp_mod11)
    assert all(v == 0 for v in l3_41_full), l3_41_full

    print(f"  R_3 ground-state sum at f=-1: {gs_dim_from_r3} == 30,380 (R3_orb={r3_f_minus1})!")
    print(f"  First splits: chi_1*chi_2 at m={chi12_splits[0][0] if chi12_splits else None}, "
          f"Lambda^3 at m={lam3_splits[0][0] if lam3_splits else None}, "
          f"R_3 at m={r3_splits[0][0] if r3_splits else None}")
    print(f"  R3(4-1)*phi^9 == sum (-1)^k x^((11k^2-9k)/2) across all 17 terms (m=-4..41): True")
    print(f"  lam3(4-1) == 0 across all 17 terms (m=-4..41): True")
    print(f"  R3(3-0)*phi^8 (m=-6..45, len={len(r3_30_mul_phi8)}): {r3_30_mul_phi8}")
    print(f"  chi12(4-1)*phi^9: {c12_41_mul_phi9}")
    print(f"  Part 1 done in {time.perf_counter() - t_p1:.3f}s")

    # =========================================================================
    # PART 2: Exact Origin & Modular Probe of the L = 3 Parity Defect
    # =========================================================================
    print("\n[Part 2] Decomposing L = 3 parity defect and testing Gamma_0(3) / Potts forms...")
    t_p2 = time.perf_counter()

    # Build theta_orb3["dim", "P_F", "weak"] up to q^{46} (plus f = -1..15 needs h <= 3*15 + 6 = 51)
    q_deg_th3 = 3 * f3_max + 7  # 52
    t_deg_3 = 2 * q_deg_th3
    u_deg_3 = 8 * q_deg_th3

    cmap3_wire = {}
    for orb in range(5):
        for x, _, _ in shells_fast[orb]:
            w = wires.to_wires(x)
            w2_m3 = tuple(int(2 * wi) % 3 for wi in w)
            if w2_m3 not in cmap3_wire:
                cmap3_wire[w2_m3] = orb
    assert len(cmap3_wire) == 6561

    S_1d = {(r, s): [0] * (t_deg_3 + 1) for r in range(3) for s in range(2)}
    for n in range(-math.isqrt(t_deg_3), math.isqrt(t_deg_3) + 1):
        S_1d[(n % 3, n % 2)][n * n] += 1
    S_plus = {r: [S_1d[(r, 0)][i] + S_1d[(r, 1)][i] for i in range(t_deg_3 + 1)] for r in range(3)}
    S_minus = {r: [S_1d[(r, 0)][i] - S_1d[(r, 1)][i] for i in range(t_deg_3 + 1)] for r in range(3)}

    H_1d = {(r, s): [0] * (u_deg_3 + 1) for r in range(3) for s in range(2)}
    for n in range(-math.isqrt(u_deg_3) - 1, math.isqrt(u_deg_3) + 2):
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
        d8_pf_by_c0[c0] = [(p_prod[2 * q] + m_prod[2 * q]) // 2 for q in range(q_deg_th3 + 1)]

    d8s_pf_by_c0_p = {}
    for c0 in range(9):
        p_prod = series_mul(Hp0_pows[c0], Hp1_pows[8 - c0], u_deg_3)
        m_prod = series_mul(Hm0_pows[c0], Hm1_pows[8 - c0], u_deg_3)
        for p2 in (0, 1):
            sgn = 1 if p2 == 0 else -1
            d8s_pf_by_c0_p[(c0, p2)] = [(p_prod[8 * q] + sgn * m_prod[8 * q]) // 2 for q in range(q_deg_th3 + 1)]

    d8_wk_cache = {}
    for z01 in (0, 1, 2):
        h_m = series_mul(Sm0_pows[z01], Sm1_pows[2 - z01], t_deg_3)
        h_p = series_mul(Sp0_pows[z01], Sp1_pows[2 - z01], t_deg_3)
        for c0_t in range(7):
            t1 = series_mul(h_m, series_mul(Sp0_pows[c0_t], Sp1_pows[6 - c0_t], t_deg_3), t_deg_3)
            t2 = series_mul(h_p, series_mul(Sm0_pows[c0_t], Sm1_pows[6 - c0_t], t_deg_3), t_deg_3)
            d8_wk_cache[(z01, c0_t)] = [(t1[2 * q] + t2[2 * q]) // 2 for q in range(q_deg_th3 + 1)]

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
                    d8s_wk_cache[(z01, c0_t, p_h, p_t)] = [-(s_h * t1[8 * q] + s_t * t2[8 * q]) // 2 for q in range(q_deg_th3 + 1)]

    theta_orb3 = {k_lbl: {o: [0] * (q_deg_th3 + 1) for o in range(5)} for k_lbl in ("dim", "P_F", "weak")}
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
        for q in range(q_deg_th3 + 1):
            td[q] += s_d8[q] + s_d8s[q]
            tp[q] += s_d8[q] - s_d8s[q]
            tw[q] += w_d8[q] + w_d8s[q]

    def trace_table(coeff_dict, f_range):
        rows = {}
        for f in f_range:
            d_v = p_v = w_v = 0
            for o in range(5):
                for h in range(0, 3 * f + 7):
                    m = 3 * f - h
                    mv = coeff_dict.get((o, m), 0)
                    if mv == 0:
                        continue
                    d_v += mv * theta_orb3["dim"][o][h]
                    p_v += mv * theta_orb3["P_F"][o][h]
                    w_v += mv * theta_orb3["weak"][o][h]
            law = 1 if (f % 2 == 1) else -3
            rows[f] = {"dim": d_v, "P_F": p_v, "weak": w_v, "defect": w_v - law * p_v}
        return rows

    tr_chi3 = trace_table(mult3, range(-1, f3_max + 1))
    tr_12 = trace_table(chi12, range(-1, f3_max + 1))
    tr_lam3 = trace_table(lam3, range(-1, f3_max + 1))
    tr_r3 = trace_table(R3, range(-1, f3_max + 1))

    decomp_rows = []
    for f in range(-1, f3_max + 1):
        assert tr_chi3[f]["P_F"] == tr_12[f]["P_F"] - tr_lam3[f]["P_F"] + tr_r3[f]["P_F"]
        assert tr_chi3[f]["weak"] == tr_12[f]["weak"] - tr_lam3[f]["weak"] + tr_r3[f]["weak"]
        assert tr_chi3[f]["defect"] == tr_12[f]["defect"] - tr_lam3[f]["defect"] + tr_r3[f]["defect"]
        decomp_rows.append({
            "f": f,
            "def_chi3": tr_chi3[f]["defect"],
            "def_chi12": tr_12[f]["defect"],
            "def_lam3": tr_lam3[f]["defect"],
            "def_R3": tr_r3[f]["defect"],
        })

    # Split F_{L3} = F_base + (q^4 d30(q^3) on o=3) + (q^6 d41(q^3) on o=4)
    F_L3_by_orb = {o: [mult3.get((o, k - 1), 0) for k in range(q_deg_3 + 1)] for o in range(5)}
    d30_x3 = [F_L3_by_orb[3][4 + 3 * k] - F_L3_by_orb[0][4 + 3 * k] for k in range((q_deg_3 - 4) // 3 + 1)]
    d41_x3 = [F_L3_by_orb[4][6 + 3 * k] - F_L3_by_orb[1][6 + 3 * k] for k in range((q_deg_3 - 6) // 3 + 1)]

    # Base series: orb 0 on m=0 mod 3 (q^{3k+1}), orb 1 on m=2 mod 3 (q^{3k}), orb 2 on m=1 mod 3 (q^{3k+2})
    F_base_dict = {}
    for m in range(-1, m3_max + 1):
        if m % 3 == 0:
            F_base_dict[m] = mult3[(0, m)]
        elif m % 3 == 2:
            F_base_dict[m] = mult3[(1, m)]
        else:
            F_base_dict[m] = mult3[(2, m)]
    F_base_q = [F_base_dict[k - 1] for k in range(q_deg_3 + 1)]

    # Compute defect of F_base, d30_o3, d41_o4
    F_base_dict_all_o = {(o, m): F_base_dict[m] for o in range(5) for m in range(-1, m3_max + 1) if (m + o) % 3 == 0}
    d30_dict = {(3, 3 + 3 * k): d30_x3[k] for k in range(len(d30_x3))}
    d41_dict = {(4, 5 + 3 * k): d41_x3[k] for k in range(len(d41_x3))}
    tr_base = trace_table(F_base_dict_all_o, range(0, f3_max + 1))
    tr_d30 = trace_table(d30_dict, range(0, f3_max + 1))
    tr_d41 = trace_table(d41_dict, range(0, f3_max + 1))
    split_def_rows = []
    for f in range(0, f3_max + 1):
        assert tr_chi3[f]["defect"] == tr_base[f]["defect"] + tr_d30[f]["defect"] + tr_d41[f]["defect"]
        split_def_rows.append({
            "f": f,
            "def_total": tr_chi3[f]["defect"],
            "def_F_base": tr_base[f]["defect"],
            "def_d30_o3": tr_d30[f]["defect"],
            "def_d41_o4": tr_d41[f]["defect"],
        })

    # Inspect G_base_q := F_base_q * phi(q)^8, and G_{L3, o}(q) := F_{L3, o}(q) * phi(q)^8
    phi_46 = build_phi(q_deg_3, 1)
    phi8_46 = series_pow(phi_46, 8, q_deg_3)
    G_base_q = series_mul(F_base_q, phi8_46, q_deg_3)
    G_base_odd = [G_base_q[2 * k + 1] for k in range(min(12, q_deg_3 // 2))]

    # Also build F_{L3, orb_complete}(q) on each mod-3 residue class:
    # Notice F_base_q combines orb 0, 1, 2. What if we replace orb 0->3 and orb 1->4?
    F_hi_q = list(F_base_q)
    for k in range(len(d30_x3)):
        F_hi_q[4 + 3 * k] += d30_x3[k]
    for k in range(len(d41_x3)):
        F_hi_q[6 + 3 * k] += d41_x3[k]
    G_hi_q = series_mul(F_hi_q, phi8_46, q_deg_3)

    # Probe Borwein cubics a(q), b(q), c_0(q), phi(q^k), and c = 4/5 Potts characters
    deg_probe = 14
    phi_p = build_phi(deg_probe + 5, 1)
    phi2_p = series_dilate(phi_p, 2, deg_probe + 5)
    phi3_p = series_dilate(phi_p, 3, deg_probe + 5)
    phi6_p = series_dilate(phi_p, 6, deg_probe + 5)
    phi9_p = series_dilate(phi_p, 9, deg_probe + 5)
    inv_phi_p = series_inv(phi_p, deg_probe + 5)
    inv_phi3_p = series_inv(phi3_p, deg_probe + 5)

    # Borwein cubics up to deg_probe
    a_bor = [0] * (deg_probe + 1)
    lim_mn = deg_probe + 5
    for m_b in range(-lim_mn, lim_mn + 1):
        for n_b in range(-lim_mn, lim_mn + 1):
            val = m_b * m_b + m_b * n_b + n_b * n_b
            if val <= deg_probe:
                a_bor[val] += 1
    b_bor = series_mul(series_pow(phi_p, 3, deg_probe), inv_phi3_p, deg_probe)
    c0_bor = series_mul(series_pow(phi3_p, 3, deg_probe), inv_phi_p, deg_probe)

    # Check d30 * phi(x_3)^k and d41 * phi(x_3)^k for small k
    d30_mul_phi = {k: series_mul(d30_x3[:deg_probe + 1], series_pow(phi_p, k, deg_probe), deg_probe) for k in (0, 1, 2, 3, 4, 8)}
    d41_mul_phi = {k: series_mul(d41_x3[:deg_probe], series_pow(phi_p, k, deg_probe - 1), deg_probe - 1) for k in (0, 1, 2, 3, 4, 8)}

    # Check c = 4/5 3-state Potts characters (Rocha-Caridi M(5, 6), shifted to q^0=1)
    def rocha_caridi(p, pp, r, s, deg):
        num = [0] * (deg + 1)
        for k in range(-10, 11):
            e1 = k * (p * pp * k + pp * r - p * s)
            e2 = (p * k + r) * (pp * k + s)
            if 0 <= e1 <= deg:
                num[e1] += 1
            if 0 <= e2 <= deg:
                num[e2] -= 1
        return series_mul(num, series_inv(build_phi(deg, 1), deg), deg)

    potts_vac = [rocha_caridi(5, 6, 1, 1, deg_probe)[i] + (rocha_caridi(5, 6, 4, 1, deg_probe)[i - 3] if i >= 3 else 0) for i in range(deg_probe + 1)]
    potts_25 = rocha_caridi(5, 6, 2, 1, deg_probe)
    potts_23 = rocha_caridi(5, 6, 1, 3, deg_probe)
    potts_115 = rocha_caridi(5, 6, 2, 3, deg_probe)

    # Also compute defect(q) = sum_{f=3..15} (-defect(f)) q^{f-3} / 16 (and raw)
    def_pos_shifted = [-tr_chi3[f]["defect"] // 16 for f in range(3, f3_max + 1)]
    assert all(-tr_chi3[f]["defect"] % 16 == 0 for f in range(3, f3_max + 1))

    # Probe d30, d41, R3, defect against phi(x_3^k), Borwein cubics, Potts c=4/5
    def check_ratio_and_div(seq, den_seq, name):
        # Compute seq / den_seq if den_seq[0] == 1
        out_s = series_mul(seq, series_inv(den_seq, len(seq) - 1), len(seq) - 1)
        return out_s

    d30_div_phi3_q3 = series_mul(d30_x3[:deg_probe + 1], inv_phi3_p, deg_probe)
    d30_phi8_mul_phi3 = series_mul(d30_mul_phi[8], phi3_p, deg_probe)
    d30_phi8_div_phi3 = series_mul(d30_mul_phi[8], inv_phi3_p, deg_probe)
    d30_phi8_div_phi2 = series_mul(d30_mul_phi[8], series_inv(phi2_p, deg_probe), deg_probe)
    d41_phi8_mul_phi3 = series_mul(d41_mul_phi[8], phi3_p, deg_probe - 1)
    d41_phi8_div_phi3 = series_mul(d41_mul_phi[8], inv_phi3_p, deg_probe - 1)
    d41_phi8_div_phi2 = series_mul(d41_mul_phi[8], series_inv(phi2_p, deg_probe - 1), deg_probe - 1)

    # Also check R3_{o}(q) * phi(q)^8 for o = 0..4 (note R3 starts at f = -1)
    # R3 for orb o has m = 3f - o, so q^{m+1} = q^{3f - o + 1}.
    #Wait: at f=-1: o=3 gives m=-6 (q^{-5}), o=2 gives m=-5 (q^{-4}), o=1 gives m=-4 (q^{-3}), o=0 gives m=-3 (q^{-2})!
    # Shift by q^5 so q_shifted^0 corresponds to m = -6!
    R3_shifted_q = []
    for k_sh in range(0, 32):
        m_val = k_sh - 6
        # Find which orb has (m_val + o) % 3 == 0? Wait: m = 3f - o -> o === -m mod 3!
        # For m === 0 mod 3: o in {0, 3}; m === 2 mod 3: o in {1, 4}; m === 1 mod 3: o = 2
        R3_shifted_q.append({o: R3.get((o, m_val), 0) for o in range(5)})

    def euler_exponents(seq):
        c0 = F(seq[0])
        assert c0 != 0
        f_norm = [F(v) / c0 for v in seq]
        nmax = len(f_norm) - 1
        b = [F(0)] * (nmax + 1)
        for n in range(1, nmax + 1):
            b[n] = n * f_norm[n] - sum(b[k] * f_norm[n - k] for k in range(1, n))
        a = [F(0)] * (nmax + 1)
        for n in range(1, nmax + 1):
            val = b[n] - sum(d * a[d] for d in divisors(n) if d < n)
            a[n] = val / n
        return [int(x) if x.denominator == 1 else str(x) for x in a[1:]]

    et_d30_phi8 = euler_exponents(d30_mul_phi[8][:12])
    et_d41_phi8 = euler_exponents(d41_mul_phi[8][:12])
    et_def_div16 = euler_exponents(def_pos_shifted[:12])
    et_d30 = euler_exponents(d30_x3[:12])
    et_d41 = euler_exponents(d41_x3[:12])

    theta_diff_even_by_o = {o: [theta_orb3["weak"][o][h] + 3 * theta_orb3["P_F"][o][h] for h in range(12)] for o in range(5)}
    theta_diff_odd_by_o = {o: [theta_orb3["weak"][o][h] - theta_orb3["P_F"][o][h] for h in range(12)] for o in range(5)}

    print("  Parity defect decomposition (f = -1..8):")
    for row in decomp_rows[:10]:
        print(f"    f={row['f']:2d}: chi3={row['def_chi3']:10d} | chi12={row['def_chi12']:10d}, -lam3={-row['def_lam3']:10d}, +R3={row['def_R3']:10d}")
    print("  F_base + d30 + d41 defect split (f = 0..8):")
    for row in split_def_rows[:9]:
        print(f"    f={row['f']:2d}: total={row['def_total']:10d} | F_base={row['def_F_base']:10d}, d30={row['def_d30_o3']:10d}, d41={row['def_d41_o4']:10d}")
    print(f"  G_base(q) odd coeffs [q^1..q^23]: {G_base_odd}")
    print(f"  G_base(q) [q^0..q^14]: {G_base_q[:15]}")
    print(f"  G_hi(q)   [q^0..q^14]: {G_hi_q[:15]}")
    print(f"  -defect(f)/16 (f=3..15): {def_pos_shifted}")
    print(f"  Euler exps d30*phi^8:  {et_d30_phi8}")
    print(f"  Euler exps d41*phi^8:  {et_d41_phi8}")
    print(f"  Euler exps -defect/16: {et_def_div16}")
    print(f"  d30 * phi^8:           {d30_mul_phi[8][:12]}")
    print(f"  d30 * phi^8 * phi(x^3):{d30_phi8_mul_phi3[:12]}")
    print(f"  d30 * phi^8 / phi(x^3):{d30_phi8_div_phi3[:12]}")
    print(f"  d41 * phi^8:           {d41_mul_phi[8][:12]}")
    print(f"  d41 * phi^8 * phi(x^3):{d41_phi8_mul_phi3[:12]}")
    print(f"  d41 * phi^8 / phi(x^3):{d41_phi8_div_phi3[:12]}")
    print(f"  d41 * phi^8 / phi(x^2):{d41_phi8_div_phi2[:12]}")
    print(f"  Potts c=4/5 vac(0+3):  {potts_vac[:12]}")
    print(f"  Potts c=4/5 (2/5):     {potts_25[:12]}")
    print(f"  Potts c=4/5 (2/3):     {potts_23[:12]}")
    print(f"  Potts c=4/5 (1/15):    {potts_115[:12]}")
    print(f"  Theta_{{wk+3PF, o}}[0..7]: { {o: theta_diff_even_by_o[o][:8] for o in range(5)} }")
    print(f"  Theta_{{wk-PF, o}}[0..7]:  { {o: theta_diff_odd_by_o[o][:8] for o in range(5)} }")
    print(f"  Part 2 done in {time.perf_counter() - t_p2:.3f}s")

    # =========================================================================
    # PART 3: Level L = 4 Parity Probe (f = 0..6, m = -1..24)
    # =========================================================================
    print("\n[Part 3] Classifying Q(E_8)/4Q(E_8) orbits & L = 4 Peterson / parity probe (f = 0..6)...")
    t_p3 = time.perf_counter()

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
    assert len(cmap4) == 65536 and sum(orb4_sizes) == 65536

    # Build H[0..7] (also needed for delta_mult3 in Peterson!)
    shells7 = build_shells_small(7)
    orb4_reps = {}
    for h_s in range(8):
        for x in shells7[h_s]:
            m4 = tuple(xi & 3 for xi in x)
            oid = cmap4[m4]
            if oid not in orb4_reps and is_antidominant(x):
                orb4_reps[oid] = (x, h_s)

    # For any remaining orbit (e.g. 2 * H[2] at h = 8, or higher h), reduce greedily mod 4*Q(E_8) and conjugate to antidominant
    if len(orb4_reps) < len(orb4_sizes):
        # Try 2 * H[2], 2 * H[3], and greedy 4*node/4*root reduction
        for h_s in (2, 3):
            for x0 in shells7[h_s]:
                x = tuple(2 * xi for xi in x0)
                oid = cmap4[tuple(xi & 3 for xi in x)]
                if oid not in orb4_reps and is_antidominant(x):
                    orb4_reps[oid] = (x, 4 * h_s)
        for oid in range(len(orb4_sizes)):
            if oid in orb4_reps:
                continue
            vt = orb4_rep_mod4[oid]
            x = [vi - 4 if vi == 3 else vi for vi in vt]
            improved = True
            while improved:
                improved = False
                cur_h = pair_e8(x, x)
                # Try shifting by +- 4 * node(i) or +- 4 * root
                for j in range(8):
                    for sgn in (4, -4):
                        x[j] += sgn
                        nh = pair_e8(x, x)
                        if nh < cur_h:
                            cur_h = nh
                            improved = True
                            break
                        x[j] -= sgn
                    if improved:
                        break
                if not improved:
                    for r in POS_ROOTS:
                        for sgn in (4, -4):
                            cand = [x[i] + sgn * r[i] for i in range(8)]
                            nh = pair_e8(cand, cand)
                            if nh < cur_h:
                                x = cand
                                cur_h = nh
                                improved = True
                                break
                        if improved:
                            break
                # Also reflect into antidominant chamber
                while True:
                    ref_done = False
                    for j in range(8):
                        if pair_e8(x, e8.node(j)) > 0:
                            x = list(e8.mirror_node(j, x))
                            ref_done = True
                    if not ref_done:
                        break
            xt = tuple(x)
            assert cmap4[tuple(xi & 3 for xi in xt)] == oid and is_antidominant(xt)
            orb4_reps[oid] = (xt, pair_e8(xt, xt) // 2)
    assert len(orb4_reps) == len(orb4_sizes), (len(orb4_reps), len(orb4_sizes))

    # Order orb4 indices cleanly by (min_h, size)
    old_to_new = {old: new for new, old in enumerate(sorted(orb4_reps.keys(), key=lambda o: (orb4_reps[o][1], orb4_sizes[o])))}
    cmap4 = {k: old_to_new[v] for k, v in cmap4.items()}
    reps4 = {old_to_new[old]: orb4_reps[old] for old in orb4_reps}
    orb4_sizes_sorted = [orb4_sizes[old] for old in sorted(orb4_reps.keys(), key=lambda o: (orb4_reps[o][1], orb4_sizes[o]))]
    num_orb4 = len(reps4)
    orb4_parent2 = {o4: cmap2_int[sum(((reps4[o4][0][i] & 1) << i) for i in range(8))] for o4 in range(num_orb4)}
    print(f"  Q(E_8)/4Q(E_8) has {num_orb4} W(E_8)-orbits:")
    for o4 in range(num_orb4):
        print(f"    orb4={o4:2d}: min_h={reps4[o4][1]}, size={orb4_sizes_sorted[o4]:5d}, parent_orb2={orb4_parent2[o4]}")

    # 3.2 Run L = 4 Peterson recursion up to m = 24
    m4_max = 24
    f4_trace_max = 6  # traces f = 0..6 need m <= 24 (actually h=0..25 -> m = 4*6 - h = -1..24)
    max_h_o4 = max(h for _, h in reps4.values())
    h4_lim = m4_max + max_h_o4 + 4
    jacobi_l4 = {
        o4: build_jacobi_counts_from_wires(wires.to_wires(reps4[o4][0]), h4_lim)
        for o4 in range(num_orb4)
    }

    # Precompute mult3_base[m3] and delta_mult3[(o3, m3)]
    mult3_base = {}
    delta_mult3 = {}
    for m3 in range(-1, m4_max + 1):
        if m3 % 3 == 0:
            mult3_base[m3] = mult3[(0, m3)]
            if mult3[(3, m3)] != mult3[(0, m3)]:
                delta_mult3[(3, m3)] = mult3[(3, m3)] - mult3[(0, m3)]
        elif m3 % 3 == 2:
            mult3_base[m3] = mult3[(1, m3)]
            if mult3[(4, m3)] != mult3[(1, m3)]:
                delta_mult3[(4, m3)] = mult3[(4, m3)] - mult3[(1, m3)]
        else:
            mult3_base[m3] = mult3[(2, m3)]

    shells7_m3 = [
        [(y, tuple(y[i] % 3 for i in range(8))) for y in shells7[h1]]
        for h1 in range(8)
    ]

    # Build N_{x, o3_target}(h1, dot) for each o4 rep x and h1 in 0..7 (only o3 in {3, 4}, since delta_mult3 only nonzero for o3 in {3, 4}!)
    # Even faster: for h1 = 6, 7, only compute for reps with h >= 4 (h=4 for f=7, h=8 for f=8)!
    max_f_for_rep = {o4: (m4_max + reps4[o4][1]) // 4 for o4 in range(num_orb4)}
    jacobi_l4_delta3 = {}
    for o4 in range(num_orb4):
        x, h = reps4[o4]
        x_m3 = tuple(xi % 3 for xi in x)
        f_lim_o4 = max_f_for_rep[o4]
        # delta_mult3 requires f3 >= 2, so f1 <= f_lim_o4 - 2, so h1 <= f_lim_o4 - 1
        h1_needed = min(7, f_lim_o4 - 1)
        by_h1 = [{} for _ in range(h1_needed + 1)]
        for h1 in range(0, h1_needed + 1):
            dmap = {}
            for y, y_m3 in shells7_m3[h1]:
                o3 = cmap3[tuple((x_m3[i] - y_m3[i]) % 3 for i in range(8))]
                if o3 in (3, 4):
                    dot = pair_e8(x, y)
                    key = (o3, dot)
                    dmap[key] = dmap.get(key, 0) + 1
            by_h1[h1] = sorted(dmap.items())
        jacobi_l4_delta3[o4] = by_h1

    # Negative-m entries of c4 from d*v' (d=4 -> o4=0, m=-16; d=2 -> o4=4, m=-4)
    c4 = {(1, -1): F(1), (4, -4): F(1, 2), (0, -16): F(1, 4)}
    assert reps4[1][1] == 1 and reps4[0][1] == 0 and reps4[4][1] == 4 and orb4_parent2[4] == 0
    mult4 = {(1, -1): 1, (4, -4): 0, (0, -16): 0}

    targets4 = []
    for o4, (x, h) in reps4.items():
        f_max_o4 = (m4_max + h) // 4
        for f in range(0, f_max_o4 + 1):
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

        # (0, 4) delta shifts
        k = 1
        while m - 4 * k >= -16:
            mp = m - 4 * k
            if mp >= -1 or (o4 == 4 and mp == -4) or (o4 == 0 and mp == -16):
                rhs += 2 * F(-4 * k) * c0_delta[k] * c4[(o4, mp)]
            k += 1

        # (0, 4) real root + r*delta shifts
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

        # (1, 3) special c3[(0, -9)] = 1/3 at x_3=0, f_3=-3
        f1_sp3 = f + 3
        m1_sp3 = f1_sp3 - h
        if m1_sp3 >= -1:
            rhs += 2 * F(3 * (1 - f1_sp3)) * c1[m1_sp3] * c3[(0, -9)]

        # (2, 2) special c2[(0, -4)] = 1/2 at x_2=0, f_2=-2 (mult_L2 part only; 1/2*mult1 part is in B_1*B_2)
        f1_sp2 = f + 2
        m1_sp2 = 2 * f1_sp2 - h
        if m1_sp2 >= -1:
            rhs += 2 * F(2 * (2 - f1_sp2)) * F(mult_L2[m1_sp2]) * c2[(0, -4)]

        # (1, 3) main sum: 2 * sum (v1, v3) * c1 * c3
        jc = jacobi_l4[o4]
        rhs_13_int = 0
        for f1 in range(-1, f + 1):
            f3 = f - f1
            h1_max = f1 + 1
            h3_max = 3 * f3 + 1
            if h3_max < 0:
                continue
            for h1 in range(0, h1_max + 1):
                m1 = f1 - h1
                c1_v = mult1[m1]
                for dot, cnt in jc[h1]:
                    h3 = h - dot + h1
                    if 0 <= h3 <= h3_max:
                        m3 = 3 * f3 - h3
                        pairing = dot - 2 * h1 - 3 * f1 - f3
                        rhs_13_int += 2 * cnt * pairing * c1_v * mult3_base[m3]
        # Add delta_mult3[(o3, m3)] correction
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
                        m3 = 3 * f3 - h3
                        dm3 = delta_mult3.get((o3, m3), 0)
                        if dm3 != 0:
                            pairing = dot - 2 * h1 - 3 * f1 - f3
                            rhs_13_int += 2 * cnt * pairing * c1_v * dm3
        rhs += F(rhs_13_int)

        # (1, 3) divisor correction from y_3 = 3 * y (c3 has 1/3 * mult1[m3 // 9] when y_3 in 3 E_8 and f3 % 3 == 0)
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
                        m1 = f1 - h1
                        dot_x_x1 = 3 * dot_y - 9 * hy  # wait: (x, y1) = (x, x - 3y) = 2h - 3 dot_y!
                        dot_x_x1 = 2 * h - 3 * dot_y
                        pairing = dot_x_x1 - 2 * h1 - 3 * f1 - f3
                        rhs_13_div += cnt * pairing * mult1[m1] * c1_sub
        rhs += F(2 * rhs_13_div, 3)

        # (2, 2) main sum: ordered pairs (v1, v2) with L1 = L2 = 2
        # A_1 A_2: mult_L2 * mult_L2
        rhs_22_aa = 0
        for f1 in range(0, f + 1):
            f2 = f - f1
            h1_max = 2 * f1 + 1
            h2_max = 2 * f2 + 1
            for h1 in range(0, h1_max + 1):
                for dot, cnt in jc[h1]:
                    h2 = h - dot + h1
                    if 0 <= h2 <= h2_max:
                        m1 = 2 * f1 - h1
                        m2 = 2 * f2 - h2
                        pairing = dot - 2 * h1 - 2 * f
                        rhs_22_aa += cnt * pairing * mult_L2[m1] * mult_L2[m2]
        rhs += F(rhs_22_aa)

        # A_1 B_2 + B_1 A_2: 2 * mult_L2(x - 2y) * (1/2 * mult1(y)) = mult_L2(x - 2y) * mult1(y)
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
                        m1 = 2 * f1 - h1
                        dot_x_x1 = 2 * h - 2 * dot_y
                        pairing = dot_x_x1 - 2 * h1 - 2 * f
                        rhs_22_ab += cnt * pairing * mult_L2[m1] * c1_sub
        rhs += F(rhs_22_ab)

        # B_1 B_2: (1/4) * mult1(z1) * mult1(z2) when x in 2 E_8 (orb2(x) == 0), f1 = 2*g1, f2 = 2*g2
        if orb4_parent2[o4] == 0 and f % 2 == 0:
            x_half = tuple(xi // 2 for xi in x)
            h_half = h // 4
            jc_half = jacobi_l4[cmap4[tuple(xi & 3 for xi in x_half)]]
            # Wait: x_half might not be antidominant in its orb4, or we can just use jacobi of x_half!
            # Wait: x_half = x / 2 has same dot counts up to W(E_8), or we compute directly!
            # Actually for o4 with parent2 == 0, x is 0 (x_half=0), 2r (x_half=r, orb4=1), or 2*v2 (x_half=v2, min_h=2)!
            # Look: reps4 of min_h=2 has h=2, which IS in orb2=2! Wait: let's just find which o4 x_half is in!
            # Wait: jc[h1] on x gives counts for x, and for x_half we only need h_half <= 2! Let's compute jc_xhalf on demand (cached).
            if o4 == 0:
                jc_xh = jacobi_l4[0]
            else:
                # Find unique o4 with same W(E_8) orbit of x_half? Wait: (1/4) sum is W(E_8)-invariant on x_half!
                # Since x_half is in E_8, its W(E_8) orbit mod 4 is cmap4[x_half mod 4]!
                jc_xh = jacobi_l4[cmap4[tuple(xi & 3 for xi in x_half)]]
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
                            # (2 v_z1, 2 v_z2) = 4 * (v_z1, v_z2) = 4 * (dot_z - 2*hz1 - g_tot)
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
        assert mval.denominator == 1, (o4, f, m, c4[(o4, m)], sub, mval)
        mult4[(o4, m)] = int(mval)

    # Check mult4 splitting across orb4 and orb2
    m4_to_orbs = {}
    for (o4, m), val in mult4.items():
        if m >= -1:
            m4_to_orbs.setdefault(m, {})[o4] = val

    l4_split_rows = []
    first_split_m = None
    for m in range(-1, m4_max + 1):
        d_o4 = m4_to_orbs[m]
        vals_set = set(d_o4.values())
        by_o2 = {}
        for o4, val in d_o4.items():
            by_o2.setdefault(orb4_parent2[o4], set()).add(val)
        splits_within_o2 = any(len(s) > 1 for s in by_o2.values())
        if len(vals_set) > 1:
            if first_split_m is None:
                first_split_m = m
            l4_split_rows.append({
                "m": m,
                "min_val": min(vals_set),
                "max_val": max(vals_set),
                "num_distinct": len(vals_set),
                "splits_within_orb2": splits_within_o2,
                "by_orb4": {str(k): v for k, v in sorted(d_o4.items())},
            })

    print(f"  L = 4 Peterson up to m = {m4_max} done! First split at m = {first_split_m}.")
    for row in l4_split_rows[:6]:
        print(f"    m={row['m']:2d}: distinct={row['num_distinct']}, within_orb2={row['splits_within_orb2']}, vals={row['by_orb4']}")

    # 3.3 Exact Theta_{K, o4}[0..25] on Q(E_8)/4Q(E_8) for f = 0..6 traces!
    q_deg_4 = 4 * f4_trace_max + 1  # 25
    t_deg_4 = 2 * q_deg_4
    u_deg_4 = 8 * q_deg_4

    S4_1d = {(r, qp, s): [0] * (t_deg_4 + 1) for r in range(4) for qp in (0, 1) for s in (0, 1)}
    for n in range(-math.isqrt(t_deg_4), math.isqrt(t_deg_4) + 1):
        r = n & 3
        qp = (n >> 2) & 1
        s = n & 1
        S4_1d[(r, qp, s)][n * n] += 1

    # For D_8: we sum over (r_0..r_7) with sum r_i even, and want sum qp_i even!
    # So we use S4_plus[(r, s)] = S4_1d[(r, 0, s)] + S4_1d[(r, 1, s)] and S4_minus[(r, s)] = S4_1d[(r, 0, s)] - S4_1d[(r, 1, s)]
    # Notice r determines s = r & 1!
    S4_p = {r: [S4_1d[(r, 0, r & 1)][i] + S4_1d[(r, 1, r & 1)][i] for i in range(t_deg_4 + 1)] for r in range(4)}
    S4_m = {r: [S4_1d[(r, 0, r & 1)][i] - S4_1d[(r, 1, r & 1)][i] for i in range(t_deg_4 + 1)] for r in range(4)}

    H4_1d = {(r, qp): [0] * (u_deg_4 + 1) for r in range(4) for qp in (0, 1)}
    for n in range(-math.isqrt(u_deg_4) - 1, math.isqrt(u_deg_4) + 2):
        val = (2 * n + 1) ** 2
        if val <= u_deg_4:
            r = n & 3
            qp = (n >> 2) & 1
            H4_1d[(r, qp)][val] += 1
    H4_p = {r: [H4_1d[(r, 0)][i] + H4_1d[(r, 1)][i] for i in range(u_deg_4 + 1)] for r in range(4)}
    H4_m = {r: [H4_1d[(r, 0)][i] - H4_1d[(r, 1)][i] for i in range(u_deg_4 + 1)] for r in range(4)}

    # Build lookup from (r_0..r_7, qp_tot) -> o4 for D_8 and D_8 + s_0
    # Wait: (r_0..r_7) has 4^8 = 65536 tuples, half (32768) have sum r_i even!
    # Cache D_8 and D_8 + s_0 series by (c0, c1, c2, c3, qp_tot) for P_F, and (p01, c0..c3, qp_tot) for weak!
    # Even faster: c1_3 := c1 + c3! Because S4_p[1] == S4_p[3], S4_m[1] == -S4_m[3]!
    assert S4_p[1] == S4_p[3] and S4_m[1] == [-v for v in S4_m[3]]
    # Note for H4: n -> -1 - n maps 2n+1 -> -(2n+1), maps r -> (3 - r) % 4, and qp -> 1 - qp!
    assert H4_p[0] == H4_p[3] and H4_p[1] == H4_p[2]
    assert H4_m[0] == [-v for v in H4_m[3]] and H4_m[1] == [-v for v in H4_m[2]]

    def poly_prod_counts(polys_and_exps, deg):
        res = [1] + [0] * deg
        for p, e in polys_and_exps:
            if e > 0:
                res = series_mul(res, series_pow(p, e, deg), deg)
        return res

    # Cache D_8 PF by (c0, c1, c2, c3, qp_tot) -> wait: S4_m[1] = -S4_m[3], so sign flip (-1)^c3!
    # So we only need (c0, c1+c3, c2) -> total 165 triples!
    d8_pf_q0 = {}
    d8_pf_q1 = {}
    d8s_pf_q0 = {}
    d8s_pf_q1 = {}
    for c0 in range(9):
        for c2 in range(9 - c0):
            c13 = 8 - c0 - c2
            key = (c0, c13, c2)
            sp = poly_prod_counts([(S4_p[0], c0), (S4_p[1], c13), (S4_p[2], c2)], t_deg_4)
            sm = poly_prod_counts([(S4_m[0], c0), (S4_m[1], c13), (S4_m[2], c2)], t_deg_4)
            d8_pf_q0[key] = [(sp[2 * q] + sm[2 * q]) // 2 for q in range(q_deg_4 + 1)]
            d8_pf_q1[key] = [(sp[2 * q] - sm[2 * q]) // 2 for q in range(q_deg_4 + 1)]

    # For H4: H4_p[0]==H4_p[3], H4_p[1]==H4_p[2]; H4_m[0]==-H4_m[3], H4_m[1]==-H4_m[2]
    for c03 in range(9):
        c12 = 8 - c03
        hp = poly_prod_counts([(H4_p[0], c03), (H4_p[1], c12)], u_deg_4)
        hm = poly_prod_counts([(H4_m[0], c03), (H4_m[1], c12)], u_deg_4)
        d8s_pf_q0[c03] = [(hp[8 * q] + hm[8 * q]) // 2 for q in range(q_deg_4 + 1)]
        d8s_pf_q1[c03] = [(hp[8 * q] - hm[8 * q]) // 2 for q in range(q_deg_4 + 1)]

    # Cache weak: (-1)^{n_0 + n_1} on D_8, and (-1)^{n_0 + n_1 + 1} on D_8 + s_0!
    # Notice: parity of n_0 + n_1 is p01 = (r_0 ^ r_1) & 1!
    # When qp_tot = 0 (sum qp_i even) vs qp_tot = 1 (sum qp_i odd):
    # Weak sign on D_8 is (-1)^{p01}, and qp projection is identical to PF!
    # Wait! In D_8, for a FIXED r_0..r_7 and qp_tot, ALL vectors in that coset have the SAME (-1)^{n_0 + n_1} == (-1)^{r_0 + r_1}!!
    # AND in D_8 + s_0, ALL vectors in a FIXED (r_0..r_7, qp_tot) coset have the SAME (-1)^{n_0 + n_1 + 1} == -(-1)^{r_0 + r_1}!!
    # WAIT A SECOND!
    # Let's check that! In D_8 + s_0, n_i === r_i mod 4, so n_i mod 2 == r_i mod 2!
    # So (-1)^{(w, weak)} and (-1)^{(w, P_F)} are CONSTANT on every (r_0..r_7, qp_tot) sub-coset!!
    # Check:
    # - On D_8: P_F sign = +1, weak sign = (-1)^{(r_0 ^ r_1) & 1}
    # - On D_8 + s_0: P_F sign = -1, weak sign = -(-1)^{(r_0 ^ r_1) & 1}
    # THAT MEANS WE DON'T EVEN NEED SEPARATE d8_wk OR d8s_wk SERIES!!

    theta_orb4 = {k_lbl: {o4: [0] * (q_deg_4 + 1) for o4 in range(num_orb4)} for k_lbl in ("dim", "P_F", "weak")}

    # Precompute wire -> node mod 4 basis matrices to convert (r_0..r_7, qp_tot) to orb4 instantly!
    # Recall from_wires(w) = sum w_k * UP[k] / 2.
    # For D_8: x = sum (r_k * UP[k] // 2) + (4 * UP[0] // 2 if qp_tot == 1 else 0)
    # Wait: (UP[k][i] // 2) mod 4? Careful: UP[k][i] might be odd! UP[0] = (0, 1, -1, 0, ...), so UP[k][i] / 2 is half-integer, and sum r_k UP[k][i] / 2 is integer because sum r_k is even!
    # So work mod 8 on UP[k][i] and divide by 2 at the end!
    UP_mod8 = [[UP_val & 7 for UP_val in u_row] for u_row in wires.UP]
    s0_half_sum = [sum(wires.UP[k][i] for k in range(8)) for i in range(8)]  # 2 * s0 in node coords = (4,8,8,12,10,8,6,4) -> /2 = (2,4,4,6,5,4,3,2)!
    # Wait: s0 in wires is (1/2,...,1/2), so s0 in node coords is sum (1/2)*(UP[k]/2) = sum UP[k]/4.
    # For D_8 + s_0: w_k = n_k + 1/2, so 4 * x = sum (2 * n_k + 1) * UP[k]!
    # So x mod 4 == ((sum (2 * n_k + 1) * UP[k]) mod 16) // 4!
    UP_mod16 = [[UP_val & 15 for UP_val in u_row] for u_row in wires.UP]

    for r_int in range(65536):
        r = [(r_int >> (2 * i)) & 3 for i in range(8)]
        if sum(r) & 1:
            continue
        c0 = r.count(0)
        c1 = r.count(1)
        c2 = r.count(2)
        c3 = 8 - c0 - c1 - c2
        key_d8 = (c0, c1 + c3, c2)
        c03 = c0 + c3
        wk_sgn_d8 = -1 if ((r[0] ^ r[1]) & 1) else 1

        # D_8 base sum (qp_tot = 0)
        base_d8 = [sum(r[k] * UP_mod8[k][i] for k in range(8)) & 7 for i in range(8)]
        assert all((b & 1) == 0 for b in base_d8)
        m4_d8_0 = tuple((b >> 1) & 3 for b in base_d8)
        # Adding 4 to n_0 shifts 2*x by 4 * UP[0] mod 8
        m4_d8_1 = tuple(((base_d8[i] + 4 * UP_mod8[0][i]) & 7) >> 1 for i in range(8))

        o4_0 = cmap4[m4_d8_0]
        o4_1 = cmap4[m4_d8_1]

        # When c3 is odd, S4_m[1]^c1 * S4_m[3]^c3 picks up (-1)^c3 relative to S4_m[1]^(c1+c3)
        # Wait: sm = (S4_m[0]^c0 * S4_m[1]^(c1+c3) * S4_m[2]^c2).
        # True sm_true = (-1)^c3 * sm!
        # So qp_tot=0 uses (sp + (-1)^c3 sm)/2 = d8_pf_q0 if c3 even else d8_pf_q1!
        s_d8_0 = d8_pf_q0[key_d8] if (c3 & 1) == 0 else d8_pf_q1[key_d8]
        s_d8_1 = d8_pf_q1[key_d8] if (c3 & 1) == 0 else d8_pf_q0[key_d8]

        for o4_v, s_vec in ((o4_0, s_d8_0), (o4_1, s_d8_1)):
            td = theta_orb4["dim"][o4_v]
            tp = theta_orb4["P_F"][o4_v]
            tw = theta_orb4["weak"][o4_v]
            for q in range(q_deg_4 + 1):
                sv = s_vec[q]
                if sv:
                    td[q] += sv
                    tp[q] += sv
                    tw[q] += wk_sgn_d8 * sv

        # D_8 + s_0: 4 * x = sum (2 * n_k + 1) * UP[k] mod 16
        base_s0 = [sum((2 * r[k] + 1) * UP_mod16[k][i] for k in range(8)) & 15 for i in range(8)]
        assert all((b & 3) == 0 for b in base_s0)
        m4_s0_0 = tuple((b >> 2) & 3 for b in base_s0)
        # Adding 4 to n_0 shifts (2*n_0+1) by 8, so 4*x shifts by 8 * UP[0] mod 16
        m4_s0_1 = tuple(((base_s0[i] + 8 * UP_mod16[0][i]) & 15) >> 2 for i in range(8))

        o4_s0 = cmap4[m4_s0_0]
        o4_s1 = cmap4[m4_s0_1]

        # Recall H4_m[3] = -H4_m[0], H4_m[2] = -H4_m[1], so true sign flip is (-1)^(c2 + c3)!
        flip_s0 = (c2 + c3) & 1
        s_s0_0 = d8s_pf_q0[c03] if flip_s0 == 0 else d8s_pf_q1[c03]
        s_s0_1 = d8s_pf_q1[c03] if flip_s0 == 0 else d8s_pf_q0[c03]

        for o4_v, s_vec in ((o4_s0, s_s0_0), (o4_s1, s_s0_1)):
            td = theta_orb4["dim"][o4_v]
            tp = theta_orb4["P_F"][o4_v]
            tw = theta_orb4["weak"][o4_v]
            for q in range(q_deg_4 + 1):
                sv = s_vec[q]
                if sv:
                    td[q] += sv
                    tp[q] -= sv
                    tw[q] -= wk_sgn_d8 * sv

    # Verify theta_orb4 against 240 * sigma3(h) and explicit H[0..5]
    for q in range(1, q_deg_4 + 1):
        assert sum(theta_orb4["dim"][o4][q] for o4 in range(num_orb4)) == 240 * stack.sigma3(q)
    # Verify exact match with H[0..4] per orbit
    pf_vec = (2, 0, 0, 0, 0, 0, 0, 0)  # wait: in node coords! Better use wires.from_wires((2,0,0,0,0,0,0,0))
    pf_node = tuple(int(v) for v in wires.from_wires((2, 0, 0, 0, 0, 0, 0, 0)))
    wk_node = tuple(int(v) for v in wires.from_wires((1, 1, 0, 0, 0, 0, 0, 0)))
    for h in range(5):
        chk_d = Counter()
        chk_p = Counter()
        chk_w = Counter()
        for y in shells4[h]:
            o4 = cmap4[tuple(yi & 3 for yi in y)]
            chk_d[o4] += 1
            chk_p[o4] += -1 if (pair_e8(y, pf_node) & 1) else 1
            chk_w[o4] += -1 if (pair_e8(y, wk_node) & 1) else 1
        for o4 in range(num_orb4):
            assert theta_orb4["dim"][o4][h] == chk_d[o4], (h, o4)
            assert theta_orb4["P_F"][o4][h] == chk_p[o4], (h, o4)
            assert theta_orb4["weak"][o4][h] == chk_w[o4], (h, o4)
    print("  Theta_{orb4} verified against H[0..4] and sigma3(1..25)!")

    # Compute L = 4 parity traces for f = 0..6
    l4_parity_rows = []
    for f in range(0, f4_trace_max + 1):
        dim_all = pf_all = wk_all = 0
        for o4 in range(num_orb4):
            for h in range(0, 4 * f + 2):
                m = 4 * f - h
                th_d = theta_orb4["dim"][o4][h]
                if th_d == 0:
                    continue
                mv = mult4.get((o4, m), 0)
                if mv == 0:
                    continue
                dim_all += mv * th_d
                pf_all += mv * theta_orb4["P_F"][o4][h]
                wk_all += mv * theta_orb4["weak"][o4][h]
        defect = wk_all + 3 * pf_all  # since 4*f + 1 is always odd, law(f) = -3
        ratio = F(wk_all, pf_all)
        l4_parity_rows.append({
            "f": f,
            "dim_all": dim_all,
            "Tr_PF": pf_all,
            "Tr_weak": wk_all,
            "ratio_weak_PF": f"{ratio.numerator}/{ratio.denominator}" if ratio.denominator != 1 else str(ratio.numerator),
            "defect_wk_plus_3_PF": defect,
        })

    # Verify s_10 duality: mult4[(o4, 4*f - h)] == mult_f[(orb_f(x), f*4 - h)] for f = 1, 2, 3!
    s10_duality_checks = 0
    for o4, (x, h) in reps4.items():
        o3_x = cmap3[tuple(xi % 3 for xi in x)]
        # f = 1 <-> L = 1
        if -1 <= 4 - h <= m4_max:
            assert mult4[(o4, 4 - h)] == mult1[4 - h]
            s10_duality_checks += 1
        # f = 2 <-> L = 2
        if -1 <= 8 - h <= m4_max:
            assert mult4[(o4, 8 - h)] == mult_L2[8 - h]
            s10_duality_checks += 1
        # f = 3 <-> L = 3
        if -1 <= 12 - h <= m4_max:
            assert mult4[(o4, 12 - h)] == mult3[(o3_x, 12 - h)]
            s10_duality_checks += 1
    # Also check (L=4, f=3) traces == (L=3, f=4) traces
    assert l4_parity_rows[3]["Tr_PF"] == tr_chi3[4]["P_F"]
    assert l4_parity_rows[3]["Tr_weak"] == tr_chi3[4]["weak"]
    assert l4_parity_rows[3]["defect_wk_plus_3_PF"] == tr_chi3[4]["defect"]
    print(f"  s_10 duality (x, 4, f) <-> (x, f, 4) verified on {s10_duality_checks}/{s10_duality_checks} root-mult checks and Tr(L=4,f=3)==Tr(L=3,f=4)!")

    print("  L = 4 parity table (f = 0..6):")
    for row in l4_parity_rows:
        print(f"    f={row['f']:2d}: Tr_PF={row['Tr_PF']:12d}, Tr_wk={row['Tr_weak']:12d}, ratio={row['ratio_weak_PF']}, defect={row['defect_wk_plus_3_PF']}")
    print(f"  Part 3 done in {time.perf_counter() - t_p3:.3f}s")

    total_el = round(time.perf_counter() - t0, 4)
    print(f"\nTotal runtime: {total_el:.3f}s")

    # Save JSON
    out = {
        "runtime_sec": total_el,
        "part1_L3_WK": {
            "minimal_reps_by_L": {str(k): v for k, v in minimal_reps_by_L.items()},
            "omega7_weyl_dim": dim_omega7,
            "omega7_by_h": {str(k): v for k, v in by_h_omega7.items()},
            "R3_ground_state_f_minus1": {str(k): v for k, v in r3_f_minus1.items()},
            "R3_ground_state_dim_sum": gs_dim_from_r3,
            "first_split_m": {
                "chi1_chi2": chi12_splits[0][0] if chi12_splits else None,
                "Lambda3_V1": lam3_splits[0][0] if lam3_splits else None,
                "R3": r3_splits[0][0] if r3_splits else None,
            },
            "R3_by_orb_m_le_15": {
                str(o): [R3.get((o, m), 0) for m in range(-6, 16)]
                for o in range(5)
            },
            "R3_splits_full": {
                "R3_30_m_minus6_to_45": r3_30_full,
                "R3_41_m_minus4_to_41": r3_41_full,
                "R3_41_mul_phi9": r3_41_mul_phi9,
                "R3_41_mul_phi8": r3_41_mul_phi8,
                "R3_30_mul_phi8": r3_30_mul_phi8,
                "R3_30_mul_phi9": r3_30_mul_phi9,
                "chi12_41_mul_phi9": c12_41_mul_phi9,
                "lam3_41_mul_phi9": l3_41_mul_phi9,
                "chi12_30_mul_phi9": c12_30_mul_phi9,
                "lam3_30_mul_phi9": l3_30_mul_phi9,
            },
        },
        "part2_L3_defect": {
            "decomp_rows": decomp_rows,
            "split_def_rows": split_def_rows,
            "G_base_q_0_to_25": G_base_q[:26],
            "G_hi_q_0_to_25": G_hi_q[:26],
            "d30_x3": d30_x3,
            "d41_x3": d41_x3,
            "d30_mul_phi8": d30_mul_phi[8][:12],
            "d41_mul_phi8": d41_mul_phi[8][:12],
            "euler_exps": {
                "d30_phi8": et_d30_phi8,
                "d41_phi8": et_d41_phi8,
                "def_div16": et_def_div16,
                "d30": et_d30,
                "d41": et_d41,
            },
            "def_pos_div16_f3_to_15": def_pos_shifted,
            "borwein_a_0_to_14": a_bor,
            "borwein_b_0_to_14": b_bor,
            "borwein_c0_0_to_14": c0_bor,
            "potts_c45": {
                "vac_0_plus_3": potts_vac,
                "h_2_5": potts_25,
                "h_2_3": potts_23,
                "h_1_15": potts_115,
            },
        },
        "part3_L4": {
            "num_orb4": num_orb4,
            "orb4_info": [
                {"orb4": o4, "min_h": reps4[o4][1], "size": orb4_sizes_sorted[o4], "parent_orb2": orb4_parent2[o4]}
                for o4 in range(num_orb4)
            ],
            "m4_max": m4_max,
            "first_split_m": first_split_m,
            "s10_duality_checks": s10_duality_checks,
            "l4_split_rows": l4_split_rows,
            "l4_parity_rows": l4_parity_rows,
        },
    }
    with open("<local-path>", "w") as fp:
        json.dump(out, fp, indent=2)


if __name__ == "__main__":
    main()
