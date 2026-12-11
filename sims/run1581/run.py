"""Run 1581 (Wave 23C, Pre-Registered Trial #9):
Phase 2 Gravity: Bare E10 Two-Body Entropic/Pairing Audit vs Explicitly Put-In Poisson Back-Reaction.

Pure Python 3.9 stdlib + tower/ ONLY.
Part (9a) uses exact integers and Fractions (float only for ln(mult) and stretch display).
Part (9b) uses exact unitary complex float64 discrete chiral walks + open-space FFT/convolution.
ZERO long dashes anywhere.
"""
import cmath
import json
import math
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, wires  # noqa: E402


# =====================================================================
# Part (9a) Helpers: Exact E8, E10, Peterson L=2, and 10x10 Matrices
# =====================================================================

def to_ten(x, L, f):
    fl = f + L
    return tuple(x[i] + fl * stack.DELTA[i] for i in range(8)) + (fl, L)


def from_ten(v):
    return (stack.xpart(v), stack.level(v), stack.frame10(v))


def form10_web(v1, v2):
    x1, L1, f1 = v1
    x2, L2, f2 = v2
    return e8.pair(x1, x2) - L1 * f2 - L2 * f1


def mirror10_web(r_web, w_web):
    c = form10_web(w_web, r_web)
    return (
        tuple(w_web[0][i] - c * r_web[0][i] for i in range(8)),
        w_web[1] - c * r_web[1],
        w_web[2] - c * r_web[2],
    )


def shift_web(u, v_web):
    x, L, f = v_web
    return (
        tuple(x[i] + L * u[i] for i in range(8)),
        L,
        f + e8.pair(x, u) + L * (e8.pair(u, u) // 2),
    )


def mat_mul(A, B):
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_of_mirror10_nodes(r_nodes):
    cols = [stack.mirror(stack.C10, 0, v) for v in []]  # unused
    del cols
    # Use r_nodes (10-tuple in node coords): s_r(v) = v - B10(v, r) * r
    basis = [tuple(1 if i == j else 0 for i in range(10)) for j in range(10)]
    out_cols = []
    for e in basis:
        c = stack.form(stack.C10, e, r_nodes)
        out_cols.append(tuple(e[i] - c * r_nodes[i] for i in range(10)))
    return [[out_cols[j][i] for j in range(10)] for i in range(10)]


def faddeev_leverrier_charpoly(M):
    """Exact integer characteristic polynomial det(t*I - M) = sum c_k t^k (list low->high)."""
    n = len(M)
    coeffs = [0] * (n + 1)
    coeffs[n] = 1
    B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        MB = mat_mul(M, B)
        tr = sum(MB[i][i] for i in range(n))
        ck = -tr // k
        assert ck * k == -tr
        coeffs[n - k] = ck
        if k < n:
            B = [[MB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return coeffs


def poly_div_linear(coeffs, r):
    """Divide poly (low->high) by (t - r) if divisible; return (quotient, rem)."""
    n = len(coeffs) - 1
    q = [0] * n
    rem = coeffs[n]
    q[n - 1] = rem
    for i in range(n - 1, 0, -1):
        rem = coeffs[i] + r * rem
        q[i - 1] = rem
    rem0 = coeffs[0] + r * rem
    return q, rem0


def poly_eval(coeffs, x):
    val = 0.0
    for c in reversed(coeffs):
        val = val * x + float(c)
    return val


def poly_str(coeffs):
    terms = []
    deg = len(coeffs) - 1
    for p in range(deg, -1, -1):
        c = coeffs[p]
        if c == 0:
            continue
        sign = "+" if c > 0 else "-"
        ac = abs(c)
        if p == 0:
            body = str(ac)
        elif p == 1:
            body = "t" if ac == 1 else f"{ac}*t"
        else:
            body = f"t^{p}" if ac == 1 else f"{ac}*t^{p}"
        if not terms:
            terms.append(body if c > 0 else f"-{body}")
        else:
            terms.append(f" {sign} {body}")
    return "".join(terms) if terms else "0"


def classify_10x10_boost(M):
    cp = faddeev_leverrier_charpoly(M)
    core = list(cp)
    m_plus1 = 0
    while len(core) > 1:
        q, rem = poly_div_linear(core, 1)
        if rem == 0:
            core = q
            m_plus1 += 1
        else:
            break
    m_minus1 = 0
    while len(core) > 1:
        q, rem = poly_div_linear(core, -1)
        if rem == 0:
            core = q
            m_minus1 += 1
        else:
            break

    # Check if core has real roots > 1 (Cauchy bound on roots)
    max_real = 1.0
    if len(core) > 1:
        deg = len(core) - 1
        bound = 1.0 + max(abs(c) for c in core[:-1]) / abs(core[-1])
        # Log-grid scan on [1.0, bound] to bracket real roots
        n_scan = 400
        xs = [math.exp(math.log(1.0) + i * math.log(bound) / n_scan) for i in range(n_scan + 1)]
        vals = [poly_eval(core, x) for x in xs]
        roots = []
        for i in range(n_scan):
            if vals[i] == 0.0:
                roots.append(xs[i])
            elif vals[i] * vals[i + 1] < 0.0:
                lo, hi = xs[i], xs[i + 1]
                flo = vals[i]
                for _ in range(100):
                    mid = 0.5 * (lo + hi)
                    fmid = poly_eval(core, mid)
                    if fmid == 0.0:
                        lo = hi = mid
                        break
                    if flo * fmid < 0.0:
                        hi = mid
                    else:
                        lo = mid
                        flo = fmid
                roots.append(0.5 * (lo + hi))
        # Also check close to 1.0 in case root is very near 1 or quadratic
        if deg == 2:
            a, b, c = core[2], core[1], core[0]
            disc = b * b - 4 * a * c
            if disc >= 0:
                max_real = (-b + math.sqrt(disc)) / (2.0 * a)
        elif roots:
            max_real = max(roots)

    return {
        "charpoly": cp,
        "mult_plus1": m_plus1,
        "mult_minus1": m_minus1,
        "core_poly": core,
        "core_deg": len(core) - 1,
        "core_poly_str": poly_str(core),
        "stretch_approx": max_real,
        "is_identity": (m_plus1 == 10),
    }


def build_e8_vectors_by_d(d_max=60):
    """Build explicit integer E8 vectors x_orth (pair8(x, r0)==0) and x_gen (pair8(x, r0)!=0)
    for every even d = 2..d_max using exact Bourbaki wire coordinates."""
    r0 = e8.node(0)
    orth_map = {}
    gen_map = {}

    # Search integer D8 wire vectors (w0..w7) with sum(w) even
    # For orth: B[0] . w / 2 = (w0 - w1 - w2 - w3 - w4 - w5 - w6 + w7)/2 == 0
    # Use 4 nonzero wires (w0, w1, w2, w3) plus orthogonal pair (w6 = w7 = k)
    # Note: B[0] . (w0, w1, w2, w3, 0, 0, k, k) / 2 = (w0 - w1 - w2 - w3)/2
    for w0 in range(-6, 7):
        for w1 in range(-6, 7):
            for w2 in range(-6, 7):
                for w3 in range(-6, 7):
                    if (w0 + w1 + w2 + w3) % 2 != 0:
                        continue
                    base_d = w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3
                    if base_d > d_max:
                        continue
                    g_val = (w0 - w1 - w2 - w3) // 2
                    for k in range(0, 6):
                        d = base_d + 2 * k * k
                        if d == 0 or d > d_max:
                            continue
                        if g_val == 0 and d not in orth_map:
                            x_f = wires.from_wires((w0, w1, w2, w3, 0, 0, k, k))
                            assert all(c.denominator == 1 for c in x_f)
                            x = tuple(int(c) for c in x_f)
                            assert e8.pair(x, x) == d
                            assert e8.pair(x, r0) == 0
                            orth_map[d] = x
                        elif g_val != 0:
                            if d not in gen_map or abs(g_val) > abs(gen_map[d][1]):
                                x_f = wires.from_wires((w0, w1, w2, w3, 0, 0, k, k))
                                assert all(c.denominator == 1 for c in x_f)
                                x = tuple(int(c) for c in x_f)
                                assert e8.pair(x, x) == d
                                assert e8.pair(x, r0) == g_val
                                gen_map[d] = (x, g_val)
    for d in range(2, d_max + 1, 2):
        assert d in orth_map, f"Missing orth E8 vector for d={d}"
        assert d in gen_map, f"Missing gen E8 vector for d={d}"
    return r0, orth_map, {d: v[0] for d, v in gen_map.items()}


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


def series_inv(a, deg):
    assert a[0] == 1
    out = [1] + [0] * deg
    la = len(a)
    for n in range(1, deg + 1):
        out[n] = -sum(a[k] * out[n - k] for k in range(1, min(n + 1, la)))
    return out


def build_phi(deg, step=1):
    phi = [1] + [0] * deg
    for k in range(step, deg + 1, step):
        for i in range(deg, k - 1, -1):
            phi[i] -= phi[i - k]
    return phi


def compute_L2_multiplicities_closed(q_max):
    """Exact E10 L=2 generating function F_{L2}(q) = (1/(q^2 phi(q)^8)) * (1 - phi(q^2)/phi(q^4))
    from run1562, returning list F_L2[0..q_max] where F_L2[m+1] = mult_{L=2}(M^2 = 2m)."""
    deg = q_max + 2
    phi1 = build_phi(deg, step=1)
    phi2 = build_phi(deg, step=2)
    phi4 = build_phi(deg, step=4)

    inv_phi1 = series_inv(phi1, deg)
    # inv_phi1^8
    inv_p8 = [1] + [0] * deg
    for _ in range(8):
        inv_p8 = series_mul(inv_p8, inv_phi1, deg)

    inv_phi4 = series_inv(phi4, deg)
    ratio = series_mul(phi2, inv_phi4, deg)
    num = [1 - ratio[0]] + [-ratio[k] for k in range(1, deg + 1)]
    assert num[0] == 0 and num[1] == 0
    g_shift = num[2:]  # (1 - phi(q^2)/phi(q^4)) / q^2
    f_l2 = series_mul(g_shift, inv_p8, q_max)
    return f_l2


def direct_peterson_L2_verify(m_max=10):
    """Independent direct E10 Peterson recursion at L=0, 1, 2 (orbit-reduced on E8 / 2 E8)
    for m = -1..m_max, cross-checking F_{L2}(q)."""
    # Simple Weyl-orbit verification using E8 vectors up to h = m_max + 2
    # At L=0: c0(k*delta) = sum_{d|k} 8/d; real roots have mult=1, c=1.
    # At L=1: every vector is W(E9)-conjugate to (0, 1, m); c1(m) = mult_1(m) (since L=1 is primitive)
    # Wait: compute L=1 directly from Peterson recursion with E8 roots up to h=m_max+1!
    # Build all E8 vectors of h(x) <= m_max + 2 via D8 cup (D8 + s0)
    # Actually at L=1, for beta = (0, 1, m): beta - gamma at L=0 is gamma = (x, 0, k),
    # so gamma' = (-x, 1, m - k) must have m' = (m - k) - h(x) >= -1 => h(x) <= m + 1 - k.
    # Since c_0(gamma) != 0 only if gamma = k*delta (h=0, k>=1) or gamma = (r, 0, k) (h=1, k>=0, r in ROOTS),
    # ONLY h(x) in {0, 1} enters L=0!
    rho10 = (0,) * 8  # we compute height directly in 10D node coords!
    del rho10

    def ht10(x, L, f):
        v = to_ten(x, L, f)
        return sum(v)

    def b10(x1, L1, f1, x2, L2, f2):
        return e8.pair(x1, x2) - L1 * f2 - L2 * f1

    def divs(n):
        return [d for d in range(1, n + 1) if n % d == 0]

    # L=0: gamma = (0, 0, k) for k >= 1 has c0 = 8 * sum_{d|k} 1/d;
    # and multiples s*(r, 0, k) for s >= 1 with c0 = 1/s (for k=0: 120 pos roots; for k>=1: 240 roots).
    pos_roots = [r for r in e8.ROOTS if sum(r) > 0]
    assert len(pos_roots) == 120
    c1 = {-1: F(1)}
    for m in range(0, m_max + 1):
        # beta = (0, 1, m)
        num = F(0)
        # gamma = (0, 0, k), gamma' = (0, 1, m - k) [ordered pair factor 2]
        for k in range(1, m + 2):
            c0_k = sum(F(8, d) for d in divs(k))
            pair_gg = -k * 1
            num += 2 * pair_gg * c0_k * c1[m - k]
        # gamma = s*(r, 0, k): m' = m - s*k - s^2 >= -1 => s^2 <= m + 1
        s_max = int(math.isqrt(m + 1))
        for s in range(1, s_max + 1):
            # k = 0: 120 pos roots, pair = -2*s^2, m' = m - s^2
            num += 2 * 120 * (-2 * s * s) * F(1, s) * c1[m - s * s]
            # k >= 1: 240 roots, m' = m - s*k - s^2 >= -1
            k_max = (m + 1 - s * s) // s
            for k in range(1, k_max + 1):
                pair_gg = -2 * s * s - s * k
                num += 2 * 240 * pair_gg * F(1, s) * c1[m - s * k - s * s]
        denom = b10((0,) * 8, 1, m, (0,) * 8, 1, m) - 2 * ht10((0,) * 8, 1, m)
        c1[m] = num / denom
        assert c1[m].denominator == 1, f"Non-integer c1[{m}]: {c1[m]}"

    # Now L=2: Q(E8)/2Q(E8) has 3 orbits: 0 (1), r (120), h2 (135).
    # Representative for orb 0: x0 = (0,)*8 (h=0); orb 1: r0 = e8.node(0) (h=1);
    # orb 2: h2 = sum of two orthogonal roots (h=2).
    r_rep = e8.node(0)
    r_orth = next(r for r in e8.ROOTS if e8.pair(r, r_rep) == 0)
    h2_rep = e8.add(r_rep, r_orth)
    assert e8.pair(h2_rep, h2_rep) == 4
    # Classify all 240 roots r by orbit of (x_rep - r) mod 2 Q(E8):
    # Note: (x - r) mod 2 Q(E8) has minimal h in {0, 1, 2}!
    # Actually: for any y in E8, orb(y):
    # - if all wires in y are even (or equivalently pair(y, w) even for all y' in E8? No: y in 2 Q(E8) iff y/2 in E8!)
    # - else if there exists r in ROOTS with (y - r)/2 in E8 -> orb 1;
    # - else -> orb 2!
    root_set = set(e8.ROOTS)

    def orb_of(y):
        if all(c % 2 == 0 for c in y):
            return 0
        for r in e8.ROOTS:
            if all((y[i] - r[i]) % 2 == 0 for i in range(8)):
                return 1
        return 2

    # Group 240 roots by (orb_of(x_rep - r), pair(x_rep, r)) for x_rep in {0, r_rep, h2_rep}
    # Use anti-dominant representatives (all pair(xrep, node_i) <= 0) and solve in (f, m) order
    # so every k=0 positive-root shift xrep - a has mp < m strictly!
    r_anti = tuple(-t for t in e8.THETA)
    assert e8.pair(r_anti, r_anti) == 2 and all(e8.pair(r_anti, e8.node(i)) <= 0 for i in range(8))
    # Find anti-dominant h=2 vector in E8
    r_anti2 = None
    for a in e8.ROOTS:
        cand = e8.add(r_anti, a)
        if e8.pair(cand, cand) == 4 and all(e8.pair(cand, e8.node(i)) <= 0 for i in range(8)):
            r_anti2 = cand
            break
    assert r_anti2 is not None and orb_of(r_anti2) == 2

    def orb_of_fast(y):
        return orb_of(y)

    reps = {0: ((0,) * 8, 0), 1: (r_anti, 1), 2: (r_anti2, 2)}

    # Also need L=1 + L=1 -> L=2!
    # Wait: for beta = (x, 2, f) with m = 2f - h(x) <= m_max:
    # Splitting beta = gamma + gamma' with gamma at L=1, gamma' at L=1:
    # gamma = (y, 1, f1), gamma' = (x - y, 1, f - f1).
    # Both must satisfy m1 = f1 - h(y) >= -1 and m2 = f - f1 - h(x - y) >= -1!
    # Thus h(y) + h(x - y) <= f + 2.
    # For m <= 8 (f <= 5), max h(y) <= 7. Even simpler: direct Peterson for m <= 6 (f <= 4)!
    # Let's build all E8 vectors with h(y) <= 6 via wires for direct L=1+L=1 verification up to m = 6!
    e8_by_h = {h: [] for h in range(0, 7)}
    # D8 integer vectors with sum w^2 <= 12
    # Wait: D8 + s0 half-integer vectors too!
    # Enumerate 2*wires in D8 (all even) and D8+s0 (all odd) with sum (2w)^2 <= 48:
    # To keep fast, only verify up to m_max_peterson = 5 (f <= 3, h(y) + h(x-y) <= 5 => h(y) <= 5, 2*w sum sq <= 40)
    # Wait: max_w for sum_8 (2w)^2 <= 40: |2w| <= 6! Recursively enumerate 8 coords with sum sq <= 40.
    vecs_2w = []

    def rec(idx, rem_sq, parity, cur):
        if idx == 8:
            if parity == 0:  # sum(2w) mod 4 == 0 for D8, or sum(w_odd) mod 4?
                # Wait: in E8 wire coords: either all 2w are even with sum(w) even (so sum(2w) % 4 == 0)
                # OR all 2w are odd with sum((2w)/2) in Z? No, s0 = (1/2,...,1/2) has 2*s0 = (1,...,1), sum=8%4==0!
                # Changing any 2w_i by +-2 changes sum(2w) by +-2, changing parity of sum(w)!
                # So in BOTH D8 and D8+s0, sum(2w) % 4 == 0!
                vecs_2w.append(tuple(cur))
            return
        step_vals = range(-6, 7, 2) if idx > 0 or True else None
        del step_vals
        # Choose even or odd based on cur[0] if idx > 0
        if idx == 0:
            for v in range(-6, 7):
                if v * v <= rem_sq:
                    cur.append(v)
                    rec(1, rem_sq - v * v, (v % 4), cur)
                    cur.pop()
        else:
            p0 = cur[0] & 1
            for v in range(-6 + p0, 7, 2):
                if v * v <= rem_sq:
                    cur.append(v)
                    rec(idx + 1, rem_sq - v * v, (parity + v) % 4, cur)
                    cur.pop()

    rec(0, 40, 0, [])
    # Convert 2*wire to E8 node vectors
    e8_h_vecs = {}
    for w2 in vecs_2w:
        h = sum(c * c for c in w2) // 8
        assert sum(c * c for c in w2) % 8 == 0
        if h <= 5:
            xf = wires.from_wires([F(c, 2) for c in w2])
            x = tuple(int(c) for c in xf)
            e8_h_vecs.setdefault(h, []).append(x)

    assert len(e8_h_vecs[0]) == 1 and len(e8_h_vecs[1]) == 240 and len(e8_h_vecs[2]) == 2160

    c2 = {(0, -4): F(1, 2), (1, -1): F(1)}
    all_e8_le5 = [(h, y) for h in range(6) for y in e8_h_vecs[h]]
    e8_set_le5 = {y: h for h, y in all_e8_le5}

    mult2_pet = {(1, -1): 1}
    targets = []
    for m in range(0, 6):
        for orb in (0, 1, 2):
            xrep, hx = reps[orb]
            if (m + hx) % 2 == 0 and (m + hx) // 2 >= 0:
                targets.append(((m + hx) // 2, m, orb, xrep, hx))
    targets.sort()
    for f, m, orb, xrep, hx in targets:
            # Run Peterson recursion for beta = (xrep, 2, f)
            num = F(0)
            # 1) L=0 + L=2 [ordered pair factor 2]:
            # gamma = (0, 0, k), gamma' = (xrep, 2, f - k) -> m' = m - 2k
            for k in range(1, (m + 4) // 2 + 1):
                mp = m - 2 * k
                if (orb, mp) in c2:
                    c0_k = sum(F(8, d) for d in divs(k))
                    pair_gg = -2 * k
                    num += 2 * pair_gg * c0_k * c2[(orb, mp)]
            # s*(r, 0, k) for s >= 1 (120 pos_roots at k=0; 240 roots at k>=1)
            for s in (1, 2, 3):
                for r in pos_roots:
                    pxr = e8.pair(xrep, r)
                    mp = m - s * s + s * pxr
                    o2 = orb if (s % 2 == 0) else orb_of(e8.sub(xrep, r))
                    if (o2, mp) in c2:
                        pair_gg = s * pxr - 2 * s * s
                        num += 2 * pair_gg * F(1, s) * c2[(o2, mp)]
                for r in e8.ROOTS:
                    pxr = e8.pair(xrep, r)
                    o2 = orb if (s % 2 == 0) else orb_of(e8.sub(xrep, r))
                    k_max = (m - s * s + s * pxr + 4) // (2 * s)
                    for k in range(1, k_max + 1):
                        mp = m - 2 * s * k - s * s + s * pxr
                        if (o2, mp) in c2:
                            pair_gg = s * pxr - 2 * s * s - 2 * s * k
                            num += 2 * pair_gg * F(1, s) * c2[(o2, mp)]
            # 2) L=1 + L=1:
            for hy, y in all_e8_le5:
                xy = e8.sub(xrep, y)
                if xy not in e8_set_le5:
                    continue
                hxy = e8_set_le5[xy]
                if hy + hxy > f + 2:
                    continue
                for f1 in range(hy - 1, f - hxy + 2):
                    m1 = f1 - hy
                    m2 = (f - f1) - hxy
                    pair_gg = e8.pair(y, xy) - f1 - (f - f1)
                    num += pair_gg * c1[m1] * c1[m2]

            denom = b10(xrep, 2, f, xrep, 2, f) - 2 * ht10(xrep, 2, f)
            cval = num / denom
            c2[(orb, m)] = cval
            if orb == 0 and m % 4 == 0 and (m // 4) >= -1 and (f % 2 == 0):
                mval = cval - F(1, 2) * c1[m // 4]
            else:
                mval = cval
            assert mval.denominator == 1, f"Non-integer mult2 at orb={orb}, m={m}: {mval}"
            mult2_pet[(orb, m)] = int(mval)
    return mult2_pet


def run_part_9a():
    print("\n=== PART (9a): BARE E10 TWO-PLACE / TWO-BODY AUDIT ===")
    r0, orth_map, gen_map = build_e8_vectors_by_d(60)
    f_l2 = compute_L2_multiplicities_closed(260)
    pet_verify = direct_peterson_L2_verify(m_max=10)

    # Cross-check F_L2 against direct Peterson for m = -1..5
    for (orb, m), mval in sorted(pet_verify.items()):
        assert mval == f_l2[m + 1], f"Peterson mismatch at orb={orb}, m={m}: {mval} != {f_l2[m+1]}"
    print(f"Verified F_L2 against direct E10 Peterson recursion for m=-1..5 across all valid orbits ({len(pet_verify)} checks).")
    print("F_L2[0..9] (m=-1..8):", f_l2[:10])

    # Load sims/run1562/results.json F_L2_q0_to_q80 to cross-check
    with open("<local-path>") as fh:
        r1562 = json.load(fh)
    f_1562 = r1562["part1_L2"]["F_L2_q0_to_q80"]
    assert f_l2[:len(f_1562)] == f_1562, "Mismatch vs sims/run1562/results.json!"
    print(f"Exact match with sims/run1562/results.json F_L2_q0_to_q80 ({len(f_1562)} terms).")

    # (i)-(iii) Two level-1 places p(0) and p(x) for d = 2..60
    p0 = ((0,) * 8, 1, -1)
    assert form10_web(p0, p0) == 2

    target_ds = {2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36}
    places_rows = []
    asymp_slope = 2.0 * math.pi * math.sqrt(2.0 / 3.0)

    for d in range(2, 61, 2):
        x = orth_map[d]
        px = (x, 1, d // 2 - 1)
        assert form10_web(px, px) == 2
        b_pair = form10_web(p0, px)
        assert b_pair == 2 - d // 2
        vx = (x, 2, d // 2 - 2)
        m2_val = -form10_web(vx, vx)
        assert m2_val == d - 8
        m_idx = m2_val // 2
        if m_idx < -1:
            mult = 0
            S_val = None
            S_over_r = None
        else:
            mult = f_l2[m_idx + 1]
            S_val = math.log(mult)
            S_over_r = S_val / math.sqrt(d)

        places_rows.append({
            "d": d,
            "r": math.sqrt(d),
            "B10_p0_px": b_pair,
            "neg_B10": -b_pair,
            "M2_composite": m2_val,
            "m": m_idx,
            "mult_L2": mult,
            "S": S_val,
            "S_over_r": S_over_r,
            "in_highlight_set": (d in target_ds),
        })

    # Compute discrete entropic force F_ent(r) = dS/dr across d = 8..60
    for idx in range(len(places_rows)):
        row = places_rows[idx]
        if row["S"] is None:
            row["F_ent_fwd"] = None
            row["F_ent_cent"] = None
            continue
        if idx + 1 < len(places_rows) and places_rows[idx + 1]["S"] is not None:
            nxt = places_rows[idx + 1]
            row["F_ent_fwd"] = (nxt["S"] - row["S"]) / (nxt["r"] - row["r"])
        else:
            row["F_ent_fwd"] = None
        if idx > 0 and idx + 1 < len(places_rows) and places_rows[idx - 1]["S"] is not None:
            prv = places_rows[idx - 1]
            nxt = places_rows[idx + 1]
            row["F_ent_cent"] = (nxt["S"] - prv["S"]) / (nxt["r"] - prv["r"])
        else:
            row["F_ent_cent"] = None

    # Also check asymptotic S(r)/r at d = 80..500
    asymp_checks = []
    for d in (80, 100, 140, 200, 300, 400, 500):
        m_idx = (d - 8) // 2
        mult = f_l2[m_idx + 1]
        mult_next = f_l2[m_idx + 2]
        r = math.sqrt(d)
        r_next = math.sqrt(d + 2)
        S_val = math.log(mult)
        F_fwd = (math.log(mult_next) - S_val) / (r_next - r)
        asymp_checks.append({
            "d": d, "r": r, "M2": d - 8,
            "S": S_val, "S_over_r": S_val / r,
            "F_ent_fwd": F_fwd,
            "ratio_to_2pi_sqrt_2_3": (S_val / r) / asymp_slope,
        })

    print("\n--- Two-Place Table (selected d) ---")
    for row in places_rows:
        if row["in_highlight_set"] or row["d"] in (40, 48, 60):
            s_str = f"{row['S']:.6f}" if row["S"] is not None else "undef"
            f_str = f"{row['F_ent_fwd']:.6f}" if row["F_ent_fwd"] is not None else "n/a"
            sr_str = f"{row['S_over_r']:.6f}" if row["S_over_r"] is not None else "n/a"
            print(f"  d={row['d']:2d} r={row['r']:.4f} -B10={row['neg_B10']:2d} M^2={row['M2_composite']:3d} "
                  f"mult={row['mult_L2']:14d} S={s_str:>10s} F_fwd={f_str:>9s} S/r={sr_str:>8s}")
    print(f"Asymptotic target 2*pi*sqrt(2/3) = {asymp_slope:.8f}; at d=500: S/r = {asymp_checks[-1]['S_over_r']:.8f}, F_fwd = {asymp_checks[-1]['F_ent_fwd']:.8f}")

    # (iv) Two timelike bodies b1 = (0, 1, 1) and b2(x) = T_x(b1) = (x, 1, 1 + d/2)
    b1 = ((0,) * 8, 1, 1)
    a1 = (r0, 0, 1)
    a2 = (e8.neg(r0), 1, 0)
    assert form10_web(a1, a1) == 2 and form10_web(a2, a2) == 2 and form10_web(a1, a2) == -3
    assert tuple(a1[i] + a2[i] if isinstance(a1[i], int) else e8.add(a1[0], a2[0]) for i in range(3)) == b1

    Ma1 = mat_of_mirror10_nodes(to_ten(*a1))
    Ma2 = mat_of_mirror10_nodes(to_ten(*a2))
    Bb1 = mat_mul(Ma1, Ma2)
    Bb1_inv = mat_mul(Ma2, Ma1)
    I10 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    assert mat_mul(Bb1, Bb1_inv) == I10

    bodies_rows = []
    body_ds = [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36]
    for d in body_ds:
        # Entropy only depends on d
        b2_m2 = 8 + d
        m_idx = b2_m2 // 2
        mult = f_l2[m_idx + 1]
        S_val = math.log(mult)
        r = math.sqrt(d)

        if d == 0:
            comm_orth_info = {"stretch_approx": 1.0, "core_poly_str": "1", "is_identity": True}
            comm_gen_info = {"stretch_approx": 1.0, "core_poly_str": "1", "is_identity": True}
            g_gen = 0
        else:
            xo = orth_map[d]
            xg = gen_map[d]
            g_gen = e8.pair(xg, r0)

            def comm_stretch_for(x):
                b2x = shift_web(x, b1)
                assert b2x == (x, 1, 1 + d // 2)
                assert form10_web(b1, b2x) == -2 - d // 2
                assert -form10_web((e8.add(b1[0], b2x[0]), 2, 2 + d // 2),
                                   (e8.add(b1[0], b2x[0]), 2, 2 + d // 2)) == 8 + d
                ta1 = shift_web(x, a1)
                ta2 = shift_web(x, a2)
                Mta1 = mat_of_mirror10_nodes(to_ten(*ta1))
                Mta2 = mat_of_mirror10_nodes(to_ten(*ta2))
                Bb2 = mat_mul(Mta1, Mta2)
                Bb2_inv = mat_mul(Mta2, Mta1)
                C = mat_mul(mat_mul(Bb1, Bb2), mat_mul(Bb1_inv, Bb2_inv))
                return classify_10x10_boost(C)

            comm_orth_info = comm_stretch_for(xo)
            comm_gen_info = comm_stretch_for(xg)

        # Also check M(0, x) = s_{p(0)} * s_{p(x)} stretch for places
        if d == 0:
            m0x_stretch = 1.0
        else:
            px = (orth_map[d], 1, d // 2 - 1)
            Mp0 = mat_of_mirror10_nodes(to_ten(*p0))
            Mpx = mat_of_mirror10_nodes(to_ten(*px))
            m0x_stretch = classify_10x10_boost(mat_mul(Mp0, Mpx))["stretch_approx"]

        bodies_rows.append({
            "d": d,
            "r": r,
            "B10_b1_b2": -2 - d // 2,
            "M2_b1_plus_b2": 8 + d,
            "mult_L2": mult,
            "S12": S_val,
            "S12_over_r": (S_val / r) if d > 0 else None,
            "comm_orth_stretch": comm_orth_info["stretch_approx"],
            "comm_orth_core": comm_orth_info["core_poly_str"],
            "comm_gen_g": g_gen,
            "comm_gen_stretch": comm_gen_info["stretch_approx"],
            "comm_gen_core": comm_gen_info["core_poly_str"],
            "place_pair_M0x_stretch": m0x_stretch,
        })

    # Compute dS12/dr
    for idx in range(1, len(bodies_rows)):
        if idx + 1 < len(bodies_rows):
            bodies_rows[idx]["dS12_dr_fwd"] = (bodies_rows[idx + 1]["S12"] - bodies_rows[idx]["S12"]) / (bodies_rows[idx + 1]["r"] - bodies_rows[idx]["r"])
        else:
            bodies_rows[idx]["dS12_dr_fwd"] = None

    # Fit log(stretch) vs log(r) for [Bb1, Bb2(x_orth)] over d >= 10
    xs_fit = [math.log(row["r"]) for row in bodies_rows if row["d"] >= 10]
    ys_fit = [math.log(row["comm_orth_stretch"]) for row in bodies_rows if row["d"] >= 10]
    mx = sum(xs_fit) / len(xs_fit)
    my = sum(ys_fit) / len(ys_fit)
    slope_stretch = sum((x - mx) * (y - my) for x, y in zip(xs_fit, ys_fit)) / sum((x - mx) ** 2 for x in xs_fit)

    print("\n--- Two-Body Table (b1=(0,1,1), b2=T_x(b1)) ---")
    for row in bodies_rows:
        print(f"  d={row['d']:2d} M2={row['M2_b1_plus_b2']:2d} mult={row['mult_L2']:14d} S12={row['S12']:8.4f} "
              f"comm_orth={row['comm_orth_stretch']:12.3f} comm_gen(g={row['comm_gen_g']:+d})={row['comm_gen_stretch']:12.3f}")
    print(f"Power-law slope of [B_b1, B_b2(x_orth)] stretch vs r (d>=10): r^{slope_stretch:.4f}")

    return {
        "asymp_2pi_sqrt_2_over_3": asymp_slope,
        "F_L2_first15": f_l2[:15],
        "places_rows": places_rows,
        "asymp_checks": asymp_checks,
        "bodies_rows": bodies_rows,
        "comm_orth_stretch_r_power": slope_stretch,
    }


# =====================================================================
# Part (9b) Helpers: 1D & 2D Chiral Walks + Self-Consistent Poisson
# =====================================================================

def fit_quadratic_accel(ts, dx_vals):
    """Fit dx(t) = 0.5 * a * t^2 by least squares (zero-intercept) and return (a, r2)."""
    xs = [0.5 * t * t for t in ts]
    num = sum(x * y for x, y in zip(xs, dx_vals))
    den = sum(x * x for x in xs)
    a = num / den
    mean_y = sum(dx_vals) / len(dx_vals)
    ss_tot = sum((y - mean_y) ** 2 for y in dx_vals)
    ss_res = sum((y - a * x) ** 2 for x, y in zip(xs, dx_vals))
    r2 = 1.0 - (ss_res / ss_tot) if ss_tot > 1e-30 else 1.0
    return a, r2


def fit_power_law(Rs, accels):
    """Fit ln|a(R)| = c - p * ln(R), returning (p, r2)."""
    lx = [math.log(R) for R in Rs]
    ly = [math.log(abs(a)) for a in accels]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    p = -sum((x - mx) * (y - my) for x, y in zip(lx, ly)) / sum((x - mx) ** 2 for x in lx)
    c = my + p * mx
    ss_tot = sum((y - my) ** 2 for y in ly)
    ss_res = sum((y - (c - p * x)) ** 2 for x, y in zip(lx, ly))
    r2 = 1.0 - (ss_res / ss_tot) if ss_tot > 1e-30 else 1.0
    return p, r2


def fft1d_inplace(a, inverse=False):
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    sign = 2.0 if inverse else -2.0
    length = 2
    while length <= n:
        ang = sign * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        half = length >> 1
        for i in range(0, n, length):
            w = 1.0 + 0j
            for k in range(half):
                u = a[i + k]
                v = a[i + k + half] * w
                a[i + k] = u + v
                a[i + k + half] = u - v
                w *= wlen
        length <<= 1
    if inverse:
        inv_n = 1.0 / n
        for i in range(n):
            a[i] *= inv_n
    return a


def fft2d_inplace(grid, inverse=False):
    nx = len(grid)
    ny = len(grid[0])
    for r in range(nx):
        fft1d_inplace(grid[r], inverse=inverse)
    for c in range(ny):
        col = [grid[r][c] for r in range(nx)]
        fft1d_inplace(col, inverse=inverse)
        for r in range(nx):
            grid[r][c] = col[r]
    return grid


# --- 1D Chiral Walk + Self-Consistent Poisson ---

def make_1d_kernel_fft(N, kernel_name, g, a_soft=1.0):
    """Build zero-padded length 2*N FFT of open-space kernel K(dx), or length N for periodic 1D Poisson."""
    if kernel_name == "1D_poisson_periodic":
        # Exact DFT multiplier for Phi'' = g (rho - 1/N): Phi_hat[m] = -g/(4 sin^2(pi m / N)) rho_hat[m]
        mult = [0.0 + 0j] * N
        for m in range(1, N):
            s = math.sin(math.pi * m / N)
            mult[m] = complex(-g / (4.0 * s * s), 0.0)
        return ("periodic", mult)

    M = 2 * N
    karr = [0.0 + 0j] * M
    for dx in range(-N + 1, N):
        idx = dx % M
        r2 = float(dx * dx)
        if kernel_name == "3D_1_over_r":
            val = -g / math.sqrt(r2 + a_soft * a_soft)
        elif kernel_name == "2D_ln_r":
            val = 0.5 * g * (math.log(r2 + a_soft * a_soft) - math.log(N * N + a_soft * a_soft))
        elif kernel_name == "8D_1_over_r6":
            val = -g / ((r2 + a_soft * a_soft) ** 3)
        elif kernel_name == "1D_poisson_open":
            val = 0.5 * g * (abs(dx) - 0.5 * N)
        else:
            raise ValueError(kernel_name)
        karr[idx] = complex(val, 0.0)
    fft1d_inplace(karr, inverse=False)
    return ("open_pad", karr)


def compute_phi_1d(rho, kdata):
    N = len(rho)
    mode, kfft = kdata
    if mode == "periodic":
        arr = [complex(r, 0.0) for r in rho]
        fft1d_inplace(arr, inverse=False)
        for i in range(N):
            arr[i] *= kfft[i]
        fft1d_inplace(arr, inverse=True)
        return [z.real for z in arr]
    M = 2 * N
    arr = [complex(rho[i], 0.0) if i < N else 0.0 + 0j for i in range(M)]
    fft1d_inplace(arr, inverse=False)
    for i in range(M):
        arr[i] *= kfft[i]
    fft1d_inplace(arr, inverse=True)
    return [arr[i].real for i in range(N)]


def run_1d_experiment(N, R, T_max, kernel_name, g, mode="full", theta_0=math.pi / 3.0, m_mass=1.0, w=1.0, a_soft=1.0):
    half = N // 2
    x_coords = [i - half for i in range(N)]
    xA0 = -0.5 * R
    xB0 = +0.5 * R

    # Stationary (<k> = 0) +E Gaussian packets: u_+ = (1, 1)/sqrt(2)
    inv_rt2 = 1.0 / math.sqrt(2.0)
    psi0 = [0.0 + 0j] * N
    psi1 = [0.0 + 0j] * N
    for i, x in enumerate(x_coords):
        ampA = math.exp(-((x - xA0) ** 2) / (4.0 * w * w))
        ampB = math.exp(-((x - xB0) ** 2) / (4.0 * w * w))
        # Normalize each branch cleanly after
        amp = ampA + ampB
        psi0[i] = complex(amp * inv_rt2, 0.0)
        psi1[i] = complex(amp * inv_rt2, 0.0)
    norm0 = math.sqrt(sum((z.real * z.real + z.imag * z.imag) for z in psi0) +
                      sum((z.real * z.real + z.imag * z.imag) for z in psi1))
    inv_n0 = 1.0 / norm0
    psi0 = [z * inv_n0 for z in psi0]
    psi1 = [z * inv_n0 for z in psi1]

    kdata = make_1d_kernel_fft(N, kernel_name, g, a_soft=a_soft) if g != 0.0 else None
    c0 = math.cos(theta_0)

    def measure(p0, p1):
        rho = [abs(p0[i]) ** 2 + abs(p1[i]) ** 2 for i in range(N)]
        tot = sum(rho)
        com = sum(x_coords[i] * rho[i] for i in range(N)) / tot
        wA = sum(rho[i] for i in range(half))
        wB = sum(rho[i] for i in range(half + 1, N))
        xA = sum(x_coords[i] * rho[i] for i in range(half)) / wA
        xB = sum(x_coords[i] * rho[i] for i in range(half + 1, N)) / wB
        return rho, tot, com, xA, xB

    rho, tot0, com0, xA_init, xB_init = measure(psi0, psi1)
    max_norm_err = abs(tot0 - 1.0)
    max_com_err = abs(com0)
    traj = [{"t": 0, "xA": xA_init, "xB": xB_init, "dxA": 0.0, "dxB": 0.0, "norm": tot0, "com": com0}]

    for t in range(1, T_max + 1):
        if g == 0.0:
            phi = [0.0] * N
        else:
            phi = compute_phi_1d(rho, kdata)

        # Strang splitting: P_half @ S @ C(theta(x)) @ P_half
        if mode == "coin_only" or g == 0.0:
            ph0, ph1 = psi0, psi1
        else:
            ph0 = [psi0[i] * cmath.exp(complex(0.0, -0.5 * m_mass * phi[i])) for i in range(N)]
            ph1 = [psi1[i] * cmath.exp(complex(0.0, -0.5 * m_mass * phi[i])) for i in range(N)]

        # Local coin C(theta(x)) = [[cos t, -i sin t], [-i sin t, cos t]]
        c0_arr = [0.0 + 0j] * N
        c1_arr = [0.0 + 0j] * N
        for i in range(N):
            if mode == "phase_only" or g == 0.0:
                th = theta_0
            elif mode == "fast_well":
                cloc = max(0.02, min(0.99, c0 * (1.0 - phi[i])))
                th = math.acos(cloc)
            else:
                cloc = max(0.02, min(0.99, c0 * (1.0 + phi[i])))
                th = math.acos(cloc)
            ct = math.cos(th)
            st = math.sin(th)
            a, b = ph0[i], ph1[i]
            c0_arr[i] = ct * a - 1j * st * b
            c1_arr[i] = -1j * st * a + ct * b

        # Shift S: psi0_new[x] = c0[x-1], psi1_new[x] = c1[x+1]
        s0 = [c0_arr[(i - 1) % N] for i in range(N)]
        s1 = [c1_arr[(i + 1) % N] for i in range(N)]

        if mode == "coin_only" or g == 0.0:
            psi0, psi1 = s0, s1
        else:
            psi0 = [s0[i] * cmath.exp(complex(0.0, -0.5 * m_mass * phi[i])) for i in range(N)]
            psi1 = [s1[i] * cmath.exp(complex(0.0, -0.5 * m_mass * phi[i])) for i in range(N)]

        rho, tot, com, xA, xB = measure(psi0, psi1)
        max_norm_err = max(max_norm_err, abs(tot - 1.0))
        max_com_err = max(max_com_err, abs(com))
        traj.append({
            "t": t, "xA": xA, "xB": xB,
            "dxA": xA - xA_init, "dxB": xB - xB_init,
            "norm": tot, "com": com,
        })

    return {
        "R": R, "kernel": kernel_name, "g": g, "mode": mode,
        "xA_init": xA_init, "xB_init": xB_init,
        "max_norm_err": max_norm_err, "max_com_err": max_com_err,
        "dxA_t4": traj[4]["dxA"], "dxB_t4": traj[4]["dxB"],
        "dxA_final": traj[-1]["dxA"], "dxB_final": traj[-1]["dxB"],
        "traj": traj,
    }


# --- 2D Chiral Walk + Self-Consistent Poisson ---

def make_2d_kernel_fft(Nx, Ny, kernel_name, g, a_soft=1.0):
    Mx, My = 2 * Nx, 2 * Ny
    grid = [[0.0 + 0j for _ in range(My)] for _ in range(Mx)]
    L_sq = float(Nx * Nx + Ny * Ny)
    for dx in range(-Nx + 1, Nx):
        ix = dx % Mx
        for dy in range(-Ny + 1, Ny):
            iy = dy % My
            r2 = float(dx * dx + dy * dy)
            if kernel_name == "3D_1_over_r":
                val = -g / math.sqrt(r2 + a_soft * a_soft)
            elif kernel_name == "2D_ln_r":
                val = 0.5 * g * (math.log(r2 + a_soft * a_soft) - math.log(L_sq + a_soft * a_soft))
            elif kernel_name == "8D_1_over_r6":
                val = -g / ((r2 + a_soft * a_soft) ** 3)
            else:
                raise ValueError(kernel_name)
            grid[ix][iy] = complex(val, 0.0)
    fft2d_inplace(grid, inverse=False)
    return grid


def compute_phi_2d(rho, kfft, Nx, Ny):
    Mx, My = 2 * Nx, 2 * Ny
    arr = [[complex(rho[x][y], 0.0) if (x < Nx and y < Ny) else 0.0 + 0j for y in range(My)] for x in range(Mx)]
    fft2d_inplace(arr, inverse=False)
    for x in range(Mx):
        row_a = arr[x]
        row_k = kfft[x]
        for y in range(My):
            row_a[y] *= row_k[y]
    fft2d_inplace(arr, inverse=True)
    return [[arr[x][y].real for y in range(Ny)] for x in range(Nx)]


def shift_x_2d(p0, p1, Nx, Ny):
    """S_x(k_x) = R_x^dag diag(e^{-ik_x}, e^{+ik_x}) R_x, R_x = (1/sqrt(2))[[1,-1],[1,1]]."""
    a = [[0.0 + 0j] * Ny for _ in range(Nx)]
    b = [[0.0 + 0j] * Ny for _ in range(Nx)]
    inv_rt2 = 1.0 / math.sqrt(2.0)
    for x in range(Nx):
        r0, r1 = p0[x], p1[x]
        ax, bx = a[x], b[x]
        for y in range(Ny):
            u, v = r0[y], r1[y]
            ax[y] = (u - v) * inv_rt2
            bx[y] = (u + v) * inv_rt2
    out0 = [[0.0 + 0j] * Ny for _ in range(Nx)]
    out1 = [[0.0 + 0j] * Ny for _ in range(Nx)]
    for x in range(Nx):
        am = a[(x - 1) % Nx]
        bp = b[(x + 1) % Nx]
        o0, o1 = out0[x], out1[x]
        for y in range(Ny):
            au, bv = am[y], bp[y]
            o0[y] = (au + bv) * inv_rt2
            o1[y] = (-au + bv) * inv_rt2
    return out0, out1


def shift_y_2d(p0, p1, Nx, Ny):
    """S_y(k_y) = R_y^dag diag(e^{-ik_y}, e^{+ik_y}) R_y, R_y = (1/sqrt(2))[[1,i],[i,1]]."""
    a = [[0.0 + 0j] * Ny for _ in range(Nx)]
    b = [[0.0 + 0j] * Ny for _ in range(Nx)]
    inv_rt2 = 1.0 / math.sqrt(2.0)
    for x in range(Nx):
        r0, r1 = p0[x], p1[x]
        ax, bx = a[x], b[x]
        for y in range(Ny):
            u, v = r0[y], r1[y]
            ax[y] = (u + 1j * v) * inv_rt2
            bx[y] = (1j * u + v) * inv_rt2
    out0 = [[0.0 + 0j] * Ny for _ in range(Nx)]
    out1 = [[0.0 + 0j] * Ny for _ in range(Nx)]
    for x in range(Nx):
        ax, bx = a[x], b[x]
        o0, o1 = out0[x], out1[x]
        for y in range(Ny):
            au = ax[(y - 1) % Ny]
            bv = bx[(y + 1) % Ny]
            o0[y] = (au - 1j * bv) * inv_rt2
            o1[y] = (-1j * au + bv) * inv_rt2
    return out0, out1


def run_2d_experiment(Nx, Ny, R, T_max, kfft, g, mode="full", theta_0=math.pi / 3.0, m_mass=1.0, w=1.0):
    hx, hy = Nx // 2, Ny // 2
    xA0, xB0 = -0.5 * R, +0.5 * R

    # Stationary (<k> = 0) +E Gaussian packets: u_+ = (1, 0)^T
    p0 = [[0.0 + 0j] * Ny for _ in range(Nx)]
    p1 = [[0.0 + 0j] * Ny for _ in range(Nx)]
    norm_sq = 0.0
    for ix in range(Nx):
        x = ix - hx
        for iy in range(Ny):
            y = iy - hy
            amp = math.exp(-((x - xA0) ** 2 + y * y) / (4.0 * w * w)) + math.exp(-((x - xB0) ** 2 + y * y) / (4.0 * w * w))
            p0[ix][iy] = complex(amp, 0.0)
            norm_sq += amp * amp
    inv_n0 = 1.0 / math.sqrt(norm_sq)
    for ix in range(Nx):
        for iy in range(Ny):
            p0[ix][iy] *= inv_n0

    c0 = math.cos(theta_0)

    def measure(q0, q1):
        rho = [[0.0] * Ny for _ in range(Nx)]
        tot = 0.0
        com_x = 0.0
        com_y = 0.0
        wA = 0.0
        wB = 0.0
        xA_num = 0.0
        xB_num = 0.0
        for ix in range(Nx):
            x = ix - hx
            r_row = rho[ix]
            q0_row, q1_row = q0[ix], q1[ix]
            row_sum = 0.0
            for iy in range(Ny):
                y = iy - hy
                u, v = q0_row[iy], q1_row[iy]
                val = u.real * u.real + u.imag * u.imag + v.real * v.real + v.imag * v.imag
                r_row[iy] = val
                row_sum += val
                com_y += y * val
            tot += row_sum
            com_x += x * row_sum
            if x < 0:
                wA += row_sum
                xA_num += x * row_sum
            elif x > 0:
                wB += row_sum
                xB_num += x * row_sum
        return rho, tot, com_x / tot, com_y / tot, xA_num / wA, xB_num / wB

    rho, tot0, cx0, cy0, xA_init, xB_init = measure(p0, p1)
    max_norm_err = abs(tot0 - 1.0)
    max_comx_err = abs(cx0)
    max_comy_err = abs(cy0)
    traj = [{"t": 0, "xA": xA_init, "xB": xB_init, "dxA": 0.0, "dxB": 0.0, "norm": tot0, "com_x": cx0, "com_y": cy0}]

    for t in range(1, T_max + 1):
        if g == 0.0:
            phi = None
        else:
            phi = compute_phi_2d(rho, kfft, Nx, Ny)

        # Strang splitting: P_half @ C_z(theta/2) @ S_y @ S_x @ S_x @ S_y @ C_z(theta/2) @ P_half
        # Note: C_z(theta/2) = diag(e^{-i theta/2}, e^{+i theta/2})
        if g == 0.0:
            th_grid = None
            e_m_th = cmath.exp(complex(0.0, -0.5 * theta_0))
            e_p_th = cmath.exp(complex(0.0, +0.5 * theta_0))
            for ix in range(Nx):
                for iy in range(Ny):
                    p0[ix][iy] *= e_m_th
                    p1[ix][iy] *= e_p_th
        else:
            th_grid = [[0.0] * Ny for _ in range(Nx)]
            for ix in range(Nx):
                for iy in range(Ny):
                    ph = phi[ix][iy]
                    if mode == "phase_only":
                        th = theta_0
                    else:
                        cloc = max(0.02, min(0.99, c0 * (1.0 + ph)))
                        th = math.acos(cloc)
                    th_grid[ix][iy] = th
                    ph_ang = 0.0 if mode == "coin_only" else -0.5 * m_mass * ph
                    p0[ix][iy] *= cmath.exp(complex(0.0, ph_ang - 0.5 * th))
                    p1[ix][iy] *= cmath.exp(complex(0.0, ph_ang + 0.5 * th))

        p0, p1 = shift_y_2d(p0, p1, Nx, Ny)
        p0, p1 = shift_x_2d(p0, p1, Nx, Ny)
        p0, p1 = shift_x_2d(p0, p1, Nx, Ny)
        p0, p1 = shift_y_2d(p0, p1, Nx, Ny)

        if g == 0.0:
            for ix in range(Nx):
                for iy in range(Ny):
                    p0[ix][iy] *= e_m_th
                    p1[ix][iy] *= e_p_th
        else:
            for ix in range(Nx):
                for iy in range(Ny):
                    th = th_grid[ix][iy]
                    ph_ang = 0.0 if mode == "coin_only" else -0.5 * m_mass * phi[ix][iy]
                    p0[ix][iy] *= cmath.exp(complex(0.0, ph_ang - 0.5 * th))
                    p1[ix][iy] *= cmath.exp(complex(0.0, ph_ang + 0.5 * th))

        rho, tot, cx, cy, xA, xB = measure(p0, p1)
        max_norm_err = max(max_norm_err, abs(tot - 1.0))
        max_comx_err = max(max_comx_err, abs(cx))
        max_comy_err = max(max_comy_err, abs(cy))
        traj.append({
            "t": t, "xA": xA, "xB": xB,
            "dxA": xA - xA_init, "dxB": xB - xB_init,
            "norm": tot, "com_x": cx, "com_y": cy,
        })

    fit_ts = [row["t"] for row in traj if 1 <= row["t"] <= T_max]
    fit_dx = [row["dxA"] for row in traj if 1 <= row["t"] <= T_max]
    accel_A, r2_t2 = fit_quadratic_accel(fit_ts, fit_dx)
    return {
        "R": R, "g": g, "mode": mode,
        "xA_init": xA_init, "xB_init": xB_init,
        "max_norm_err": max_norm_err, "max_comx_err": max_comx_err, "max_comy_err": max_comy_err,
        "accel_A": accel_A, "fit_t2_r2": r2_t2,
        "dxA_final": traj[-1]["dxA"], "dxB_final": traj[-1]["dxB"],
        "traj": traj,
    }


def attach_grav_accel(rows, free_rows, ts_strict, ts_ext):
    for row, frow in zip(rows, free_rows):
        dxA_grav = [row["traj"][t]["dxA"] - frow["traj"][t]["dxA"] for t in range(len(row["traj"]))]
        dxB_grav = [row["traj"][t]["dxB"] - frow["traj"][t]["dxB"] for t in range(len(row["traj"]))]
        a_strict, r2_strict = fit_quadratic_accel(ts_strict, [dxA_grav[t] for t in ts_strict])
        a_ext, r2_ext = fit_quadratic_accel(ts_ext, [dxA_grav[t] for t in ts_ext])
        row["dxA_grav"] = dxA_grav
        row["dxB_grav"] = dxB_grav
        row["accel_A"] = a_strict
        row["fit_t2_r2"] = r2_strict
        row["accel_A_ext"] = a_ext
        row["fit_t2_r2_ext"] = r2_ext
        row["dxA_grav_strict_end"] = dxA_grav[ts_strict[-1]]
        row["dxB_grav_strict_end"] = dxB_grav[ts_strict[-1]]
        row["dxA_grav_final"] = dxA_grav[-1]
        row["dxB_grav_final"] = dxB_grav[-1]


def run_part_9b():
    print("\n=== PART (9b): PUT-IN POISSON BACK-REACTION ON 1D & 2D CHIRAL WALKS ===")
    Rs = [10, 14, 18, 22, 28, 34]

    # --- 1D Experiments ---
    N1 = 256
    T1 = 12
    g_map_1d = {
        "3D_1_over_r": 0.04,
        "2D_ln_r": 0.01,
        "8D_1_over_r6": 0.08,
        "1D_poisson_open": 0.002,
        "1D_poisson_periodic": 0.002,
    }

    res_1d = {}
    free_1d = [run_1d_experiment(N1, R, T1, "3D_1_over_r", 0.0, mode="full") for R in Rs]
    res_1d["free_g0"] = {
        "rows": free_1d,
        "max_norm_err": max(r["max_norm_err"] for r in free_1d),
        "max_com_err": max(r["max_com_err"] for r in free_1d),
        "max_abs_dxA_t4": max(abs(r["dxA_t4"]) for r in free_1d),
        "max_abs_dxA_t12": max(abs(r["dxA_final"]) for r in free_1d),
    }
    print(f"1D Free control (g=0): max_norm_err={res_1d['free_g0']['max_norm_err']:.2e}, "
          f"max_com_err={res_1d['free_g0']['max_com_err']:.2e}, "
          f"max|dxA(t=4)|={res_1d['free_g0']['max_abs_dxA_t4']:.2e}, max|dxA(t=12)|={res_1d['free_g0']['max_abs_dxA_t12']:.2e}")

    for kname, gval in g_map_1d.items():
        rows = [run_1d_experiment(N1, R, T1, kname, gval, mode="full") for R in Rs]
        attach_grav_accel(rows, free_1d, [3, 6, 9, 12], [3, 6])
        accels = [r["accel_A"] for r in rows]
        p_all, r2_all = fit_power_law(Rs, accels)
        p_far, r2_far = fit_power_law(Rs[1:], accels[1:])
        res_1d[kname] = {
            "g": gval,
            "rows": rows,
            "power_p_all": p_all,
            "r2_all": r2_all,
            "power_p_far_R14_34": p_far,
            "r2_far": r2_far,
            "max_norm_err": max(r["max_norm_err"] for r in rows),
            "max_com_err": max(r["max_com_err"] for r in rows),
        }
        print(f"1D [{kname:20s}] g={gval:.4f}: p(10..34)={p_all:.4f} (R2={r2_all:.6f}), "
              f"p(14..34)={p_far:.4f}, a(10)={accels[0]:+.3e} (t2_R2={rows[0]['fit_t2_r2']:.5f}), "
              f"a(34)={accels[-1]:+.3e} (t2_R2={rows[-1]['fit_t2_r2']:.5f}), "
              f"dxA_g(10,t=12)={rows[0]['dxA_grav_strict_end']:+.3e}, norm_err={res_1d[kname]['max_norm_err']:.2e}")

    # Ablations at 1D 3D_1_over_r
    res_1d_abl = {}
    for abmode in ("phase_only", "coin_only", "fast_well"):
        rows = [run_1d_experiment(N1, R, T1, "3D_1_over_r", 0.04, mode=abmode) for R in Rs]
        attach_grav_accel(rows, free_1d, [3, 6, 9, 12], [3, 6])
        accels = [r["accel_A"] for r in rows]
        p_all, r2_all = fit_power_law(Rs, accels)
        res_1d_abl[abmode] = {
            "rows": rows, "power_p_all": p_all, "r2_all": r2_all,
            "max_norm_err": max(r["max_norm_err"] for r in rows),
            "max_com_err": max(r["max_com_err"] for r in rows),
        }
        print(f"1D Ablation [{abmode:10s}] (3D 1/r): p={p_all:.4f} (R2={r2_all:.6f}), "
              f"a(10)={accels[0]:+.3e}, dxA_g(10,t=12)={rows[0]['dxA_grav_strict_end']:+.3e}")

    # --- 2D Experiments ---
    Nx, Ny, T2 = 128, 64, 6
    g_map_2d = {
        "3D_1_over_r": 0.04,
        "2D_ln_r": 0.01,
        "8D_1_over_r6": 0.08,
    }
    res_2d = {}
    free_2d = [run_2d_experiment(Nx, Ny, R, T2, None, 0.0, mode="full") for R in Rs]
    res_2d["free_g0"] = {
        "rows": free_2d,
        "max_norm_err": max(r["max_norm_err"] for r in free_2d),
        "max_comx_err": max(r["max_comx_err"] for r in free_2d),
        "max_comy_err": max(r["max_comy_err"] for r in free_2d),
        "max_abs_dxA_t3": max(abs(r["traj"][3]["dxA"]) for r in free_2d),
        "max_abs_dxA_t6": max(abs(r["dxA_final"]) for r in free_2d),
    }
    print(f"\n2D Free control (g=0): max_norm_err={res_2d['free_g0']['max_norm_err']:.2e}, "
          f"max_comx={res_2d['free_g0']['max_comx_err']:.2e}, max_comy={res_2d['free_g0']['max_comy_err']:.2e}, "
          f"max|dxA(t=3)|={res_2d['free_g0']['max_abs_dxA_t3']:.2e}, max|dxA(t=6)|={res_2d['free_g0']['max_abs_dxA_t6']:.2e}")

    for kname, gval in g_map_2d.items():
        kfft = make_2d_kernel_fft(Nx, Ny, kname, gval, a_soft=1.0)
        rows = [run_2d_experiment(Nx, Ny, R, T2, kfft, gval, mode="full") for R in Rs]
        attach_grav_accel(rows, free_2d, [3, 6], [1, 2, 3, 4, 5, 6])
        accels = [r["accel_A"] for r in rows]
        p_all, r2_all = fit_power_law(Rs, accels)
        p_far, r2_far = fit_power_law(Rs[1:], accels[1:])
        res_2d[kname] = {
            "g": gval,
            "rows": rows,
            "power_p_all": p_all,
            "r2_all": r2_all,
            "power_p_far_R14_34": p_far,
            "r2_far": r2_far,
            "max_norm_err": max(r["max_norm_err"] for r in rows),
            "max_comx_err": max(r["max_comx_err"] for r in rows),
            "max_comy_err": max(r["max_comy_err"] for r in rows),
        }
        print(f"2D [{kname:20s}] g={gval:.4f}: p(10..34)={p_all:.4f} (R2={r2_all:.6f}), "
              f"p(14..34)={p_far:.4f}, a(10)={accels[0]:+.3e} (t2_R2={rows[0]['fit_t2_r2']:.5f}), "
              f"a(34)={accels[-1]:+.3e} (t2_R2={rows[-1]['fit_t2_r2']:.5f}), "
              f"dxA_g(10,t=6)={rows[0]['dxA_grav_strict_end']:+.3e}, norm_err={res_2d[kname]['max_norm_err']:.2e}")

    # 2D ablation check at R=14 for coin_only and phase_only
    kfft_3d = make_2d_kernel_fft(Nx, Ny, "3D_1_over_r", 0.04, a_soft=1.0)
    res_2d_abl = {}
    for abmode in ("phase_only", "coin_only"):
        r_ab = run_2d_experiment(Nx, Ny, 14, T2, kfft_3d, 0.04, mode=abmode)
        attach_grav_accel([r_ab], [free_2d[1]], [3, 6], [1, 2, 3, 4, 5, 6])
        res_2d_abl[abmode] = r_ab
        print(f"2D Ablation [{abmode:10s}] (R=14, 3D 1/r): a={r_ab['accel_A']:+.3e}, dxA_g(t=6)={r_ab['dxA_grav_strict_end']:+.3e}")

    # --- Clean Pre-Overlap Far-Field Suite: R_far = [18, 22, 28, 34, 42, 50] ---
    # Strictly zero causal overlap at x=0: 1D uses T=6 (reach 6 < 9), 2D uses T=3 (2*3 = 6 < 9).
    R_far = [18, 22, 28, 34, 42, 50]
    g_far_map = {
        "3D_1_over_r": 0.04,
        "2D_ln_r": 0.01,
        "8D_1_over_r6": 0.50,
        "1D_poisson_open": 0.002,
    }
    print("\n--- Clean Pre-Overlap Far-Field Suite (R_far = [18..50]) ---")
    free_1d_far = [run_1d_experiment(N1, R, 6, "3D_1_over_r", 0.0, mode="full") for R in R_far]
    far_1d = {"free_max_dxA_t6": max(abs(r["dxA_final"]) for r in free_1d_far)}
    for kname, gval in g_far_map.items():
        rows = [run_1d_experiment(N1, R, 6, kname, gval, mode="full") for R in R_far]
        attach_grav_accel(rows, free_1d_far, [3, 6], [3, 6])
        accels = [r["accel_A"] for r in rows]
        dx_t3 = [r["dxA_grav"][3] for r in rows]
        p_a, r2_a = fit_power_law(R_far, accels)
        p_t3, r2_t3 = fit_power_law(R_far, dx_t3)
        far_1d[kname] = {
            "g": gval, "rows": rows,
            "power_p_accel": p_a, "r2_accel": r2_a,
            "power_p_t3": p_t3, "r2_t3": r2_t3,
            "max_norm_err": max(r["max_norm_err"] for r in rows),
            "max_com_err": max(r["max_com_err"] for r in rows),
        }
        print(f"1D-Far [{kname:16s}] g={gval:.3f}: p(t=3,6)={p_a:.4f} (R2={r2_a:.6f}), "
              f"p(t=3)={p_t3:.4f} (R2={r2_t3:.6f}), a(18)={accels[0]:+.3e}, a(50)={accels[-1]:+.3e}")

    Nx_f, Ny_f, T2_f = 128, 32, 3
    free_2d_far = [run_2d_experiment(Nx_f, Ny_f, R, T2_f, None, 0.0, mode="full") for R in R_far]
    far_2d = {
        "free_max_dxA_t3": max(abs(r["dxA_final"]) for r in free_2d_far),
        "free_max_comy": max(r["max_comy_err"] for r in free_2d_far),
    }
    for kname in ("3D_1_over_r", "2D_ln_r", "8D_1_over_r6"):
        gval = g_far_map[kname]
        kfft_f = make_2d_kernel_fft(Nx_f, Ny_f, kname, gval, a_soft=1.0)
        rows = [run_2d_experiment(Nx_f, Ny_f, R, T2_f, kfft_f, gval, mode="full") for R in R_far]
        attach_grav_accel(rows, free_2d_far, [3], [3])
        accels = [r["accel_A"] for r in rows]
        p_a, r2_a = fit_power_law(R_far, accels)
        far_2d[kname] = {
            "g": gval, "rows": rows,
            "power_p_t3": p_a, "r2_t3": r2_a,
            "max_norm_err": max(r["max_norm_err"] for r in rows),
            "max_comx_err": max(r["max_comx_err"] for r in rows),
            "max_comy_err": max(r["max_comy_err"] for r in rows),
        }
        print(f"2D-Far [{kname:16s}] g={gval:.3f}: p(t=3)={p_a:.4f} (R2={r2_a:.6f}), "
              f"a(18)={accels[0]:+.3e}, a(50)={accels[-1]:+.3e}, comy_err={far_2d[kname]['max_comy_err']:.2e}")

    return {
        "Rs": Rs,
        "1D": res_1d,
        "1D_ablations": res_1d_abl,
        "2D": res_2d,
        "2D_ablations_R14": res_2d_abl,
        "R_far": R_far,
        "1D_far_pre_overlap": far_1d,
        "2D_far_pre_overlap": far_2d,
    }


def main():
    t0 = time.time()
    out_9a = run_part_9a()
    t1 = time.time()
    print(f"\n[Timing] Part (9a) finished in {t1 - t0:.2f}s")
    out_9b = run_part_9b()
    t2 = time.time()
    print(f"\n[Timing] Part (9b) finished in {t2 - t1:.2f}s; Total = {t2 - t0:.2f}s")

    results = {
        "meta": {
            "run": "run1581",
            "trial": "Trial #9 (Wave 23C)",
            "elapsed_sec": round(t2 - t0, 3),
            "python": sys.version.split()[0],
        },
        "part_9a_bare_e10": out_9a,
        "part_9b_put_in_poisson": out_9b,
    }
    with open("<local-path>", "w") as fh:
        json.dump(results, fh, indent=2)
    print("Saved <local-path> cleanly.")


if __name__ == "__main__":
    main()
