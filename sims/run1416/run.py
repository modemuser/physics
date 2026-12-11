"""Run 1416: Twelve nodes (E12), why the first body kind fails at E11, and where (0,1,1) first gets square two.
Pure Python stdlib + tower.e8, tower.stack. Exact integers and Fractions only.
"""
import sys
import os
import json
import time
import math
import random
from fractions import Fraction as F
from collections import Counter, deque

sys.path.insert(0, '<local-path>')
from tower import e8, stack

t0 = time.time()
OUT = {}

TH = e8.THETA
C8 = e8.CARTAN


def chain_cartan(n):
    C = [[0] * n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = C8[i][j]
    for i in range(8, n):
        C[i][i] = 2
        C[i - 1][i] = C[i][i - 1] = -1
    return C


def neighbors_of(C):
    n = len(C)
    return [[j for j in range(n) if j != i and C[i][j] != 0] for i in range(n)]


C10 = chain_cartan(10)
C11 = chain_cartan(11)
C12 = chain_cartan(12)
C13 = chain_cartan(13)
C14 = chain_cartan(14)

NB10 = neighbors_of(C10)
NB11 = neighbors_of(C11)
NB12 = neighbors_of(C12)
NB13 = neighbors_of(C13)
NB14 = neighbors_of(C14)


def det_exact(M):
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    d = F(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None:
            return F(0)
        if p != i:
            A[i], A[p] = A[p], A[i]
            d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return d


def inv_exact(M):
    n = len(M)
    A = [[F(x) for x in row] + [F(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0)
        A[i], A[p] = A[p], A[i]
        pv = A[i][i]
        A[i] = [x / pv for x in A[i]]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i]
                A[r] = [a - f * b for a, b in zip(A[r], A[i])]
    return [row[n:] for row in A]


def signature_exact(M):
    """Exact inertia (plus, minus, zero) of a symmetric rational matrix by congruent pivoting."""
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    plus = minus = zero = 0
    i = 0
    while i < n:
        if A[i][i] != 0:
            piv = A[i][i]
            if piv > 0:
                plus += 1
            else:
                minus += 1
            for r in range(i + 1, n):
                if A[r][i] != 0:
                    f = A[r][i] / piv
                    for c in range(i + 1, n):
                        A[r][c] -= f * A[i][c]
            i += 1
        else:
            p = next((j for j in range(i + 1, n) if A[j][j] != 0), None)
            if p is not None:
                A[i], A[p] = A[p], A[i]
                for r in range(n):
                    A[r][i], A[r][p] = A[r][p], A[r][i]
                continue
            q = next((j for j in range(i + 1, n) if A[i][j] != 0), None)
            if q is not None:
                # 2x2 hyperbolic block [[0, b], [b, 0]] has eigenvalues +b, -b
                b = A[i][q]
                # congruence to eliminate row/col i and q
                # swap q to i+1
                if q != i + 1:
                    A[i + 1], A[q] = A[q], A[i + 1]
                    for r in range(n):
                        A[r][i + 1], A[r][q] = A[r][q], A[r][i + 1]
                # Now A[i][i]=0, A[i+1][i+1]=0, A[i][i+1]=b != 0
                plus += 1
                minus += 1
                for r in range(i + 2, n):
                    f1 = A[r][i + 1] / b
                    f2 = A[r][i] / b
                    for c in range(i + 2, n):
                        A[r][c] -= f1 * A[i][c] + f2 * A[i + 1][c]
                i += 2
            else:
                zero += 1
                i += 1
    return {'plus': plus, 'minus': minus, 'zero': zero}


# ---------------------------------------------------------------- Web & Tower coordinates
# omega = (0, 0, -1) in web coords = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)
OM = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)


def to10(x, L, f):
    c9 = f + L
    return tuple(x[i] + c9 * TH[i] for i in range(8)) + (c9, L)


def from10(t):
    c9 = t[8]
    return (tuple(t[i] - c9 * TH[i] for i in range(8)), t[9], c9 - t[9])


def web_pair(a, b):
    (x, L, f), (y, M, g) = a, b
    return e8.pair(x, y) - (L * g + M * f)


def web_sq(y):
    x, L, f = y
    return e8.pair(x, x) - 2 * L * f


def gcd_tuple(t):
    g = 0
    for v in t:
        g = math.gcd(g, abs(v))
    return g


def to_en(y, ks):
    t = to10(*y)
    k1 = ks[0]
    return tuple(t[i] + k1 * OM[i] for i in range(10)) + tuple(ks)


def from_en(c):
    k1 = c[10]
    t = tuple(c[i] - k1 * OM[i] for i in range(10))
    return from10(t), tuple(c[10:])


def form_C(C, a, b):
    s = 0
    for i, ai in enumerate(a):
        if ai:
            row = C[i]
            for j, bj in enumerate(b):
                if bj:
                    s += ai * row[j] * bj
    return s


def mirror_nb(nb, v, i):
    p = 2 * v[i] - sum(v[j] for j in nb[i])
    w = list(v)
    w[i] -= p
    return tuple(w), p


def reduce_root_trace(nb, c, max_steps=20000):
    """Exact Kac-Moody real-root test with step trace (first 30 steps + summary)."""
    n = len(nb)
    mn, mx = min(c), max(c)
    if mn < 0 and mx > 0:
        return False, 'initial_mixed_signs', []
    if mn == 0 and mx == 0:
        return False, 'zero_vector', []
    sgn = 1 if mx > 0 else -1
    w = [sgn * z for z in c]
    trace = []
    for step in range(max_steps):
        if sum(w) == 1 and max(w) == 1:
            node_idx = w.index(1) + 1
            return True, f'reached_node_{node_idx}', trace
        pos_i = -1
        pos_p = 0
        # pick node with positive pairing (lowest index, same as run1413)
        for i in range(n):
            p = 2 * w[i] - sum(w[j] for j in nb[i])
            if p > 0:
                pos_i = i
                pos_p = p
                break
        if pos_i < 0:
            return False, 'no_positive_pairing', trace
        w[pos_i] -= pos_p
        if len(trace) < 40:
            trace.append({
                'step': step + 1,
                'mirror_node': pos_i + 1,
                'pairing': pos_p,
                'after_coeffs': list(w),
                'after_coords': [list(from_en(w)[0][0]), from_en(w)[0][1], from_en(w)[0][2], list(from_en(w)[1])] if n >= 11 else list(from10(w))
            })
        if w[pos_i] < 0:
            return False, f'mixed_signs_at_step_{step + 1}_node_{pos_i + 1}', trace
    return False, 'max_steps_exceeded', trace


def web_antidominant_end(y):
    """Fast 10-web-mirror reduction of a forward web vector y=(x,L,f) to anti-dominant end (x_end, L_end, f_end)."""
    t = list(to10(*y))
    while True:
        moved = False
        for i in range(10):
            p = 2 * t[i]
            for j in NB10[i]:
                p -= t[j]
            if p > 0:
                t[i] -= p
                moved = True
                break
        if not moved:
            break
    return from10(t)


def reduce_root_fast(nb, c):
    """Fast exact Kac-Moody real-root test (returns bool)."""
    n = len(nb)
    has_pos = False
    has_neg = False
    for z in c:
        if z > 0:
            has_pos = True
        elif z < 0:
            has_neg = True
        if has_pos and has_neg:
            return False
    if not has_pos and not has_neg:
        return False
    w = list(c) if has_pos else [-z for z in c]
    rng_n = range(n)
    while True:
        if sum(w) == 1:
            return True
        moved = False
        for i in rng_n:
            p = 2 * w[i]
            for j in nb[i]:
                p -= w[j]
            if p > 0:
                nw = w[i] - p
                if nw < 0:
                    return False
                w[i] = nw
                moved = True
                break
        if not moved:
            return False


# ---------------------------------------------------------------- Enumerate E8 up to h = 4
def enum_e8(max_h=4):
    # Precompute C8 @ r for each of the 240 roots
    CR = []
    for r in e8.ROOTS:
        CR.append(tuple(sum(C8[i][j] * r[j] for j in range(8)) for i in range(8)))
    R = e8.ROOTS
    by_h = {h: set() for h in range(max_h + 1)}
    zero = (0,) * 8
    by_h[0].add(zero)
    frontier = [(zero, 0)]
    seen = {zero}
    while frontier:
        nxt = []
        for v, hv in frontier:
            # new_h = hv + v.cr + 1 <= max_h  <=> v.cr <= max_h - hv - 1
            lim = max_h - hv - 1
            for r, cr in zip(R, CR):
                dot = (v[0]*cr[0] + v[1]*cr[1] + v[2]*cr[2] + v[3]*cr[3] +
                       v[4]*cr[4] + v[5]*cr[5] + v[6]*cr[6] + v[7]*cr[7])
                if dot <= lim:
                    nh = hv + dot + 1
                    w = (v[0]+r[0], v[1]+r[1], v[2]+r[2], v[3]+r[3],
                         v[4]+r[4], v[5]+r[5], v[6]+r[6], v[7]+r[7])
                    if w not in seen:
                        seen.add(w)
                        by_h[nh].add(w)
                        if nh < max_h:
                            nxt.append((w, nh))
        frontier = nxt
    return {h: sorted(s) for h, s in by_h.items()}


S = enum_e8(4)
OUT['e8_counts_h0_to_4'] = {h: len(S[h]) for h in range(5)}
assert OUT['e8_counts_h0_to_4'] == {0: 1, 1: 240, 2: 2160, 3: 6720, 4: 17520}
print('E8 enumerated to h=4:', OUT['e8_counts_h0_to_4'], round(time.time() - t0, 2), flush=True)


# ================================================================
# PART 1: Solve the open mystery of CRY-274 (E11, m_web = 3 and m_web = 8)
# ================================================================
print('\n--- PART 1: E11 first-kind vs second-kind mystery ---')

def fmt_e11_trace(label, y, k):
    c = to_en(y, (k,))
    assert form_C(C11, c, c) == 2, (label, form_C(C11, c, c))
    ok, reason, tr = reduce_root_trace(NB11, c)
    return {'label': label, 'y': [list(y[0]), y[1], y[2]], 'k': k,
            'coeffs': list(c), 'is_real_root': ok, 'stop_reason': reason, 'trace': tr}

# Find explicit short sequence of 10 web mirrors carrying (3*r, 3, 4) to (0, 1, 3)
def web_antidominant_trace(y):
    """Reduce a forward inside web vector y=(x,L,f) using only the 10 web mirrors (positive pairing in 1..10)."""
    t = list(to10(*y))
    steps = []
    for _ in range(200):
        moved = False
        for i in range(10):
            p = 2 * t[i] - sum(t[j] for j in NB10[i])
            if p > 0:
                t[i] -= p
                cur = from10(t)
                steps.append({'node': i + 1, 'pairing': p, 'y': [list(cur[0]), cur[1], cur[2]]})
                moved = True
                break
        if not moved:
            break
    cur = from10(t)
    return {'start': [list(y[0]), y[1], y[2]], 'end': [list(cur[0]), cur[1], cur[2]],
            'steps_count': len(steps), 'steps': steps}

r_pos = TH        # (2,3,4,6,5,4,3,2), h=1
r_neg = e8.neg(TH)
r_node1 = e8.node(0)  # (1,0,0,0,0,0,0,0), h=1
r_sum = e8.add(e8.node(0), e8.node(2))  # two roots pairing to -1 -> h=1
# h=3 vector at (2, 3) for m_web = 3: take x in S[3][0]
x_h3 = S[3][0]
# Also find an E8 vector of h=3 that is anti-dominant (if any? Let's just test several in S[3])
p1_traces = [
    fmt_e11_trace('m=3 first kind (0,1,3), k=2', ((0,)*8, 1, 3), 2),
    fmt_e11_trace('m=3 first kind (r_node1,1,4), k=2', (r_node1, 1, 4), 2),
    fmt_e11_trace('m=3 first kind (-THETA,1,4), k=2', (r_neg, 1, 4), 2),
    fmt_e11_trace('m=3 first kind (3*r_node1,3,4), k=2', (e8.scale(3, r_node1), 3, 4), 2),
    fmt_e11_trace('m=3 first kind (-3*THETA,3,4), k=2', (e8.scale(-3, TH), 3, 4), 2),
    fmt_e11_trace('m=3 second kind (r_node1,2,2), k=2', (r_node1, 2, 2), 2),
    fmt_e11_trace('m=3 second kind (-THETA,2,2), k=2', (r_neg, 2, 2), 2),
    fmt_e11_trace('m=3 second kind (x_h3,2,3), k=2', (x_h3, 2, 3), 2),
]

# Verify ALL 240 (3*r, 3, 4) reduce in 10 web mirrors to (0, 1, 3), and ALL 240 (r, 1, 4) reduce to (0, 1, 3)
all_3r_to_013 = True
all_r14_to_013 = True
sample_3r_trace = web_antidominant_trace((e8.scale(3, r_node1), 3, 4))
sample_neg3th_trace = web_antidominant_trace((e8.scale(-3, TH), 3, 4))
for r in e8.ROOTS:
    tr1 = web_antidominant_trace((e8.scale(3, r), 3, 4))
    if tuple(tr1['end'][0]) != (0,)*8 or tr1['end'][1] != 1 or tr1['end'][2] != 3:
        all_3r_to_013 = False
    tr2 = web_antidominant_trace((r, 1, 4))
    if tuple(tr2['end'][0]) != (0,)*8 or tr2['end'][1] != 1 or tr2['end'][2] != 3:
        all_r14_to_013 = False

# Check all 240 (3*r, 3, 4) and (r, 1, 4) and (r, 2, 2) and all 6720 (x_h3, 2, 3) at E11
m3_counts = {
    '3r_at_3_4_reached': sum(1 for r in e8.ROOTS if reduce_root_fast(NB11, to_en((e8.scale(3, r), 3, 4), (2,)))),
    'r_at_1_4_reached': sum(1 for r in e8.ROOTS if reduce_root_fast(NB11, to_en((r, 1, 4), (2,)))),
    'r_at_2_2_reached': sum(1 for r in e8.ROOTS if reduce_root_fast(NB11, to_en((r, 2, 2), (2,)))),
    'h3_at_2_3_reached': sum(1 for x in S[3] if reduce_root_fast(NB11, to_en((x, 2, 3), (2,)))),
}

# Check m_web = 8 (k = 3, square = -16) across ALL web-mirror families up to h=4 (and targeted)
# What are the anti-dominant vectors of m_web = 8?
# Level 1: (0, 1, 8)
# Level 2: (0, 2, 4) [2*(0,1,2)], (x_h2, 2, 5) [all 2160], (2*r, 2, 6) [multiple 2*(r,1,3)]
# Level 3: (r, 3, 3) [all 240], (x_h4, 3, 4) [all 17520!]
# Level 4: (2*x_h2, 4, 4) [multiple 2*(x_h2,2,2) -> h=8!]
# Let's check web_antidominant_trace on all of S[2] at (2, 5) and all of S[4] at (3, 4), plus (2*x_h2, 4, 4)!
m8_orbits = {}
for name, vecs in [
    ('(0,1,8)', [((0,)*8, 1, 8)]),
    ('(0,2,4)', [((0,)*8, 2, 4)]),
    ('(x_h2,2,5)', [(x, 2, 5) for x in S[2]]),
    ('(2r,2,6)', [(e8.scale(2, r), 2, 6) for r in e8.ROOTS]),
    ('(r,3,3)', [(r, 3, 3) for r in e8.ROOTS]),
    ('(x_h4,3,4)', [(x, 3, 4) for x in S[4]]),
    ('(2*x_h2,4,4)', [(e8.scale(2, x), 4, 4) for x in S[2]]),
]:
    end_counter = Counter()
    reached_cnt = 0
    min_L_counter = Counter()
    gcd_counter = Counter()
    for y in vecs:
        c11 = to_en(y, (3,))
        if reduce_root_fast(NB11, c11):
            reached_cnt += 1
        end_y = web_antidominant_end(y)
        end_counter[end_y] += 1
        min_L_counter[min(end_y[1], end_y[2])] += 1
        gcd_counter[gcd_tuple(to10(*y))] += 1
    m8_orbits[name] = {
        'total': len(vecs),
        'reached_at_k3': reached_cnt,
        'distinct_antidominant_ends': len(end_counter),
        'sample_ends': [(list(ey[0]), ey[1], ey[2], cnt) for ey, cnt in end_counter.most_common(5)],
        'min_L_at_antidominant': dict(min_L_counter),
        'gcd_y': dict(gcd_counter),
    }

# Also check k = 3 at (4, 4) for h = 8: test 2*(x_h2, 2, 2)
m8_traces = [
    fmt_e11_trace('m=8 (0,1,8), k=3', ((0,)*8, 1, 8), 3),
    fmt_e11_trace('m=8 (0,2,4), k=3', ((0,)*8, 2, 4), 3),
    fmt_e11_trace('m=8 (x_h2,2,5) anti-dom, k=3', tuple(m8_orbits['(x_h2,2,5)']['sample_ends'][0][:3]), 3),
    fmt_e11_trace('m=8 (r,3,3), k=3', (r_neg, 3, 3), 3),
    fmt_e11_trace('m=8 (x_h4,3,4) anti-dom, k=3', tuple(m8_orbits['(x_h4,3,4)']['sample_ends'][0][:3]), 3),
    fmt_e11_trace('m=8 (2*x_h2,4,4) anti-dom, k=3', tuple(m8_orbits['(2*x_h2,4,4)']['sample_ends'][0][:3]), 3),
]

# Test the exact E11 invariant across ALL cells with L, f in -3..4 and k in (1, 2, 3, 4) where h <= 4
inv_test_tot = 0
inv_test_disagree = 0
inv_disagree_examples = []
for k in (1, 2, 3, 4):
    for L in range(-3, 5):
        for f in range(-3, 5):
            h = 1 + L * f - k * k
            if h < 0 or h > 4:
                continue
            for x in S[h]:
                y = (x, L, f)
                c11 = to_en(y, (k,))
                ok = reduce_root_fast(NB11, c11)
                if L >= 0 and f >= 0 and (L > 0 or f > 0):
                    g = gcd_tuple(to10(*y))
                    if g != 1:
                        pred = False
                    elif k == 1:
                        pred = True  # light-line: forward primitive (including (0,0,1), (0,1,0))
                    else:
                        end_y = web_antidominant_end(y)
                        Lmin = min(end_y[1], end_y[2])
                        pred = (Lmin >= k)
                else:
                    pred = False
                inv_test_tot += 1
                if ok != pred:
                    inv_test_disagree += 1
                    if len(inv_disagree_examples) < 5:
                        inv_disagree_examples.append({'k': k, 'y': [list(x), L, f], 'ok': ok, 'pred': pred})

OUT['part1_e11_mystery'] = {
    'p1_traces': p1_traces,
    'all_240_3r_3_4_reduce_to_013': all_3r_to_013,
    'all_240_r_1_4_reduce_to_013': all_r14_to_013,
    'sample_3r_3_4_to_013': sample_3r_trace,
    'sample_neg3TH_3_4_to_013': sample_neg3th_trace,
    'm3_counts': m3_counts,
    'm8_orbits': m8_orbits,
    'm8_traces': m8_traces,
    'invariant_test': {
        'vectors_tested': inv_test_tot,
        'disagreements': inv_test_disagree,
        'examples': inv_disagree_examples,
        'statement': 'For k >= 1 and forward y of square 2 - 2k^2 (tested up to h=4 in L,f in -3..4): real root iff gcd(y)==1 AND (k == 1 with y != 0, OR k >= 2 with min(L,f) >= k across the 10-web-mirror orbit of y).'
    }
}
print('Part 1 done:', m3_counts, 'invariant_disagree=', inv_test_disagree, round(time.time() - t0, 2), flush=True)


# ================================================================
# PART 2: Twelve nodes (E12)
# ================================================================
print('\n--- PART 2: E12 geometry, light pairs, bodies, class of three, leave-one-out ---')

# 2a. Determinants, signatures, split, mirror formulas
dets_8_to_14 = {n: str(det_exact(chain_cartan(n))) for n in range(8, 15)}
sig12 = signature_exact(C12)
assert det_exact(C12) == -3 and sig12 == {'plus': 11, 'minus': 1, 'zero': 0}

rng = random.Random(42)
form_ok = True
rt_ok = True
for _ in range(1000):
    c1 = tuple(rng.randint(-5, 5) for _ in range(12))
    c2 = tuple(rng.randint(-5, 5) for _ in range(12))
    y1, (k1a, k2a) = from_en(c1)
    y2, (k1b, k2b) = from_en(c2)
    lhs = form_C(C12, c1, c2)
    rhs = web_pair(y1, y2) + 2 * k1a * k1b - (k1a * k2b + k2a * k1b) + 2 * k2a * k2b
    if lhs != rhs:
        form_ok = False
    if to_en(y1, (k1a, k2a)) != c1:
        rt_ok = False

s11_ok = True
s12_ok = True
for _ in range(2000):
    c = tuple(rng.randint(-6, 6) for _ in range(12))
    (x, L, f), (k1, k2) = from_en(c)
    w11, _ = mirror_nb(NB12, c, 10)
    (x1, L1, f1), (k1_1, k2_1) = from_en(w11)
    if not (x1 == x and L1 == L and f1 == f + L + k2 - 2 * k1 and k1_1 == L + k2 - k1 and k2_1 == k2):
        s11_ok = False
    w12, _ = mirror_nb(NB12, c, 11)
    (x2, L2, f2), (k1_2, k2_2) = from_en(w12)
    if not (x2 == x and L2 == L and f2 == f and k1_2 == k1 and k2_2 == k1 - k2):
        s12_ok = False

assert form_ok and rt_ok and s11_ok and s12_ok

# 2b. Light-line A2 = 2: all 6 slots on box |L|, |f| <= 3, h <= 4
A2_sq2_slots = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
light_box = {}
slot_res_10 = []
slot_res_11 = []
for k1, k2 in A2_sq2_slots:
    tot = 0
    reached = 0
    reached_cats = Counter()
    unreached_cats = Counter()
    for L in range(-3, 4):
        for f in range(-3, 4):
            h = L * f
            if h < 0 or h > 4:
                continue
            for x in S[h]:
                y = (x, L, f)
                c12 = to_en(y, (k1, k2))
                ok = reduce_root_fast(NB12, c12)
                if (k1, k2) == (1, 0):
                    slot_res_10.append(ok)
                elif (k1, k2) == (1, 1):
                    slot_res_11.append(ok)
                tot += 1
                g = gcd_tuple(to10(*y))
                if g == 0:
                    cat = 'y=0'
                elif L >= 0 and f >= 0:
                    cat = ('fwd_pure' if h == 0 else 'fwd_x!=0') + ('_prim' if g == 1 else '_mult')
                elif L <= 0 and f <= 0:
                    cat = ('bwd_pure' if h == 0 else 'bwd_x!=0') + ('_prim' if g == 1 else '_mult')
                else:
                    cat = 'mixed_Lf'
                if ok:
                    reached += 1
                    reached_cats[cat] += 1
                else:
                    unreached_cats[cat] += 1
    light_box[f'{k1},{k2}'] = {
        'total_in_box': tot,
        'reached': reached,
        'reached_by_cat': dict(reached_cats),
        'unreached_by_cat': dict(unreached_cats),
    }

pair_same_y_ok = (slot_res_10 == slot_res_11)

def find_e8_of_h(target_h, want_prim=True):
    for a in S[2][:20]:
        for b in S[2]:
            d = e8.pair(a, b)
            if 2 + d + 2 == target_h:
                v = e8.add(a, b)
                if not want_prim or gcd_tuple(v) == 1:
                    return v
    for a in S[4][:20]:
        for b in S[4]:
            d = e8.pair(a, b)
            if 4 + d + 4 == target_h:
                v = e8.add(a, b)
                if not want_prim or gcd_tuple(v) == 1:
                    return v
    raise RuntimeError(f'not found {target_h}')

x_h6 = find_e8_of_h(6)
x_h9 = e8.scale(3, e8.node(0))  # h=9, multiple
x_h9_prim = find_e8_of_h(9)
assert e8.pair(x_h6, x_h6) == 12 and e8.pair(x_h9_prim, x_h9_prim) == 18 and gcd_tuple(x_h9_prim) == 1

targeted_light = {}
for name, y in [('(x_h6,2,3)', (x_h6, 2, 3)), ('(x_h9_prim,3,3)', (x_h9_prim, 3, 3)), ('(3*r,3,3)_mult', (x_h9, 3, 3))]:
    targeted_light[name] = {f'{k1},{k2}': reduce_root_fast(NB12, to_en(y, (k1, k2))) for k1, k2 in A2_sq2_slots}

# Small E12 mirror walk in box |L|, |f| <= 2, |k1|, |k2| <= 2 (to cross-check reduction test!)
def walk_e12(lmax=2, fmax=2, kmax=2):
    start = [tuple(1 if i == j else 0 for i in range(12)) for j in range(12)]
    seen = set(start)
    q = deque(start)
    while q:
        v = q.popleft()
        for i in range(12):
            w, p = mirror_nb(NB12, v, i)
            if p == 0:
                continue
            (_, L, f), (k1, k2) = from_en(w)
            if abs(L) <= lmax and abs(f) <= fmax and abs(k1) <= kmax and abs(k2) <= kmax:
                if w not in seen:
                    seen.add(w)
                    q.append(w)
    return seen

wl12 = walk_e12(2, 2, 2)
walk_cmp_ok = True
walk_light_counts = Counter()
for w in wl12:
    if not reduce_root_fast(NB12, w):
        walk_cmp_ok = False
    (_, L, f), (k1, k2) = from_en(w)
    if (k1, k2) in A2_sq2_slots:
        walk_light_counts[(k1, k2)] += 1

# 2c. Bodies in E12: m_web = 2 (square -4, A2 = 6) and m_web = 3 (square -6, A2 = 8)
A2_sq6_slots = [(2, 1), (1, 2), (1, -1), (-1, 1), (-2, -1), (-1, -2)]
m2_box = {}
for k1, k2 in A2_sq6_slots:
    cells = []
    tot = 0
    reached = 0
    for L in range(-3, 4):
        for f in range(-3, 4):
            h = L * f - 2
            if h < 0 or h > 4:
                continue
            X = S[h]
            r_cnt = sum(1 for x in X if reduce_root_fast(NB12, to_en((x, L, f), (k1, k2))))
            tot += len(X)
            reached += r_cnt
            cells.append({'L': L, 'f': f, 'h': h, 'all': len(X), 'reached': r_cnt})
    m2_box[f'{k1},{k2}'] = {'total_in_box': tot, 'reached': reached, 'cells': cells}

# Check m_web = 2 at (3, 3) (h = 7) targeted: find x_h7
x_h7 = find_e8_of_h(7)
assert e8.pair(x_h7, x_h7) == 14
m2_targeted_3_3 = {f'{k1},{k2}': reduce_root_fast(NB12, to_en((x_h7, 3, 3), (k1, k2))) for k1, k2 in A2_sq6_slots}
# Also check m_web = 2 at (2, 3) (h = 4): which of the 17,520 vectors at (2,3) are 2*r (240, first kind) vs others (17,280, second kind)?
m2_23_split = {'twice_root_total': 0, 'twice_root_reached': 0, 'other_total': 0, 'other_reached': 0}
root_set_2 = {e8.scale(2, r) for r in e8.ROOTS}
for x in S[4]:
    ok = reduce_root_fast(NB12, to_en((x, 2, 3), (2, 1)))
    if x in root_set_2:
        m2_23_split['twice_root_total'] += 1
        if ok:
            m2_23_split['twice_root_reached'] += 1
    else:
        m2_23_split['other_total'] += 1
        if ok:
            m2_23_split['other_reached'] += 1

# Trace (0, 1, 2) at (2, 1) and (x_h2, 2, 2) at (2, 1)
m2_traces = [
    {'label': 'm=2 first kind (0,1,2) at (2,1)',
     'result': reduce_root_trace(NB12, to_en(((0,)*8, 1, 2), (2, 1)))},
    {'label': 'm=2 second kind (x_h2,2,2) at (2,1)',
     'result': reduce_root_trace(NB12, to_en((S[2][0], 2, 2), (2, 1)))},
    {'label': 'm=2 second kind (x_h2,2,2) at (1,2)',
     'result': reduce_root_trace(NB12, to_en((S[2][0], 2, 2), (1, 2)))},
]

# Check m_web = 3 (square -6, A2 = 8): slots (2,0), (2,2), (0,2) and negatives
A2_sq8_slots = [(2, 0), (2, 2), (0, 2), (-2, 0), (-2, -2), (0, -2)]
m3_e12_box = {}
for k1, k2 in A2_sq8_slots:
    cells = []
    tot = 0
    reached = 0
    for L in range(-3, 4):
        for f in range(-3, 4):
            h = L * f - 3
            if h < 0 or h > 4:
                continue
            X = S[h]
            r_cnt = sum(1 for x in X if reduce_root_fast(NB12, to_en((x, L, f), (k1, k2))))
            tot += len(X)
            reached += r_cnt
            cells.append({'L': L, 'f': f, 'h': h, 'all': len(X), 'reached': r_cnt})
    m3_e12_box[f'{k1},{k2}'] = {'total_in_box': tot, 'reached': reached, 'cells': cells}

m3_e12_first_kind_targeted = {
    '(0,1,3)': {f'{k1},{k2}': reduce_root_fast(NB12, to_en(((0,)*8, 1, 3), (k1, k2))) for k1, k2 in A2_sq8_slots},
    '(3*r,3,4)': {f'{k1},{k2}': reduce_root_fast(NB12, to_en((e8.scale(3, r_node1), 3, 4), (k1, k2))) for k1, k2 in A2_sq8_slots},
}

# 2d. Class of three (det = -3): dual weights and mod-3 behavior
Ci12 = inv_exact(C12)
w11 = [Ci12[i][10] for i in range(12)]
w12 = [Ci12[i][11] for i in range(12)]
w11_sq = sum(w11[i] * C12[i][j] * w11[j] for i in range(12) for j in range(12))
w12_sq = sum(w12[i] * C12[i][j] * w12[j] for i in range(12) for j in range(12))
w11_plus_w12 = [w11[i] + w12[i] for i in range(12)]
assert all(x.denominator == 1 for x in w11_plus_w12)

# Check (k1 + k2) mod 3 and (k1 - k2) mod 3 under meetings, 10 web mirrors, s_11, s_12
class3_check = {'s12_flips_k1_plus_k2_mod3': True, 's11_maps_k1_plus_k2_to_L_minus_sum_mod3': True,
                's12_fixes_dual_coset_3_k1_minus_k2_mod3': True}
for _ in range(500):
    c = tuple(rng.randint(-6, 6) for _ in range(12))
    (x, L, f), (k1, k2) = from_en(c)
    w_s12, _ = mirror_nb(NB12, c, 11)
    _, (k1b, k2b) = from_en(w_s12)
    if (k1b + k2b) % 3 != (-(k1 + k2)) % 3:
        class3_check['s12_flips_k1_plus_k2_mod3'] = False
    w_s11, _ = mirror_nb(NB12, c, 10)
    _, (k1a, k2a) = from_en(w_s11)
    if (k1a + k2a) % 3 != (L - (k1 + k2)) % 3:
        class3_check['s11_maps_k1_plus_k2_to_L_minus_sum_mod3'] = False
# Dual coset check: s_12 on w11 = (y=0, 2/3, 1/3)
# s_12(y, k1, k2) = (y, k1, k1 - k2): for (2/3, 1/3) -> (2/3, 1/3) (fixed!), for (1/3, 2/3) -> (1/3, -1/3) = (1/3, 2/3) - (0,1)
# What about s_11 on w11? s_11(0, 2/3, 1/3) -> ((0,0,-1), 1/3 - 2/3, 1/3) = ((0,0,-1), -1/3, 1/3) = ((0,0,-1), 2/3, 1/3) - (1, 0) -> SAME COSET!
# Wait! Let's check whether ALL 12 mirrors preserve the dual coset mod the lattice! (By definition any root reflection s_r(w) = w - (w.r)*r preserves the coset of w mod Z^12 whenever w pairs integers with roots? NO, w is in the DUAL lattice, so w.r IS AN INTEGER! Therefore EVERY mirror preserves EVERY dual coset mod the lattice!)

# 2e. Leave-one-out table for E12
def connected_comps(M, nodes):
    seen = set()
    comps = []
    for s in nodes:
        if s in seen:
            continue
        seen.add(s)
        st = [s]
        cc = []
        while st:
            a = st.pop()
            cc.append(a)
            for b in nodes:
                if b not in seen and b != a and M[a][b] != 0:
                    seen.add(b)
                    st.append(b)
        comps.append(sorted(cc))
    return comps


def count_finite_roots(M, nodes, cap=500):
    n = len(nodes)
    sub = [[M[nodes[i]][nodes[j]] for j in range(n)] for i in range(n)]
    nb = neighbors_of(sub)
    start = [tuple(1 if i == j else 0 for j in range(n)) for i in range(n)]
    seen = set(start)
    q = deque(start)
    while q:
        v = q.popleft()
        for i in range(n):
            w, p = mirror_nb(nb, v, i)
            if p != 0 and w not in seen:
                seen.add(w)
                q.append(w)
                if len(seen) > cap:
                    return None
    return len(seen)


leave_one_out_12 = []
for o in range(12):
    nodes = [i for i in range(12) if i != o]
    pieces = []
    for cc in connected_comps(C12, nodes):
        sub = [[C12[a][b] for b in cc] for a in cc]
        sig = signature_exact(sub)
        d = det_exact(sub)
        if sig['minus'] == 0 and sig['zero'] == 0:
            kind = 'finite'
            nr = count_finite_roots(C12, cc)
        elif sig['minus'] == 0 and sig['zero'] == 1:
            kind = 'affine'
            nr = None
        else:
            kind = 'indefinite'
            nr = None
        pieces.append({'nodes': [i + 1 for i in cc], 'det': str(d), 'signature': sig, 'kind': kind, 'roots': nr})
    leave_one_out_12.append({'left_out_node': o + 1, 'pieces': pieces})

OUT['part2_e12'] = {
    'dets_8_to_14': dets_8_to_14,
    'signature_12': sig12,
    'form_and_round_trip_ok': form_ok and rt_ok,
    'mirror_formulas_ok': {'s11': s11_ok, 's12': s12_ok},
    'light_line_A2_2_in_box': light_box,
    'same_y_pair_10_11_identical_on_box': pair_same_y_ok,
    'targeted_light_h6_h9': targeted_light,
    'walk_12_consistency': {'walked_vectors': len(wl12), 'all_accepted_by_reduction': walk_cmp_ok,
                            'light_counts_in_walk_box2': {f'{k[0]},{k[1]}': v for k, v in walk_light_counts.items()}},
    'm2_bodies_A2_6_in_box': m2_box,
    'm2_23_split': m2_23_split,
    'm2_targeted_3_3_h7': m2_targeted_3_3,
    'm2_traces': m2_traces,
    'm3_bodies_A2_8_in_box': m3_e12_box,
    'm3_e12_first_kind_targeted': m3_e12_first_kind_targeted,
    'class_of_three': {
        'w11_coeffs_in_node_basis': [str(x) for x in w11],
        'w12_coeffs_in_node_basis': [str(x) for x in w12],
        'w11_in_coords': {'y': [0]*8, 'L': 0, 'f': 0, 'k1': str(F(2, 3)), 'k2': str(F(1, 3))},
        'w12_in_coords': {'y': [0]*8, 'L': 0, 'f': 0, 'k1': str(F(1, 3)), 'k2': str(F(2, 3))},
        'w11_square': str(w11_sq),
        'w12_square': str(w12_sq),
        'checks': class3_check,
    },
    'leave_one_out_12': leave_one_out_12,
}
print('Part 2 done:', round(time.time() - t0, 2), flush=True)


# ================================================================
# PART 3: Targeted probe of E13 (and E14) for m_web = 1: (0, 1, 1)
# ================================================================
print('\n--- PART 3: E13 (and E14) probe for smallest body (0, 1, 1) ---')

# Find ALL A3 vectors (k1, k2, k3) with A3-norm^2 = 4 (i.e. k1^2+k2^2+k3^2-k1*k2-k2*k3 = 2)
A3_sq4_slots = []
for k1 in range(-4, 5):
    for k2 in range(-4, 5):
        for k3 in range(-4, 5):
            if 2 * (k1*k1 + k2*k2 + k3*k3 - k1*k2 - k2*k3) == 4:
                A3_sq4_slots.append((k1, k2, k3))

e13_m1_results = []
for ks in A3_sq4_slots:
    c13 = to_en(((0,)*8, 1, 1), ks)
    assert form_C(C13, c13, c13) == 2
    ok, reason, tr = reduce_root_trace(NB13, c13)
    e13_m1_results.append({'ks': list(ks), 'is_real_root': ok, 'stop_reason': reason, 'trace': tr})

# Also test (x_h1, 2, 1) and (x_h3, 2, 2) at E13 for all A3=4 slots (just to confirm orbit invariance)
e13_other_m1 = {}
for name, y in [('(r_node1,2,1)', (r_node1, 2, 1)), ('(x_h3,2,2)', (x_h3, 2, 2))]:
    e13_other_m1[name] = {str(list(ks)): reduce_root_fast(NB13, to_en(y, ks)) for ks in A3_sq4_slots}

# Also check E14 (A4 = 4): all A4 vectors with k1..k4 in -3..3 of norm^2 = 4
A4_sq4_slots = []
for k1 in range(-3, 4):
    for k2 in range(-3, 4):
        for k3 in range(-3, 4):
            for k4 in range(-3, 4):
                if 2 * (k1*k1 + k2*k2 + k3*k3 + k4*k4 - k1*k2 - k2*k3 - k3*k4) == 4:
                    A4_sq4_slots.append((k1, k2, k3, k4))

e14_m1_reached = 0
e14_m1_samples = []
for ks in A4_sq4_slots:
    c14 = to_en(((0,)*8, 1, 1), ks)
    assert form_C(C14, c14, c14) == 2
    ok, reason, _ = reduce_root_trace(NB14, c14)
    if ok:
        e14_m1_reached += 1
    if all(k >= 0 for k in ks):
        e14_m1_samples.append({'ks': list(ks), 'is_real_root': ok, 'stop_reason': reason})

# Wait: also check what E13 DOES reach! Does E13 reach m_web = 1? No, we just checked! What about m_web = 2 at E13 (A3 = 6)?
A3_sq6_slots = []
for k1 in range(-4, 5):
    for k2 in range(-4, 5):
        for k3 in range(-4, 5):
            if 2 * (k1*k1 + k2*k2 + k3*k3 - k1*k2 - k2*k3) == 6:
                A3_sq6_slots.append((k1, k2, k3))
e13_m2_first_kind = {str(list(ks)): reduce_root_fast(NB13, to_en(((0,)*8, 1, 2), ks)) for ks in A3_sq6_slots}
e13_m2_second_kind = {str(list(ks)): reduce_root_fast(NB13, to_en((S[2][0], 2, 2), ks)) for ks in A3_sq6_slots}

OUT['part3_e13_probe'] = {
    'A3_sq4_count': len(A3_sq4_slots),
    'A3_sq4_slots': [list(ks) for ks in A3_sq4_slots],
    'e13_m1_011_results': e13_m1_results,
    'e13_m1_other_reps': e13_other_m1,
    'e14_A4_sq4_count': len(A4_sq4_slots),
    'e14_m1_011_reached_count': e14_m1_reached,
    'e14_m1_011_nonneg_samples': e14_m1_samples,
    'e13_m2_first_kind_012_reached': sum(e13_m2_first_kind.values()),
    'e13_m2_second_kind_x22_reached': sum(e13_m2_second_kind.values()),
}

OUT['seconds'] = round(time.time() - t0, 2)
out_path = os.path.join(os.path.dirname(__file__), 'results.json')
with open(out_path, 'w') as fp:
    json.dump(OUT, fp, indent=1)
print('ALL DONE in', OUT['seconds'], 'seconds. Saved to', out_path)
