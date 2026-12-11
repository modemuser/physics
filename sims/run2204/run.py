"""Run 2204: what the machine holds for an atom and a nucleus.

(1) holons per hydrogen level: SO(4) characters of 248^(x)k (branching of CRY-2005 taken as input)
(2) the frame: affine E8 marks, squared marks, heights, slabs against Madelung / oscillator
(3) the surface: inside/surface shares of the place counts against the modem's logistic

Exact: sympy and Fractions; floats only for the logistic guide. Small memory.
"""
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, log, ceil
import sympy as sp

out = []
def p(*a):
    s = " ".join(str(x) for x in a)
    print(s); out.append(s)

# ---------------------------------------------------------------- (1)
p("=" * 70); p("(1) HOLONS PER LEVEL")

def irrep(tj1, tj2):
    """weights (2m1, 2m2) of (j1,j2), given as twice the spins"""
    c = Counter()
    for a in range(-tj1, tj1 + 1, 2):
        for b in range(-tj2, tj2 + 1, 2):
            c[(a, b)] += 1
    return c

def add(c, d, mult=1):
    for k, v in d.items():
        c[k] += mult * v

def tensor(c, d):
    e = Counter()
    for (a, b), u in c.items():
        for (x, y), v in d.items():
            e[(a + x, b + y)] += u * v
    return e

def decompose(c):
    c = Counter({k: v for k, v in c.items() if v})
    res = Counter()
    while c:
        # highest weight: maximal a+b, then a
        a, b = max(c, key=lambda k: (k[0] + k[1], k[0]))
        m = c[(a, b)]
        assert a >= 0 and b >= 0 and m > 0
        res[(a, b)] += m
        for k, v in irrep(a, b).items():
            c[k] -= m * v
        c = Counter({k: v for k, v in c.items() if v})
    return res

# CRY-2005: 248 = (1,0) + (0,1) + 12 (1/2,1/2) + 32 (1/2,0) + 32 (0,1/2) + 66 (0,0)  (twice-spins below)
BR = {(2, 0): 1, (0, 2): 1, (1, 1): 12, (1, 0): 32, (0, 1): 32, (0, 0): 66}
R248 = Counter()
for (a, b), m in BR.items():
    add(R248, irrep(a, b), m)
assert sum(R248.values()) == 248
p("248 rebuilt from CRY-2005's branching:", sum(R248.values()), "; max j1+j2 over pieces =",
  max(F(a + b, 2) for (a, b) in BR))
R12 = Counter(); add(R12, irrep(1, 1), 12)

KMAX = 6
pw248 = [Counter({(0, 0): 1})]
pw12 = [Counter({(0, 0): 1})]
dec248, dec12 = [decompose(pw248[0])], [decompose(pw12[0])]
for k in range(1, KMAX + 1):
    pw248.append(tensor(pw248[-1], R248)); dec248.append(decompose(pw248[-1]))
    pw12.append(tensor(pw12[-1], R12)); dec12.append(decompose(pw12[-1]))
    assert sum(pw248[-1].values()) == 248 ** k

p("\n n  j    (j,j) dim | k_min(248^k) | k_min(12(1/2,1/2)^k) | mult of (j,j) at k_min in 248^k | from 12^k alone")
kmin = {}
for n in range(1, 8):
    tj = n - 1  # twice j
    k1 = next((k for k in range(0, KMAX + 1) if dec248[k].get((tj, tj), 0) > 0), None)
    k2 = next((k for k in range(0, KMAX + 1) if dec12[k].get((tj, tj), 0) > 0), None)
    m1 = dec248[k1][(tj, tj)] if k1 is not None else None
    m2 = dec12[k1][(tj, tj)] if k1 is not None else None
    kmin[n] = k1
    p(f" {n}  {F(tj,2)!s:4} {n*n:5}     | {k1!s:12} | {k2!s:20} | {m1!s:31} | {m2}")
p("Parity of the 12-part: (j,j) in 12(1/2,1/2)^k for k = 0..6, n = 1..7 (1 = present):")
for n in range(1, 8):
    p(f"   n={n}:", [int(dec12[k].get((n - 1, n - 1), 0) > 0) for k in range(KMAX + 1)])
p("Max level n reachable with k holons (largest (j,j) in 248^k):",
  [max(a for (a, b) in dec248[k] if a == b) + 1 for k in range(KMAX + 1)])
# at k = n-1 which factor types contribute: count words in {(1,0),(0,1),(1/2,1/2)} with #(1,0) = #(0,1)
p("Top (j,j) at k = n-1 from factor words: sum_a C(k; a, a, k-2a) 12^(k-2a) =",
  [sum(comb(k, a) * comb(k - a, a) * 12 ** (k - 2 * a) for a in range(k // 2 + 1)) for k in range(1, KMAX + 1)])

# oscillator shells as SO(4) multiplets: Sym^N (1/2,1/2) = sum (N/2-i, N/2-i)
p("\nNucleus shells as multiplets: Sym^N(1/2,1/2) contains (N/2,N/2), so needs k >= N holons; first k with")
for N in range(0, 6):
    sym = Counter()
    for i in range(0, N // 2 + 1):
        add(sym, irrep(N - 2 * i, N - 2 * i))
    dec = decompose(sym)
    need = next(k for k in range(KMAX + 1) if all(dec248[k].get(key, 0) >= m for key, m in dec.items()))
    p(f"   N={N}: Sym^N dim {sum(sym.values())} (2x = {2*sum(sym.values())} = osc closure)  -> k_min = {need}")
p("Diagonal SO(3): each 248 piece has l <= j1+j2 <= 1, so l = N (the stretched 3D oscillator state) needs N holons too.")

# periods in holons
p("\nPeriods in holons")
mad = []
for k in range(1, 9):
    orbs = [(k - l, l) for l in range(0, k) if k - l > l]   # (n, l) with n + l = k, l < n
    mad.append(orbs)
periods = {}
for P in range(1, 8):
    # period P: s of group P, then l>=1 orbitals of group P+1 (P=1: 1s only)
    orbs = [o for o in mad[P - 1] if o[1] == 0] + ([o for o in mad[P] if o[1] >= 1] if P >= 2 else [])
    if P == 1: orbs = [(1, 0)]
    if P >= 2:
        orbs = [(n_, l) for (n_, l) in mad[P - 1] if l == 0] + [(n_, l) for (n_, l) in mad[P] if l >= 1]
    size = sum(2 * (2 * l + 1) for (_, l) in orbs)
    groups = sorted({n_ + l for (n_, l) in orbs})
    hol_group = max(ceil(g / 2) - 1 for g in groups)
    hol_n = max(n_ for (n_, _) in orbs) - 1
    periods[P] = (size, hol_group, hol_n)
    p(f"   period {P}: size {size:3}  orbitals {orbs}  holons (n+l group picture) {hol_group}, (principal n picture) {hol_n}")
p("   holons per period, group picture:", [periods[P][1] for P in range(1, 8)])
p("   holons per period, principal-n picture:", [periods[P][2] for P in range(1, 8)])

# ---------------------------------------------------------------- (2)
p("\n" + "=" * 70); p("(2) THE FRAME")
# E8 simple roots, Bourbaki: a1 = (1,-1,-1,-1,-1,-1,-1,1)/2, a2 = e1+e2, a_i = e_{i-1} - e_{i-2} (i = 3..8)
h = sp.Rational(1, 2)
simple = [sp.Matrix([h, -h, -h, -h, -h, -h, -h, h]), sp.Matrix([1, 1, 0, 0, 0, 0, 0, 0])]
for i in range(3, 9):
    v = [0] * 8; v[i - 2] = 1; v[i - 3] = -1; simple.append(sp.Matrix(v))
C = sp.Matrix(8, 8, lambda i, j: simple[i].dot(simple[j]))
roots = []
for i, j in combinations(range(8), 2):
    for s, t in product([1, -1], repeat=2):
        v = [0] * 8; v[i] = s; v[j] = t; roots.append(tuple(sp.Integer(x) for x in v))
for signs in product([1, -1], repeat=8):
    if signs.count(-1) % 2 == 0:
        roots.append(tuple(h * s for s in signs))
assert len(roots) == 240
S = sp.Matrix.hstack(*simple)
Sinv = S.inv()
coeffs = [tuple(Sinv * sp.Matrix(r)) for r in roots]
assert all(all(c.is_integer for c in cf) for cf in coeffs)
heights = [sum(cf) for cf in coeffs]
theta_i = max(range(240), key=lambda i: heights[i])
theta = coeffs[theta_i]
p("highest root in simple coordinates (marks a_1..a_8):", list(theta), " height", heights[theta_i])
# affine Cartan matrix and its null vector
th = sp.Matrix(roots[theta_i]); a0 = -th
allsimp = [a0] + simple
CA = sp.Matrix(9, 9, lambda i, j: 2 * allsimp[i].dot(allsimp[j]) / allsimp[j].dot(allsimp[j]))
ns = CA.nullspace()[0]; ns = ns / min(x for x in ns if x != 0)
marks = [int(x) for x in ns]
p("affine E8 marks (null vector of the affine Cartan matrix, a_0 first):", marks)
sq = [m * m for m in marks]
p("squared marks:", sq, " sum =", sum(sq), "; sum of marks =", sum(marks), "(Coxeter number 30)")
MAD = [2 * ceil(k / 2) ** 2 for k in range(1, 9)]
p("Madelung group sizes:", MAD, " sum", sum(MAD), "; halves", [x // 2 for x in MAD])
p("multiset squared marks:", sorted(sq), " vs 2x? ", sorted(2 * x for x in sq))
# exact matching test: can the 9 squared marks be partitioned into 8 blocks with sums = MAD (any order)?
def partitions_into(vals, targets):
    """count ways to assign every val to a target block so that block sums equal targets (targets as multiset)"""
    targets = sorted(targets, reverse=True); vals = sorted(vals, reverse=True)
    sols = 0
    def rec(i, rem):
        nonlocal sols
        if i == len(vals):
            if all(r == 0 for r in rem): sols += 1
            return
        seen = set()
        for t in range(len(rem)):
            if rem[t] >= vals[i] and rem[t] not in seen:
                seen.add(rem[t]); rem[t] -= vals[i]; rec(i + 1, rem); rem[t] += vals[i]
    rec(0, list(targets))
    return sols
p("partitions of the 9 squared marks into blocks with Madelung sums 2,2,8,8,18,18,32,32:", partitions_into(sq, MAD))
p("partitions of the 9 squared marks into blocks with sums 1,1,4,4,9,9,16,16 (+ leftover 60 as one block):",
  partitions_into(sq, [1, 1, 4, 4, 9, 9, 16, 16, 60]))
p("partitions into hydrogen-with-spin 2,8,18,32 + 60:", partitions_into(sq, [2, 8, 18, 32, 60]),
  "; into hydrogen 1,4,9,16 (a day of 30) + 90:", partitions_into(sq, [1, 4, 9, 16, 90]),
  "; into 1,4,9,16 + 1,4,9,16 + 60:", partitions_into(sq, [1, 4, 9, 16, 1, 4, 9, 16, 60]),
  "; into 4 x 30:", partitions_into(sq, [30, 30, 30, 30]))
# marks as grading of the 248? sum a_i^2 = 120: also the number of positive roots
pos = [i for i in range(240) if heights[i] > 0]
p("positive roots:", len(pos))
hc = Counter(heights[i] for i in pos)
p("positive roots per height 1..29:", [hc[t] for t in range(1, 30)])

def greedy_blocks(seq, targets):
    """consume seq (list of counts in order) into consecutive blocks with the given sums; report how far it goes"""
    got, i = [], 0
    for t in targets:
        s = 0
        while i < len(seq) and s < t:
            s += seq[i]; i += 1
        got.append(s)
        if s != t: return got, False
    return got, True
top = [hc[t] for t in range(29, 0, -1)]
bot = [hc[t] for t in range(1, 30)]
p("heights from the top against Madelung:", greedy_blocks(top, MAD))
p("heights from the bottom against Madelung:", greedy_blocks(bot, MAD))
OSCSH = [n * (n + 1) for n in range(1, 9)]
p("|height| of all 240 from the top against oscillator shells", OSCSH, ":",
  greedy_blocks([2 * x for x in top], OSCSH))
SOSH = [n * n - n + 2 for n in range(1, 9)]
p("|height| from the top against spin-orbit shells", SOSH, ":", greedy_blocks([2 * x for x in top], SOSH))
# slabs: E_n = first n Bourbaki nodes
def subsystem_count(nodes):
    cnt = 0
    for cf in coeffs:
        if all(cf[i] == 0 for i in range(8) if i not in nodes): cnt += 1
    return cnt
EN = [subsystem_count(list(range(n))) for n in range(1, 9)]
slabs = [EN[0]] + [EN[i] - EN[i - 1] for i in range(1, 8)]
OSC = [n * (n + 1) * (n + 2) // 3 for n in range(1, 9)]
A = []
s = 0
for x in MAD: s += x; A.append(s)
H = [2 * sum(m * m for m in range(1, n + 1)) for n in range(1, 9)]
p("E_n roots:", EN, " slabs:", slabs)
p("oscillator closures:", OSC, " shared with E_n:", sorted(set(EN) & set(OSC)))
p("E_n positive roots:", [x // 2 for x in EN], " Madelung A:", A, " shared:", sorted(set(x // 2 for x in EN) & set(A)))
p("hydrogen closures H:", H[:4], "; identity osc(2m-1) = 2 A(2m) = 4 H(m):",
  [(OSC[2 * m - 2], 2 * A[2 * m - 1], 4 * H[m - 1]) for m in range(1, 5)])
p("a day: 1+4+9+16 =", 1 + 4 + 9 + 16, "= h(E8) = sum of marks =", sum(marks), "; frame 4 x 30 = 120 = sum squared marks = A(8) = |positive roots|")
# Coxeter element orbits on the roots: 240 = 8 x 30
import numpy as np
Sn = np.array([[float(x) for x in v] for v in simple])
def refl(v, a):
    return v - 2 * np.dot(v, a) / np.dot(a, a) * a
rootsf = [np.array([float(x) for x in r]) for r in roots]
def cox(v):
    for a in Sn: v = refl(v, a)
    return v
key = lambda v: tuple(np.round(v * 2).astype(int))
idx = {key(r): i for i, r in enumerate(rootsf)}
seen_, orbs = set(), []
for i in range(240):
    if i in seen_: continue
    o, v = [], rootsf[i]
    while idx[key(v)] not in seen_:
        seen_.add(idx[key(v)]); o.append(idx[key(v)]); v = cox(v)
    orbs.append(o)
p("Coxeter element orbits on the 240 roots:", sorted(len(o) for o in orbs))
p("heights along one Coxeter orbit (positive count):", [sum(1 for i in o if heights[i] > 0) for o in orbs])

# ---------------------------------------------------------------- (3)
p("\n" + "=" * 70); p("(3) THE SURFACE")
# A8 picture (CRY-1887): places 1..8 plus the singled-out 0; roots e_a - e_b and +-(triples)
places = range(9)
rts = []
for a, b in product(places, repeat=2):
    if a != b: rts.append(("mover" if 0 not in (a, b) else "filler", frozenset({a, b}) - {0}))
for t in combinations(places, 3):
    for s in (1, -1):
        rts.append(("filler", frozenset(t) - {0}))
assert len(rts) == 240
def inside(n, kind=None):
    return sum(1 for k, s in rts if s <= set(range(1, n + 1)) and (kind is None or k == kind))
osc = [inside(n) for n in range(0, 9)]
so = [inside(n, "filler") for n in range(0, 9)]
p("roots on the first n places (oscillator):", osc[1:], "; without movers (spin-orbit):", so[1:])
p("\n n  A=osc(n)  inside=osc(n-1)  surface  f=inside/A  (n-1)/(n+2)  u=2f-1  logit f  ln((n-1)/3)")
for n in range(1, 9):
    f = F(osc[n - 1], osc[n])
    lg = log(f / (1 - f)) if 0 < f < 1 else float("-inf")
    p(f" {n}  {osc[n]:4}   {osc[n-1]:4}         {osc[n]-osc[n-1]:4}     {str(f):6}      {str(F(n-1,n+2)):6}     {str(2*f-1):6}  {lg:8.4f}  {log((n-1)/3) if n>1 else float('-inf'):8.4f}")
    assert f == F(n - 1, n + 2)
p("f(n) = (n-1)/(n+2) exactly; surface share 3/(n+2); u = (n-4)/(n+2) = 0 at n = 4 (A = 40: inside 20 = surface 20)")
p("logit f second differences (zero iff linear in n):",
  [round(log(F(n, 3)) - 2 * log(F(n - 1, 3)) + log(F(n - 2, 3)), 4) for n in range(3, 8)])
# whole-E8 profile
p("\nwhole-E8 share c(n) = osc(n)/240 and its logit:")
lc = []
for n in range(1, 8):
    c = F(osc[n], 240); lc.append(log(c / (1 - c)))
    p(f"   n={n}: c = {c}  logit = {lc[-1]:.4f}")
p("   first differences:", [round(lc[i + 1] - lc[i], 4) for i in range(6)])
# least squares line on n = 2..6 (guide)
xs = list(range(2, 7)); ys = lc[1:6]
mx = sum(xs) / 5; my = sum(ys) / 5
sl = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
n0 = mx - my / sl
p(f"   guide: least-squares logit ~ (n - n0)/a on n = 2..6: a = {1/sl:.3f}, n0 = {n0:.3f}; residuals",
  [round(y - sl * (x - n0), 3) for x, y in zip(xs, ys)])
# shell ratios: spin-orbit / oscillator shell, mover share
p("\nper-shell ratios (reading for r_v, a/R):")
for n in range(1, 9):
    sh, shs = osc[n] - osc[n - 1], so[n] - so[n - 1]
    p(f"   shell {n}: oscillator {sh}, spin-orbit {shs}, ratio {F(shs, sh)} = {shs/sh:.3f}; movers {sh-shs}, share {F(sh-shs, sh)}")
p("cumulative spin-orbit/oscillator:", [f"{so[n]}/{osc[n]}={so[n]/osc[n]:.3f}" for n in range(1, 9)])
p("surface share at the measured closures (n = 3: 20, n = 4: 40 ... n = 8: 240):",
  [f"{3}/{n+2}" for n in range(1, 9)])

open("<local-path>", "w").write("\n".join(out) + "\n")
