"""run 1363: fair shares over the eight steps. Exact integers and Fractions; floats only where said.
Run from repo root: .venv/bin/python sims/run1363/run.py"""
import sys, json, itertools, math
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np, sympy
sys.path.insert(0, '.')
from tower import e8
R = e8.ROOTS; N = 240; IX = e8.INDEX; pair = e8.pair; add = e8.add; sub = e8.sub; neg = e8.neg
out = {}
F1 = sorted(i for i, v in enumerate(R) if v[0] == 0 and all(v[j] == 0 for j in (5, 6, 7)))
F2 = sorted(i for i, v in enumerate(R) if all(pair(v, R[f]) == 0 for f in F1))
out["four sizes"] = [len(F1), len(F2)]
S1 = set(F1)
nb = {h: [r for r in F1 if pair(R[h], R[r]) == -1] for h in F1}
out["neighbours per place in the four (set)"] = sorted({len(v) for v in nb.values()})
# ---- part 1
pos = {h: k for k, h in enumerate(F1)}
A = sympy.zeros(24, 24)
for h in F1:
    for r in nb[h]: A[pos[h], pos[r]] = 1
P = A / 8
ev = A.eigenvals()
out["1 adjacency eigenvalues (value: multiplicity)"] = {str(k): v for k, v in sorted(ev.items())}
out["1 walk eigenvalues = adjacency/8"] = {str(Fr(int(k), 8)): v for k, v in sorted(ev.items())}
J = sympy.zeros(24, 24)
for h in F1: J[pos[h], pos[tuple(-x for x in R[h]) and IX[neg(R[h])]]] = 1
Q = P * J
evq = (8 * Q).eigenvals()
out["1 half-keeping walk Q=P J eigenvalues (x8) (value: mult)"] = {str(k): v for k, v in sorted(evq.items())}
out["1 Q^2 == P^2 and J commutes with P"] = [bool(Q * Q == P * P), bool(J * P == P * J)]
# linear function mean over neighbours
lin = sympy.Matrix([R[h][1] for h in F1])  # one coordinate of the root (a linear function)
out["1 linear function (a coordinate of the root): P f = -f/2 (neighbours at 120 degrees), Q f = +f/2 (halves at 60 degrees)"] = [bool(P * lin == -lin / 2), bool(Q * lin == lin / 2)]
out["1 the 8 neighbours add to MINUS 4 h (all 24 h); the 8 halves add to +4 h"] = [all(tuple(sum(R[n][k] for n in nb[h]) for k in range(8)) == tuple(-4 * x for x in R[h]) for h in F1), all(tuple(sum(R[a][k] for a in F1 if pair(R[a], R[h]) == 1) for k in range(8)) == tuple(4 * x for x in R[h]) for h in F1)]
# second largest eigenvalue, gap, mixing: P is not bipartite?
out["1 eigenvalue -1 (period two) present in P?"] = (-8 in ev)
out["1 second largest eigenvalue: P (neighbours), Q (halves)"] = [str(Fr(1, 4)), str(Fr(1, 2))]
# ---- part 2
res2 = {}
allsplits_in_four_per_h = set()
halves_ok = True; hop_ok = True; neg_ok = True; bij = True
for h in F1:
    hv = R[h]
    sp = []
    for a in F1:
        for b in F1:
            if a < b and add(R[a], R[b]) == hv: sp.append((a, b))
    allsplits_in_four_per_h.add(len(sp))
    halves = sorted([x for s in sp for x in s])
    if len(set(halves)) != 8: halves_ok = False
    P1 = sorted(r for r in F1 if pair(R[r], hv) == 1)
    if halves != P1: halves_ok = False
    if halves != sorted(IX[neg(R[n])] for n in nb[h]): neg_ok = False
    hopped = sorted(IX[add(hv, R[n])] for n in nb[h])   # stack hop: h -> h + a, a meets h
    if hopped != halves: hop_ok = False
res2["splits of a root of the four lying wholly in the four (set over all 24 roots)"] = sorted(allsplits_in_four_per_h)
res2["the 8 halves are 8 distinct roots = roots of the four pairing +1 with h (all 24 h)"] = halves_ok
res2["the 8 halves = minus the 8 neighbours (all 24 h)"] = neg_ok
res2["the 8 halves = h + a over the 8 neighbours a, i.e. the stack hop's targets (all 24 h)"] = hop_ok
res2["are any halves neighbours of h (pairing -1 with h)?"] = any(set(nb[h]) & {x for a in F1 for b in F1 if a < b and add(R[a], R[b]) == R[h] for x in (a, b)} for h in F1)
# whole-E8 splits of h (a+b=h, both roots anywhere): 28
h0 = F1[0]
tot = [(a, b) for a in range(N) for b in range(a + 1, N) if add(R[a], R[b]) == R[h0]]
res2["splits of one root in all of E8"] = len(tot)
halves_all = [x for s in tot for x in s]
rest = [i for i in range(N) if i not in S1 and i not in set(F2)]
par = {i: i for i in rest}
def f(x):
    while par[x] != x:
        par[x] = par[par[x]]; x = par[x]
    return x
for rho in sorted(S1 | set(F2)):
    for i in rest:
        j = IX[e8.mirror_root(R[rho], R[i])]
        if f(i) != f(j): par[f(i)] = f(j)
cls = defaultdict(list)
for i in rest: cls[f(i)].append(i)
blocks = sorted(cls.values(), key=lambda L: (len(L), min(L)))
where = Counter()
for x in halves_all:
    where["four" if x in S1 else "other four" if x in set(F2) else "block of %d #%d" % (len(blocks[[k for k, b in enumerate(blocks) if x in b][0]]), [k for k, b in enumerate(blocks) if x in b][0])] += 1
res2["56 halves of one root (28 splits): where they lie"] = dict(where)
res2["splits with both halves in the four / one in a block"] = [sum(1 for a, b in tot if a in S1 and b in S1), sum(1 for a, b in tot if (a in S1) != (b in S1))]
res2["share of the kept half landing in the four under fair shares over 28 splits, two halves each"] = str(Fr(8, 56))
out["2"] = res2
# ---- part 3: the 64 ordered pairs of neighbours of h0
hv = R[h0]
Nn = nb[h0]
# cube axes: from neighbour v0 take the three neighbours adjacent (pairing +1) to it; edge vectors u_i = n_i - v0
v0 = Nn[0]
adj = [n for n in Nn if pair(R[n], R[v0]) == 1]
us = [sub(R[n], R[v0]) for n in adj]
out["3 neighbours adjacent (pairing 1) to one neighbour; edge vectors orthogonal, norm 2"] = [len(adj), [[pair(a, b) for b in us] for a in us]]
def coords(d):
    c = [Fr(pair(d, u), 2) for u in us]
    assert all(x.denominator == 1 for x in c)
    recon = tuple(sum(int(c[i]) * us[i][k] for i in range(3)) for k in range(8))
    return tuple(int(x) for x in c), recon == tuple(d)
pairs64 = []
cnt_pair = Counter(); cnt_vec = Counter(); recon_ok = True
byclass = defaultdict(Counter)
for n in Nn:
    for m in Nn:
        d = sub(R[n], R[m]); p = pair(R[n], R[m]); c, ok = coords(d); recon_ok &= ok
        pairs64.append((n, m, p, c))
        cnt_pair[p] += 1; cnt_vec[c] += 1
out["3 64 ordered pairs by pairing (2: same, -1: meet, 0, 1)"] = {str(k): v for k, v in sorted(cnt_pair.items())}
out["3 differences are whole combos of the edge vectors (coords)"] = recon_ok
out["3 distinct differences"] = len(cnt_vec)
steps = {c: v for c, v in cnt_vec.items() if all(abs(x) == 1 for x in c)}
out["3 the 8 steps (+-1,+-1,+-1): count of ordered pairs each"] = {str(k): v for k, v in sorted(steps.items())}
byshape = Counter()
for c, v in cnt_vec.items(): byshape[sum(1 for x in c if x != 0)] += 1
out["3 vectors by number of nonzero coordinates (0,1,2,3): how many distinct"] = dict(sorted(byshape.items()))
mult = defaultdict(set)
for c, v in cnt_vec.items(): mult[sum(1 for x in c if x != 0)].add(v)
out["3 ordered pairs per vector, by number of nonzero coords"] = {str(k): sorted(v) for k, v in sorted(mult.items())}
dist = {c: Fr(v, 64) for c, v in cnt_vec.items()}
axis = {-1: Fr(1, 4), 0: Fr(1, 2), 1: Fr(1, 4)}
prod_ok = all(Fr(cnt_vec.get(c, 0), 64) == axis[c[0]] * axis[c[1]] * axis[c[2]] for c in itertools.product((-1, 0, 1), repeat=3))
out["3 distribution = product of three axis walks (1/4,1/2,1/4) exactly, all 27 points"] = prod_ok
out["3 old one-eighth walk: each step 1/8; induced: each step 1/64, steps in total"] = [str(Fr(1, 64)), str(Fr(8, 64))]
# ---- part 4
def old_hist(n):  # histories of n steps (+-1)^3 ending at y: integer counts
    cur = {(0, 0, 0): 1}
    for _ in range(n):
        nxt = defaultdict(int)
        for y, c in cur.items():
            for e in itertools.product((-1, 1), repeat=3):
                nxt[(y[0] + e[0], y[1] + e[1], y[2] + e[2])] += c
        cur = nxt
    return cur
def conv(dist1, dist2):
    o = defaultdict(Fr)
    for a, p in dist1.items():
        for b, q in dist2.items():
            o[(a[0] + b[0], a[1] + b[1], a[2] + b[2])] += p * q
    return o
cur = {(0, 0, 0): Fr(1)}
termwise = True; checked = []
for m in range(1, 6):
    cur = conv(cur, dist)          # m double hops from the COMPUTED 64-pair distribution
    hist = old_hist(2 * m)
    ok = all(Fr(hist.get((2 * x[0], 2 * x[1], 2 * x[2]), 0), 8 ** (2 * m)) == p for x, p in cur.items()) and \
         sum(1 for y in hist if all(t % 2 == 0 for t in y)) == len(cur) and sum(hist.values()) == 8 ** (2 * m)
    termwise &= ok; checked.append((m, ok, len(cur)))
out["4 m double hops (from the computed 64-pair law) equal the old 2m-step law at 2x, exactly, m=1..5"] = [termwise, checked]
def a(m, k): return Fr(math.comb(2 * m, m + k), 4 ** m) if abs(k) <= m else Fr(0)
# partial Green sum and exact balance (1-L) S_M = delta - L^(M+1)
M = 10
def Lm(m, x): return a(m, x[0]) * a(m, x[1]) * a(m, x[2])
box = list(itertools.product(range(-3, 4), repeat=3))
S = {x: sum(Lm(m, x) for m in range(M + 1)) for x in box}
bal = True
for x in itertools.product(range(-2, 3), repeat=3):
    LS = sum(dist[c] * S[(x[0] - c[0], x[1] - c[1], x[2] - c[2])] for c in dist)
    if S[x] - LS != (1 if x == (0, 0, 0) else 0) - Lm(M + 1, x): bal = False
out["4 exact balance (1-L) S_M = delta - (share of next double day) at |x|<=2, M=10"] = bal
out["4 weights sum to one; 27 neighbours; weights 1/64 (corner), 1/32 (edge-mid), 1/16 (face), 1/8 (stay)"] = [str(sum(dist.values())), sorted({str(v) for v in dist.values()})]
# floats: G(0) and |x| G along an axis, M2 terms with tail (asymptotic 2 pi^-1.5 M^-1/2, said as a float estimate)
M2 = 4_000_000
from scipy.special import gammaln as gl
mm = np.arange(1, M2 + 1, dtype=np.float64)
def term(k):
    return np.exp(gl(2 * mm + 1) - gl(mm + k + 1) - gl(mm - k + 1) - 2 * mm * math.log(2)) if k else np.exp(gl(2 * mm + 1) - 2 * gl(mm + 1) - 2 * mm * math.log(2))
a0 = term(0)
tail = 2 * math.pi ** -1.5 / math.sqrt(M2)
G0 = 1 + float(np.sum(a0 ** 3)) + tail
out["4 G_L(0) = G_O(0) (float, sum to 4e6 + asymptotic tail; Watson bcc 1.3932039...)"] = G0
rows = {}
for k in (1, 2, 4, 8, 16, 32):
    ak = term(k)
    Gk = float(np.sum(ak * a0 ** 2)) + (0 if k > 0 else 1) + tail   # m=0 term is zero for k>0
    rows[k] = [Gk, k * Gk, 2 * k * Gk]   # G_L(k,0,0) = G_O(2k,0,0); k*G_L; |y|*G_O with |y|=2k
out["4 along an axis, k: [G_L(k,0,0)=G_O(2k,0,0), |x| G_L (-> 1/pi=%.6f), |y| G_O at y=(2k,0,0) (-> 2/pi=%.6f)]" % (1 / math.pi, 2 / math.pi)] = {str(k): v for k, v in rows.items()}
out["4 constants (by hand, STA-027/028): |x| G_L -> 1/pi, |y| G_O -> 2/pi for y in coords (+-1,+-1,+-1); G_L(x)=G_O(2x), factor 1"] = [1 / math.pi, 2 / math.pi]
# ---- part 5
def mir(rr, v):   # rr=(a, m_r) a root with frame; v=(x, frame)
    p = pair(v[0], rr[0])
    return (sub(v[0], tuple(p * t for t in rr[0])), v[1] - p * rr[1])
tab = defaultdict(Counter); place_ok = True; tabd = defaultdict(Counter)
for n, m_, p0, c in pairs64:
    v = (hv, 0)
    v1 = mir((R[n], 1), v)
    v2 = mir((R[m_], 1), v1)
    place_ok &= (v1 == (add(hv, R[n]), 1)) and v2[0] == tuple(hv[k] + R[n][k] + (1 - p0) * R[m_][k] for k in range(8)) and v2[0] in e8.ROOTSET and v2[0] in {R[i] for i in F1}
    tab[p0][v2[1]] += 1
    d = mir((R[m_], -1), v1)   # second hop taken a frame down instead
    tabd[p0][d[1]] += 1
out["5 two hops up (mirror in n at frame +1, then in n' at frame +1): final frame by pairing(n,n') [2 same, -1 meet, 0, 1]"] = {str(k): dict(v) for k, v in sorted(tab.items())}
out["5 final place = h + n + (1-pair) n' and stays among the four's 24 (all 64)"] = place_ok
out["5 up then down (second mirror at frame -1): final frame by pairing"] = {str(k): dict(v) for k, v in sorted(tabd.items())}
# shifts: the difference d = n - n' as a shift; frame change of root alpha = pair(alpha, d)
cls_of = lambda c: sum(1 for x in c if x != 0)
shift = defaultdict(Counter); own = Counter()
for n, m_, p0, c in pairs64:
    d = sub(R[n], R[m_])
    own[pair(hv, d)] += 1
    for al in R: shift[cls_of(c)][pair(al, d)] += 1
out["5 shift by n-n': frame change of the place's own root h, over the 64 pairs"] = dict(own)
out["5 shift by n-n': frame changes of all 240 roots, summed over the 64 pairs, by number of nonzero coordinates of the difference (0 same,1 edge,2 face,3 step)"] = {str(k): {str(a): b for a, b in sorted(v.items())} for k, v in sorted(shift.items())}
step_one = {}
for c in steps:
    d = None
    for n, m_, p0, cc in pairs64:
        if cc == c: d = sub(R[n], R[m_]); break
    step_one[str(c)] = [Counter(pair(al, d) for al in R)[g] for g in range(-3, 4)]
out["5 per step, roots by frame change -3..3 (CRY-185: 2,27,54,74,54,27,2)"] = step_one
json.dump(out, open('sims/run1363/results.json', 'w'), indent=1, default=str)
print(json.dumps(out, indent=1, default=str))
