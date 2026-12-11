"""Run 1818: is the walk's hop a bracket of E12? Exact integers / Fractions. Bourbaki numbering of run 1804 (E8 = nodes 1..8, then 9..12 a chain).
Run from repo root: .venv/bin/python sims/run1818/run.py"""
import sys, itertools, json, random
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import sympy as sp
import lib_hinge as L

OUT = {}
LOG = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); LOG.append(s); sys.stdout.flush()

N = 12
EDGES = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)] + [(k, k + 1) for k in range(8, N)]
C = [[0]*N for _ in range(N)]
for i in range(N): C[i][i] = 2
for a, b in EDGES: C[a-1][b-1] = C[b-1][a-1] = -1
NBR = [[j for j in range(N) if j != i and C[i][j]] for i in range(N)]
def ip(x, y): return sum(x[i]*C[i][j]*y[j] for i in range(N) for j in NBR[i] + [i] if x[i] and y[j])
def pr(x, k): return sum(C[k][j]*x[j] for j in NBR[k] + [k])          # <x, alpha_{k+1}>
def add(*vs): return tuple(sum(c) for c in zip(*vs))
def sc(c, v): return tuple(c*a for a in v)
def sub(a, b): return tuple(x-y for x, y in zip(a, b))
def e(k): return tuple(1 if i == k-1 else 0 for i in range(N))
def refl(k, x):
    c = pr(x, k-1); x = list(x); x[k-1] -= c; return tuple(x)
def ext(v8): return tuple(v8) + (0,)*4
theta = (2, 3, 4, 6, 5, 4, 3, 2)
delta = [theta + (1, 0, 0, 0)]
for j in range(3): delta.append(add(delta[-1], e(10 + j)))
n = [sc(-1, d) for d in delta]
w = add(*n)
Z12 = (0,)*N
E8IDX = range(8)

def cls(v, cap=200000):
    """'real' / 'imag' / 'no' / 'zero' by Weyl reduction (run 1799 / 1804 routine, integer)."""
    v = tuple(int(x) for x in v)
    if not any(v): return 'zero'
    if all(x >= 0 for x in v): pass
    elif all(x <= 0 for x in v): v = tuple(-x for x in v)
    else: return 'no'
    v = list(v); nrm = ip(v, v)
    if nrm > 2 or nrm == 1: return 'no'
    for _ in range(cap):
        p = [pr(v, i) for i in range(N)]
        pos = [i for i in range(N) if p[i] > 0]
        if not pos:
            if nrm == 2: return 'no'
            supp = [i for i in range(N) if v[i] > 0]
            seen = {supp[0]}; fr = [supp[0]]
            while fr:
                a = fr.pop()
                for b in supp:
                    if b not in seen and C[a][b] != 0: seen.add(b); fr.append(b)
            return 'imag' if len(seen) == len(supp) else 'no'
        if nrm == 2 and sum(v) == 1: return 'real'
        i = pos[0]; v[i] -= p[i]
        if v[i] < 0 or any(x < 0 for x in v): return 'no'
    return 'cap'

def reduce_dominant(v):
    """Weyl-reduce a positive vector to the fundamental chamber (for imaginary roots); returns (vector, steps)."""
    if all(x <= 0 for x in v): v = tuple(-x for x in v)
    v = list(v); st = 0
    while True:
        p = [pr(v, i) for i in range(N)]
        pos = [i for i in range(N) if p[i] > 0]
        if not pos: return tuple(v), st
        i = pos[0]; v[i] -= p[i]; st += 1

# ---- basic checks
Gm = [[ip(n[i], n[j]) for j in range(4)] for i in range(4)]
assert Gm == [[0 if i == j else -1 for j in range(4)] for i in range(4)]
assert all(pr(n[j], k) == 0 for j in range(4) for k in E8IDX)
say("setup: <n_i,n_j> = -(1-delta_ij); n_j orthogonal to all E8 simple roots.")

# ================= item 2 first (used elsewhere): the four links are Weyl-conjugate
say("\n=== 2. the four links")
s10, s11, s12 = (lambda x: refl(10, x)), (lambda x: refl(11, x)), (lambda x: refl(12, x))
conj = [n[0], s10(n[0]), s11(s10(n[0])), s12(s11(s10(n[0])))]
say("n_{j+1} = s_{9+j} ... s_10 (n_1), j=1..3:", [conj[j] == n[j] for j in range(4)])
supp = lambda v: [i+1 for i in range(N) if v[i]]
say("support of delta_1 (nodes, Bourbaki):", supp(delta[0]), "(E9 = nodes 1..9); of delta_2:", supp(delta[1]))
say("s_10, s_11, s_12 fix all E8 simple roots' span pointwise (reflections in nodes 10-12 fix E8 part): <alpha_k, alpha_j> = 0 for k in 10..12, j <= 7:",
    all(C[k][j] == 0 for k in (9, 10, 11) for j in range(7)), " (node 9 touches node 8, not 10)")
# every E8 root at every place m n_j is real; and the four sets meet only in E8
E8R = [ext(v) for v in L.ROOTS]
t_real = Counter(); bad = []
for j in range(4):
    for m in range(-5, 6):
        if m == 0: continue
        for r in E8R:
            c = cls(add(r, sc(m, n[j])))
            t_real[c] += 1
            if c != 'real': bad.append((j, m, r))
say("alpha + m n_j for the 240 roots, m in -5..5 (m != 0), j=1..4:", dict(t_real))
say("m n_j (m = 1..5) imaginary:", [cls(sc(m, n[j])) for j in range(4) for m in range(1, 6)].count('imag'), "of 20")
say("<n_j, alpha + m n_k> = -m (j != k), 0 (j = k): (c_j = n_j acts as the frame operator of every other link)",
    all(ip(n[j], add(E8R[3], sc(m, n[k]))) == (0 if j == k else -m) for j in range(4) for k in range(4) for m in range(-3, 4)))
OUT['item2'] = dict(conj=[conj[j] == n[j] for j in range(4)], real_counts=dict(t_real))

# ================= item 1
say("\n=== 1. affine level")
eL = L.copy_member('e', 1)
say("electron e_L[1] (E8 coords):", eL, "norm", L.ip(eL, eL))
spl = L.wire_pairing_split(eL, eL)
say("wire split of <e_L,e_L> = 2 (photon, Z, colour, room):", {k: str(v) for k, v in spl.items()})
amp = []
for vec, n2, nm in zip(L.CARTAN_ORTH_VECS, L.CARTAN_ORTH_NSQ, L.CARTAN_ORTH_NAMES):
    amp.append((nm, L.ip(eL, vec), n2))
say("hop amplitudes alpha(H_k) = <alpha,v_k>/|v_k| (squared, per wire):", [(nm, str(Fr(a*a)/n2)) for nm, a, n2 in amp])
# the same for all 240: how many roots have zero photon, Z, colour pairings (hop only through room wires)?
def wires_sq(v):
    s = L.wire_pairing_split(v, v); return s
cnt = Counter()
for v in L.ROOTS:
    s = wires_sq(v)
    key = tuple(int(s[k] != 0) for k in ('photon', 'Z', 'colour', 'room'))
    cnt[key] += 1
say("240 roots by which wire classes (photon,Z,colour,room) they pair non-zero with:", dict(cnt))
say("roots pairing zero with every wire: ", sum(1 for v in L.ROOTS if all(L.ip(v, vec) == 0 for vec in L.CARTAN_ORTH_VECS)), "(a root is nonzero in E8 (x) R: none)")
# uniform amplitude on matter?  solve f(alpha) = 1 for all alpha in a set (f linear on the root lattice)
def uniform_amp(roots, val=1):
    M = sp.Matrix([list(map(int, r)) + [val] for r in roots])
    A = M[:, :8]; b = M[:, 8]
    return A.rank(), A.row_join(b).rank()
Mp = L.M_PLUS
cp1 = L.COPIES[1]
res = {}
res['M+ (64)'] = uniform_amp(Mp); res['copy 1 (16)'] = uniform_amp(cp1)
res['M+ and M- (128)'] = uniform_amp(list(Mp) + [L.e8.neg(v) for v in Mp])
res['all 240'] = uniform_amp(list(L.ROOTS))
say("equal amplitude 1 for all roots of a set needs rank(A) = rank(A|1): (rank A, rank A|1) =", res)
OUT['item1'] = dict(uniform=res, wire_split=dict((k, str(v)) for k, v in spl.items()), classes=str(dict(cnt)))
# Leibniz for the derivation d/dt on the loop algebra, sample with the project's structure constants (tautological in the t-exponent, checked for completeness)
random.seed(3)
okc = 0
for _ in range(2000):
    a = random.choice(L.ROOTS); b = random.choice(L.ROOTS); m = random.randint(-3, 3); k = random.randint(-3, 3)
    N_ab = L.bracket_N(a, b) if L.e8.add(a, b) in L.ROOT_SET else 0
    # D[E_a t^m, E_b t^k] = (m+k) N t^(m+k-1); [D E_a t^m, E_b t^k] + [E_a t^m, D E_b t^k] = (m + k) N t^(m+k-1)
    okc += ((m + k) * N_ab == m * N_ab + k * N_ab)
say("Leibniz for D = d/dt on 2000 random E8 root pairs (structure constants from lib_hinge):", okc, "/ 2000 (tautological in the exponents; from memory that D is outer)")

# ================= item 3
say("\n=== 3. across links")
lam = eL8 = ext(eL)
def nrm_path(a): return 2 - 2*sum(a[i]*a[j] for i in range(4) for j in range(i+1, 4))
rows = []
for a in itertools.product(range(-2, 3), repeat=4):
    if not any(a): continue
    v = add(lam, *[sc(a[j], n[j]) for j in range(4)])
    cn = ip(v, v)
    assert cn == nrm_path(a)
    rows.append((a, cn, cls(v)))
tab = defaultdict(Counter)
for a, cn, c in rows: tab[cn][c] += 1
say("electron root + places a (|a_j|<=2): total norm 2 - 2 sum_{i<j} a_i a_j confirmed on all", len(rows), ";  by norm -> class counts:")
for cn in sorted(tab, reverse=True): say("   norm", cn, dict(tab[cn]))
paths = {'(1,0,0,0)': (1,0,0,0), '(1,1,0,0)': (1,1,0,0), '(1,-1,0,0)': (1,-1,0,0), '(2,1,0,0)': (2,1,0,0), '(3,1,0,0)': (3,1,0,0), '(1,1,1,0)': (1,1,1,0), '(2,1,1,0)': (2,1,1,0), '(1,1,1,1)': (1,1,1,1), '(2,2,2,2)': (2,2,2,2), '(-1,1,0,0)':(-1,1,0,0)}
ptab = {k: (nrm_path(a), cls(add(lam, *[sc(a[j], n[j]) for j in range(4)]))) for k, a in paths.items()}
say("selected places a -> (norm, class) for lambda = e_L:", ptab)
rest = {m: (2 - 12*m*m, cls(add(lam, sc(m, w))), cls(sc(m, w))) for m in (1, 2, 3)}
say("at rest: a = (m,m,m,m): (norm of e_L + m w, class of e_L + m w, class of m w itself):", rest)
# lambda = 0
say("0 + a (pure places): classes of (1,1,0,0),(1,1,1,0),(1,1,1,1),(1,-1,0,0):",
    [cls(sc(1, add(n[0], n[1]))), cls(add(n[0], n[1], n[2])), cls(w), cls(sub(n[0], n[1]))])
# dominant representatives of the imaginary vectors
for nm, v in (('n1+n2', add(n[0], n[1])), ('e_L+n1+n2', add(lam, n[0], n[1])), ('e_L+n1+n2+n3', add(lam, n[0], n[1], n[2])), ('n1+n2+n3', add(n[0], n[1], n[2])), ('w', w), ('e_L+w', add(lam, w))):
    d, st = reduce_dominant(v)
    say("  dominant rep of", nm, ":", d, "height", sum(d), "norm", ip(d, d), "reflections", st, "class", cls(v))
OUT['item3'] = dict(table={str(k): dict(v) for k, v in tab.items()}, paths=ptab, rest=str(rest))

# ================= item 4
say("\n=== 4. E12 Cartan, time-like wire, pairings")
# charge of a place x = sum c_j n_j under H_w and n_i - n_j
def Tof(c): return sum(c)
okc = 0
for c in itertools.product(range(-3, 4), repeat=4):
    x = add(*[sc(c[j], n[j]) for j in range(4)])
    okc += (ip(x, w) == -3*Tof(c))
    for i in range(4):
        for j in range(4):
            okc += (ip(x, sub(n[i], n[j])) == c[i] - c[j])
say("charge under w is -3T and under n_i - n_j is c_i - c_j: all", okc, "of", 7**4*(1+16), "checks; <w,w> =", ip(w, w), ", <n_i-n_j, n_i-n_j> = 2")
# split of <x,y> into time wire (norm -12) and 3 space wires
def time_part(cx, cy): return Fr(-3*Tof(cx) * -3*Tof(cy), -12)      # <x,w><y,w>/<w,w>
rows4 = []
for (i, m, j, mp) in [(0, 1, 0, 1), (0, 1, 1, 1), (0, 1, 1, -1), (0, 3, 1, 1), (0, 1, 0, -1)]:
    cx = [0]*4; cy = [0]*4; cx[i] = m; cy[j] = mp
    x = sc(m, n[i]); y = sc(mp, n[j])
    xy = ip(x, y); tp = time_part(cx, cy)
    rows4.append(dict(i=i+1, m=m, j=j+1, mp=mp, xy=xy, time=str(tp), space=str(xy - tp)))
say("<x,y> for x = m n_i, y = m' n_j split into time wire part -(3/4) T T' and space wires:")
for r in rows4: say("   ", r)
# two electrons / electron and positron: total pairing and E8 wire split
ee = L.wire_pairing_split(eL, eL)
say("E8 wires, like labels e_L,e_L:", {k: str(v) for k, v in ee.items()}, "; unlike e_L,-e_L:", {k: str(-v) for k, v in ee.items()})
pt = []
for (m, mp, i, j) in [(3, 1, 0, 1), (1, 3, 0, 1), (1, 1, 0, 1), (1, 1, 0, 0), (2, 1, 0, 1)]:
    a = add(lam, sc(m, n[i])); b = add(lam, sc(mp, n[j]))
    pt.append(dict(m=m, mp=mp, links=(i+1, j+1), total=ip(a, b), cls_a=cls(a), cls_b=cls(b), sum_class=cls(add(a, b)), sum_norm=ip(add(a, b), add(a, b))))
say("two like labels alpha + m n_i, alpha + m' n_j (both real roots):")
for r in pt: say("   ", r)
OUT['item4'] = dict(rows=[str(r) for r in rows4], like=[str(r) for r in pt])

# ================= item 5
say("\n=== 5. same-copy mass operators")
Lx = L
def E12(v8): return ext(tuple(int(x) for x in v8))
mneg = lambda v: tuple(-x for x in v)
ECOPY = {a: Lx.copy_member('e', a) for a in (1, 2, 3, 4)}
ECC = {a: Lx.copy_member('e^c', a) for a in (1, 2, 3, 4)}
say("pairings <e_L[a], e^c[b]> (rows a, cols b):")
tabp = [[Lx.ip(ECOPY[a], ECC[b]) for b in (1, 2, 3, 4)] for a in (1, 2, 3, 4)]
for r in tabp: say("   ", [int(x) for x in r])
day = Lx.lin((1, tuple(Fr(x) for x in (3, 6, 8, 15, 10, 6, 3, 1))))
def dayq(v): return Lx.ip(day, v)
res5 = {}
for a in (1, 2, 3, 4):
    eL_a = E12(ECOPY[a]); f = E12(mneg(ECC[a]))            # right-hand electron -e^c[a]
    lam_a = sub(f, eL_a)                                     # operator's E8 part
    L8 = tuple(int(x) for x in lam_a[:8])
    nm = ip(lam_a, lam_a)
    # E8 quantum numbers of lam_a: Q, colour, T3 pairings (lib_hinge wires)
    sp_ = Lx.wire_pairing_split(L8, L8)
    q = Lx.ip(L8, Lx.Qv); z = Lx.ip(L8, Lx.Zv)
    col = (Lx.ip(L8, Lx.N1), Lx.ip(L8, Lx.N3)); t2 = Lx.ip(L8, Lx.N2)
    # exhaustive: places p (for e_L[a]) and q (for -e^c[a]) with both real and operator real, |c_j| <= 3
    found = []
    singles = [(0, 0, 0, 0)] + [tuple(m if k == j else 0 for k in range(4)) for j in range(4) for m in range(-3, 4) if m]
    for p in singles:
        sp_state = add(eL_a, *[sc(p[j], n[j]) for j in range(4)])
        if cls(sp_state) != 'real': continue
        for qq in singles:
            tgt = add(f, *[sc(qq[j], n[j]) for j in range(4)])
            if cls(tgt) != 'real': continue
            op = sub(tgt, sp_state)
            if cls(op) == 'real': found.append((p, qq))
    res5[a] = dict(norm_lambda=nm, Q=str(q), colour=[str(c) for c in col], T3x2=str(t2), Z=str(z), wire_split={k: str(v) for k, v in sp_.items()},
                   day=str(dayq(L8)), n_found=len(found), found=[str(x) for x in found[:6]])
    say(f" copy {a}: lambda = -(e_L+e^c): norm {nm}, Q-pairing {q}, colour {col}, T3x2 {t2}, wire split {{{', '.join(k+':'+str(v) for k, v in sp_.items())}}}, day <b,lambda> = {dayq(L8)}; "
        f"real transitions e_L[a]@p -> -e^c[a]@q with operator real: {len(found)}")
allfound = {a: res5[a]['n_found'] for a in res5}
# structure of the found pairs: always p = -s n_i, q = s n_k, i != k?
a = 1
eL_a = E12(ECOPY[a]); f = E12(mneg(ECC[a]))
pat = Counter()
for p in [(0,0,0,0)] + [tuple(m if k == j else 0 for k in range(4)) for j in range(4) for m in range(-3, 4) if m]:
    for qq in [(0,0,0,0)] + [tuple(m if k == j else 0 for k in range(4)) for j in range(4) for m in range(-3, 4) if m]:
        S = add(eL_a, *[sc(p[j], n[j]) for j in range(4)]); T = add(f, *[sc(qq[j], n[j]) for j in range(4)])
        if cls(S) == 'real' and cls(T) == 'real' and cls(sub(T, S)) == 'real':
            pat[(tuple(p), tuple(qq))] += 1
say("copy 1 transitions (p, q) as link coordinates:", sorted(pat))
OUT['item5'] = res5
# compare with Higgs roots of E8 and with lambda: lam_a - r_H
Hn = Lx.HIGGS_NEUTRAL_ROOTS
lam1 = tuple(int(x) for x in sub(E12(mneg(ECC[1])), E12(ECOPY[1]))[:8])
d = [(Lx.ip(tuple(a_ - b_ for a_, b_ in zip(lam1, r)), tuple(a_ - b_ for a_, b_ in zip(lam1, r))), Lx.ip(r, lam1)) for r in Hn]
say("copy 1: lambda vs the 12 neutral Higgs roots r: (|lambda - r|^2, <lambda,r>) sorted:", sorted(d))
# E8 alone: which pairs (e_L[a], -e^c[b]) join by an E8 root (norm 2)?
say("E8 root joins e_L[a] to -e^c[b] iff <e_L[a], e^c[b]> = -1:", [[int(x) == -1 for x in r] for r in tabp])
# general: any orthogonal pair of E8 roots (alpha, beta) joins in E12 at (-s n_i, s n_k)?
rnd = random.Random(5)
ok = 0; tot = 0
for _ in range(60):
    al = rnd.choice(Lx.ROOTS); be = rnd.choice([r for r in Lx.ROOTS if Lx.ip(al, r) == 0])
    i, k = rnd.sample(range(4), 2); s = rnd.choice([1, -1])
    S = add(E12(al), sc(-s, n[i])); T = add(E12(be), sc(s, n[k])); O = sub(T, S)
    tot += 1; ok += (cls(S) == 'real' and cls(T) == 'real' and cls(O) == 'real')
say("random orthogonal root pairs (alpha, beta) at (-s n_i, s n_k): all three real in", ok, "of", tot)
OUT['item5']['orthogonal_pairs'] = (ok, tot)

# ---- extras
say("\n=== extras")
# uniform amplitude on unions of copies
for sub_ in ([1], [1, 2], [1, 2, 3], [1, 2, 3, 4], [1, 4]):
    rts = [v for c in sub_ for v in L.COPIES[c]]
    say(f"copies {sub_}: (rank A, rank A|1) =", uniform_amp(rts))
say("day <b,.> over the 16 of copy 1: values", sorted(Counter(int(dayq(v)) for v in L.COPIES[1]).items()))
OUT['extras'] = {}
Hn = L.HIGGS_NEUTRAL_ROOTS
lam1 = tuple(int(x) for x in sub(E12(mneg(ECC[1])), E12(ECOPY[1]))[:8])
for r in Hn:
    if L.ip(r, lam1) == 2:
        rho = tuple(a_ - b_ for a_, b_ in zip(lam1, r))
        say("lambda_1 = r_H + rho with r_H neutral Higgs root, rho:", L.classify_root(rho), "; <r_H, rho> =", L.ip(r, rho),
            "; Higgs root wire split Z, room:", L.wire_pairing_split(r, r)['Z'], L.wire_pairing_split(r, r)['room'])
        break
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
open('<local-path>', 'w').write("\n".join(LOG))
