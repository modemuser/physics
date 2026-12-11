"""Run 1975: colourless sets as bodies. Exact. src/python/physics/ read-only. Older labels. Frames of sets add link by link (rule by hand)."""
import sys; sys.dont_write_bytecode = True
import itertools, random
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np
import physics.frame as F, physics.labels as Lb
R = list(F.ROOTS); IDX = {r: i for i, r in enumerate(R)}
fr = [tuple(F.frame(r)) for r in R]; old = [Lb.old_label(r) for r in R]; inner = F.inner
Tof = lambda f: sum(f); m2 = lambda f: sum(f) ** 2 - sum(x * x for x in f)
e = lambda k: tuple(int(i == k - 1) for i in range(8))
add = lambda *fs: tuple(sum(x) for x in zip(*fs))
def BL(l):
    k = l.kind; s = -1 if k.startswith('-') else 1; k = k.lstrip('-')
    b = {'u': Fr(1,3), 'd': Fr(1,3), 'u^c': Fr(-1,3), 'd^c': Fr(-1,3), 'e': Fr(-1), 'nu': Fr(-1), 'e^c': Fr(1), 'nu^c': Fr(1)}.get(k)
    return None if b is None else s * b
matter = [i for i in range(240) if BL(old[i]) is not None and sorted(fr[i]) == list(range(min(fr[i]), min(fr[i]) + 4))]
print('matter roots', len(matter))
kind = lambda i: old[i].kind
col = lambda i: tuple(old[i].colour) if isinstance(old[i].colour, tuple) else (0, 0)
Y = {i: old[i].Y for i in matter}; T3 = {i: old[i].T3 for i in matter}; Q = {i: old[i].T3 + old[i].Y for i in matter}
BLd = {i: BL(old[i]) for i in matter}
Tch = lambda Yt, T3t, w, bl: -(4*Yt + 12*T3t + 8*(w[0]+w[1]) + 10*bl)
# spatial parts (times 4): 4 f_i - T
sp = {i: tuple(4*x - Tof(fr[i]) for x in fr[i]) for i in matter}
# ---- Q1: Gram matrix of spatial parts
gens = sorted({old[i].generation for i in matter}, key=str); print('generation labels', gens)
rep = {}
for i in matter: rep.setdefault(old[i].generation, set()).add(sp[i])
print('spatial part (x4) of each generation label:', {str(g): sorted(v) for g, v in rep.items()})
S = {g: next(iter(v)) for g, v in rep.items() if len(v) == 1}
assert all(len(v) == 1 for v in rep.values())
ks = [1, 2, 3, 4]
G = [[Fr(sum(a*b for a, b in zip(S[g], S[h])), 16) for h in ks] for g in ks]
print('Gram <s_g, s_g\'> for the four generations (g=1..4):'); [print('   ', [str(x) for x in r]) for r in G]
print('opposite labels: s_(-g) = -s_g :', all(S[-g] == tuple(-x for x in S[g]) for g in ks))
sg = lambda g: S[g] if g > 0 else tuple(-x for x in S[-g])
def formula(Sset):
    Yt = sum(Y[i] for i in Sset); T3t = sum(T3[i] for i in Sset); bl = sum(BLd[i] for i in Sset)
    w = (sum(col(i)[0] for i in Sset), sum(col(i)[1] for i in Sset))
    Tt = Tch(Yt, T3t, w, bl)
    n = [0]*4
    for i in Sset:
        g = old[i].generation; n[abs(g)-1] += 1 if g > 0 else -1
    s2 = sum(n[a]*n[b]*G[a][b] for a in range(4) for b in range(4))
    return Tt, s2, Fr(3, 4) * Tt**2 - s2
def actual(Sset):
    v = add(*[fr[i] for i in Sset]); return Tof(v), m2(v)
random.seed(3); bad = 0; N = 0
quarks = [i for i in matter if kind(i) in ('u','d','-u^c','-d^c')]
antiq = [i for i in matter if kind(i) in ('-u','-d','u^c','d^c')]
leps = [i for i in matter if i not in set(quarks) | set(antiq)]
print('quarks', len(quarks), 'antiquarks', len(antiq), 'leptons', len(leps), Counter(kind(i) for i in leps))
for _ in range(100000):
    k = random.choice([1,2,3,4,5,6]); Ss = random.sample(matter, k)
    Tt, s2, mm = formula(Ss); Ta, ma = actual(Ss); N += 1
    if Tt != Ta or mm != ma: bad += 1
print('Q1 formula m^2 = (3/4)T^2 - |S|^2 with T from charges; failures on', bad, 'of', N, 'random matter sets (all sizes 1..6, colour included in T)')
# ---- colourless threes
byc = defaultdict(list)
for i in quarks: byc[col(i)].append(i)
print('colours', {k: len(v) for k, v in byc.items()})
cl = list(byc.values())
threes = [(a, b, c) for a in cl[0] for b in cl[1] for c in cl[2]]
print('colourless threes', len(threes))
bad = 0; rows = []
short = {'u': 'uL', 'd': 'dL', '-u^c': 'uR', '-d^c': 'dR'}
for t in threes:
    Tt, s2, mm = formula(t); Ta, ma = actual(t)
    if Tt != Ta or mm != ma: bad += 1
    cont = tuple(sorted(short[kind(i)] for i in t)); ng = len({old[i].generation for i in t})
    rows.append((t, cont, ng, Yt:=sum(Y[i] for i in t), sum(T3[i] for i in t), sum(Q[i] for i in t), Tt, s2, ma))
print('Q1 check on all', len(threes), 'colourless threes: failures', bad)
print('Q2 table by content: content | Q | Y | T3 | T | |S|^2 values {value: (n time-like, n space-like)} by number of generations (1,2,3)')
tab = defaultdict(lambda: defaultdict(lambda: [0, 0])); info = {}
for t, cont, ng, Yt, T3t, Qt, Tt, s2, ma in rows:
    tab[(cont, ng)][s2][0 if ma > 0 else 1] += 1; info[cont] = (Qt, Yt, T3t, Tt)
for cont in sorted(info):
    Qt, Yt, T3t, Tt = info[cont]
    print(f'  {"".join(cont)}: Q={Qt} Y={Yt} T3={T3t} T={Tt} (3/4)T^2={Fr(3,4)*Tt**2}')
    for ng in (1,2,3):
        if (cont, ng) in tab: print(f'      {ng} generation(s):', {str(k): tuple(v) for k, v in sorted(tab[(cont, ng)].items())})
print('time-like iff (3/4) T^2 > |S|^2 : check', all((r[8] > 0) == (Fr(3,4)*r[6]**2 > r[7]) for r in rows))
tl = Counter((r[5], r[2]) for r in rows if r[8] > 0); sl = Counter((r[5], r[2]) for r in rows if r[8] < 0); nl = Counter((r[5], r[2]) for r in rows if r[8] == 0)
print('Q2 electric charge of time-like threes (Q, ngens): count', sorted(tl.items(), key=str)); print('   space-like', sorted(sl.items(), key=str)); print('   null', dict(nl))
print('   one generation: time-like Q:', sorted({str(r[5]) for r in rows if r[2]==1 and r[8]>0}), ' space-like Q:', sorted({str(r[5]) for r in rows if r[2]==1 and r[8]<0}))
print('   all: time-like', sum(tl.values()), 'space-like', sum(sl.values()), 'null', sum(nl.values()))
# ---- Q3 quark-antiquark colourless pairs
cw = lambda S_: (sum(col(i)[0] for i in S_), sum(col(i)[1] for i in S_))
pairs = [(i, j) for i in quarks for j in antiq if cw((i, j)) == (0, 0) and R[j] != tuple(-x for x in R[i])]
print('Q3 colourless quark-antiquark pairs (not a root and its opposite):', len(pairs))
c3 = Counter(); nullp = []
for i, j in pairs:
    Tt, s2, mm = formula((i, j)); Ta, ma = actual((i, j)); assert (Tt, mm) == (Ta, ma)
    cont = tuple(sorted((short.get(kind(i), kind(i)), kind(j)))); c3[('time' if ma > 0 else 'space' if ma < 0 else 'null')] += 1
    if ma == 0: nullp.append((i, j))
print('   ', dict(c3))
tabp = defaultdict(Counter)
for i, j in pairs:
    Tt, s2, mm = formula((i, j)); tabp[(kind(i), kind(j), Tt, abs(old[i].generation) == abs(old[j].generation))][('t' if mm > 0 else 's' if mm < 0 else 'n', str(s2))] += 1
for k, v in sorted(tabp.items(), key=str): print('    (quark, antiquark, T, same generation):', k, dict(v))
print('   Q of the pairs:', Counter(str(Q[i]+Q[j]) for i, j in pairs))
print('   null pairs:', len(nullp))
cn = Counter()
for i, j in nullp:
    v = add(fr[i], fr[j]); Tt = Tof(v)
    cn[(kind(i), kind(j), 'same gen' if abs(old[i].generation)==abs(old[j].generation) else 'diff gen', Tt, tuple(sorted(v)), 'one link' if sum(1 for x in v if x) == 1 else 'multiple', str(Q[i]+Q[j]))] += 1
for k, v in sorted(cn.items(), key=str): print('     ', k, 'x', v)
# is v a multiple of a single link? is the null v a multiple of some fixed ray?
rays = Counter(); 
for i, j in nullp:
    v = add(fr[i], fr[j]); from math import gcd; g = 0
    for x in v: g = gcd(g, abs(x))
    rays[tuple(sorted(x // g for x in v))] += 1
print('   null pair frames reduced by gcd, sorted entries:', dict(rays))
# ---- Q4 six quarks (two of each colour), quark threes with leptons
def vec_stats(sets):
    pass
Qt_ = lambda S_: sum(Q[i] for i in S_)
t6 = Counter(); ex6 = {}; tT = Counter(); mxS = {}
pr = [list(itertools.combinations(c, 2)) for c in cl]
fr_arr = {i: np.array(fr[i]) for i in quarks}
for A in pr[0]:
    fa = fr[A[0]]; fa = add(fr[A[0]], fr[A[1]])
    for B in pr[1]:
        fb = add(fa, fr[B[0]], fr[B[1]])
        for C in pr[2]:
            v = add(fb, fr[C[0]], fr[C[1]]); mm = m2(v)
            qq = Q[A[0]]+Q[A[1]]+Q[B[0]]+Q[B[1]]+Q[C[0]]+Q[C[1]]
            key = (str(qq), 'time' if mm > 0 else 'space' if mm < 0 else 'null'); t6[key] += 1
            Tv = Tof(v); tT[(Tv, 'time' if mm > 0 else 'space' if mm < 0 else 'null')] += 1; mxS[Tv] = max(mxS.get(Tv, 0), Fr(3, 4)*Tv**2 - mm)
            if key not in ex6 or mm < ex6[key][0]: ex6[key] = (mm, Tof(v))
print('Q4 colourless six quarks (two of each colour):', sum(t6.values()), ' by total Q and kind:', sorted(t6.items()))
print('   example min m^2 for each key:', {k: ex6[k] for k in sorted(ex6)})
print('   six quarks by own time T: (T, kind): count', sorted(tT.items()), '\n   max |S|^2 at each T:', {k: str(v) for k, v in sorted(mxS.items())})
# three quarks plus lepton(s)
tl_ = Counter(); 
for t in threes:
    v0 = add(*[fr[i] for i in t]); q0 = Qt_(t)
    for l in leps:
        v = add(v0, fr[l]); mm = m2(v); tl_[(1, str(q0+Q[l]), 'time' if mm>0 else 'space' if mm<0 else 'null')] += 1
    for a, b in itertools.combinations(leps, 2):
        v = add(v0, fr[a], fr[b]); mm = m2(v); tl_[(2, str(q0+Q[a]+Q[b]), 'time' if mm>0 else 'space' if mm<0 else 'null')] += 1
print('   three quarks + 1 or 2 leptons (n leptons, total Q, kind):'); [print('      ', k, v) for k, v in sorted(tl_.items(), key=str)]
# the exact rule: time-like iff |T| > (2/sqrt3)|S| holds by the formula; show |T|/|S| for the 6 quarks
# smallest colourless time-like sets by total charge, sets of distinct matter roots, sizes 1..4
print('Q4 smallest colourless time-like sets of matter roots, by total electric charge (distinct roots)')
found = {}
Tarr = {i: Tof(fr[i]) for i in matter}
for k in (1, 2, 3):
    for Ss in itertools.combinations(matter, k):
        if cw(Ss) != (0, 0): continue
        q = Qt_(Ss)
        if q not in (0, 1, -1, 2, -2) : continue
        if (q, k) in found: found[(q, k)][0] += 1; continue
        mm = m2(add(*[fr[i] for i in Ss]))
        if mm > 0: found[(q, k)] = [1, tuple(kind(i) for i in Ss), mm]
for k in sorted(found, key=lambda x: (x[0], x[1])): print('   Q', k[0], 'size', k[1], 'first time-like example', found[k][1], 'm^2', found[k][2], ' (count of later ones seen:', found[k][0]-1, ')')
# size 4 by numpy would be heavy; do size 4 only for those Q missing at smaller sizes
missing = [q for q in (0,1,-1,2,-2) if not any((q, k) in found for k in (1,2,3))]
print('   charges with no time-like colourless set up to size 3:', missing)
# ---- Q5 weak isospin
a2 = e(2); print('Q5 alpha_2 frame', fr[IDX[a2]], 'f(alpha_2) =', F.day_sum(a2))
refl = lambda g, r: tuple(x - inner(r, g) * y for x, y in zip(g, g)) if False else tuple(x - inner(r, g) * y for x, y in zip(r, g))
def blindw(Ss):
    v0 = add(*[fr[i] for i in Ss]); return add(*[fr[IDX[refl(a2, R[i])]] for i in Ss]) == v0
cnt = Counter(); random.seed(5)
for _ in range(60000):
    k = random.choice([1,2,3,4]); Ss = random.sample(matter, k); t3 = sum(T3[i] for i in Ss)
    cnt[(k, t3 == 0, blindw(Ss))] += 1
print('   (size, total T3 = 0, frame blind to the weak reflection):', sorted(cnt.items()))
# all roots incl. non-matter: single and pairs exhaustively
c2 = Counter()
for i in range(240): c2[('1', inner(R[i], a2) == 0, blindw([i]))] += 1
for a, b in itertools.combinations(range(240), 2): c2[('2', inner(add(R[a], R[b]), a2) == 0, blindw([a, b]))] += 1
print('   all 240 roots and pairs: (size, <sum,alpha_2>=0, blind):', sorted(c2.items()))
def free(Ss): return cw(Ss) == (0, 0) and sum(T3[i] for i in Ss) == 0
print('   smallest matter sets free of colour and weak choice:')
for k in (1, 2, 3):
    c = Counter(); exs = {}
    for Ss in itertools.combinations(matter, k):
        if free(Ss):
            key = (tuple(sorted(kind(i) for i in Ss)), str(Qt_(Ss)), 'time' if m2(add(*[fr[i] for i in Ss])) > 0 else 'space/null'); c[key] += 1
    print('    size', k, 'total sets', sum(c.values()))
    qs = Counter(); 
    for key, v in c.items(): qs[(key[1], key[2])] += v
    print('      by (Q, kind):', sorted(qs.items()))
    if k <= 2: print('      by content:', sorted(c.items(), key=str))
    else:
        # sort threes: show content with Q
        print('      contents (quark kinds / leptons):', sorted(Counter((key[0], key[1]) for key in c for _ in range(1)).items(), key=str)[:60])
# integer charge vs colourless and weak singlet, size <= 3
ci = Counter()
for k in (1, 2, 3):
    for Ss in itertools.combinations(matter, k):
        q = Qt_(Ss); ci[(k, cw(Ss) == (0,0), sum(T3[i] for i in Ss) == 0, q.denominator == 1)] += 1
print('   (size, colourless, weak singlet, integer Q) counts:', sorted(ci.items()))
# ---- Q6 shedding between colourless threes
frames = np.array([add(*[fr[i] for i in t]) for t in threes]); n = len(threes)
cont = [tuple(sorted(short[kind(i)] for i in t)) for t in threes]; ngn = [len({old[i].generation for i in t}) for t in threes]
M2 = [m2(tuple(f)) for f in frames.tolist()]
shed = Counter(); badp = 0; total = 0; sd = Counter()
for a in range(n):
    d = frames[a] - frames
    nz = (d != 0).sum(axis=1); idx = np.where(nz == 1)[0]
    for b in idx:
        j = int(np.nonzero(d[b])[0][0]); c = int(d[b][j])
        Tb = int(frames[b].sum()); pj = Tb - int(frames[b][j])
        if M2[a] - M2[b] != 2*c*pj: badp += 1
        total += 1
        shed[(cont[a], cont[b], c)] += 1
        sd[(('t' if M2[a] > 0 else 's'), ('t' if M2[b] > 0 else 's'), c)] += 1
print('Q6 ordered pairs of colourless threes with v_A - v_B = c n_j:', total, ' CRY-1705 formula failures', badp)
print('   by (A kind, B kind, c):', sorted(sd.items(), key=str))
ud = {k: v for k, v in shed.items() if (k[0] == ('dL','dL','uL') and k[1] == ('dL','uL','uL')) or (k[0] == ('dL','uL','uL') and k[1] == ('dL','dL','uL'))}
print('   between udd and uud (left-handed):', sorted(ud.items(), key=str))
print('   by contents (A, B, c), top 40:'); [print('      ', k, v) for k, v in sorted(shed.items(), key=lambda kv: -kv[1])[:40]]
print('   distinct (A content, B content, c) triples:', len(shed))
# Frame multiplicity: how many distinct frames among threes
print('distinct frames among the threes:', len({tuple(f) for f in frames.tolist()}))

# ---- extras
print('EXTRA generation label of each quark kind (older labels):', {k: sorted({old[i].generation for i in matter if kind(i) == k}) for k in ('u','d','-u^c','-d^c','-u','-d','u^c','d^c','e','nu','e^c','nu^c')})
print('EXTRA null pairs: (quark kind, gen, antiquark kind, gen, one link?) counts')
c = Counter()
for i, j in nullp:
    v = add(fr[i], fr[j]); c[(kind(i), old[i].generation, kind(j), old[j].generation, 'link' if sum(1 for x in v if x)==1 else 'ray')] += 1
for k, v in sorted(c.items(), key=str): print('     ', k, v)
print('EXTRA udd (dLdLuL) -> uud (dLuLuL), c=12: A=udd, B=uud with v_A = v_B + 12 n_j')
c = Counter()
for a in range(n):
    if cont[a] != ('dL','dL','uL'): continue
    d = frames[a] - frames; idx = np.where(((d != 0).sum(axis=1) == 1))[0]
    for b in idx:
        if cont[b] == ('dL','uL','uL'):
            j = int(np.nonzero(d[b])[0][0]); c[(ngn[a], ngn[b], j, int(d[b][j]), M2[a], M2[b], int(frames[b].sum()) - int(frames[b][j]))] += 1
for k, v in sorted(c.items(), key=str): print('     (A gens, B gens, link j, c, m2_A, m2_B, p_j)', k, v)
print('EXTRA shedding c values overall:', sorted(Counter(k[2] for k in shed.elements()).items()) if False else sorted({k[2] for k in shed}))
print('EXTRA space->time with one generation A (udd) etc: sets of (A time/space, B time/space, c) listed above')
