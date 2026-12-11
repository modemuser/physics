"""Run 1974: a mass term in frames. Exact. src/python/physics/ read-only. Older labels unless said."""
import sys; sys.dont_write_bytecode = True
import physics.frame as F, physics.labels as Lb
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import sympy as sp
R = list(F.ROOTS); IDX = {r: i for i, r in enumerate(R)}
fr = {r: tuple(F.frame(r)) for r in R}; old = {r: Lb.old_label(r) for r in R}; tk = {r: Lb.tick_frame_label(r) for r in R}
add = lambda *vs: tuple(map(sum, zip(*vs)))
neg = lambda v: tuple(-x for x in v)
T = lambda v: sum(v); m2 = lambda v: T(v) ** 2 - sum(x * x for x in v)
spat = lambda v: tuple(Fr(4 * x - T(v), 4) for x in v)
e = lambda k: tuple(int(i == k - 1) for i in range(8)); TH = tuple(F.THETA)
inner = F.inner
D5 = {r for r in R if inner(r, e(7)) == 0 and inner(r, e(8)) == 0 and inner(r, TH) == 0}
Rset = set(R)
L = {'e': [], 'nu': [], 'u': [], 'd': []}; Rt = {'e': [], 'nu': [], 'u': [], 'd': []}
for r in R:
    l = old[r]
    if l.generation is None or l.generation < 0: continue
    if l.kind in L: L[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Rt: Rt[l.kind[:-2]].append(r)
trip = []  # (kind, gi, gj, a, b, h)
for k in L:
    for a in L[k]:
        for b in Rt[k]:
            if old[a].colour != tuple(-x for x in old[b].colour) and old[a].colour != old[b].colour and False: pass
            h = neg(add(a, b))
            if h in Rset: trip.append((k, old[a].generation, old[b].generation, a, b, h))
print('1. triples a+b+h=0, a in {e,nu,u,d} (positive copies), b in conjugates of the same kind:', len(trip))
print('   by kind and (gen a, gen b):', sorted(Counter((t[0], t[1], t[2]) for t in trip).items()))
print('   same-kind restriction: charge conservation forces h neutral-type; also scanned all kind pairs below')
bad = sum(1 for t in trip if add(fr[t[3]], fr[t[4]], fr[t[5]]) != (0, 0, 0, 0)); print('   v(a)+v(b)+v(h)=0 fails on', bad, 'of', len(trip))
# colour matching: for quarks, a colour index; h colourless?
col = Counter((t[0], old[t[3]].colour, old[t[4]].colour, str(old[t[5]].colour), old[t[5]].kind, tk[t[5]].kind) for t in trip)
print('   (kind, colour a, colour b, colour h, old kind of h, tick kind of h):')
for k, v in sorted(col.items(), key=str): print('    ', k, v)
print('   rows: kind gi gj | h (simple-root coords) | old label of h (kind,Y,T3,col) | tick label (kind,colour,T3,Y) | frame | T_h | m2_h | D5? | spatial part of h x4 | T_a T_b')
for t in sorted(trip, key=lambda t: (t[0], t[1], t[2], old[t[3]].colour)):
    k, gi, gj, a, b, h = t; o, w = old[h], tk[h]
    print('    ', k, gi, gj, '|', h, '|', (o.kind, str(o.Y), str(o.T3), o.colour), '|', (w.kind, w.colour, str(w.T3), str(w.Y)), '|', fr[h], '| T', T(fr[h]), '| m2', m2(fr[h]), '| D5', h in D5, '| s', tuple(map(str, spat(fr[h]))), '|', T(fr[a]), T(fr[b]))
# 2 tables
print('\n2. tables m^2(h), own time T_h, per kind; entries over (gen a rows, gen b cols), colours merged if equal')
tabs = {}
for k in L:
    M = [[None] * 4 for _ in range(4)]; TT = [[None] * 4 for _ in range(4)]
    for t in trip:
        if t[0] != k: continue
        i, j = t[1] - 1, t[2] - 1; vals = (m2(fr[t[5]]), T(fr[t[5]]))
        if M[i][j] is None: M[i][j] = set()
        M[i][j].add(vals[0]); 
        if TT[i][j] is None: TT[i][j] = set()
        TT[i][j].add(vals[1])
    tabs[k] = (M, TT)
    print('  kind', k)
    for i in range(4): print('    m2', [sorted(x) if x else '-' for x in M[i]], ' T', [sorted(x) if x else '-' for x in TT[i]])
    miss = [(i + 1, j + 1) for i in range(4) for j in range(4) if M[i][j] is None]
    print('    missing (gen a, gen b):', miss)
    single = all(x is None or len(x) == 1 for r_ in M for x in r_)
    print('    one value per entry:', single)
    if single:
        A = sp.Matrix(4, 4, lambda i, j: sp.Integer(next(iter(M[i][j]))) if M[i][j] else 0)
        print('    symmetric:', A == A.T, '; distinct nonzero values:', sorted({x for x in A if x != 0}))
        print('    eigenvalues of m2 table (missing as 0):', A.eigenvals())
        if A == A.T:
            print('    eigenvalues numeric 12 digits:', [sp.N(x, 12) for x in A.eigenvals()])
        print('    singular values:', [sp.N(s, 12) for s in A.singular_values()])
        if all(x >= 0 for x in A):
            B = A.applyfunc(sp.sqrt); print('    sqrt table eigenvalues:', [sp.N(x, 12) for x in B.eigenvals()], ' singular:', [sp.N(s, 12) for s in B.singular_values()])
        else: print('    table has negative entries: sqrt table skipped')
        for dropped in range(4):
            idx = [x for x in range(4) if x != dropped]; S = A.extract(idx, idx)
            print('    sub-table gens', [x + 1 for x in idx], 'rows', S.tolist(), ' distinct offdiag', sorted({S[i, j] for i in range(3) for j in range(3) if i != j}))
# generation geometry
print('\n   spatial parts of the generations (x4) and Gram of s_i:')
sp_g = {}
for r in R:
    l = old[r]
    if l.generation and l.generation > 0 and l.kind in ('e', 'u', 'd', 'nu'): sp_g.setdefault(l.generation, set()).add(tuple(4 * s for s in spat(fr[r])))
print('   ', {g: sorted(v) for g, v in sorted(sp_g.items())})
sg = {g: [Fr(x, 4) for x in next(iter(v))] for g, v in sp_g.items()}
print('    s_i.s_j (in turns of f units; frame metric is sum f_i g_i - T T so spatial dot = sum s s):', {(i, j): sum(x * y for x, y in zip(sg[i], sg[j])) for i in sg for j in sg if i <= j})
# extra: all kind pairs joined (any a left, any b right, any kind, any sign of gen) with h in R
print('\n   scan: all a in left kinds {e,nu,u,d} (positive copies), all b in right kinds {e^c,..} positive copies, any combination with h a root:')
allk = Counter()
for ka in L:
    for kb in Rt:
        for a in L[ka]:
            for b in Rt[kb]:
                if neg(add(a, b)) in Rset: allk[(ka, kb)] += 1
print('   ', sorted(allk.items()))
# 3 the joining roots
hs = {t[5] for t in trip}
print('\n3. distinct joining roots h:', len(hs), '; in D5:', sum(h in D5 for h in hs), '; T values', sorted(Counter(T(fr[h]) for h in hs).items()), '; tick kinds', sorted(Counter(tk[h].kind for h in hs).items()))
print('   old kinds of h:', sorted(Counter(old[h].kind for h in hs).items()))
# neutral lepton-doublet roots in the tick's frame
def places(r):
    y = [Fr(inner(r, c), 5) for c in Lb.CSB5]; return Lb._turning_label(y)
nlh = [r for r in R if tk[r].kind in ('L', 'Lbar') and tk[r].charge == 0]
print('   tick-frame neutral lepton-doublet roots:', len(nlh), '; of them in hs:', sum(r in hs for r in nlh))
rows = defaultdict(list)
for r in nlh: rows[str(places(r))].append(r)
print('   by turning-five label (pair of places) -> frame, T, m2, D5:')
for k, v in sorted(rows.items()):
    print('    ', k, [(fr[r], T(fr[r]), m2(fr[r]), r in D5, tk[r].kind, r in hs) for r in v])
print('   m2 of the ten neutral (tick) roots by pair:', sorted(Counter(m2(fr[r]) for r in nlh).items()))
print('   m2 values in hs:', sorted(Counter(m2(fr[h]) for h in hs).items()))
# 4 Higgs role vs three neutrinos
print('\n4. one slot: for each neutral lepton-doublet root h, its disjoint partners (3) and sharing-place (6):')
P = {r: places(r) for r in nlh}
def pair(r): 
    p = P[r]; return frozenset(p[1]) if p and p[0] == '2' else None
pl = {r: pair(r) for r in nlh}
for r in nlh[:0]: pass
seen = defaultdict(list)
for r in nlh: seen[pl[r]].append(r)
for h in nlh:
    dis = [r for r in nlh if r != h and pl[r] and pl[h] and not (pl[r] & pl[h])]
    sh = [r for r in nlh if r != h and pl[r] and pl[h] and (pl[r] & pl[h])]
    print('   h', sorted(pl[h]) if pl[h] else pl[h], 'm2', m2(fr[h]), 'T', T(fr[h]), 'disjoint:', [(m2(fr[r]), T(fr[r])) for r in dis], 'sharing:', [(m2(fr[r]), T(fr[r])) for r in sh], 'a+h pairs sum? <h,r>', sorted({inner(h, r) for r in dis}), sorted({inner(h, r) for r in sh}))
# 5 shedding
print('\n5. shedding among the triples (frame differences c n_j):')
cnt = Counter(); ex = []
for t in trip:
    k, gi, gj, a, b, h = t
    for name, x, y in (('v(a)=-v(b)+c n_j', fr[a], neg(fr[b])), ('v(a)=v(h)+c n_j', fr[a], fr[h]), ('v(b)=-v(a)+c n_j', fr[b], neg(fr[a])), ('v(a)=-v(h)+c n_j', fr[a], neg(fr[h]))):
        d = tuple(p - q for p, q in zip(x, y)); nz = [(i, c) for i, c in enumerate(d) if c]
        if len(nz) == 1: cnt[(name, k, nz[0][1])] += 1; ex.append((name, k, gi, gj, nz[0], m2(x), m2(y)))
print('   counts (relation, kind, c):', sorted(cnt.items()))
print('   examples:', ex[:12])
# 4 (redone with the ten of kind L only, tick's-frame labels: one sign, no opposites)
print('\n4b. the ten L-kind neutral roots only (tick labels): pair, frame, T, m2, |s|^2 (spatial part squared, f units), then partners')
ten = [r for r in nlh if tk[r].kind == 'L']
ss = lambda v: sum(x * x for x in spat(v))
for h in sorted(ten, key=lambda r: sorted(pl[r])):
    dis = [r for r in ten if r != h and not (pl[r] & pl[h])]; sh = [r for r in ten if r != h and (pl[r] & pl[h])]
    print('   ', sorted(pl[h]), fr[h], 'T', T(fr[h]), 'm2', m2(fr[h]), '|s|^2', ss(fr[h]), '| disjoint (3):', sorted((m2(fr[r]), T(fr[r])) for r in dis), '| sharing (6):', sorted((m2(fr[r]), T(fr[r])) for r in sh))
print('   identity check m2 = (3/4)T^2 - |s|^2 on all 240 roots, failures:', sum(1 for r in R if Fr(3, 4) * T(fr[r]) ** 2 - ss(fr[r]) != m2(fr[r])))
print('   old-label joining roots: |s|^2 and T:', sorted({(T(fr[h]), ss(fr[h]), m2(fr[h])) for h in hs}))
