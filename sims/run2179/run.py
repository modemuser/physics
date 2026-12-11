"""run2179: a product in place of a sum: the Gram determinant (squared volume, the wedge) of a cluster of nucleon
roots, its relatives (permanent, the tick's overlap, blocks, counts), ranks, and parameter-free criteria against the
measured table of run 2174.
Labels: the tick's frame (CRY-1885), standard order, five places (20 nucleon roots); eight places in section 8.
Exact integers and Fractions; nothing fitted.  Objects, orbits, the measured loader: run 2174's own code (its first
three sections are executed unchanged, output muted).
Run: PYTHONPATH=. .venv/bin/python sims/run2179/run.py > sims/run2179/out.txt
"""
import sys, os, io, json, itertools, collections, contextlib, math, time
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
T0 = time.time()
SRC = open(os.path.join(ROOT, 'sims/run2174/run.py')).read()
MARK = '# ================================================================ 4. the structure side'
assert MARK in SRC
with contextlib.redirect_stdout(io.StringIO()):
    exec(compile(SRC.split(MARK)[0], 'run2174_prefix', 'exec'))
assert not FAILS
RES = {}; FAILS = []
import numpy as np, sympy as sp
from physics.labels import tick_frame_label
C = collections.Counter

def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

def det(M):
    """exact determinant of an integer (or Fraction) matrix: fraction-free elimination."""
    M = [[Fr(x) for x in row] for row in M]; n = len(M); d = Fr(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None: return Fr(0)
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            if f:
                for c in range(i, n): M[r][c] -= f * M[i][c]
    return d
def rank(M):
    M = [[Fr(x) for x in row] for row in M]; r = 0; n = len(M); m = len(M[0]) if n else 0
    for c in range(m):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, n):
            f = M[i][c] / M[r][c]
            if f:
                for k in range(c, m): M[i][k] -= f * M[r][k]
        r += 1
    return r
def perm(M):
    n = len(M); dp = {0: 1}
    for i in range(n):
        nd = collections.defaultdict(int)
        for mask, v in dp.items():
            for j in range(n):
                if not mask >> j & 1 and M[i][j]: nd[mask | 1 << j] += v * M[i][j]
        dp = nd
    return dp.get((1 << n) - 1, 0)
def I(x):
    x = Fr(x); assert x.denominator == 1; return int(x)
def sub(Mx, mem): return [[Mx[i][j] for j in mem] for i in mem]

# ================================================================ 0. the blocks
say('== 0. the 20 nucleon roots in the four blocks (Y, T3, the places\' four, colour)')
G20l = [[int(x) for x in row] for row in G20]
tau = [1] * 10 + [-1] * 10                       # 2 T3: +1 proton roots, -1 neutron roots
ip = lambda u, v: int(np.asarray(u) @ CA @ np.asarray(v))
check('0 Y and T3 of the nucleon roots: <a, s5> = 3 for all 20, <a, c> = +1 (proton roots), -1 (neutron roots); |s5|^2 = 30, |c|^2 = 2, <s5, c> = 0; no colour part (product 0 with the six gluons)',
      all(ip(R[r], s5) == 3 for r in NUC) and all(ip(R[NUC[i]], cv) == tau[i] for i in range(20)) and ip(s5, s5) == 30 and ip(cv, cv) == 2 and ip(s5, cv) == 0
      and all(G[r, g] == 0 for r in NUC for g in gl))
# 10 x the block Grams, integers
GY10 = [[3] * 20 for _ in range(20)]
GT10 = [[5 * tau[i] * tau[j] for j in range(20)] for i in range(20)]
GP10 = [[10 * G20l[i][j] - 3 - 5 * tau[i] * tau[j] for j in range(20)] for i in range(20)]
vals_pl = C()
for i in range(20):
    for j in range(20):
        sh = len(slot[NUC[i]] & slot[NUC[j]]); vals_pl[(sh, GP10[i][j])] += 1
check('0 the places\' block: <w_S, w_T> = 6/5 (same slot), 1/5 (one place shared), -4/5 (disjoint), the same for both kinds: P_S = y + t + w_S, N_S = y - t + w_S',
      set(vals_pl) == {(2, 12), (1, 2), (0, -8)}, dict(vals_pl))
rk_all = rank(G20l); rk_p = rank(sub(G20l, range(10))); rk_pl = rank(GP10)
Hrows = [[int(G[NUC[i], h]) for h in H5] for i in range(20)]
G25 = [[int(G[a, b]) for b in NUC + H5] for a in NUC + H5]
check('0 RANKS: all 20 nucleon roots span 6 dimensions; one kind alone 5; the places\' block 4; nucleon roots with the five places still 6',
      (rk_all, rk_p, rk_pl, rank(G25)) == (6, 5, 4, 6), (rk_all, rk_p, rk_pl, rank(G25)))
RES['ranks'] = dict(all20=rk_all, one_kind=rk_p, places_block=rk_pl, with_places=rank(G25))
# the tick's overlap B on nucleon roots, from the days themselves
BITS = np.array([tick.bits(ROOTS[r]) for r in NUC], dtype=np.int64)
Bm = (BITS @ BITS.T).tolist()
check('0 the tick\'s overlap of days B(a,b) = sum_t g_t(a) g_t(b) = G_Y + 15 G_T3 + 6 G_places on nucleon roots (CRY-1910): 6<a,b> + 3 like kinds, 6<a,b> - 6 unlike',
      all(10 * Bm[i][j] == GY10[i][j] + 15 * GT10[i][j] + 6 * GP10[i][j] for i in range(20) for j in range(20))
      and all(Bm[i][j] == 6 * G20l[i][j] + (3 if tau[i] == tau[j] else -6) for i in range(20) for j in range(20)))

# ================================================================ 1. volumes of all orbits, A <= 8
say('\n== 1. V(C) = det[<a_i,a_j>] for every orbit of sets, A <= 8 (S_5; S_5 x Z_2 at N = Z)')
ORB = {}
def orbits(Z, Nn):
    k = (min(Z, Nn), max(Z, Nn))
    if k in ORB: return ORB[k]
    r = analyse(*k); out = []
    for d in r['orbits']:
        mem = list(d['rep']); g = sub(G20l, mem); A = len(mem)
        rk = rank(g) if A else 0
        V = I(det(g)) if A else 1
        o = dict(d); o.update(V=V, rank=rk, per=perm(g) if A else 1, VB=I(det(sub(Bm, mem))) if A else 1, perB=None)
        # one place adjoined
        vp = []
        for kpl in range(5):
            gg = [row + [Hrows[mem[i]][kpl]] for i, row in enumerate(g)] + [[Hrows[m][kpl] for m in mem] + [2]]
            vp.append(I(det(gg)))
        o['Vplace'] = vp
        out.append(o)
    ORB[k] = out; return out
NUCL = [(Z, A - Z) for A in range(1, 9) for Z in range(0, A // 2 + 1)]
for k in NUCL: orbits(*k)
check('1 V > 0 iff rank = A; V <= 2^A with equality iff all products are 0 (Hadamard), on every orbit',
      all((o['V'] > 0) == (o['rank'] == sum(k)) and o['V'] <= 2 ** sum(k) and ((o['V'] == 2 ** sum(k)) == (o['LK'] == 0 and o['EX'] == 0)) for k in NUCL for o in ORB[k]))
check('1 P1: EVERY set of 7 or 8 nucleon roots has V = 0 (rank <= 6): all orbits of A = 7, 8', all(o['V'] == 0 for k in NUCL if sum(k) >= 7 for o in ORB[k]),
      {k: len(ORB[k]) for k in NUCL if sum(k) >= 7})
say('   (Z,N): orbits | sets with V = 0 / all sets | max V (orbits: size,|S|^2,links,exch) | max V / 2^A | min V > 0 (orbits) | values of V {V: sets}')
SUM = {}
for k in NUCL:
    o = ORB[k]; A = sum(k); n = sum(d['size'] for d in o); z = sum(d['size'] for d in o if d['V'] == 0)
    mx = max(d['V'] for d in o); pos = [d['V'] for d in o if d['V'] > 0]; mn = min(pos) if pos else None
    dist = dict(sorted(C({}).items()))
    cc = C()
    for d in o: cc[d['V']] += d['size']
    SUM[k] = dict(A=A, orbits=len(o), sets=n, zero=z, maxV=mx, minVpos=mn, dist=dict(sorted(cc.items())),
                  maxorb=[(d['size'], d['S2'], d['LK'], d['EX']) for d in o if d['V'] == mx and mx > 0],
                  minorb=[(d['size'], d['S2'], d['LK'], d['EX']) for d in o if d['V'] == mn] if mn else [],
                  maxper=max(d['per'] for d in o), minper=min(d['per'] for d in o), maxVB=max(d['VB'] for d in o),
                  minVBpos=min([d['VB'] for d in o if d['VB'] > 0], default=None))
    say('   (%d,%d): %4d | %6d / %6d | %3d %s | %s | %s %s | %s' % (k[0], k[1], len(o), z, n, mx, SUM[k]['maxorb'][:4], Fr(mx, 2 ** A), mn, SUM[k]['minorb'][:4], SUM[k]['dist']))
RES['volumes'] = {'%d_%d' % k: {kk: (str(v) if isinstance(v, Fr) else v) for kk, v in SUM[k].items()} for k in NUCL}
d_orb = {(o['LK'], o['EX']): o for o in ORB[(1, 1)]}
check('1 P2 deuteron: orthogonal pair V = 4 (60 sets), linked p + n = h V = 3 (30), one slot V = 3 (10)',
      d_orb[(0, 0)]['V'] == 4 and d_orb[(1, 0)]['V'] == 3 and d_orb[(0, 1)]['V'] == 3, {str(k): (o['size'], o['V']) for k, o in d_orb.items()})
four = [o for o in ORB[(2, 2)] if o['V'] == 16]
check('1 P2 closed four: V = 16 = 2^4, and it is the ONLY orbit of (2,2) with V = 16 (30 sets)', len(four) == 1 and four[0]['size'] == 30 and four[0]['LK'] == 0 and four[0]['EX'] == 0)
say('   tritons (size, |S|^2, links, exch, V, rank):', [(o['size'], o['S2'], o['LK'], o['EX'], o['V'], o['rank']) for o in ORB[(1, 2)]])
say('   fours (2,2) (size, |S|^2, links, exch, V, rank):', [(o['size'], o['S2'], o['LK'], o['EX'], o['V'], o['rank']) for o in ORB[(2, 2)]])
say('   five (2,3) orbits by V {V: orbits}:', dict(sorted(C(o['V'] for o in ORB[(2, 3)]).items())), '| six (3,3):', dict(sorted(C(o['V'] for o in ORB[(3, 3)]).items())), '| (2,4):', dict(sorted(C(o['V'] for o in ORB[(2, 4)]).items())))
say('   max V(5) orbits (2,3):', SUM[(2, 3)]['maxorb'], '| max V(6) orbits (3,3):', SUM[(3, 3)]['maxorb'], '(2,4):', SUM[(2, 4)]['maxorb'])

# the sixes: sublattices of E6's root lattice (determinant 3); the best five and six as blocks
def blocks_of(mem):
    mem = list(mem); seen = set(); out = []
    for a in mem:
        if a in seen: continue
        st = [a]; comp = {a}
        while st:
            x = st.pop()
            for b in mem:
                if b not in comp and G20l[x][b] != 0: comp.add(b); st.append(b)
        seen |= comp; out.append(sorted(comp))
    return out
def rname(i): return ('P' if i < 10 else 'N') + ''.join(str(x + 1) for x in sorted(slot[NUC[i]]))
def bdesc(mem):
    out = []
    for b in blocks_of(mem):
        v = I(det(sub(G20l, b)))
        pr = [G20l[a][c] for a, c in itertools.combinations(b, 2)]
        out.append('{%s} V=%d products %s' % (' '.join(rname(i) for i in b), v, pr))
    return ' x '.join(out)
sixV = C(o['V'] for k in NUCL if sum(k) == 6 for o in ORB[k] if o['V'] > 0)
check('1b every independent six has V = 3 k^2, k = 1, 2, 3 (a sublattice of index k in E6\'s root lattice, determinant 3): V = 3 means the six are a BASIS of the colourless lattice',
      set(sixV) == {3, 12, 27}, dict(sixV))
b6 = [o for o in ORB[(3, 3)] if o['V'] == 27][0]; b6b = blocks_of(b6['rep'])
say('   the best six (Li-6, V = 27, one orbit of 30):', bdesc(b6['rep']))
check('1b the best six is three pairs at right angles to one another, each pair with product +-1 (V = 3 each: an A2): 27 = 3^3, three A2 in E6 (index 3); it holds NO closed four',
      sorted(len(b) for b in b6b) == [2, 2, 2] and not any(set(F) <= set(b6['rep']) for F in [tuple(sorted(o_['rep'])) for o_ in four]) )
for o in [o for o in ORB[(2, 3)] if o['V'] == 18]: say('   a best five (He-5, V = 18, orbit of %d):' % o['size'], bdesc(o['rep']))
for o in [o for o in ORB[(2, 4)] if o['V'] == 12][:3]: say('   a best six (He-6, V = 12, orbit of %d):' % o['size'], bdesc(o['rep']))
say('   the closed four:', bdesc(four[0]['rep']))
has4 = lambda o: any(Vset(c4) == 16 for c4 in itertools.combinations(sorted(o['rep']), 4))
VC = {}
def Vset(mem):
    mem = tuple(sorted(mem))
    if mem not in VC: VC[mem] = I(det(sub(G20l, mem)))
    return VC[mem]
for k in ((2, 3), (2, 4), (3, 3)):
    w = [o['V'] for o in ORB[k] if has4(o)]
    say('   (%d,%d): orbits holding a closed four: %d, their V: %s | max V over all orbits %d' % (k[0], k[1], len(w), dict(sorted(C(w).items())), SUM[k]['maxV']))
    RES['with_four_%d_%d' % k] = dict(C(w))
# with a place adjoined
say('\n   with ONE place adjoined as a member: V(C + h_k), k = 0..4, for the units')
for nme, k, sel in (('linked d', (1, 1), lambda o: o['LK'] == 1), ('orthogonal d', (1, 1), lambda o: o['LK'] == 0 and o['EX'] == 0), ('one-slot d', (1, 1), lambda o: o['EX'] == 1),
                    ('t two links', (1, 2), lambda o: o['LK'] == 2), ('t orthogonal', (1, 2), lambda o: o['LK'] == 0 and o['EX'] == 0), ('closed four', (2, 2), lambda o: o['V'] == 16)):
    for o in ORB[k]:
        if sel(o): say('     %-13s V = %2d | with a place: %s (2 x V = %d would be a place at right angles)' % (nme, o['V'], sorted(o['Vplace']), 2 * o['V'])); RES['place_' + nme] = sorted(o['Vplace'])
lk = d_orb[(1, 0)]
check('1 P2 a linked pair with its place, a closed four with its place: V = 0 (p + n = h; the four sums to 2h); no place is at right angles to a closed four',
      0 in lk['Vplace'] and 0 in four[0]['Vplace'] and max(four[0]['Vplace']) < 32, (sorted(lk['Vplace']), sorted(four[0]['Vplace'])))
say('   max over orbits and places of V(C + h)/2^(A+1):', {k: str(max(Fr(max(o['Vplace']), 2 ** (sum(k) + 1)) for o in ORB[k])) for k in NUCL if sum(k) <= 6})

# ================================================================ 2. the multiplicative gain R
say('\n== 2. R(C) = V(C) / best product over a partition into units (alpha, d, t, He-3, n, p); Fischer: R <= 1')
UNITS = [(2, 2), (1, 1), (1, 2), (2, 1), (1, 0), (0, 1)]
def S_(k): return SUM[(min(k), max(k))]
def best_part(k, val, pick, proper=True, memo=None):
    """extremum over partitions of (Z,N) into units of prod val(unit); proper: the whole is not one of its own parts."""
    memo = {} if memo is None else memo
    def f(z, n):
        if (z, n) == (0, 0): return (1, ())
        if (z, n) in memo: return memo[(z, n)]
        best = None
        for u in UNITS:
            if u[0] <= z and u[1] <= n:
                sub_ = f(z - u[0], n - u[1])
                if sub_ is None: continue
                c = (val(u) * sub_[0], tuple(sorted(sub_[1] + (u,))))
                if best is None or pick(c[0], best[0]): best = c
        memo[(z, n)] = best; return best
    best = None
    for u in UNITS:
        if u[0] <= k[0] and u[1] <= k[1] and not (proper and u == k):
            sub_ = f(k[0] - u[0], k[1] - u[1])
            if sub_ is None: continue
            c = (val(u) * sub_[0], tuple(sorted(sub_[1] + (u,))))
            if best is None or pick(c[0], best[0]): best = c
    return best
UN = {(2, 2): 'a', (1, 1): 'd', (1, 2): 't', (2, 1): 'h', (1, 0): 'p', (0, 1): 'n'}
def pname(p): return '+'.join(UN[u] for u in p)
gt = lambda a, b: a > b
lt = lambda a, b: a < b
KEYS8 = [k for k in MEAS if k[0] + k[1] <= 8 and k[0] <= 10 and k[1] <= 10 and MEAS[k]['n'] is not None]
say('   nuclide: max V | best product of max V(units) [partition] | R_max | min V>0 | least product of min V>0 (units) [partition] | R_min | measured bound levels')
GAIN = {}
for k in KEYS8:
    s = S_(k); A = sum(k)
    if A == 1: continue
    bp = best_part(k, lambda u: S_(u)['maxV'], gt); lp = best_part(k, lambda u: S_(u)['minVpos'], lt)
    Rmax = Fr(s['maxV'], bp[0]); Rmin = Fr(s['minVpos'], lp[0]) if s['minVpos'] else None
    GAIN[k] = dict(Rmax=Rmax, Rmin=Rmin, bp=bp, lp=lp)
    say('   %-6s: %3d | %3d [%s] | %-6s | %4s | %3d [%s] | %-6s | %d' % (nm(k), s['maxV'], bp[0], pname(bp[1]), Rmax, s['minVpos'], lp[0], pname(lp[1]), Rmin if Rmin is not None else 'none (all V = 0)', MEAS[k]['n']))
RES['gain'] = {nm(k): dict(Rmax=str(v['Rmax']), Rmin=str(v['Rmin']), part_max=pname(v['bp'][1]), part_min=pname(v['lp'][1])) for k, v in GAIN.items()}
check('2 P4 (Fischer): R_max <= 1 for every nuclide, = 1 exactly for d, t, He-3, He-4 (and the pairs nn, pp), < 1 from A = 5 on',
      all(v['Rmax'] <= 1 for v in GAIN.values()) and all((GAIN[k]['Rmax'] == 1) == (sum(k) <= 4 and max(k) <= 2) for k in GAIN), {nm(k): str(v['Rmax']) for k, v in GAIN.items() if v['Rmax'] == 1})
# Fischer on every orbit and every split into two parts (same set): V(C) <= V(C1) V(C2)
viol = 0; ntest = 0; eqn = 0
for k in NUCL:
    if sum(k) > 6: continue
    for o in ORB[k]:
        mem = list(o['rep'])
        for r_ in range(1, len(mem) // 2 + 1):
            for c1 in itertools.combinations(mem, r_):
                c2 = [m for m in mem if m not in c1]
                v1 = I(det(sub(G20l, c1))); v2 = I(det(sub(G20l, c2))); ntest += 1
                cross0 = all(G20l[a][b] == 0 for a in c1 for b in c2)
                if o['V'] > v1 * v2: viol += 1
                if (o['V'] == v1 * v2) != (cross0 or v1 * v2 == 0): eqn += 1
check('2 Fischer on every orbit with A <= 6 and every split in two: V(C1 u C2) <= V(C1) V(C2); equality iff every product between the parts is 0 (or a part is dependent)', viol == 0 and eqn == 0, '%d splits' % ntest)

# ================================================================ 3. other products
say('\n== 3. other products')
say('   (a) permanent of the Gram (the symmetric product) and determinant, permanent of the tick\'s overlap B')
say('   nuclide: max per | best product of max per(units) | ratio | max det B | best product of max det B(units) | ratio | min det B > 0 | least product | ratio')
PG = {}
for k in KEYS8:
    if sum(k) == 1: continue
    s = S_(k)
    bp = best_part(k, lambda u: S_(u)['maxper'], gt); bB = best_part(k, lambda u: S_(u)['maxVB'], gt); lB = best_part(k, lambda u: S_(u)['minVBpos'], lt)
    PG[k] = dict(per=Fr(s['maxper'], bp[0]), VB=Fr(s['maxVB'], bB[0]), VBmin=Fr(s['minVBpos'], lB[0]) if s['minVBpos'] else None)
    say('   %-6s: %6d | %6d [%s] | %-8s | %9d | %9d | %-10s | %s | %d | %s' % (nm(k), s['maxper'], bp[0], pname(bp[1]), PG[k]['per'], s['maxVB'], bB[0], PG[k]['VB'], s['minVBpos'], lB[0], PG[k]['VBmin']))
check('3a P5 (Lieb): the best permanent is at least the best product over units for every nuclide, strictly larger for all with A >= 2', all(v['per'] >= 1 for v in PG.values()), {nm(k): str(v['per']) for k, v in PG.items() if v['per'] == 1})
check('3a P6: det B never exceeds the product over units (Fischer again)', all(v['VB'] <= 1 for v in PG.values()), {nm(k): str(v['VB']) for k, v in PG.items() if v['VB'] == 1})
# Cauchy-Binet by blocks: det(x G_Y + z G_T + u G_pl) = sum V_abc x^a z^b u^c
x_, z_, u_ = sp.symbols('x z u')
def block_poly(mem):
    M = sp.Matrix(len(mem), len(mem), lambda i, j: sp.Rational(GY10[mem[i]][mem[j]], 10) * x_ + sp.Rational(GT10[mem[i]][mem[j]], 10) * z_ + sp.Rational(GP10[mem[i]][mem[j]], 10) * u_)
    return sp.expand(M.det(method='berkowitz'))
say('\n   (b) V by blocks: det(x G_Y + z G_T3 + u G_places) = sum V_abc x^a z^b u^c (a, b <= 1, c <= 4); V = value at (1,1,1), det B at (1,15,6)')
SHOW = [('linked d', (1, 1), lambda o: o['LK'] == 1), ('orthogonal d', (1, 1), lambda o: o['LK'] == 0 and o['EX'] == 0), ('one-slot d', (1, 1), lambda o: o['EX'] == 1),
        ('t two links', (1, 2), lambda o: o['LK'] == 2), ('t orthogonal', (1, 2), lambda o: o['LK'] == 0 and o['EX'] == 0), ('closed four', (2, 2), lambda o: o['V'] == 16),
        ('best five', (2, 3), lambda o: o['V'] == SUM[(2, 3)]['maxV']), ('best six (3,3)', (3, 3), lambda o: o['V'] == SUM[(3, 3)]['maxV']), ('best six (2,4)', (2, 4), lambda o: o['V'] == SUM[(2, 4)]['maxV'])]
okpoly = True
for nme, k, sel in SHOW:
    for o in [o for o in ORB[k] if sel(o)][:2]:
        pl = block_poly(list(o['rep'])); v1 = pl.subs({x_: 1, z_: 1, u_: 1}); vb = pl.subs({x_: 1, z_: 15, u_: 6})
        okpoly &= (v1 == o['V'] and vb == o['VB'])
        say('     %-14s (size %3d, links %d, exch %d): %s   -> V = %s, det B = %s' % (nme, o['size'], o['LK'], o['EX'], pl, v1, vb))
        RES['blocks_' + nme] = str(pl)
check('3b the block polynomial gives V at (1,1,1) and det B at (1,15,6) on the sets shown', okpoly)
six = [o for k in NUCL if sum(k) == 6 for o in ORB[k] if o['V'] > 0]
check('3b P6: for every independent six, det B = 15 x 6^4 x V (all three blocks full: 1 + 1 + 4)', all(o['VB'] == 15 * 6 ** 4 * o['V'] for o in six) and len(six) > 0, len(six))
# the places' block alone
say('\n   the places\' block alone: determinants of G_places on sets of four (as 10^4 x det, and det)')
slots = sorted({tuple(sorted(slot[r])) for r in NUC}); sidx = {s: next(i for i in range(10) if tuple(sorted(slot[NUC[i]])) == s) for s in slots}
def gshape(ss):
    deg = sorted(C(x for s in ss for x in s).values(), reverse=True); return tuple(deg)
d4 = collections.defaultdict(C)
for ss in itertools.combinations(slots, 4):
    mem = [sidx[s] for s in ss]; d4[gshape(ss)][det(sub(GP10, mem)) / 10 ** 4] += 1
for sh, cc in sorted(d4.items()): say('     four slots as edges on the five places, degrees %s: {det: how many} %s' % (sh, {str(a): b for a, b in cc.items()}))
f_o = four[0]; fmem = list(f_o['rep']); fslots = [tuple(sorted(slot[NUC[i]])) for i in fmem]
dfour = det(sub(GP10, fmem)) / 10 ** 4; rfour = rank(sub(GP10, fmem))
say('     the closed four %s: slots %s (a ring of four on four places), det in the places\' block = %s, rank there = %d' % (fmem, fslots, dfour, rfour))
check('3b P7: every 5 x 5 determinant in the places\' block is 0 (rank 4), AND the closed four\'s own 4 x 4 determinant there is 0 (rank 3: w12 + w34 = w13 + w24): the four is NOT a basis of the places\' block',
      rk_pl == 4 and dfour == 0 and rfour == 3)
pl4 = C()
for o in ORB[(2, 2)]: pl4[(o['V'], str(det(sub(GP10, list(o['rep']))) / 10 ** 4))] += 1
say('     the 19 orbits of fours (2,2): {(V, det in the places\' block): orbits}', dict(pl4))
RES['places_block_fours'] = {str(k): v for k, v in pl4.items()}

# (d) the wedge between two units in ONE E8
say('\n   (d) two units in ONE E8: ratio V(C1 u C2) / (V(C1) V(C2)) = prod sin^2(principal angles between the spans); 1 = independent of each other, 0 = collapsed')
def all_sets(Z, Nn): return [pp + nn for pp in itertools.combinations(range(10), Z) for nn in itertools.combinations(range(10, 20), Nn)]
F0 = tuple(sorted(four[0]['rep'])); assert Vset(F0) == 16
def cls(mem):
    lkc = sum(1 for a, b in itertools.combinations(mem, 2) if G20l[a][b] == -1); exc = sum(1 for a, b in itertools.combinations(mem, 2) if G20l[a][b] == 1)
    return (lkc, exc)
WED = {}
for nme, (Z, Nn) in (('n', (0, 1)), ('p', (1, 0)), ('nn', (0, 2)), ('d', (1, 1)), ('t', (1, 2)), ('He-3', (2, 1)), ('four', (2, 2))):
    cc = C()
    for X in all_sets(Z, Nn):
        if set(X) & set(F0): continue
        vx = Vset(X)
        if vx == 0: cc[('X dependent', cls(X))] += 1; continue
        cc[(str(Fr(Vset(F0 + X), 16 * vx)), cls(X))] += 1
    tot = C()
    for (rt, c_), n_ in cc.items(): tot[rt] += n_
    WED[nme] = dict(tot)
    say('     closed four + %-4s: {ratio: placements} %s' % (nme, dict(sorted(tot.items()))))
    if nme == 'd': say('          by the deuteron\'s own kind (links, exch): ', {str(k): v for k, v in sorted(cc.items())})
RES['wedge_four_plus'] = WED
check('3d P8: a closed four with a triton, He-3 or a second four in one E8 is ALWAYS collapsed (ratio 0: seven or eight in six dimensions); with a deuteron the ratio is never 1 (no deuteron at right angles to a four)',
      set(WED['t']) == {'0'} and set(WED['He-3']) == {'0'} and set(WED['four']) <= {'0', 'X dependent'} and '1' not in WED['d'], WED['d'])
for (n1, k1), (n2, k2) in ((('d', (1, 1)), ('d', (1, 1))), (('d', (1, 1)), ('t', (1, 2))), (('t', (1, 2)), ('t', (1, 2))), (('t', (1, 2)), ('He-3', (2, 1)))):
    cc = C(); S1 = all_sets(*k1); S2_ = all_sets(*k2)
    for X in S1:
        vx = Vset(X)
        if vx == 0: continue
        sx = set(X)
        for Y_ in S2_:
            if sx & set(Y_): continue
            vy = Vset(Y_)
            if vy == 0: continue
            cc[Fr(Vset(X + Y_), vx * vy)] += 1
    say('     %s + %s (ordered placements, both independent): {ratio: placements} %s' % (n1, n2, {str(a): b for a, b in sorted(cc.items())}))
    RES['wedge_%s_%s' % (n1, n2)] = {str(a): b for a, b in cc.items()}

# ================================================================ 4. counts that multiply
say('\n== 4. counts: sets, orbits, independent sets; their logs against the fitted formula\'s kind bits and the measured separation energies (a GUIDE)')
def ranks_(v):
    o = sorted(range(len(v)), key=lambda i: v[i]); rk = [0.0] * len(v); i = 0
    while i < len(o):
        j = i
        while j + 1 < len(o) and v[o[j + 1]] == v[o[i]]: j += 1
        for t_ in range(i, j + 1): rk[o[t_]] = (i + j) / 2 + 1
        i = j + 1
    return rk
def spearman(x, y): return float(np.corrcoef(np.array(ranks_(x)), np.array(ranks_(y)))[0, 1])
def l2c(n, kk): return (math.lgamma(n + 1) - math.lgamma(kk + 1) - math.lgamma(n - kk + 1)) / math.log(2)
def kind_bits(Z, Nn): A = Z + Nn; return l2c(A, A / 2) - l2c(A, Z)
def lcount(Z, Nn): return math.log2(math.comb(10, Z) * math.comb(10, Nn))
def short(Z, Nn):
    A = Z + Nn; return max(lcount(z, A - z) for z in range(max(0, A - 10), min(10, A) + 1)) - lcount(Z, Nn)
say('   (Z,N): sets = C(10,Z) C(10,N) | log2 | orbits | independent sets (V > 0) | sets at max V | kind bits log2 C(A,A/2) - log2 C(A,Z) | the same on sets: max over isobars of log2 sets - log2 sets')
for k in NUCL:
    s = SUM[k]; ind = s['sets'] - s['zero']; atmax = s['dist'][s['maxV']] if s['maxV'] > 0 else 0
    say('   (%d,%d): %6d | %5.2f | %4d | %6d | %5d | %5.3f | %5.3f' % (k[0], k[1], s['sets'], math.log2(s['sets']), s['orbits'], ind, atmax, kind_bits(*k), short(*k)))
KEYS16 = [k for k in MEAS if k[0] + k[1] <= 16 and k[0] <= 10 and k[1] <= 10 and MEAS[k]['n'] is not None]
xs, ys = [], []
for k in KEYS16:
    if sum(k) >= 2: xs.append(short(*k)); ys.append(kind_bits(*k))
rho_kb = spearman(xs, ys)
say('   kind bits against the same shortfall counted on sets of roots, %d nuclides A <= 16: rank correlation %.3f; ratio (sets / formula) min %.2f max %.2f over those with N != Z'
    % (len(xs), rho_kb, min(a / b for a, b in zip(xs, ys) if b > 1e-9), max(a / b for a, b in zip(xs, ys) if b > 1e-9)))
sepn = [(k, fl(GS[k]['sn'])) for k in KEYS16 if k[1] >= 1 and fl(GS[k]['sn']) is not None and sum(k) >= 2]
sepp = [(k, fl(GS[k]['sp'])) for k in KEYS16 if k[0] >= 1 and fl(GS[k]['sp']) is not None and sum(k) >= 2]
dn = [lcount(*k) - lcount(k[0], k[1] - 1) for k, _ in sepn]; dp_ = [lcount(*k) - lcount(k[0] - 1, k[1]) for k, _ in sepp]
rho_n = spearman(dn, [e for _, e in sepn]); rho_p = spearman(dp_, [e for _, e in sepp])
say('   measured neutron separation energy against the step of log2(sets) = log2((11 - N)/N): %d nuclides, rank correlation %.2f; proton: %d, %.2f' % (len(sepn), rho_n, len(sepp), rho_p))
mono = sum(1 for (k, e), (k2, e2) in itertools.combinations(sepn, 2) if k[0] == k2[0] and abs(k[1] - k2[1]) == 1 and (e > e2) == (k[1] < k2[1]))
tot_ = sum(1 for (k, e), (k2, e2) in itertools.combinations(sepn, 2) if k[0] == k2[0] and abs(k[1] - k2[1]) == 1)
say('   along each element, neighbouring isotopes: the log count\'s step always falls with N; the measured separation energy falls in %d of %d steps (the rest are the odd-even rises)' % (mono, tot_))
RES['counts'] = dict(rho_kindbits=rho_kb, rho_sn=rho_n, rho_sp=rho_p, sn_falls=mono, sn_steps=tot_)

# ================================================================ 5. the criteria, scored
say('\n== 5. the criteria (fixed in predictions.md), bound / unbound, against the measured table (run 2174\'s loader); A = 1 bound by all')
def fits_beside_four(k):
    Z, Nn = k
    if Z < 2 or Nn < 2: return False
    for X in all_sets(Z - 2, Nn - 2):
        if set(X) & set(F0): continue
        if Vset(F0 + X) > 0: return True
    return False
def crit(k, name):
    A = sum(k)
    if A == 1: return True
    if name == 'none': return False
    if A >= 7 and name in ('K1', 'K2', 'K3', 'K4', 'K6', 'K7'): return False          # rank 6: every V is 0 (asserted for A = 7, 8; a theorem for all A >= 7)
    if A > 8: return None
    s = S_(k)
    if name == 'K1': return s['maxV'] == 2 ** A
    if name == 'K2': return s['maxV'] > 0
    if name == 'K3': return s['maxV'] > best_part(k, lambda u: S_(u)['maxV'], gt)[0]
    if name == 'K4': return s['minVpos'] is not None and s['minVpos'] < best_part(k, lambda u: S_(u)['minVpos'], lt)[0]
    if name == 'K5': return s['maxper'] > best_part(k, lambda u: S_(u)['maxper'], gt)[0]
    if name == 'K6': return (s['maxV'] == 2 ** A) if A <= 4 else fits_beside_four(k)
    if name == 'K7': return s['minVBpos'] is not None and s['minVBpos'] < best_part(k, lambda u: S_(u)['minVBpos'], lt)[0]
    if name == 'R12': return any(o['blocks'] == 1 for o in ORB[(min(k), max(k))])
CR = ['K1', 'K2', 'K3', 'K4', 'K5', 'K6', 'K7', 'R12', 'none']
CRT = {'K1': 'Hadamard: some set with V = 2^A', 'K2': 'fits: some set with V > 0', 'K3': 'max V beats every product of units, strictly', 'K4': 'most linked: min V>0 below every product of units\' min V>0',
       'K5': 'permanent beats every product of units', 'K6': 'beside a closed four, independent (A >= 5); K1 below', 'K7': 'K4 with the tick\'s overlap B', 'R12': 'run 2174: one orthogonal block', 'none': 'baseline: nothing bound'}
say('   %-7s' % 'nuclide' + ''.join('%5s' % c for c in CR) + '   measured bound levels')
for k in KEYS8:
    say('   %-7s' % nm(k) + ''.join('%5s' % ('b' if crit(k, c) else '.') for c in CR) + '   %4d' % MEAS[k]['n'])
SC = {}
def score(keys, label, names):
    say('\n   SCORE over %s (%d nuclides): hits (bound/unbound) | of the %d bound ones | misses (b = called bound, measured unbound; u = called unbound, measured bound)' % (label, len(keys), sum(1 for k in keys if MEAS[k]['n'] >= 1)))
    for c in names:
        hit = 0; bh = 0; miss = []
        for k in keys:
            p = crit(k, c); m = MEAS[k]['n'] >= 1
            if p == m: hit += 1; bh += m
            else: miss.append(nm(k) + (' b' if p else ' u'))
        SC[(label, c)] = hit
        say('   %-4s %-58s: %2d/%d | %2d | %s' % (c, CRT[c], hit, len(keys), bh, '; '.join(miss) if len(miss) <= 30 else '%d misses: %s ...' % (len(miss), '; '.join(miss[:12]))))
    RES['score_' + label] = {c: SC[(label, c)] for c in names}
score(KEYS8, 'A<=8', CR)
score(KEYS16, 'A<=16', ['K1', 'K2', 'K3', 'K4', 'K6', 'K7', 'none'])
say('   (K5, the permanent, is not carried above A = 8: by Lieb\'s inequality it calls every nuclide bound; R12 above A = 8 calls nothing bound, as K1.)')
say('\n   THE ONE QUESTION: lithium (Li-6, Li-7) bound with A = 5 (He-5, Li-5) and Be-8 unbound?')
for c in CR:
    li = crit((3, 3), c) and crit((3, 4), c); a5 = crit((2, 3), c) or crit((3, 2), c); be = crit((4, 4), c)
    say('     %-4s Li-6 %s, Li-7 %s | He-5 %s, Li-5 %s | Be-8 %s  ->  %s' % (c, *('bound' if crit(k, c) else 'unbound' for k in ((3, 3), (3, 4), (2, 3), (3, 2), (4, 4))), 'YES' if li and not a5 and not be else 'no'))
    RES['question_' + c] = bool(li and not a5 and not be)

# ================================================================ 6. item 4: ranks, A5 x A1, E6, eight places
say('\n== 6. ranks: where the four and the six come from')
colourless = [r for r in range(240) if all(G[r, g] == 0 for g in gl)]
MOV = sorted({idx(R[a] - R[b]) for a in H5 for b in H5 if a != b}); PL = list(H5) + [int(NEG[h]) for h in H5]
A5 = MOV + PL; lep = [int(NEG[r]) for r in NUC]
closed = all((idx(R[a] + R[b]) < 0) or (idx(R[a] + R[b]) in A5) for a in A5 for b in A5)
def components(nodes):
    nodes = list(nodes); seen = set(); comp = 0
    for s0 in nodes:
        if s0 in seen: continue
        comp += 1; st = [s0]; seen.add(s0)
        while st:
            a = st.pop()
            for b in nodes:
                if b not in seen and G[a, b] != 0: seen.add(b); st.append(b)
    return comp
check('6 the 72 colourless roots (E6: rank 6) = 30 + 2 + 40: the 20 movers with the +-5 places are a closed, connected system of 30 roots of rank 5 (an A5), at right angles to the changer (A1); the rest are the 20 nucleon and 20 lepton roots',
      len(colourless) == 72 and rank([list(R[r] @ CA) for r in colourless]) == 6 and len(set(A5)) == 30 and closed and components(A5) == 1 and rank([list(R[r]) for r in A5]) == 5
      and all(G[a, CH] == 0 for a in A5) and set(colourless) == set(A5) | {CH, int(NEG[CH])} | set(NUC) | set(lep))
# Lambda^3(6): six points = origin 0 and places 1..5, h_k = e_k - e_0; weight of a triple T: product with h_k = [k in T] - [0 in T]
up = list(P) + [int(NEG[n]) for n in N]          # the 20 colourless roots with <a, c> = +1
pat = C()
trip = set()
for a in up:
    pr = tuple(int(G[a, h]) for h in H5)
    if a in P: T = frozenset(i + 1 for i in range(5) if pr[i] == 1); ok = sorted(pr) == [0, 0, 1, 1, 1]
    else: T = frozenset([0] + [i + 1 for i in range(5) if pr[i] == 0]); ok = sorted(pr) == [-1, -1, -1, 0, 0]
    pat[ok] += 1; trip.add(T)
check('6 P10: the 20 colourless roots with T3 = +1/2 (10 proton roots and the 10 opposites of neutron roots) are the 20 weights of Lambda^3(6), six = the origin and the five places (h_k = e_k - e_0): a proton root is a triple of places, minus a neutron root a pair of places with the origin; so nucleon and lepton roots are (20, 2) of A5 x A1',
      pat == C({True: 20}) and len(trip) == 20 and all(len(T) == 3 for T in trip))
def max_orth(nodes):
    """largest set of mutually orthogonal roots among nodes (exact branch and bound)."""
    nodes = list(nodes); best = [[]]
    adj = {a: {b for b in nodes if b != a and G[a, b] == 0} for a in nodes}
    def go(cur, cand):
        if len(cur) > len(best[0]): best[0] = list(cur)
        if len(cur) + len(cand) <= len(best[0]): return
        cand = sorted(cand, key=lambda a: -len(adj[a] & cand))
        for i, a in enumerate(cand):
            if len(cur) + len(cand) - i <= len(best[0]): return
            go(cur + [a], set(cand[i + 1:]) & adj[a])
    go([], set(nodes)); return best[0]
mo_nuc = max_orth(NUC); mo_e6 = max_orth(colourless); mo_all = max_orth(range(240)); mo_a5 = max_orth(A5)
mo_np = max_orth(NUC + list(H5))
check('6 the largest set of mutually orthogonal roots: among the 20 nucleon roots 4 (the closed four); among nucleon roots and places 4; in the A5 of movers and places 3; in ALL 72 colourless roots (E6) 4; in E8 8. So V = 2^A stops at A = 4 because E6 holds no five roots at right angles',
      (len(mo_nuc), len(mo_np), len(mo_a5), len(mo_e6), len(mo_all)) == (4, 4, 3, 4, 8), (len(mo_nuc), len(mo_np), len(mo_a5), len(mo_e6), len(mo_all)))
RES['max_orth'] = dict(nucleon=len(mo_nuc), nucleon_places=len(mo_np), A5=len(mo_a5), E6=len(mo_e6), E8=len(mo_all))
# largest independent sets by class
def max_rank(nodes): return rank([list(R[r]) for r in nodes])
one_slot = [r for r in NUC if slot[r] == slot[P[0]]]
say('   ranks: one slot (p and n) %d | one kind %d | all nucleon roots %d | with places and movers %d | with the changer %d | all colourless %d | with colour 8' % (
    max_rank(one_slot), max_rank(P), max_rank(NUC), max_rank(NUC + A5), max_rank(NUC + A5 + [CH]), max_rank(colourless)))
say('   blocks: Y 1 + T3 1 + places 4 + colour 2 = 8;  A1 (changer) 1 + A5 (Y and the places) 5 + A2 (colour) 2 = 8;  nucleon roots use 1 + 1 + 4 = 6, one kind 5 (Y + T3 enter only together)')
say('   dimensions of the exterior powers of the six: 1, 6, 15, 20, 15, 6, 1: twenty is Lambda^3(6), a COUNT of weights; no rank here is 20')
indep6 = {k: (SUM[k]['sets'] - SUM[k]['zero'], SUM[k]['sets']) for k in NUCL if sum(k) == 6}
say('   independent sixes (V > 0) / all sets, by (Z,N):', indep6, '| independent fives:', {k: (SUM[k]['sets'] - SUM[k]['zero'], SUM[k]['sets']) for k in NUCL if sum(k) == 5})
RES['independent_sixes'] = {str(k): v for k, v in indep6.items()}

say('\n   eight places (five and the added three; the two eights of CRY-1867)')
J6 = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
eights = [list(H5) + list(T) for T in itertools.combinations(J6, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))]
assert len(eights) == 2
for ei, E in enumerate(eights):
    s8 = R[E].sum(axis=0)
    T56 = [r for r in range(240) if sorted(int(G[r, e]) for e in E) == [0] * 5 + [1] * 3]
    kinds = C('p' if r in P else 'n' if r in N else tick_frame_label(ROOTS[r]).kind for r in T56)
    rk56 = max_rank(T56)
    # the block at right angles to s8: G - <a,s8><b,s8>/|s8|^2
    n8 = ip(s8, s8); gp = [[Fr(int(G[a, b])) - Fr(ip(R[a], s8) * ip(R[b], s8), n8) for b in T56] for a in T56]
    mo = max_orth(T56); tr = [tuple(i for i, e in enumerate(E) if G[r, e] == 1) for r in mo]
    grade = C(Fr(ip(R[r], s8), 3) for r in NUC)
    mo_g = max_orth([r for r in range(240) if ip(R[r], s8) == 3])
    say('     eight %d: roots with three products 1 and five 0: %d %s | rank %d | rank at right angles to the sum of the eight: %d | largest orthogonal set: %d, as triples of places %s' % (
        ei, len(T56), dict(kinds), rk56, rank(gp), len(mo), tr))
    say('              grade <a, s8>/3 of the 20 nucleon roots: %s | all roots of grade 1: %d, largest orthogonal set among them: %d' % ({str(a): b for a, b in grade.items()}, sum(1 for r in range(240) if ip(R[r], s8) == 3), len(mo_g)))
    RES['eight%d' % ei] = dict(n=len(T56), kinds=dict(kinds), rank=rk56, rank_perp=rank(gp), max_orth=len(mo), triples=[list(t) for t in tr], max_orth_grade1=len(mo_g))
    if ei == 0:
        fano = len(mo) == 7 and all(len(set(a) & set(b)) == 1 for a, b in itertools.combinations(tr, 2)) and len({x for t in tr for x in t}) == 7
        check('6 P10 eight places: 56 roots are triples of the eight (Lambda^3), rank 8 (7 at right angles to the sum); the largest orthogonal set is 7 = 2^7: seven triples on seven places, two sharing exactly one: a Fano plane',
              len(T56) == 56 and rk56 == 8 and rank(gp) == 7 and fano, (len(T56), rk56, len(mo)))
say('   the chain of largest orthogonal sets (largest A with V = 2^A): nucleon roots at five places 4 (in E6: 4) -> triples of eight places 7 -> E8 8;  of ranks: 2 (one slot), 5 (one kind), 6 (nucleon roots; E6), 8 (E8)')

say('\nchecks: %d, failing: %d %s   (%.0f s)' % (len([k for k in RES if isinstance(RES[k], dict) and 'ok' in RES[k]]), len(FAILS), FAILS, time.time() - T0))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
