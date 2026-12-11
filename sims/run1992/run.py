"""Run 1992: the E14 frame read on four of six links (and E13 on four of five). The construction of a body at E12 (day sums of a root under the turn of a chain,
laid on null links) repeated with the longer chains: k = 4, 5, 6, 7, 8, 9 day sums.  Exact.  src/python/physics/ read-only.
Frame: f_i(a) = f(C_k^i a) = <a, C_k^-i b>, the older day vector b = (3,6,8,15,10,6,3,1) (physics.tick, standard order)
and the chain's turn C_k in E8's own coordinates.  Labels: older (physics.labels.old_label) and the tick's own
(physics.labels.tick_frame_label) are used only to NAME roots; every frame is the same vector in both."""
import sys; sys.dont_write_bytecode = True
import json, os
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from itertools import combinations
import physics.tick as Tk, physics.labels as Lb, physics.spacetime as St
from physics.e8 import ROOTS, inner, CARTAN, S, THETA, I8, word
P = lambda *a, **kw: print(*a, flush=True, **kw)
R = [tuple(int(x) for x in r) for r in ROOTS]; RA = np.array(R, dtype=np.int64); NR = len(R); RIDX = {r: i for i, r in enumerate(R)}
Cm = CARTAN.astype(np.int64); RC = RA @ Cm                      # <a, v> = RC @ v
b = np.array(Tk.day_vector(), dtype=np.int64)
inv = lambda M: np.rint(np.linalg.inv(M)).astype(np.int64)
pw = np.linalg.matrix_power
neg = lambda v: tuple(-x for x in v); add = lambda *vs: tuple(map(sum, zip(*vs)))
def order(M, cap=400):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I8).all(): return n
        X = M @ X
    return None
def sr(n): return I8[n - 1].copy() if n else -np.array(THETA, dtype=np.int64)     # simple root of node n; node 0: -theta
old = {r: Lb.old_label(r) for r in R}; tk = {r: Lb.tick_frame_label(r) for r in R}
matter = [tuple(r) for r in Lb.matter_roots()]; mset = set(matter)
gN = np.array(json.load(open('sims/run1937/results.json'))['gN_matrix'], dtype=np.int64); gNi = inv(gN)

CHAINS = [('k4', (7, 8, 0)), ('k5', (6, 7, 8, 0)), ('k6', (5, 6, 7, 8, 0)), ('k7', (4, 5, 6, 7, 8, 0)),
          ('k8a', (3, 4, 5, 6, 7, 8, 0)), ('k8b', (2, 4, 5, 6, 7, 8, 0)), ('k8c', (1, 3, 4, 5, 6, 7, 8)),
          ('k9', (1, 3, 4, 5, 6, 7, 8, 0))]
P('Run 1992. b =', tuple(b), ' <b,b> =', inner(b, b))
P('day sums of b on the nine simple roots (node: f): ', {n: inner(sr(n), b) for n in (1, 2, 3, 4, 5, 6, 7, 8, 0)}, ' (node 0 is -theta)')

# older five chi, tick chi, the tick's own fives
o5 = [np.array(x, dtype=np.int64) for x in (I8[4], I8[4] + I8[5], I8[4] + I8[5] + I8[6], I8[4] + I8[5] + I8[6] + I8[7],
                                           I8[4] + I8[5] + I8[6] + I8[7] - np.array(THETA))]
ONM = ['X', '1', '2', '3', '4']
chi_t = [gNi @ x for x in o5]
CS = [np.array(c, dtype=np.int64) for c in Lb.CS5]; CB = [np.array(c, dtype=np.int64) for c in Lb.CSB5]
def perm_of(C, vs):
    out = []
    for x in vs:
        im = C @ x; out.append(next((j for j, c in enumerate(vs) if (c == im).all()), None))
    return out
def places(r):
    l = Lb._turning_label(Lb._y(r, Lb.CSB5))
    if l is None: return None
    if l[0] == '1': return frozenset([l[1]])
    if l[0] == '2': return frozenset(l[1])
    return None
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
pn = lambda p: '-' if p is None else ''.join(PN[i] for i in sorted(p))

# functionals of the older labels as row vectors on simple-root coordinates
rowY = np.array([Fr(0)] * 8); rowY[4] = Fr(1); rowY[3] = Fr(-5, 6)
rowT3 = np.array([Fr(int(x), 2) for x in Cm[1]]); rowp1 = np.array([Fr(int(x)) for x in Cm[0]]); rowp3 = np.array([Fr(int(x)) for x in Cm[2]])
def BLk(l):
    k = l.kind; s = -1 if k.startswith('-') else 1; k = k.lstrip('-')
    base = {'u': Fr(1, 3), 'd': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'e': -1, 'nu': -1, 'e^c': 1, 'nu^c': 1}.get(k)
    return None if base is None else s * base
cols = sp.symbols('x1:9')
Bm = sp.Matrix([[sp.Integer(x) for x in r] for r in matter]); Bv = sp.Matrix([sp.Rational(BLk(old[r]).numerator, BLk(old[r]).denominator) for r in matter])
solB = list(sp.linsolve((Bm, Bv), list(cols)))
assert len(solB) == 1 and not any(v.free_symbols for v in solB[0])
rowBL = [sp.nsimplify(v) for v in solB[0]]
P('B - L on the 128 matter roots is the linear form with coefficients on (c1..c8):', rowBL)
def unit(i): v = [0] * 8; v[i] = 1; return v
FUN = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in rowY], [sp.Rational(x.numerator, x.denominator) for x in rowT3],
                 [sp.Rational(x.numerator, x.denominator) for x in rowp1], [sp.Rational(x.numerator, x.denominator) for x in rowp3],
                 rowBL, unit(5), unit(6), unit(7)])
FNAMES = ['Y', 'T3', 'p1', 'p3', 'B-L', 'c6', 'c7', 'c8']
P('the eight forms (Y, T3, p1, p3, B-L, c6, c7, c8) are independent:', FUN.rank() == 8)

kind_old = lambda r: old[r].kind.lstrip('-')
def refl(v): v = np.array(v, dtype=np.int64); return I8 - np.outer(v, v @ Cm)
def chain_data(chain):
    k = len(chain) + 1; C = I8.copy()
    for n in chain: C = refl(sr(n)) @ C
    Ci = inv(C); od = order(C); assert od == k
    D = [pw(Ci, i) @ b for i in range(k)]                          # d_i = C^-i b ; f_i(a) = <a, d_i>
    F = np.stack([RC @ d for d in D], axis=1)
    return dict(k=k, C=C, D=D, F=F, T=F.sum(1))
CD4 = chain_data((7, 8, 0)); CD5 = chain_data((6, 7, 8, 0)); CD6 = chain_data((5, 6, 7, 8, 0))
G12 = [[inner(x, y) for y in CD4['D']] for x in CD4['D']]
P('E12 Gram of d_i:', G12)
for nm, cd in (('E13', CD5), ('E14', CD6)):
    P(nm, 'Gram of d_i first row (lags 0..k-1):', [inner(cd['D'][0], d) for d in cd['D']])
FUNT = FUN.T
def charges(d):
    u = sp.Matrix([int(x) for x in (Cm @ d)]); x = FUNT.LUsolve(u)
    return tuple(x)
def charges_vec(vecs):                       # sum of d_i
    return charges(sum(vecs, np.zeros(8, dtype=np.int64)))
def fmt(x):
    return ' + '.join(f'({c}) {n}' for c, n in zip(x, FNAMES) if c != 0) or '0'
# verify charge formula on all 240 roots for one d
dchk = CD6['D'][1]; xx = charges(dchk)
FUNn = [[Fr(int(sp.numer(v)), int(sp.denom(v))) for v in FUN.row(i)] for i in range(8)]
assert all(sum(Fr(int(sp.numer(xx[q])), int(sp.denom(xx[q]))) * sum(FUNn[q][t] * R[i][t] for t in range(8)) for q in range(8)) == int(RC[i] @ dchk) for i in range(NR))
P('charge decomposition of a link form verified on all 240 roots')

# ring forms of the tick (run 1981)
W = Tk.tick_matrix(); Wi = np.rint(np.linalg.inv(W)).astype(np.int64)
th = [np.array(THETA, dtype=np.int64)]
for t in range(1, 30): th.append(Wi @ th[-1])
vec = lambda w: sum((int(w[t]) * th[t] for t in range(30)), np.zeros(8, dtype=np.int64))
q = lambda N, j: [N * (t % N == j) - 1 for t in range(30)]
B1 = vec([1] * 30); B2 = vec([(-1) ** t for t in range(30)])
B3 = [vec(q(3, j)) for j in range(3)]; B5 = [vec(q(5, j)) for j in range(5)]
B3s = vec([(0, 1, -1)[t % 3] for t in range(30)])
def span_proj(d, basis):
    """exact orthogonal projection (E8 inner product) of d onto span(basis): returns (|proj|^2, |d|^2, rank)"""
    Bm_ = sp.Matrix([[int(x) for x in v] for v in basis]); Gm = Bm_ * sp.Matrix(Cm.tolist()) * Bm_.T
    dv = sp.Matrix([int(x) for x in d]); rhs = Bm_ * sp.Matrix(Cm.tolist()) * dv
    # pseudo-inverse on the span: solve Gm c = rhs (Gm may be singular)
    sol = Gm.gauss_jordan_solve(rhs)[0]; sol = sol.subs({s_: 0 for s_ in sol.free_symbols})
    pr = Bm_.T * sol
    return (pr.T * sp.Matrix(Cm.tolist()) * pr)[0], (dv.T * sp.Matrix(Cm.tolist()) * dv)[0], Gm.rank()
RING5 = B5; RINGS = [B1, B2] + B3 + [B3s] + B5

# the labels
PNAME = PN
def tkkey(r):
    l = tk[r]; return (l.kind, pn(places(r)))
matter_pos = [r for r in matter if old[r].generation > 0]
KEYS = defaultdict(dict)
for r in matter_pos: KEYS[(kind_old(r), old[r].colour)][old[r].generation] = r

def analyse_subset(cd, S, tag, detail):
    k = cd['k']; Rr = [i for i in range(k) if i not in S]; F = cd['F']; D = cd['D']
    FS = F[:, S]; T4 = FS.sum(1); m4 = T4 * T4 - (FS * FS).sum(1)
    FR_ = F[:, Rr]; TR = FR_.sum(1); mR = TR * TR - (FR_ * FR_).sum(1)
    assert all(int(cd['T'][i] ** 2 - (F[i] ** 2).sum()) == int(m4[i] + mR[i] + 2 * T4[i] * TR[i]) for i in range(NR))
    s4sq = [Fr(int((((4 * FS[i] - T4[i]) ** 2).sum())), 16) for i in range(NR)]
    assert all(Fr(3, 4) * int(T4[i]) ** 2 - s4sq[i] == int(m4[i]) for i in range(NR))
    lad = (np.diff(np.sort(FS, 1), axis=1) == 1).all(1)
    GS = [[inner(D[i], D[j]) for j in S] for i in S]
    perm_eq = any(all(GS[p[a]][p[c]] == G12[a][c] for a in range(4) for c in range(4)) for p in permutations(range(4)))
    sameT = int((T4 == CD4['T']).sum()); samesort = sum(1 for i in range(NR) if sorted(FS[i]) == sorted(CD4['F'][i]))
    samem = int((m4 == (CD4['T'] ** 2 - (CD4['F'] ** 2).sum(1))).sum())
    kinds = Counter('zero' if not FS[i].any() else ('time' if m4[i] > 0 else 'space' if m4[i] < 0 else 'null') for i in range(NR))
    ladmat = sum(1 for i in range(NR) if lad[i] and R[i] in mset)
    ch = {n: charges(D[i]) for n, i in zip('abcdef', range(k))}
    cT4 = charges_vec([D[i] for i in S]); cTR = charges_vec([D[i] for i in Rr])
    # generation: per key, remainder pair (ordered, unordered) and T4, TR over generations 1..4
    gen_rows = {}
    nsep_pair = []; nsep_TR = []; nsep_T4 = []; nsep_m4 = []; nsep_mR = []; nsep_s4 = []
    for key, gd in KEYS.items():
        gs = sorted(gd)
        pairs = [tuple(int(x) for x in FR_[RIDX[gd[g]]]) for g in gs]
        nsep_pair.append(len(set(pairs))); nsep_TR.append(len({int(TR[RIDX[gd[g]]]) for g in gs})); nsep_T4.append(len({int(T4[RIDX[gd[g]]]) for g in gs}))
        nsep_m4.append(len({int(m4[RIDX[gd[g]]]) for g in gs})); nsep_mR.append(len({int(mR[RIDX[gd[g]]]) for g in gs}))
        nsep_s4.append(len({s4sq[RIDX[gd[g]]] for g in gs}))
    out = dict(S=S, Rr=Rr, perm_eq=perm_eq, sameT=sameT, samesort=samesort, samem=samem, kinds=dict(kinds), lad=int(lad.sum()), ladmat=ladmat,
               s4vals=sorted(Counter(s4sq).items()), cT4=cT4, cTR=cTR, ch=ch, nsep=dict(pair=(min(nsep_pair), max(nsep_pair)), TR=(min(nsep_TR), max(nsep_TR)),
               T4=(min(nsep_T4), max(nsep_T4)), m4=(min(nsep_m4), max(nsep_m4)), mR=(min(nsep_mR), max(nsep_mR)), s4=(min(nsep_s4), max(nsep_s4))),
               T4a=T4, TRa=TR, m4a=m4, mRa=mR, FRa=FR_, FSa=FS, GS=GS, nkeys=len(KEYS))
    return out

from itertools import permutations
def report(cd, nm, nlinks):
    P(f'\n################ {nm}: four of {nlinks} links ################')
    k = cd['k']; res = {}
    for S in combinations(range(k), 4):
        res[S] = analyse_subset(cd, list(S), nm, False)
    omit = lambda S: tuple(i for i in range(k) if i not in S)
    def cls(S):
        o = omit(S)
        if k == 6: dd = (o[1] - o[0]) % 6; return min(dd, 6 - dd)
        return 0
    P('Table: subset S (omitted links) | class | Gram = E12 up to permutation | roots with same T / same sorted frame / same m^2 as E12 | ladders (on matter) | kinds | #|s4|^2 values | gen: distinct values over the 4 gens (min,max) of pair, T_R, T4, m4^2, m_R^2, |s4|^2')
    for S, o in res.items():
        P(' S', S, 'omit', omit(S), 'cls', cls(S), '|', o['perm_eq'], '|', o['sameT'], o['samesort'], o['samem'], '|', o['lad'], f"({o['ladmat']})", '|', o['kinds'], '|', len(o['s4vals']), '|', o['nsep'])
    return res
RES6 = report(CD6, 'E14', 6)
RES5 = report(CD5, 'E13', 5)
for nm, RS in (('E14', RES6), ('E13', RES5)):
    P(f'\n---- {nm}: statistics identical inside a rotation class? ----')
    byc = defaultdict(list)
    for S, o in RS.items():
        o_ = tuple(i for i in range(CD6['k'] if nm == 'E14' else CD5['k']) if i not in S)
        c = min((o_[1] - o_[0]) % 6, (o_[0] - o_[1]) % 6) if nm == 'E14' else 0
        byc[c].append((S, o))
    for c, lst in byc.items():
        sig = {(str(o['kinds']), o['lad'], str(o['s4vals']), str(o['nsep']), tuple(sorted(Counter(zip(o['T4a'], o['m4a'], o['TRa'])).items()))) for S, o in lst}
        P('  class', c, 'subsets', [S for S, o in lst], ': one set of statistics:', len(sig) == 1)

# detail: E14 representative per class and the charge formulas of every subset
P('\n================ (1)/(2) E14: four-link part and remainder as charge forms (older labels) ================')
P('E12 for comparison: T = ', fmt(charges_vec(CD4['D'])))
P('E14 T6 = ', fmt(charges_vec(CD6['D'])))
for S, o in RES6.items():
    P(' S', S, 'omit', tuple(o['Rr']), '\n    T4 =', fmt(o['cT4']), '\n    T_R =', fmt(o['cTR']), '\n    f_%d =' % o['Rr'][0], fmt(o['ch']['abcdef'[o['Rr'][0]]]), '\n    f_%d =' % o['Rr'][1], fmt(o['ch']['abcdef'[o['Rr'][1]]]),
      '\n    f_a - f_b =', fmt(tuple(x - y for x, y in zip(o['ch']['abcdef'[o['Rr'][0]]], o['ch']['abcdef'[o['Rr'][1]]]))))
P('\n================ (4) E13 four of five: remainder one link ================')
P('E13 T5 = ', fmt(charges_vec(CD5['D'])))
for S, o in RES5.items():
    P(' S', S, 'omit', tuple(o['Rr']), '\n    T4 =', fmt(o['cT4']), '\n    f_%d =' % o['Rr'][0], fmt(o['ch']['abcdef'[o['Rr'][0]]]))

# generation tables: for each representative subset, per older state key, the remainder over the four generations
def gen_table(res, nm, S):
    o = res[S]; RRn = o['Rr']
    P(f'\n--- {nm} S={S}: remainder (f_{RRn[0]}, ...) by older state and generation 1..4 (T4, T_R, m4^2, m_R^2 in brackets for g=1,2,3,4) ---')
    for key, gd in sorted(KEYS.items(), key=str):
        gs = sorted(gd)
        P('   ', key, ' | rem', [tuple(int(x) for x in o['FRa'][RIDX[gd[g]]]) for g in gs], '| T4', [int(o['T4a'][RIDX[gd[g]]]) for g in gs], '| m4^2', [int(o['m4a'][RIDX[gd[g]]]) for g in gs],
          '| m_R^2', [int(o['mRa'][RIDX[gd[g]]]) for g in gs])
REPS6 = {}
for S, o in RES6.items():
    om = o['Rr']; dd = min((om[1] - om[0]) % 6, (om[0] - om[1]) % 6)
    REPS6.setdefault(dd, S)
P('\nE14 representatives by distance of the omitted pair:', REPS6)
for dd, S in REPS6.items(): gen_table(RES6, 'E14', S)
gen_table(RES5, 'E13', (0, 1, 2, 3))

# lepton against down: sets of remainders, older labels, by generation
P('\n================ (2) lepton against down quark, older labels ================')
for nm, RS in (('E14', RES6), ('E13', RES5)):
    for S in ([REPS6[d] for d in sorted(REPS6)] if nm == 'E14' else [(0, 1, 2, 3)]):
        o = RS[S]; FRa = o['FRa']
        P(f'-- {nm} S={S}')
        for g in (1, 2, 3, 4):
            sets = {}
            for fam, kinds in (('lepton L (e,nu)', ('e', 'nu')), ('down L (d)', ('d',)), ('up L (u)', ('u',)), ('lepton R (e^c,nu^c)', ('e^c', 'nu^c')), ('down R (d^c)', ('d^c',)), ('e only', ('e',)), ('e^c only', ('e^c',))):
                sets[fam] = {tuple(int(x) for x in FRa[RIDX[r]]) for r in matter_pos if old[r].generation == g and kind_old(r) in kinds}
            P('   g', g, {f: sorted(v) for f, v in sets.items()})
            P('      overlap lepton L/down L:', sorted(sets['lepton L (e,nu)'] & sets['down L (d)']), ' lepton R/down R:', sorted(sets['lepton R (e^c,nu^c)'] & sets['down R (d^c)']), ' e vs d:', sorted(sets['e only'] & sets['down L (d)']))

# mass-term triples: joining root remainder, sides, lepton vs down
P('\n================ mass triples: remainder of the joining root and the sides (older labels) ================')
Lo = defaultdict(list); Ro = defaultdict(list)
for r in matter_pos:
    if kind_old(r) in ('e', 'nu', 'u', 'd') and not old[r].kind.endswith('^c'): Lo[kind_old(r)].append(r)
for r in R:
    l = old[r]
    if l.generation is not None and l.generation > 0 and l.kind.endswith('^c') and l.kind[:-2] in ('e', 'nu', 'u', 'd'): Ro[l.kind[:-2]].append(r)
trip_o = []
for kd in Lo:
    for a in Lo[kd]:
        for bb in Ro[kd]:
            h = neg(add(a, bb))
            if h in RIDX: trip_o.append((kd, old[a].generation, old[bb].generation, a, bb, h))
P('triples', len(trip_o), 'joining roots', len({t[5] for t in trip_o}))
for nm, RS, SS in (('E14', RES6, [REPS6[d] for d in sorted(REPS6)]), ('E13', RES5, [(0, 1, 2, 3)])):
    for S in SS:
        o = RS[S]; FRa = o['FRa']; rem = lambda r: tuple(int(x) for x in FRa[RIDX[r]])
        P('--', nm, 'S', S)
        lin = all(tuple(x + y + z for x, y, z in zip(rem(t[3]), rem(t[4]), rem(t[5]))) == (0,) * len(o['Rr']) for t in trip_o)
        P('   remainders of a, b, h add to zero:', lin)
        for kd in ('e', 'd'):
            tab = defaultdict(set); tl_ = defaultdict(set); tr_ = defaultdict(set)
            for t in trip_o:
                if t[0] == kd:
                    tab[(t[1], t[2])].add(rem(t[5])); tl_[(t[1], t[2])].add(rem(t[3])); tr_[(t[1], t[2])].add(rem(t[4]))
            P('   ', kd, 'joining remainder by (g_a, g_b):', {p: sorted(v) for p, v in sorted(tab.items())})
            P('   ', kd, 'left remainder by (g_a, g_b):', {p: sorted(v) for p, v in sorted(tl_.items())})
            P('   ', kd, 'right remainder by (g_a, g_b):', {p: sorted(v) for p, v in sorted(tr_.items())})
        he = {p: v for p, v in [((t[1], t[2]), rem(t[5])) for t in trip_o if t[0] == 'e']}; hd = {p: v for p, v in [((t[1], t[2]), rem(t[5])) for t in trip_o if t[0] == 'd']}

# tick's own labels
P("\n================ (2) tick's labels: remainder by (kind, place(s)) ================")
tkr = [r for r in R if tk[r].kind in ('Q', 'u^c', 'e^c', 'd^c', 'L')]
for nm, RS, SS in (('E14', RES6, [REPS6[d] for d in sorted(REPS6)]), ('E13', RES5, [(0, 1, 2, 3)])):
    for S in SS:
        o = RS[S]; FRa = o['FRa']; rem = lambda r: tuple(int(x) for x in FRa[RIDX[r]])
        P('--', nm, 'S', S)
        grp = defaultdict(set); grpc = defaultdict(set)
        for r in tkr:
            grp[(tk[r].kind, pn(places(r)))].add(rem(r)); grpc[(tk[r].kind, tk[r].charge, pn(places(r)))].add(rem(r))
        P('   distinct remainders per (kind, places): ', {k_: len(v) for k_, v in sorted(grp.items())})
        P('   remainder is a function of (kind, charge, places):', all(len(v) == 1 for v in grpc.values()), '; groups', len(grpc))
        # single place states: by place regardless of kind
        byp = defaultdict(set)
        for r in tkr:
            pl = places(r)
            if pl is not None and len(pl) == 1 and tk[r].kind in ('Q', 'u^c', 'e^c'): byp[pn(pl)].add(rem(r))
        P('   single-place ten-type states, remainder values by place:', {p: sorted(v) for p, v in sorted(byp.items())})
        # L against d^c at the same pair
        for pr in sorted({pn(places(r)) for r in tkr if tk[r].kind in ('L', 'd^c') and places(r) and len(places(r)) == 2}):
            Lr = {rem(r) for r in tkr if tk[r].kind == 'L' and pn(places(r)) == pr}; Dr = {rem(r) for r in tkr if tk[r].kind == 'd^c' and pn(places(r)) == pr}
            P('   pair', pr, ': L', sorted(Lr), ' d^c', sorted(Dr), ' same sets:', Lr == Dr, ' overlap', sorted(Lr & Dr))

# ring of five
P('\n================ (3) the remainder against the ring of five (CRY-1745, CRY-1747) ================')
for nm, cd, SS in (('E14', CD6, [REPS6[d] for d in sorted(REPS6)]), ('E13', CD5, [(0, 1, 2, 3)])):
    k = cd['k']
    for S in SS:
        Rr = [i for i in range(k) if i not in S]
        P('--', nm, 'S', S, 'remainder links', Rr)
        for nmv, dv in [('d_%d' % i, cd['D'][i]) for i in Rr] + [('sum of remainder links', sum((cd['D'][i] for i in Rr), np.zeros(8, dtype=np.int64)))] + [('four-link part', sum((cd['D'][i] for i in S), np.zeros(8, dtype=np.int64)))]:
            p5 = span_proj(dv, RING5); pa = span_proj(dv, RINGS)
            P('   ', nmv, '|d|^2 =', p5[1], '; in span of the five ring forms B5_j (rank %s): |proj|^2 =' % p5[2], p5[0], '; in span of all rings (rank %s): |proj|^2 =' % pa[2], pa[0])
# ring-of-five clock: remainder and Z phase on single-place states
P('\nsingle-place states: Z_1 phase (float, guide) and remainder, E14 representative classes')
import cmath
f5 = lambda r: [int(RC[RIDX[r]] @ B5[j]) for j in range(5)]
Z1 = lambda r: sum(cmath.exp(2j * cmath.pi * j / 5) * f5(r)[j] for j in range(5))
for r in [x for x in tkr if tk[x].kind in ('Q', 'u^c', 'e^c') and places(x) is not None and len(places(x)) == 1][:10]:
    P('  ', tk[r].kind, pn(places(r)), 'Z1 modulus', round(abs(Z1(r)), 3), 'phase deg', round(cmath.phase(Z1(r)) * 180 / cmath.pi, 1))
# translation by the tick W: remainder of W a against remainder of a (the clock)

# ======================================================= part 2: lengths, joining roots, tick's forces and ring, generation offsets
P('\n================ part 2 ================')
FORCE5 = [np.array(c, dtype=np.int64) for c in Lb.CS5]; RING5c = [np.array(c, dtype=np.int64) for c in Lb.CSB5]
sf = span_proj(CD6['D'][0], FORCE5); sr_ = span_proj(CD6['D'][0], RING5c); s5 = span_proj(CD6['D'][0], B5)
P('rank span(c_i) =', sf[2], ' rank span(c\'_a) =', sr_[2], '; B5 span in c\'_a span?', span_proj(B5[0], RING5c)[0] == span_proj(B5[0], RING5c)[1] and span_proj(B5[1], RING5c)[0] == span_proj(B5[1], RING5c)[1])
P('b itself: |b|^2 =', sf[1], ' in forces', sf[0], ' in ring', sr_[0], ' in B5', s5[0])
def lengths(cd, S):
    D = cd['D']; M4 = sum((D[i] for i in S), np.zeros(8, dtype=np.int64))                       # 4 m4
    m4sq = Fr(inner(M4, M4), 16)
    ys = [4 * D[i] - M4 for i in S]; y2 = [Fr(inner(y, y), 16) for y in ys]
    return m4sq, y2
P('\nE12 (4 links): |m|^2, |y_i|^2 =', lengths(CD4, [0, 1, 2, 3]))
P('E14 four-link part: |m4|^2 = |M4/4|^2 (own-time vector) and |y_i|^2 (spatial part of link i), per subset; E12 is 25 and 5 each')
for S in combinations(range(6), 4):
    m4sq, y2 = lengths(CD6, S); Rr = [i for i in range(6) if i not in S]
    MR = sum((CD6['D'][i] for i in Rr), np.zeros(8, dtype=np.int64))
    P('  S', S, 'omit', tuple(Rr), '|m4|^2 =', m4sq, ' |y_i|^2 =', [str(x) for x in y2], ' Gram of the four d_i:', [[inner(CD6['D'][i], CD6['D'][j]) for j in S] for i in S][0], '(first row) ; |d_R1+d_R2|^2 =', inner(MR, MR))
P('E13 four-link part:')
for S in combinations(range(5), 4):
    m4sq, y2 = lengths(CD5, S); P('  S', S, '|m4|^2 =', m4sq, ' |y_i|^2 =', [str(x) for x in y2])

# generation offsets of own time: T4 and T_R of the state e (and d) over copies 1..4, relative to copy 1
P('\nown-time offsets over generations 1..4 relative to generation 1, state e (colourless): T4 | T_R')
for nm, cd, ss in (('E14', CD6, list(combinations(range(6), 4))), ('E13', CD5, list(combinations(range(5), 4)))):
    for S in ss:
        k = cd['k']; Rr = [i for i in range(k) if i not in S]
        re_ = KEYS[('e', (0, 0))]; T4v = [int(cd['F'][RIDX[re_[g]]][list(S)].sum()) for g in (1, 2, 3, 4)]; TRv = [int(cd['F'][RIDX[re_[g]]][Rr].sum()) for g in (1, 2, 3, 4)]
        P('  ', nm, S, [t - T4v[0] for t in T4v], '|', [t - TRv[0] for t in TRv])

# joining roots: four-link and remainder numbers by unordered generation pair, all subsets
P('\njoining roots (older labels): four-link T4, m4^2 and remainder (T_R, m_R^2) by unordered pair of generations; lepton and down use the same root (asserted)')
hroot = defaultdict(set)
for t in trip_o: hroot[(t[0], tuple(sorted((t[1], t[2]))))].add(t[5])
assert all(hroot[('e', p)] == hroot[('d', p)] for (kd, p) in list(hroot) if kd == 'e')
P('joining-root sets per pair (e):', {p: len(v) for (kd, p), v in hroot.items() if kd == 'e'})
def hvals(cd, S):
    k = cd['k']; Rr = [i for i in range(k) if i not in S]; out = {}
    for (kd, p), v in sorted(hroot.items()):
        if kd != 'e': continue
        vals = set()
        for h in v:
            f = cd['F'][RIDX[h]]; fs_ = f[list(S)]; fr = f[Rr]
            vals.add((int(fs_.sum()), int(fs_.sum() ** 2 - (fs_ ** 2).sum()), int(fr.sum()), int(fr.sum() ** 2 - (fr ** 2).sum())))
        out[p] = sorted(vals)
    return out
for nm, cd, ss in (('E14', CD6, [REPS6[d] for d in sorted(REPS6)]), ('E13', CD5, [(0, 1, 2, 3)])):
    for S in ss:
        hv = hvals(cd, S); P('  ', nm, S, {p: v for p, v in hv.items()})
        P('      number of distinct (T4, m4^2) over the six pairs:', len({tuple(x[:2] for x in v) and tuple(map(lambda z: z[:2], v)) for v in hv.values()}), '; distinct remainders (T_R, m_R^2):', len({tuple(map(lambda z: z[2:], v)) for v in hv.values()}))
# all 15 subsets: do the six pairs give six different remainders?
P('\nall subsets: number of different (T4, m4^2) and different remainder (T_R, m_R^2) among the six pairs of generations of the joining root')
for nm, cd, ss in (('E14', CD6, list(combinations(range(6), 4))), ('E13', CD5, list(combinations(range(5), 4)))):
    for S in ss:
        hv = hvals(cd, S)
        P('  ', nm, S, 'four-link', len({tuple(z[:2] for z in v) for v in hv.values()}), ' remainder', len({tuple(z[2:] for z in v) for v in hv.values()}), ' remainder TR only', len({tuple(z[2] for z in v) for v in hv.values()}))

# tick's labels with the colour: remainder as a function of (kind, charge, colour, places)
P("\ntick's labels: is the remainder a function of (kind, charge, colour, places)?")
for nm, RS, SS in (('E14', RES6, [REPS6[d] for d in sorted(REPS6)]), ('E13', RES5, [(0, 1, 2, 3)])):
    for S in SS:
        o = RS[S]; FRa = o['FRa']; rem = lambda r: tuple(int(x) for x in FRa[RIDX[r]])
        g1 = defaultdict(set)
        for r in tkr: g1[(tk[r].kind, tk[r].charge, tk[r].colour, pn(places(r)))].add(rem(r))
        P('  ', nm, S, all(len(v) == 1 for v in g1.values()), 'groups', len(g1))
        # does the remainder (all in one number) tell the five places apart for e^c, and for each of Q-type states of one colour/charge
        for kd in ('e^c',):
            P('     ', kd, 'remainder by place 1,2,3,4,X:', {pn(places(r)): rem(r) for r in tkr if tk[r].kind == kd and places(r) is not None and len(places(r)) == 1})
        # decomposition of the remainder forms into the tick's forces and ring
for nm, cd, ss in (('E14', CD6, [REPS6[d] for d in sorted(REPS6)]), ('E13', CD5, [(0, 1, 2, 3)])):
    k = cd['k']
    for S in ss:
        Rr = [i for i in range(k) if i not in S]
        for i in Rr:
            pf = span_proj(cd['D'][i], FORCE5); pr = span_proj(cd['D'][i], RING5c)
            P('  ', nm, S, 'link', i, '|d|^2 =', pf[1], ' forces part', pf[0], ' ring part', pr[0], ' sum', pf[0] + pr[0], ' (rank', pf[2], pr[2], ')')
        MR = sum((cd['D'][i] for i in Rr), np.zeros(8, dtype=np.int64)); pf = span_proj(MR, FORCE5); pr = span_proj(MR, RING5c)
        P('  ', nm, S, 'sum of remainder links: |.|^2 =', pf[1], ' forces', pf[0], ' ring', pr[0])

# ======================================================= part 3: the tick W on the remainder (the clock of five)
P('\n================ part 3: remainder of W a against remainder of a (single-place states, tick labels) ================')
def Wr(r): return tuple(int(x) for x in W @ np.array(r))
sing = [r for r in R if tk[r].kind in ('Q', 'u^c', 'e^c') and places(r) is not None and len(places(r)) == 1]
P('single-place states', len(sing), '; W maps places by +1 (1->2->3->4->X->1): check', Counter((pn(places(r)), pn(places(Wr(r))) if Wr(r) in RIDX and places(Wr(r)) else None) for r in sing).most_common(6))
for nm, cd, ss in (('E14', CD6, [REPS6[d] for d in sorted(REPS6)]), ('E13', CD5, [(0, 1, 2, 3)])):
    k = cd['k']
    for S in ss:
        Rr = [i for i in range(k) if i not in S]
        diffs = Counter(); dmod = Counter(); per = defaultdict(Counter)
        for r in sing:
            w = Wr(r)
            if w not in RIDX: continue
            for j, i in enumerate(Rr):
                dd = int(RC[RIDX[w]] @ cd['D'][i]) - int(RC[RIDX[r]] @ cd['D'][i]); per[j][dd] += 1; dmod[(j, dd % 5)] += 1
        P('  ', nm, S, 'remainder link j: f_j(Wa) - f_j(a) over single-place states (value: count):', {j: dict(sorted(c.items())) for j, c in per.items()}, '; mod 5:', {j: sorted({m for (jj, m) in dmod if jj == j}) for j in per})

# ======================================================= part 4: rotation classes, label-free statistics
P('\n================ part 4: are the label-free statistics equal inside a rotation class (omitted pair at distance 1, 2, 3)? ================')
for nm, RS, k in (('E14', RES6, 6), ('E13', RES5, 5)):
    byc = defaultdict(set)
    for S, o in RS.items():
        om = o['Rr']; c = min((om[1] - om[0]) % 6, (om[0] - om[1]) % 6) if k == 6 else 0
        sig = (str(sorted(o['kinds'].items())), o['lad'], str(o['s4vals']), tuple(sorted(Counter(zip(map(int, o['T4a']), map(int, o['m4a']), map(int, o['TRa']), map(int, o['mRa']))).items())))
        byc[c].add(sig)
    P('  ', nm, {c: len(v) for c, v in byc.items()}, '(1 = one set of statistics per class)')
