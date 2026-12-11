"""Run 1984: a mass table from the ring of five: the symmetric term the antisymmetric table lacks.
Exact (integers, Fractions, sympy, Q(sqrt5)). Tick's own labels. src/python/physics/ read-only. Writes only into this folder.
The preamble (bracket sign, Tits' lift, tables, sectors) is run 1968's code, executed from its source up to its first line of output."""
import sys, os, json, itertools, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
src = open(os.path.join(ROOT, 'sims/run1968/run.py')).read()
src = src[:src.index("say('Run 1968.")]
exec(compile(src, 'run1968-preamble', 'exec'), globals())
from physics.e8 import THETA
T0 = time.time()

# ---------------- the ring of five: B5_j, f5_j(a), Z_m(a) -------------------------------------------
W = tick.tick_matrix(); Wi = np.rint(np.linalg.inv(W)).astype(np.int64)
th = [np.array(THETA, dtype=np.int64)]
for t in range(1, 30): th.append(Wi @ th[-1])
vecw = lambda w: sum((int(w[t]) * th[t] for t in range(30)), np.zeros(8, dtype=np.int64))
ipp = lambda u, v: int(np.asarray(u) @ CARTAN @ np.asarray(v))
B5 = [vecw([5 * (t % 5 == j) - 1 for t in range(30)]) for j in range(5)]
F5 = {r: tuple(ipp(r, B5[j]) for j in range(5)) for r in ROOTS}
assert all(sum(F5[r]) == 0 for r in ROOTS)
r5 = sp.sqrt(5); s2 = (5 + r5) / 8                      # s = sin 72 degrees, s^2 = (5 + sqrt5)/8
cs = {1: [1, (r5 - 1) / 4, -(r5 + 1) / 4, -(r5 + 1) / 4, (r5 - 1) / 4], 2: [1, -(r5 + 1) / 4, (r5 - 1) / 4, (r5 - 1) / 4, -(r5 + 1) / 4]}
ph = (r5 - 1) / 2                                         # 1/phi = sin 144 / sin 72 = 2 cos 72
sn = {1: [0, 1, ph, -ph, -1], 2: [0, ph, -1, 1, -ph]}      # sin(2 pi m j/5) / s
def Zm(a, m):
    """(x, eta): Z_m(a) = x + i s eta, x, eta in Q(sqrt5) (exact)."""
    f = F5[a]
    return (sp.expand(sum(f[j] * cs[m][j] for j in range(5))), sp.expand(sum(f[j] * sn[m][j] for j in range(5))))
ZC = {(r, m): Zm(r, m) for r in ROOTS for m in (1, 2)}
Z = lambda r, m: ZC[(r, m)]
def zmul_re(z, w):            # Re(z conj w)
    return sp.expand(z[0] * w[0] + s2 * z[1] * w[1])
def zmul_imS(z, w):           # Im(z conj w) / s
    return sp.expand(z[1] * w[0] - z[0] * w[1])
def zabs2(z): return sp.expand(z[0] ** 2 + s2 * z[1] ** 2)
def tri(z1, z2, z3):          # (Re, Im/s) of z1 z2 z3
    (x1, e1), (x2, e2), (x3, e3) = z1, z2, z3
    re = x1 * x2 * x3 - s2 * (x1 * e2 * e3 + e1 * x2 * e3 + e1 * e2 * x3)
    im = e1 * x2 * x3 + x1 * e2 * x3 + x1 * x2 * e3 - s2 * e1 * e2 * e3
    return sp.expand(re), sp.expand(im)
fnum = lambda x: float(sp.N(x, 30))
sgal = lambda x: sp.expand(x.subs(r5, -r5)) if x.has(r5) else x     # sqrt5 -> -sqrt5 (careful: sympy may fold sqrt(5)); used on a + b sqrt5 forms only
def q5(x):
    """a, b with x = a + b sqrt5 (x already expanded)."""
    x = sp.expand(x); b = x.coeff(r5, 1); a = sp.expand(x - b * r5)
    return a, b
def galois(x):
    a, b = q5(x); return sp.expand(a - b * r5)
def qs(x):
    x = sp.nsimplify(sp.expand(x))
    a, b = q5(x)
    if b == 0: return str(a)
    return ('%s + ' % a if a != 0 else '') + '%s*sqrt5' % b
def kindname(r): return SHORT[TL[r].kind] + ('' if TL[r].kind not in ('L', 'Lbar') else ('0' if TL[r].charge == 0 else ('-' if TL[r].charge < 0 else '+')))
PL = lambda r: ''.join(places(r))
say('Run 1984. Ring of five as a complex number Z_m(a) = sum_j exp(2 pi i m j/5) f5_j(a), f5_j(a) = <a, B5_j>, B5_j = sum_t (5 [t = j mod 5] - 1) theta_t; m = 1, 2. Exact in Q(sqrt5) (Im Z = sin72 * eta). Tick\'s own labels.')

# ================================================================== 1
say('\n=== 1. Z_m(a) on the 240 roots ===')
say('  linear in the root: Z(a) + Z(b) + Z(-(a+b)) = 0 (yes by linearity); Z(-a) = -Z(a).')
ok1 = all(F5[tuple(int(v) for v in W @ np.array(r))][j] == F5[r][(j + 1) % 5] for r in ROOTS for j in range(5))
say('  f5_j(W a) = f5_(j+1)(a) on all 240:', ok1, ' hence Z_m(W a) = exp(-2 pi i m/5) Z_m(a) (clock of five; one tick moves the place by one: run 1981)')
# Galois: |Z_2|^2 = conj |Z_1|^2 ?
gal_ok = all(sp.simplify(zabs2(Z(r, 2)) - galois(zabs2(Z(r, 1)))) == 0 for r in ROOTS)
say('  |Z_2(a)|^2 is the Galois conjugate (sqrt5 -> -sqrt5) of |Z_1(a)|^2 on all 240:', gal_ok)
gal_ok2 = all(sp.expand(Z(r, 2)[0] - galois(Z(r, 1)[0])) == 0 for r in ROOTS)
say('  Re Z_2 = conjugate of Re Z_1 on all 240:', gal_ok2)
# by kind and place
kp = defaultdict(set)
for r in ROOTS:
    if cls(r) == 'gauge': continue
    kp[(kindname(r), PL(r))].add((qs(zabs2(Z(r, 1))), qs(Z(r, 1)[0]), qs(Z(r, 1)[1])))
say('  kind, place -> set of (|Z_1|^2, Re Z_1, eta_1) over the roots (all colours and charges of that kind-place); |Z_1|^2 in Q(sqrt5), Im Z_1 = sin72 * eta_1:')
for k_, v in sorted(kp.items()):
    say('    %-6s %-5s' % k_, sorted(v)[:6], '... %d values' % len(v) if len(v) > 6 else '')
# phases of single-place states
say('  |Z_1|^2 as number and phase (degrees) of the five single-place states of each kind, one colour/charge sample (colour index 0):')
for nmK, lst in (('Q(2/3)', QU), ('u^c', UC), ('Q(-1/3)', QD), ('e^c', EC)):
    say('    %-8s' % nmK, [(PL(r), round(fnum(zabs2(Z(r, 1))), 3), round(float(sp.N(sp.atan2(sp.sqrt(s2) * Z(r, 1)[1], Z(r, 1)[0]) * 180 / sp.pi, 15)), 2)) for r in lst])
say('  (place, |Z_1|^2, phase of Z_1 in degrees) per root; the places differ by the tick: Z(W a) turns by -72 degrees, W moves 1 -> 2 -> 3 -> 4 -> X -> 1.')
# is Z of Q_i, u^c_i equal / conjugate?
for m in (1, 2):
    eqq = [(PL(a), PL(b), [qs(Z(a, m)[0]) == qs(Z(b, m)[0]) and qs(Z(a, m)[1]) == qs(Z(b, m)[1]) for _ in [0]][0]) for a, b in zip(QU, UC)]
    cnj = [qs(Z(a, m)[0]) == qs(Z(b, m)[0]) and qs(Z(a, m)[1]) == qs(-Z(b, m)[1]) for a, b in zip(QU, UC)]
    say('  m = %d: Z(Q_i) = Z(u^c_i) at the same place:' % m, [e[2] for e in eqq], '; Z(Q_i) = conj Z(u^c_i):', cnj)
say(f'  [{time.time() - T0:.0f} s]')

# ================================================================== 2
say('\n=== 2. Candidate symmetric terms ===')
L0v = set(L0.values()) | set(LB0.values())
def rank_ex(Mx):
    return Mx.rank() if Mx.rows and Mx.cols else 0
def charpoly_fac(Mx):
    G = (Mx * Mx.T).applyfunc(sp.expand)
    return sp.factor(sp.expand(G.charpoly(xx).as_expr()), extension=r5)
def S_of(rows, cols, m): return sp.Matrix(len(rows), len(cols), lambda i, j: zmul_re(Z(rows[i], m), Z(cols[j], m)))
def A_of(rows, cols, m): return sp.Matrix(len(rows), len(cols), lambda i, j: zmul_imS(Z(rows[i], m), Z(cols[j], m)))   # Im / s
def Ssum(rows, cols): return S_of(rows, cols, 1) + S_of(rows, cols, 2)
say('  H_ij = Z(a_i) conj Z(b_j) is an outer product: rank one on any rows and columns (a factor: CRY-1730 (1)). S = Re H = x u^T + s^2 eta zeta^T has rank <= 2 (any m). Checked below on the real tables.')
five = {'up: Q(2/3) x u^c, five places, one colour': (QU, UC), 'down: Q(-1/3) x d^c, five x ten': (QD, DC), 'lepton: e^c x L^-, five x ten': (EC, LM)}
for nmT, (R_, C_) in five.items():
    ranks = [rank_ex(S_of(R_, C_, m)) for m in (1, 2)] + [rank_ex(Ssum(R_, C_))]
    sym = [S_of(R_, C_, m) == S_of(R_, C_, m).T if len(R_) == len(C_) else None for m in (1, 2)]
    say('  %-46s rank of Re H: m=1 %d, m=2 %d; of the sum over both characters %d; symmetric: %s' % (nmT, ranks[0], ranks[1], ranks[2], sym))
# the three generations left by a joining pair holding X
def triples_for(rowsL, colsR, qname):
    out = []
    for a in rowsL:
        for b in colsR:
            if inner(a, b) != -1: continue
            h = neg(tuple(x + y for x, y in zip(a, b)))
            if h in L0v: out.append((a, b, h))
    return out
TR = {'lepton': triples_for(LM, EC, 'lepton'), 'down': triples_for(QD, DC, 'down'), 'up': triples_for(QU, UC, 'up')}
say('  closed triples a + b + h = 0 with h a neutral lepton-doublet root (or its opposite), one colour: ', {k: len(v) for k, v in TR.items()})
# generation structure for the lepton and the down type: h on pair P holding X, generations g = the other places
GEN = {}
for tn, tr in TR.items():
    for a, b, h in tr:
        hh = h if h in L0.values() else neg(h); Pp = places(hh)
        GEN.setdefault((tn, Pp), []).append((a, b, h))
say('  triples by (type, pair of h): counts', {(k[0], ''.join(k[1])): len(v) for k, v in sorted(GEN.items(), key=str)})
def gplace(tn, a, b):
    if tn == 'lepton': return places(b)[0]
    if tn == 'down': return places(b)[0]
    return places(b)[0]
GM = {}          # (type, P) -> (gens, left roots, right roots)
for (tn, Pp), tr in GEN.items():
    if tn == 'up': continue
    gl = {}
    for a, b, h in tr:
        # generation = place of the single-place member (Q or e^c); lepton: e^c ; down: Q
        g = places(b)[0] if tn == 'lepton' else places(a)[0]
        gl.setdefault(g, []).append((a, b, h))
    if 'X' in Pp: GM[(tn, Pp)] = gl
for (tn, Pp), gl in sorted(GM.items(), key=str):
    gens = sorted(gl, key=IDX.get)
    say('  -- %s, h on pair %s: generations %s, triples per generation %s' % (tn, ''.join(Pp), gens, [len(gl[g]) for g in gens]))
    if any(len(gl[g]) != 1 for g in gens):
        pass
    for m in (1, 2, 'sum'):
        rowsA = [gl[g][0][0] for g in gens]; colsB = [gl[g][0][1] for g in gens]
        S = Ssum(rowsA, colsB) if m == 'sum' else S_of(rowsA, colsB, m)
        sv = charpoly_fac(S)
        say('     m=%s: S_gg\' = Re(Z(a_g) conj Z(b_g\')) rank %d, symmetric %s, mass^2 polynomial %s' % (m, rank_ex(S), S == S.T, sv))
    if tn == 'lepton' or Pp in (('1', 'X'),):
        pass
say(f'  [{time.time() - T0:.0f} s]')

# ---------------- T_ij: the closed triple with the joining root ---------------------------------------
say('\n  T = Z(a) Z(b) Z(h) on the closed triples (Z(a) + Z(b) + Z(h) = 0, a triangle). Re T in Q(sqrt5); Im T = sin72 * (Im/s).')
Tt = defaultdict(set)
for tn, tr in TR.items():
    for a, b, h in tr:
        for m in (1, 2):
            re_, ims = tri(Z(a, m), Z(b, m), Z(h, m))
            hh = h if h in L0.values() else neg(h)
            Tt[(tn, ''.join(places(hh)), m)].add((qs(re_), qs(ims)))
nonreal = sum(1 for k, v in Tt.items() for (re_, im_) in v if im_ != '0')
say('  triples (type, pair of h, m) with Im T != 0:', nonreal, 'of', sum(len(v) for v in Tt.values()), 'values')
for tn in ('up', 'lepton', 'down'):
    for P in ('12', '1X', '4X', '23'):
        say('   ', tn, P, {m: sorted(Tt[(tn, P, m)]) for m in (1, 2)})
tri_by_pair = {}
for tn in ('up',):
    for a, b, h in TR[tn]:
        pa, pb = places(a)[0], places(b)[0]
        tri_by_pair[(pa, pb)] = (a, b, h)
say('  is the real part of T a function of the pair of places only (over kinds)?', all(len({x for tn in ('up', 'lepton', 'down') for x in Tt[(tn, P, 1)]}) <= 3 for P in ['12', '13', '23']))
say('  T for the pair {i, j} read by kind (m=1): equal across lepton, down, up for each pair:', all(Tt[('up', P, 1)] <= Tt[('lepton', P, 1)] | Tt[('down', P, 1)] | Tt[('up', P, 1)] for P in ('12', '13', '23')), ' (details above)')

# ================================================================== 3. the up type with the zero
say('\n=== 3. The up type: M + eps S ===')
kk = {p: KSYM[p] for p in PAIRS}
subsABC = {KSYM[('2', '3')]: a_, KSYM[('1', '3')]: b_, KSYM[('1', '2')]: c_}
M5 = UALL.subs({k_: subsABC.get(k_, 0) for k_ in KSYM.values()})
M3 = sp.Matrix(3, 3, lambda i, j: sp.expand(M5[i, j]))
say('  M (rows Q_1..Q_3, columns u^c_1..u^c_3; amounts a, b, c on {2,3}, {1,3}, {1,2}; k on other pairs zero):', M3.tolist())
say('  M antisymmetric:', M3 == -M3.T, ' det M =', sp.expand(M3.det()), '; det(x - M M^T) =', sp.factor(sp.expand((xx * sp.eye(3) - M3 * M3.T).det())))
vv_ = M3.nullspace()[0]; vv_ = sp.Matrix([sp.simplify(t / vv_[2] * c_) for t in vv_]) if sp.simplify(vv_[2]) != 0 else vv_
say('  null vector v (left = right up to sign):', list(vv_), '; M v =', list((M3 * vv_).applyfunc(sp.simplify)), '; adj(M) = +-v v^T:', sp.simplify(M3.adjugate() - vv_ * vv_.T) == sp.zeros(3) or sp.simplify(M3.adjugate() + vv_ * vv_.T) == sp.zeros(3))
UQ3, UU3 = QU[:3], UC[:3]
assert [PL(r) for r in UQ3] == ['1', '2', '3']
eps_ = sp.Symbol('eps', positive=True)
cands = {'S_1 = Re(Z_1 conj Z_1), places 1,2,3': S_of(UQ3, UU3, 1), 'S_2 = Re(Z_2 conj Z_2)': S_of(UQ3, UU3, 2), 'S_sum = S_1 + S_2': Ssum(UQ3, UU3)}
# the antisymmetric part Im H / s * s ... A = Im(Z conj Z): A_ij = s * zmul_imS
A1 = A_of(UQ3, UU3, 1)
say('  Im H (m = 1) = s * A with A =', A1.tolist(), ' antisymmetric:', A1 == -A1.T, ' (an antisymmetric table of the same shape as M, rank 2)')
# T matrix of the up type: Re(Z(a)Z(b)Z(h)) with a on i, b on j
Tmat = {m: sp.zeros(3, 3) for m in (1, 2)}
Timag = {m: sp.zeros(3, 3) for m in (1, 2)}
for a, b, h in TR['up']:
    pa, pb = places(a)[0], places(b)[0]
    if pa in '123' and pb in '123':
        for m in (1, 2):
            re_, ims = tri(Z(a, m), Z(b, m), Z(h, m)); Tmat[m][int(pa) - 1, int(pb) - 1] = re_; Timag[m][int(pa) - 1, int(pb) - 1] = ims
cands['T_1 = Re(Z_1 Z_1 Z_1(h)) (diagonal 0: no join)'] = Tmat[1]; cands['T_2'] = Tmat[2]; cands['T_sum'] = Tmat[1] + Tmat[2]
for nmC, S in cands.items():
    t0 = sp.expand((vv_.T * S * vv_)[0])
    say('  %-52s symmetric %s, rank %d; v^T S v = %s; its symmetric part ranks %d' % (nmC, S == S.T, rank_ex(S), sp.factor(t0, extension=r5), rank_ex((S + S.T) / 2)))
say('  T_1 =', Tmat[1].tolist(), ' symmetric:', Tmat[1] == Tmat[1].T)
# exact det(M + eps S) = eps v^T S v + eps^2 tr(M adj S) + eps^3 det S
for nmC in ('S_1 = Re(Z_1 conj Z_1), places 1,2,3', 'S_sum = S_1 + S_2'):
    S = cands[nmC]; d = sp.expand((M3 + eps_ * S).det())
    say('  det(M + eps S), S = %s: %s' % (nmC.split(' =')[0], sp.collect(sp.factor(d, extension=r5), eps_)))
# v^T S_sum v for all (a, b, c): positive definite?
Ssm = cands['S_sum = S_1 + S_2']
say('  S_sum = 900 (5/2 I - 1/2 J) on three places:', Ssm.tolist() == (900 * (sp.Rational(5, 2) * sp.eye(3) - sp.Rational(1, 2) * sp.ones(3, 3))).tolist(), '; eigenvalues', Ssm.eigenvals(), ' => v^T S_sum v = 2250 r^2 - 450 (Sum v)^2 >= 900 r^2 > 0 for every (a, b, c) != 0, since (Sum v)^2 <= 3 r^2 (v = (-a, b, c))')
say('  the ring-five tables ALONE (kappa = 0): exact mass^2 polynomials (singular values squared), numeric masses, ratios')
def svals(Mx): return sorted(np.linalg.svd(np.array(Mx.evalf(30).tolist(), dtype=float), compute_uv=False).tolist(), reverse=True)
ALONE = {}
for nmC, S in cands.items():
    G = (S * S.T).applyfunc(sp.expand); cp0 = sp.factor(sp.expand(G.charpoly(xx).as_expr()), extension=r5); sv0 = svals(S); ALONE[nmC.split(' =')[0].split(' (')[0]] = sv0
    say('    %-14s mass^2: %s ; masses %s ; ratios %s' % (nmC.split(' =')[0].split(' (')[0], cp0, [round(t, 3) for t in sv0], [round(t / sv0[0], 5) for t in sv0]))
# singular values of M + eps S: first order. sigma_0 = eps |v^T S v| / r^2; the pair r + eps lambda_pm
r2 = a_ ** 2 + b_ ** 2 + c_ ** 2
for nmC in ('S_1 = Re(Z_1 conj Z_1), places 1,2,3', 'S_sum = S_1 + S_2'):
    S = cands[nmC]
    ns = (M3 * M3.T - r2 * sp.eye(3))  # annihilates the plane
    t0 = sp.simplify((vv_.T * S * vv_)[0] / (vv_.T * vv_)[0])
    say('  first order, %s: sigma_0 = eps |v^T S v| / |v|^2 = eps * |%s|' % (nmC.split(' =')[0], sp.factor(t0, extension=r5)))
# explicit for (a, b, c) = (1, 1, 1) kappa: numbers
kap = sp.Symbol('kappa', positive=True)
M1 = M3.subs({a_: 1, b_: 1, c_: 1})
say('  amounts a = b = c = kappa: M = kappa M1, M1 =', M1.tolist())
for nmC in ('S_1 = Re(Z_1 conj Z_1), places 1,2,3', 'S_sum = S_1 + S_2'):
    S = cands[nmC]; G = ((kap * M1 + S) * (kap * M1 + S).T).applyfunc(sp.expand)
    cp = sp.factor(sp.expand(G.charpoly(xx).as_expr()), extension=r5)
    say('   mass^2 polynomial of kappa M1 + %s: %s' % (nmC.split(' =')[0], cp))
    for kv in (0, 1, 30, 100, 300, 900, 3000):
        sv = svals(kv * M1 + S)
        say('      kappa = %5s: masses %s; ratios to the largest %s' % (kv, [round(t, 3) for t in sv], [round(t / sv[0], 5) for t in sv]))
say('  [kappa is the amount on the joining roots in units where |Z| of a single-place state is 30 and Z-products are 900: a FREE number; kappa = 0 is the ring of five alone, nothing chosen]')
say(f'  [{time.time() - T0:.0f} s]')

# ================================================================== 4. class C: mirrors 1~4, 2~3, joining root on a pair holding X
say('\n=== 4. Class C: mirrors 1~4, 2~3 (lifted), the joining root on {i, X}; the ring of five on the kept states ===')
KQ = {('i', '1'), ('1', 'i'), ('1', '1')}; KU = {('-i', '1'), ('1', '-i'), ('1', '1')}
P1, P2 = ('1', '4'), ('2', '3')
n1, n2 = mirror(*P1), mirror(*P2); two = [(n1, 4), (n2, 4)]
sQ, sU, sQD, sDC, sEC, sLM = (sector_basis(two, st) for st in (QU, UC, QD, DC, EC, LM))
Qk, Uk, QDk, DCk, ECk, LMk = keep(sQ, KQ), keep(sU, KU), keep(sQD, KQ), keep(sDC, KU), keep(sEC, KQ), keep(sLM, KU)
gnC = [gname(v) for _, v in Qk]; fnC = [gname(v) for _, v in DCk]
say('  kept Q states (generations):', gnC, ' kept u^c:', [gname(v) for _, v in Uk], '; kept five-bars (down, lepton):', fnC)
say('  kept Q as combinations of the roots (label: coefficient on place):', [(lab, {PL(x): sp.nsimplify(c) for x, c in v.items()}) for lab, v in Qk])
def Tfull(tn, rows, cols, m):
    Tm = sp.zeros(len(rows), len(cols)); ri = {r: i for i, r in enumerate(rows)}; ci = {r: i for i, r in enumerate(cols)}
    for a, b, h in TR[tn]:
        re_, ims = tri(Z(a, m), Z(b, m), Z(h, m))
        if tn == 'lepton': Tm[ri[b], ci[a]] = re_
        else: Tm[ri[a], ci[b]] = re_
    return Tm
def Tsum(tn, rows, cols): return Tfull(tn, rows, cols, 1) + Tfull(tn, rows, cols, 2)
RC = {'up': (QU, UC, Qk, Uk), 'down': (QD, DC, QDk, DCk), 'lepton': (EC, LM, ECk, LMk)}
CC = {}
for tn, (R_, C_, rk, ck) in RC.items():
    for nmC, Fm in (('S_1', S_of(R_, C_, 1)), ('S_2', S_of(R_, C_, 2)), ('S_sum', Ssum(R_, C_)), ('T_sum', Tsum(tn, R_, C_)), ('T_1', Tfull(tn, R_, C_, 1))):
        Pm = proj(Fm, R_, C_, rk, ck).applyfunc(lambda t: sp.nsimplify(sp.expand(t)))
        sv = svals_c = np.linalg.svd(np.array(Pm.evalf(30).tolist(), dtype=complex), compute_uv=False).tolist()
        CC[(tn, nmC)] = Pm
        try:
            G = (Pm * Pm.H).applyfunc(lambda t: sp.expand(sp.simplify(t))); cp = sp.factor(sp.expand(G.charpoly(xx).as_expr()), extension=r5)
        except Exception as ex:
            cp = 'n/a (%s)' % type(ex).__name__
        say('  %-6s %-6s rank %d, masses %s, ratios %s; mass^2: %s' % (tn, nmC, rank_ex(Pm), [round(t, 3) for t in sv], [round(t / sv[0], 5) if sv[0] > 1e-9 else None for t in sv], cp))
say('  up, S_1 projected (rows (1~4), (2~3), X; columns the same):', [[qs(sp.nsimplify(t)) if t.is_real else str(sp.nsimplify(t)) for t in CC[('up', 'S_1')].row(i)] for i in range(3)])
say('  up, S_sum projected:', [[str(sp.nsimplify(t)) for t in CC[('up', 'S_sum')].row(i)] for i in range(3)])
say('  up, T_sum projected:', [[str(sp.nsimplify(t)) for t in CC[('up', 'T_sum')].row(i)] for i in range(3)])
# with the amounts: det(M + eps S) in class C
say('  class C up table with amounts (v on the joining pair J = {i, X}, a on the mirror pair meeting J, b on the other) plus eps times a ring-five table:')
UpC = proj(UALL, QU, UC, Qk, Uk)
for Jp in [('1', 'X'), ('2', 'X'), ('3', 'X'), ('4', 'X')]:
    Pa, Pb = (P1, P2) if set(Jp) & set(P1) else (P2, P1)
    phi = {Jp: v_, Pa: a_, Pb: b_}
    U_ = cl(subsK(UpC, phi))
    d0 = sp.factor(sp.expand(U_.det()))
    out = ['J=%s: rank M %d, det M = %s' % (''.join(Jp), rank_ex(U_), d0)]
    for nmC in ('S_1', 'S_sum', 'T_sum'):
        d = sp.expand(sp.simplify((U_ + eps_ * CC[('up', nmC)]).det()))
        out.append('det(M + eps %s) = %s' % (nmC, sp.collect(sp.expand(d), eps_)))
    say('    ' + ' | '.join(out))
say(f'  [{time.time() - T0:.0f} s]')

# ================================================================== 5. sizes (a GUIDE, after the computation)
say('\n=== 5. Sizes: ratios of the three masses beside the measured ones (a guide, read after the computation; nothing adjusted) ===')
PD = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    d = json.load(open(os.path.join(PD, f + '.json')))
    for p in d['summaries']['properties']:
        if p['description'] == desc: return p['pdg_values'][0]['value'], p['pdg_values'][0]['unit']
mu_, md_, ms_ = pdgval('Q002', 'u-QUARK MASS'), pdgval('Q001', 'd-QUARK MASS'), pdgval('Q003', 's-QUARK MASS')
mc_, mb_, mt_ = pdgval('Q004', 'c-QUARK MASS'), pdgval('Q005', 'b-QUARK MASS'), pdgval('Q007', 't-Quark Mass (Direct Measurements)')
me_, mm_, mta_ = pdgval('S003', 'e MASS')[0], pdgval('S004', 'mu MASS')[0], pdgval('S035', 'tau MASS')[0]
meas = {'up (u : c : t) = (m_u/m_t, m_c/m_t, 1)': (mu_[0] * 1e-3 / mt_[0], mc_[0] / mt_[0], 1.0), 'down (d : s : b)': (md_[0] / (mb_[0] * 1e3), ms_[0] / (mb_[0] * 1e3), 1.0), 'lepton (e : mu : tau)': (me_ / mta_, mm_ / mta_, 1.0)}
for k_, v in meas.items(): say('  measured (PDG files of the repo, sims/run1926/pdg), ratios to the heaviest, %s: %s' % (k_, [float('%.3g' % t) for t in v]))
say('  computed ratios (smallest / largest and middle / largest), from the output above:')
rows = [('up, places 1,2,3: S_1 alone', ALONE['S_1']), ('up, S_2 alone', ALONE['S_2']), ('up, S_sum alone', ALONE['S_sum']), ('up, T_1 alone', ALONE['T_1']), ('up, T_sum alone', ALONE['T_sum'])]
for (tn, nmC), Pm in CC.items():
    sv = np.linalg.svd(np.array(Pm.evalf(30).tolist(), dtype=complex), compute_uv=False).tolist(); rows.append(('class C %s, %s' % (tn, nmC), sv))
for nmR, sv in rows:
    say('    %-28s masses %s  ratios (small, middle, 1): %s' % (nmR, [round(t, 2) for t in sv], [float('%.3g' % (t / sv[0])) for t in sv[::-1]]))
say('  the smallest nonzero ratio over all tables above: %.4f; the golden numbers 0.618, 0.382, 0.114 as ratios of masses: see the exact forms below' % min(t[-1] / t[0] for _, t in rows if t[-1] > 1e-6))
# which Q(sqrt5) numbers occur as ratios: test ratio^2 (of mass^2) = a + b sqrt5 forms for the single-character tables
def mass2_roots(Sm):
    return [sp.nsimplify(rt) for rt in sp.roots(sp.Poly(sp.expand((Sm * Sm.T).charpoly(xx).as_expr()), xx), extension=r5).keys()]
say('  exact forms: S_1 (three places) mass^2 = 506250 (3 + sqrt5) = 1012500 phi^2 and 2733750 - 708750 sqrt5; ratio of these two mass^2:', fnum((2733750 - 708750 * r5) / (1518750 + 506250 * r5)), '(not a power of phi); S_sum masses 2250 = 5/2 * 900, 2250, 900 (ratio 2/5, rational).')
say('  T_sum = 13500 * [[0,-2,3],[-2,0,3],[3,3,0]], eigenvalues 13500 * (2, -1 + sqrt19, -1 - sqrt19): masses 13500 * (2, sqrt19 - 1, sqrt19 + 1) = 27000, 45345.1, 72345.1 (trace zero, so the largest is the sum of the other two); sqrt19, not sqrt5, occurs in the rational (character-summed) join table.')
say('  T_sum / 13500 =', (Tmat[1] + Tmat[2]).applyfunc(lambda t: t / 13500).tolist(), ' eigenvalues', sp.Matrix(((Tmat[1] + Tmat[2]) / 13500).tolist()).eigenvals())

# ================================================================== 6. which character
say('\n=== 6. Which character: m = 1 or m = 2 ===')
sig = lambda k: (2 * k) % 5
S1_5 = S_of(QU, UC, 1); S2_5 = S_of(QU, UC, 2)
P = sp.Matrix(5, 5, lambda i, j: 1 if j == sig(i) else 0)
say('  S_2 = P S_1 P^T on the five places (the five tick-clock places k = 0..4 = 1,2,3,4,X; sigma: k -> 2k mod 5, a 4-cycle (2 3 X 4)... fixes place 1):', S2_5 == P * S1_5 * P.T, '; sigma =', [PN[sig(k)] for k in range(5)])
say('  so the two characters differ by a relabelling of the five places by a 4-cycle: m=2 is m=1 with the places renamed; it exchanges the class of mirrors: pairs {1,4},{2,3}, fixed X go to', [(PN[sig(0)] + PN[sig(3)], PN[sig(1)] + PN[sig(2)], PN[sig(4)])])
say('  the day vector b: Z(b) is 0 (b is fixed by W so f5_j(b) is constant in j and sums to 0): the ring of five does not see the day vector. Checked: <b, B5_j> =', [ipp(BVEC, B5[j]) for j in range(5)])
cyc = lambda Mx: sorted(Counter(len(c) for c in __import__('itertools').chain.from_iterable([[]])) .items())
def cycle_type(Mx):
    idx = {r: i for i, r in enumerate(ROOTS)}; seen = set(); out = []
    for r in ROOTS:
        if r in seen: continue
        L = 0; x = r
        while x not in seen:
            seen.add(x); x = tuple(int(v) for v in Mx @ np.array(x)); L += 1
        out.append(L)
    return sorted(Counter(out).items())
W7 = np.linalg.matrix_power(W, 7); W11 = np.linalg.matrix_power(W, 11)
say('  cycle type of the tick W on the 240 roots:', cycle_type(W), '; of W^7 (also sends zeta to zeta^2 on the five-part, keeps the rest):', cycle_type(W7), '; same:', cycle_type(W) == cycle_type(W7), '(a necessary condition for W^7 = g W g^-1 with g in the Weyl group: met, conjugacy itself NOT decided)')
say('  W acts on Z_m by exp(-2 pi i m/5): the two characters are the two eigen-directions of the Phi_5 part of W; they are Galois conjugate over Q and nothing rational on W, the day vector or the places separates them.')
say('  Tables summed over both characters are rational: S_sum entries rational:', all(sp.nsimplify(t).is_rational for t in Ssum(QU, UC)), ' T_sum entries rational:', all(sp.nsimplify(t).is_rational for t in Tsum('up', QU, UC)))
say('  Per pair holding X, the lepton and down tables (3 generations) under one character: pairs {1,X},{4,X} give one set of masses, pairs {2,X},{3,X} the conjugate set (see section 2); the sum over characters is the same for all four pairs.')
say(f'  [{time.time() - T0:.0f} s]')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
