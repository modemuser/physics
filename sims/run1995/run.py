"""Run 1995: the smallest change to class C's mass tables (CRY-1704, CRY-1742) that lets an entry read a single leg of the
triangle a + b + h = 0, with nothing put in beyond the frames on file; what each such variant gives for EVERY value of the
amounts; then the test against the measured masses on file (a guide, not a result).
Exact structure (integers, Fractions, sympy); digits only in flags marked [digits] and in the comparison. src/python/physics/ read-only.
The preamble (bracket sign, Tits' lift, tables, sectors) is run 1968's code, executed from its source up to its first line of
output (as run 1987 did). Writes only into this folder."""
import sys, os, json, itertools, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
src = open(os.path.join(ROOT, 'sims/run1968/run.py')).read()
src = src[:src.index("say('Run 1968.")]
exec(compile(src, 'run1968-preamble', 'exec'), globals())
import physics.frame as CF
from scipy.optimize import least_squares
T0 = time.time()
KQ = {('i', '1'), ('1', 'i'), ('1', '1')}; KU = {('-i', '1'), ('1', '-i'), ('1', '1')}      # kept sectors, run 1968
RES = {}
A_, B_ = a_, b_                                             # amounts: a on the mirror pair sharing a place with J, b on the other, v on J
R_ = lambda q: sp.Rational(q.numerator, q.denominator) if isinstance(q, Fr) else sp.Rational(q)
f3 = lambda t: float('%.3g' % t)
fac = lambda x, y: max(abs(x / y), abs(y / x)) if x != 0 and y != 0 else float('inf')

say('Run 1995. Class C read leg by leg: every way an entry can read v(a) or v(b) alone from what is on file; relations for all amounts; then the measured masses (a guide).')
say('[P] = exact identity here; [digits] = a flag decided at random amounts in floats; [C] = comparison with measured values.')

# ------------------------------------------------------------------ frames and counts of single roots (label-free)
FRM = {r: tuple(Fr(x) for x in CF.frame(r)) for r in ROOTS}
OMG = {r: Fr(tick.counts(r)[1], 30) for r in ROOTS}
assert all(tuple(-x for x in FRM[r]) == FRM[neg(r)] for r in ROOTS)
def qT(l): return R_(sum(l[0]))
def qm2(l): return R_(sum(l[0]) ** 2 - sum(x * x for x in l[0]))
def qdr(l): return R_(sum(x * x for x in l[0])) / 30
def qom(l): return R_(l[1])
def qsin(l): return sp.sqrt(R_(l[1]))
def qcos(l): return sp.sqrt(1 - R_(l[1]))
def qtan(l):
    if l[1] == 1: raise ZeroDivisionError
    return sp.sqrt(R_(l[1]) / (1 - R_(l[1])))
def qform(l, k): return R_(sum(x * y for x, y in zip(l[0], k[0])) - sum(l[0]) * sum(k[0]))
SINGLE = [('T', qT), ('m2', qm2), ('drift', qdr), ('sin2m', qom), ('sinm', qsin), ('cosm', qcos), ('tanm', qtan)]
VARS = []                                                    # (name, f(L, R, ten, five))
for nmq, q in SINGLE:
    VARS.append((f'{nmq}(left)', lambda L, R, t, f, q=q: q(L)))
    VARS.append((f'{nmq}(right)', lambda L, R, t, f, q=q: q(R)))
    VARS.append((f'{nmq}(ten/row)', lambda L, R, t, f, q=q: q(t)))
    VARS.append((f'{nmq}(five/col)', lambda L, R, t, f, q=q: q(f)))
VARS += [('T_L*T_R', lambda L, R, t, f: qT(L) * qT(R)), ('T_L-T_R (the split)', lambda L, R, t, f: qT(L) - qT(R)),
         ('m2_L*m2_R', lambda L, R, t, f: qm2(L) * qm2(R)), ('m2_L-m2_R', lambda L, R, t, f: qm2(L) - qm2(R)),
         ('<v_L,v_R>', lambda L, R, t, f: qform(L, R)), ('drift_L*drift_R', lambda L, R, t, f: qdr(L) * qdr(R)),
         ('sin2m_L*sin2m_R', lambda L, R, t, f: qom(L) * qom(R)), ('sin2m_L-sin2m_R', lambda L, R, t, f: qom(L) - qom(R)),
         ('sinm_L*sinm_R', lambda L, R, t, f: qsin(L) * qsin(R)), ('tanm_L*tanm_R', lambda L, R, t, f: qtan(L) * qtan(R))]
say(f'\n=== 0. The enumeration: {len(VARS)} variants. Each multiplies the entry (a, b) of the table by ONE quantity on file, read on a single leg or on the two legs apart ===')
say('  single-leg quantities: own time T; m^2 = T^2 - sum f^2; the drift (sum f^2)/30 = (T^2 - m^2)/30 (CRY-1750); the modem\'s angle of the leg, sin^2 m = Q/30 (CRY-1750), as sin^2 m, sin m, cos m, tan m.')
say('  which leg: the left-handed one (L for the lepton, Q for the quarks), the right-handed one (e^c, d^c, u^c), the ten (the table\'s row) or the five-bar (the table\'s column; for the up type the column u^c).')
say('  two legs apart: T_L T_R, T_L - T_R (the split itself, since T_L + T_R = -T_h is fixed), m2_L m2_R, m2_L - m2_R, <v_L, v_R> (E12\'s form), drift_L drift_R, the angle\'s products and difference.')
say('  NOT enumerated: an added term (it needs a new amount); other functions of the same quantities (the leg values are printed, so any function can be read off); weights on the kept sectors instead of on roots.')
say('  variants:', [n for n, _ in VARS])

# ------------------------------------------------------------------ state sets by colour (tick's labels)
def qset(kind, charge, c, opp=False, single=True):
    if opp: rs = [neg(r) for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    else: rs = [r for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    return sorted(rs, key=lambda r: [IDX[p] for p in places(r)])
QUc = [qset('Q', Fr(2, 3), c) for c in COLS3]; UCc = [qset('ubar(u)', Fr(2, 3), c, opp=True) for c in COLS3]
QDc = [qset('Q', Fr(-1, 3), c) for c in COLS3]; DCc = [qset('dbar', Fr(-1, 3), c, opp=True) for c in COLS3]
assert QUc[0] == QU and UCc[0] == UC and QDc[0] == QD and DCc[0] == DC
assert all(len(s) == 5 for s in QUc + UCc + QDc) and all(len(s) == 10 for s in DCc)
GRP = defaultdict(list)
for r in ROOTS: GRP[(TL[r].kind, TL[r].charge, places(r))].append(r)
def leg_own(r): return (FRM[r], OMG[r])
def leg_mean(r):
    g = GRP[(TL[r].kind, TL[r].charge, places(r))]
    return (tuple(sum(FRM[x][i] for x in g) / len(g) for i in range(4)), sum(OMG[x] for x in g) / len(g))
for s in QUc[0] + UCc[0] + QDc[0] + DCc[0]: assert len(GRP[(TL[s].kind, TL[s].charge, places(s))]) == 3
for s in EC + LM: assert len(GRP[(TL[s].kind, TL[s].charge, places(s))]) == 1

# ------------------------------------------------------------------ 1. class C as it is
say('\n=== 1. Class C as it stands, entry by entry (tick\'s labels) ===')
say('  entry (a, b) of a table = eps(a, b) sgm(h) phi(h), h = -(a + b): the sign of the bracket [E_a, E_b] and the amount on the joining root; then the projection on the mirrors\' kept sectors.')
say('  It reads: the ROOT h (through phi) and the cocycle sign of the pair. It reads no frame at all (not v(h), not v(a), not v(b)).')
CONFIGS = [('frame pairs 14,23', ('1', '4'), ('2', '3'), ('1', 'X')), ('frame pairs 14,23', ('1', '4'), ('2', '3'), ('4', 'X')),
           ('frame pairs 14,23', ('1', '4'), ('2', '3'), ('2', 'X')), ('frame pairs 14,23', ('1', '4'), ('2', '3'), ('3', 'X')),
           ('run 1968 pairs 12,34', ('1', '2'), ('3', '4'), ('1', 'X'))]
def terms(rows, cols, Rk, Ck, phi):
    """list of (p, q, coefficient, row root, column root): the projected table is sum coefficient x weight."""
    out = []
    for p, (_, vv) in enumerate(Rk):
        for q, (_, uu) in enumerate(Ck):
            for x, cv in vv.items():
                for y, cu in uu.items():
                    if inner(x, y) == -1:
                        h = neg(add(x, y))
                        if h in phi: out.append((p, q, sp.expand(cv * cu * eps(x, y) * sgm(eps, h) * phi[h]), x, y))
    return out
def table(tm, nr, nc, W=None, kind='down', legf=leg_own):
    M = sp.zeros(nr, nc)
    for p, q, cf, x, y in tm:
        if W is None: w = 1
        else:
            t, f = legf(x), legf(y); L, Rr = (f, t) if kind == 'lepton' else (t, f)
            w = W(L, Rr, t, f)
        M[p, q] += cf * w
    return M.applyfunc(lambda e: sp.expand(sp.radsimp(e)))
def nummats(M):
    """M = a Ma + b Mb + v Mv as complex arrays."""
    out = []
    for s in (a_, b_, v_):
        out.append(np.array([[complex(sp.N(sp.expand(M[i, j]).coeff(s), 30)) for j in range(M.cols)] for i in range(M.rows)], dtype=complex))
    return out
def svs(mats, p): return np.sort(np.linalg.svd(p[0] * mats[0] + p[1] * mats[1] + p[2] * mats[2], compute_uv=False))
PTS = [(3.0, 5.0, 7.0), (0.37, 2.9, 11.3), (41.0, 0.6, 1.7)]
def xratios(M, B):
    """pattern kept?  and the factors entry / base entry."""
    keptp, xs = True, {}
    for i in range(M.rows):
        for j in range(M.cols):
            if B[i, j] == 0:
                if M[i, j] != 0: keptp = False
            else:
                xs[(i, j)] = sp.nsimplify(sp.radsimp(sp.simplify(M[i, j] / B[i, j])))
    return keptp, xs
CFG = []
for (nmc, P1, P2, Jp) in CONFIGS:
    n1, n2 = mirror(*P1), mirror(*P2); two = [(n1, 4), (n2, 4)]
    Pa, Pb = (P1, P2) if set(Jp) & set(P1) else (P2, P1)
    phiB = {LB0[Jp]: v_, LB0[Pa]: a_, LB0[Pb]: b_}; ph0 = conj_field(phiB, eps)
    d = {'name': f'{nmc}, J={"".join(Jp)}', 'Pa': Pa, 'Pb': Pb}
    ECk, LMk = keep(sector_basis(two, EC), KQ), keep(sector_basis(two, LM), KU)
    d['gn'] = [gname(v) for _, v in ECk]; d['fn'] = [gname(v) for _, v in LMk]
    d['lep'] = terms(EC, LM, ECk, LMk, ph0)
    d['down'], d['up'] = [], []
    for c in range(3):
        Qk, Dk = keep(sector_basis(two, QDc[c]), KQ), keep(sector_basis(two, DCc[c]), KU)
        assert [gname(v) for _, v in Qk] == d['gn'] and [gname(v) for _, v in Dk] == d['fn']
        d['down'].append(terms(QDc[c], DCc[c], Qk, Dk, ph0))
        Qk, Uk = keep(sector_basis(two, QUc[c]), KQ), keep(sector_basis(two, UCc[c]), KU)
        d['up'].append(terms(QUc[c], UCc[c], Qk, Uk, phiB))
    d['BL'] = table(d['lep'], 3, 4); d['BD'] = [table(t, 3, 4) for t in d['down']]; d['BU'] = [table(t, 3, 3) for t in d['up']]
    pl, pd_, pu = spec(d['BL']), [spec(x) for x in d['BD']], [spec(x) for x in d['BU']]
    formD = sp.factor((xx - a_ ** 2) * (xx - b_ ** 2) * (xx - (a_ ** 2 + b_ ** 2 + v_ ** 2 / 2)))
    formU = (xx - b_ ** 2) * (xx ** 2 - (a_ ** 2 + v_ ** 2) * xx + v_ ** 4 / 4)
    okD = all(sp.expand(p - formD) == 0 for p in pd_ + [pl]); okU = all(sp.expand(p - formU) == 0 for p in pu)
    say(f'  --- {d["name"]}: a on {"".join(Pa)}, b on {"".join(Pb)}, v on {"".join(Jp)}; generations {d["gn"]}; five-bars kept {d["fn"]}')
    say(f'      base [P]: lepton = down (three colours) = (x-a^2)(x-b^2)(x-(a^2+b^2+v^2/2)): {okD}; up (three colours) = (x-b^2)(x^2-(a^2+v^2)x+v^4/4): {okU}')
    say('      lepton table (rows e^c, columns L):', [[str(x) for x in d['BL'].row(i)] for i in range(3)])
    say('      down table, first colour (rows Q, columns d^c):', [[str(x) for x in d['BD'][0].row(i)] for i in range(3)])
    say('      up table, first colour (rows Q, columns u^c):', [[str(x) for x in d['BU'][0].row(i)] for i in range(3)])
    # which root pairs each entry reads
    rd = defaultdict(list)
    for p, q, cf, x, y in d['lep']: rd[(d['gn'][p], d['fn'][q])].append(f'{nm(x)}+{nm(y)}->h on {"".join(places(neg(add(x, y))))}')
    say('      lepton entries, the root pairs each reads (ten leg + five-bar leg -> the pair of the joining root):', {f'{k[0]} x {k[1]}': v for k, v in rd.items()})
    CFG.append(d)
say(f'  [{time.time() - T0:.0f} s]')

# closed form for a weighted class-C table when the zero pattern is kept [P]
x1, x2, x3, x4, x5 = sp.symbols('x1:6', positive=True)
Dg = sp.Matrix([[0, b_ * x1, v_ * x2 / sp.sqrt(2), 0], [0, 0, 0, a_ * x3], [b_ * x4, 0, a_ * x5, 0]])
pg = sp.expand((Dg * Dg.T).charpoly(xx).as_expr())
y_, z_, u_ = a_ ** 2, b_ ** 2, v_ ** 2 / 2
cf_ = sp.expand((xx - y_ * x3 ** 2) * (xx ** 2 - (z_ * (x1 ** 2 + x4 ** 2) + u_ * x2 ** 2 + y_ * x5 ** 2) * xx + z_ * (z_ * x1 ** 2 * x4 ** 2 + y_ * x1 ** 2 * x5 ** 2 + u_ * x2 ** 2 * x4 ** 2)))
say('\n  [P] a class-C down-type table with every entry multiplied by a number (zero pattern kept): D = [[0, b x1, v x2/sqrt2, 0], [0, 0, 0, a x3], [b x4, 0, a x5, 0]] (run 1968\'s order); with y = a^2, z = b^2, u = v^2/2:')
say('      m1^2 = y x3^2;   m2^2 + m3^2 = z (x1^2 + x4^2) + u x2^2 + y x5^2;   m2^2 m3^2 = z (z x1^2 x4^2 + y x1^2 x5^2 + u x2^2 x4^2):', sp.expand(pg - cf_) == 0)
Ug = sp.Matrix([[a_ * x1, 0, v_ * x2 / sp.sqrt(2)], [0, b_ * x3, 0], [v_ * x4 / sp.sqrt(2), 0, 0]])
pgu = sp.expand((Ug * Ug.T).charpoly(xx).as_expr())
cfu = sp.expand((xx - b_ ** 2 * x3 ** 2) * (xx ** 2 - (a_ ** 2 * x1 ** 2 + v_ ** 2 * (x2 ** 2 + x4 ** 2) / 2) * xx + v_ ** 4 * x2 ** 2 * x4 ** 2 / 4))
say('      up: U = [[a x1, 0, v x2/sqrt2], [0, b x3, 0], [v x4/sqrt2, 0, 0]]: m1^2 = b^2 x3^2; m2^2 + m3^2 = a^2 x1^2 + v^2 (x2^2 + x4^2)/2; m2 m3 = v^2 x2 x4/2:', sp.expand(pgu - cfu) == 0)
say('      So a variant is FIVE numbers per kind (down type) and FOUR (up type). Lepton = down holds for all amounts iff the five squares agree; the lepton is the down type times c iff all five ratios are c.')
say('      Relations for all amounts between a lepton and a down table with numbers x (lepton) and w (down): y = m1^2/w3^2 from the down mass that factors; z solves w4^4 z^2 - (w4^2 S + y w5^2 (w1^2 - w4^2)) z + P = 0 (S, P sum and product of the other two down mass^2);')
say('      u = (S - z (w1^2 + w4^2) - y w5^2)/w2^2; the lepton masses follow from the closed form with x. Three relations (six masses, three amounts), with y, z, u >= 0 as conditions.')

# ------------------------------------------------------------------ measured values
PD = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    j = json.load(open(os.path.join(PD, f + '.json')))
    for p in j['summaries']['properties']:
        if p['description'] == desc:
            v = p['pdg_values'][0]; sc = {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]
            return v['value'] * sc, v['error_positive'] * sc, f'sims/run1926/pdg/{f}.json, entry "{desc}" ({v["value_text"]} {v["unit"]})'
    raise KeyError((f, desc))
MEAS = {'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
        'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
        'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS')}
m = {k: v[0] for k, v in MEAS.items()}
DN = np.array([m['d'], m['s'], m['b']]); LP = np.array([m['e'], m['mu'], m['tau']]); UP = np.array([m['u'], m['c'], m['t']])
rng = np.random.default_rng(1995)
def solve_amounts(mats, target, nstart=36):
    """all (found) real amounts whose three masses are the target (sorted): least squares on the logs, many starts."""
    lt = np.log(target); sols = []
    def res(p):
        s = svs(mats, np.exp(p))
        if s[0] <= 0: return np.array([50.0, 50.0, 50.0])
        return np.log(s) - lt
    for k in range(nstart):
        p0 = rng.uniform(lt[0] - 5, lt[2] + 5, size=3)
        try: r = least_squares(res, p0, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=400)
        except Exception: continue
        if r.cost < 1e-18 and not any(np.allclose(r.x, s, atol=1e-5) for s in sols): sols.append(r.x)
    return [np.exp(s) for s in sols]
def judge(pred, meas, tol_across=2.0, tol_within=1.3):
    f = [pred[i] / meas[i] for i in range(3)]
    w1 = fac(pred[0] / pred[1], meas[0] / meas[1]); w2 = fac(pred[1] / pred[2], meas[1] / meas[2])
    worst = max(max(fac(pred[i], meas[i]) for i in range(3)), 0)
    ok = all(fac(pred[i], meas[i]) <= tol_across for i in range(3)) and w1 <= tol_within and w2 <= tol_within
    return ok, f, (w1, w2), worst
def test(matsA, targetA, matsB, measB):
    """amounts from kind A's measured masses; predicted masses of kind B; the best solution by the within-kind ratios then worst factor."""
    sols = solve_amounts(matsA, targetA)
    if not sols: return None
    best = None
    for s in sols:
        pred = svs(matsB, s)
        if pred[0] <= 0: j = (False, [0, pred[1] / measB[1], pred[2] / measB[2]], (float('inf'), fac(pred[1] / pred[2], measB[1] / measB[2])), float('inf'))
        else: j = judge(pred, measB)
        key = max(j[2])
        if best is None or key < best[0]: best = (key, j, s, len(sols))
    return best

# ------------------------------------------------------------------ 2 and 3. the variants on class C
say('\n=== 2. The variants on class C (tick\'s labels): what the tables become, for all amounts; 3. the test [C] ===')
say('  For each variant and placement: is the zero pattern kept; the squares of the five factors for the lepton and for the down quark (colour sum: the weight read on the MEAN frame of the three colours; the modem\'s angle on the mean share);')
say('  does a quark\'s mass depend on its colour when the weight is read colour by colour [digits]; lepton = down?; lepton = c x down?; a mass that is 0 for all amounts?;')
say('  test [C]: the three amounts from the measured d, s, b (colour-sum weights), then the predicted e, mu, tau; factors predicted/measured (lightest, middle, heaviest); PASS needs every factor within 2 and both ratios within the kind within 1.3 (fixed in predictions.md).')
say('  measured [C]:', {k: f'{v[0]:.6g} MeV' for k, v in MEAS.items()}, '; sources: sims/run1926/pdg (as run 1987).')
legtab = defaultdict(dict)
for knd, st in (('e^c', EC), ('L(-1)', LM), ('Q(-1/3)', QDc[0]), ('d^c', DCc[0]), ('Q(2/3)', QUc[0]), ('u^c', UCc[0])):
    for r in st:
        own = [leg_own(x) for x in GRP[(TL[r].kind, TL[r].charge, places(r))]]; mn = leg_mean(r)
        legtab[knd][''.join(places(r))] = {'T by colour': sorted(int(sum(l[0])) for l in own), 'T mean': str(sum(mn[0])), 'm2 by colour': sorted(int(qm2(l)) for l in own), 'm2 of mean frame': str(qm2(mn)),
                                           'Q by colour': sorted(int(30 * l[1]) for l in own), 'frame mean': [str(x) for x in mn[0]]}
say('  the legs (tick\'s labels; by place; quarks: the three colours, then the colour mean):')
for knd, dd in legtab.items():
    for pl, vals in dd.items(): say(f'      {knd} at {pl}: T {vals["T by colour"]} (mean {vals["T mean"]}); m^2 {vals["m2 by colour"]} (mean frame {vals["m2 of mean frame"]}); Q {vals["Q by colour"]}; mean frame {vals["frame mean"]}')
RES['legs_tick'] = legtab
SUMM = defaultdict(list)
for vn, W in VARS:
    say(f'\n  -- variant: entry x {vn}')
    for d in CFG:
        row = {'variant': vn, 'config': d['name']}
        try:
            ML = table(d['lep'], 3, 4, W, 'lepton'); MDm = table(d['down'][0], 3, 4, W, 'down', leg_mean); MDc = [table(d['down'][c], 3, 4, W, 'down') for c in range(3)]
            MUm = table(d['up'][0], 3, 3, W, 'up', leg_mean); MUc = [table(d['up'][c], 3, 3, W, 'up') for c in range(3)]
        except ZeroDivisionError:
            say(f'     {d["name"]}: undefined (a leg with Q = 30: tan m infinite)'); row['undefined'] = True; SUMM[vn].append(row); continue
        kl, xl = xratios(ML, d['BL']); kd, xd = xratios(MDm, d['BD'][0]); ku, xu = xratios(MUm, d['BU'][0])
        nl, nd, nu = nummats(ML), nummats(MDm), nummats(MUm); ndc = [nummats(M) for M in MDc]; nuc = [nummats(M) for M in MUc]
        sl = [svs(nl, p) for p in PTS]; sd = [svs(nd, p) for p in PTS]; su = [svs(nu, p) for p in PTS]
        coldep = any(not np.allclose(svs(ndc[0], p), svs(ndc[c], p), rtol=1e-9, atol=1e-12) for p in PTS for c in (1, 2))
        coldepu = any(not np.allclose(svs(nuc[0], p), svs(nuc[c], p), rtol=1e-9, atol=1e-12) for p in PTS for c in (1, 2))
        zl = all(s[0] < 1e-12 for s in sl); zd = all(s[0] < 1e-12 for s in sd); zu = all(s[0] < 1e-12 for s in su)
        eq = all(np.allclose(a, b, rtol=1e-9, atol=1e-12) for a, b in zip(sl, sd))
        rat = [a[i] / b[i] for a, b in zip(sl, sd) for i in range(3) if b[i] > 1e-12]
        prop = (not zd) and len(rat) > 0 and np.allclose(rat, rat[0], rtol=1e-9)
        sq = lambda xs: [str(sp.nsimplify(sp.simplify(sp.expand(x * sp.conjugate(x))))) for _, x in sorted(xs.items())]
        row.update({'pattern kept (lepton, down, up)': (kl, kd, ku), 'x^2 lepton': sq(xl), 'x^2 down (colour sum)': sq(xd), 'x^2 up (colour sum)': sq(xu), 'colour-dependent down masses': bool(coldep), 'colour-dependent up masses': bool(coldepu),
                    'lepton = down': bool(eq), 'lepton = c x down': (f3(rat[0]) if prop else False), 'zero mass for all amounts (lepton, down, up)': (bool(zl), bool(zd), bool(zu))})
        # the direction: lepton against down at the three points, mass by mass
        row['lepton/down at three amounts (lightest, middle, heaviest)'] = [[f3(a[i] / b[i]) if b[i] > 1e-12 else None for i in range(3)] for a, b in zip(sl, sd)]
        # the test
        if zd or zl:
            row['test'] = 'FAIL: a mass is 0 for all amounts (' + ('down' if zd else '') + (' lepton' if zl else '') + ')'
        else:
            t = test(nd, DN, nl, LP)
            if t is None: row['test'] = 'FAIL: no amounts give the measured d, s, b (36 starts)'
            else:
                key, (ok, f, w, worst), s, ns = t
                row['test'] = ('PASS' if ok else 'FAIL') + f': e, mu, tau predicted/measured = ({f3(f[0])}, {f3(f[1])}, {f3(f[2])}); ratios within the kind off by ({f3(w[0])}, {f3(w[1])}); best of {ns} solution(s); amounts (a, b, v) = ({f3(s[0])}, {f3(s[1])}, {f3(s[2])}) MeV'
                row['test pass'] = bool(ok)
        if not zu and not zd:
            t = test(nu, UP, nd, DN)
            if t is None: row['tied test'] = 'no amounts give the measured u, c, t'
            else:
                key, (ok, f, w, worst), s, ns = t
                row['tied test'] = ('PASS' if ok else 'FAIL') + f': d, s, b predicted/measured = ({f3(f[0])}, {f3(f[1])}, {f3(f[2])}); ratios off by ({f3(w[0])}, {f3(w[1])}); best of {ns}'
        else: row['tied test'] = 'a mass is 0 for all amounts'
        SUMM[vn].append(row)
        say(f'     {d["name"]}: pattern kept (lep, down, up) {row["pattern kept (lepton, down, up)"]}; x^2 lepton {row["x^2 lepton"]}; x^2 down {row["x^2 down (colour sum)"]}; x^2 up {row["x^2 up (colour sum)"]}')
        say(f'        colour by colour the down masses differ [digits]: {coldep} (up: {coldepu}); lepton = down: {eq}; lepton = c x down: {row["lepton = c x down"]}; zero mass (lep, down, up): {row["zero mass for all amounts (lepton, down, up)"]}; lepton/down at three amounts: {row["lepton/down at three amounts (lightest, middle, heaviest)"]}')
        say(f'        test [C] down -> lepton: {row["test"]}')
        say(f'        test [C] tied, up -> down: {row["tied test"]}')
    say(f'  [{time.time() - T0:.0f} s]')
RES['class_C'] = {k: v for k, v in SUMM.items()}

# ------------------------------------------------------------------ 4. older labels
say('\n=== 4. Older labels (physics.labels.old_label, raw copies 1 to 4): the same variants on the table of the four copies ===')
OLr = {r: labels.old_label(r) for r in ROOTS}
Lo = {'e': [], 'd': []}; Ro = {'e': [], 'd': []}
for r in ROOTS:
    l = OLr[r]
    if l.generation is None or l.generation < 0: continue
    if l.kind in Lo: Lo[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Ro: Ro[l.kind[:-2]].append(r)
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0, 0)
Eo = sorted(Lo['e'], key=lambda r: OLr[r].generation); ECo = sorted(Ro['e'], key=lambda r: OLr[r].generation)
dcols = sorted({colw(OLr[r]) for r in Lo['d']})
Do = [sorted([r for r in Lo['d'] if colw(OLr[r]) == c], key=lambda r: OLr[r].generation) for c in dcols]
def partner(dl):
    out = []
    for g in (1, 2, 3, 4):
        cand = [b for b in Ro['d'] if OLr[b].generation == g and any(neg(add(a, b)) in INDEX for a in dl)]
        assert len(cand) == 1, (g, len(cand)); out.append(cand[0])
    return out
DCo = [partner(dl) for dl in Do]
GRo = defaultdict(list)
for r in ROOTS: GRo[(OLr[r].kind, OLr[r].generation)].append(r)
def leg_mean_old(r):
    g = GRo[(OLr[r].kind, OLr[r].generation)]
    return (tuple(sum(FRM[x][i] for x in g) / len(g) for i in range(4)), sum(OMG[x] for x in g) / len(g))
HJ = sorted({neg(add(a, b)) for a in Eo for b in ECo if neg(add(a, b)) in INDEX})
HS = {h: sp.Symbol('h%d' % i, real=True) for i, h in enumerate(HJ)}
say(f'  states: e, e^c on copies 1..4; d, d^c by colour {dcols}; joining roots of the lepton term: {len(HJ)}; the same roots join the down term:', all(neg(add(a, b)) in HS for dl, dr in zip(Do, DCo) for a in dl for b in dr if inner(a, b) == -1))
for knd, st in (('e', Eo), ('e^c', ECo), ('d', Do[0]), ('d^c', DCo[0])):
    say(f'      {knd}: by copy: T by colour {[sorted(int(sum(FRM[x])) for x in GRo[(OLr[r].kind, OLr[r].generation)]) for r in st]}; T of the colour mean {[str(sum(leg_mean_old(r)[0])) for r in st]}; m^2 by colour {[sorted(int(qm2(leg_own(x))) for x in GRo[(OLr[r].kind, OLr[r].generation)]) for r in st]}; m^2 of the mean frame {[str(qm2(leg_mean_old(r))) for r in st]}; Q by colour {[sorted(int(30 * OMG[x]) for x in GRo[(OLr[r].kind, OLr[r].generation)]) for r in st]}')
say('      m^2 of the joining root by pair of copies:', {f'{OLr[a].generation}{OLr[b].generation}': int(qm2(leg_own(neg(add(a, b))))) for a in Eo for b in ECo if inner(a, b) == -1})
def otable(rows, cols, W=None, kind='down', legf=leg_own):
    M = sp.zeros(4, 4)
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if inner(a, b) == -1:
                h = neg(add(a, b))
                if h in HS:
                    if W is None: w = 1
                    else:
                        L, Rr = legf(a), legf(b); w = W(L, Rr, L, Rr)
                    M[i, j] = eps(a, b) * sgm(eps, h) * HS[h] * w
    return M
BLo = otable(Eo, ECo); BDo = [otable(Do[c], DCo[c]) for c in range(3)]
say('  base table, lepton (rows e copies 1..4, columns e^c):', [[str(x) for x in BLo.row(i)] for i in range(4)])
say('  base table, down, first colour:', [[str(x) for x in BDo[0].row(i)] for i in range(4)])
cpl = sp.expand((BLo * BLo.T).charpoly(xx).as_expr()); cpd = [sp.expand((B * B.T).charpoly(xx).as_expr()) for B in BDo]
say('  [P] base: the lepton and the down mass^2 polynomials agree for all six amounts (each colour):', [sp.expand(cpl - c) == 0 for c in cpd], '; number of masses 4, amounts 6')
hs = list(HS.values())
def onum(M):
    return [np.array([[complex(sp.N(sp.expand(M[i, j]).coeff(s), 30)) for j in range(4)] for i in range(4)], dtype=complex) for s in hs]
OPTS = [rng.uniform(0.2, 9, size=6) for _ in range(3)]
osv = lambda mats, p: np.sort(np.linalg.svd(sum(p[k] * mats[k] for k in range(6)), compute_uv=False))
say('  variants in the older labels: the lepton is read (left = e = row, right = e^c = column); the ten/five roles are not defined here, so 28 - 14 single-leg and the 10 two-leg variants.')
OSUM = {}
for vn, W in VARS:
    if '(ten' in vn or '(five' in vn: continue
    try:
        ML = otable(Eo, ECo, W); MDm = otable(Do[0], DCo[0], W, legf=leg_mean_old); MDc = [otable(Do[c], DCo[c], W) for c in range(3)]
    except ZeroDivisionError:
        say(f'  -- {vn}: undefined'); continue
    wl = sorted({str(sp.nsimplify(ML[i, j] / BLo[i, j])) for i in range(4) for j in range(4) if BLo[i, j] != 0})
    wd = sorted({str(sp.nsimplify(MDm[i, j] / BDo[0][i, j])) for i in range(4) for j in range(4) if BDo[0][i, j] != 0})
    wdc = [sorted({str(sp.nsimplify(MDc[c][i, j] / BDo[c][i, j])) for i in range(4) for j in range(4) if BDo[c][i, j] != 0}) for c in range(3)]
    nl, nd = onum(ML), onum(MDm); ndc = [onum(M) for M in MDc]
    sl = [osv(nl, p) for p in OPTS]; sd = [osv(nd, p) for p in OPTS]
    zd = all(s[-1] < 1e-12 for s in sd); zl = all(s[-1] < 1e-12 for s in sl)
    rat = [a[i] / b[i] for a, b in zip(sl, sd) for i in range(4) if b[i] > 1e-12]
    prop = (not zd) and np.allclose(rat, rat[0], rtol=1e-9)
    coldep = any(not np.allclose(osv(ndc[0], p), osv(ndc[c], p), rtol=1e-9, atol=1e-12) for p in OPTS for c in (1, 2))
    scal = len(wl) == 1 and len(wd) == 1
    cexact = str(sp.nsimplify(sp.Abs(sp.sympify(wl[0]) / sp.sympify(wd[0])))) if scal and sp.sympify(wd[0]) != 0 else None
    OSUM[vn] = {'weights lepton': wl, 'weights down (colour sum)': wd, 'weights down by colour': wdc, 'one number per kind': scal, 'lepton = c x down': (cexact if scal else (f3(rat[0]) if prop else False)),
                'colour-dependent down masses': bool(coldep), 'down all zero': bool(zd), 'lepton all zero': bool(zl),
                'lepton/down at three amounts': [[f3(a[i] / b[i]) if b[i] > 1e-12 else None for i in range(4)] for a, b in zip(sl, sd)]}
    say(f'  -- {vn}: weights lepton {wl}; down colour sum {wd}; down by colour {wdc}; one number per kind: {scal}; lepton = c x down: {OSUM[vn]["lepton = c x down"]}; colour by colour the down masses differ [digits]: {coldep}' + ('' if scal or prop else f'; lepton/down, four masses at three random amounts: {OSUM[vn]["lepton/down at three amounts"]}'))
RES['older'] = OSUM
r1 = m['d'] / m['s'] / (m['e'] / m['mu']); r2 = m['s'] / m['b'] / (m['mu'] / m['tau'])
say(f'  test [C] for every variant with lepton = c x down: the ratios within a kind are equal for the two kinds; measured (d/s)/(e/mu) = {r1:.3g}, (s/b)/(mu/tau) = {r2:.3g} (tolerance 1.3): FAIL, as CRY-1751.')
say(f'      one common factor would need m_e/m_d = m_mu/m_s = m_tau/m_b; measured {m["e"] / m["d"]:.3g}, {m["mu"] / m["s"]:.3g}, {m["tau"] / m["b"]:.3g}.')
# the non-scalar variants in the older labels: any three copies, three amounts
say('  the variants that are NOT one number per kind, on any three of the four copies (3 amounts on the 3 pairs; colour-sum weights): amounts from d, s, b, predicted e, mu, tau [C]:')
for vn, W in VARS:
    if vn not in OSUM or OSUM[vn]['one number per kind'] or OSUM[vn]['down all zero']: continue
    outs = []
    for tr in itertools.combinations(range(4), 3):
        ML = otable(Eo, ECo, W).extract(list(tr), list(tr)); MD = otable(Do[0], DCo[0], W, legf=leg_mean_old).extract(list(tr), list(tr))
        hh = sorted({s for e in ML for s in e.free_symbols}, key=str)
        if len(hh) != 3: outs.append((tr, 'not three amounts')); continue
        mk = lambda M: [np.array([[complex(sp.N(sp.expand(M[i, j]).coeff(s), 30)) for j in range(3)] for i in range(3)], dtype=complex) for s in hh]
        nl, nd = mk(ML), mk(MD)
        if all(svs(nd, p)[0] < 1e-12 for p in PTS): outs.append((tr, 'a down mass is 0 for all amounts')); continue
        t = test(nd, DN, nl, LP)
        if t is None: outs.append((tr, 'no amounts give d, s, b')); continue
        key, (ok, f, w, worst), s, ns = t
        outs.append((tuple(i + 1 for i in tr), ('PASS' if ok else 'FAIL') + f' e, mu, tau pred/meas ({f3(f[0])}, {f3(f[1])}, {f3(f[2])}); within-kind ratios off ({f3(w[0])}, {f3(w[1])})'))
    OSUM[vn]['three-copy tests'] = outs
    say(f'     {vn}: {outs}')
say(f'  [{time.time() - T0:.0f} s]')

# ------------------------------------------------------------------ summary
say('\n=== Summary by variant (class C, tick\'s labels; five placements) ===')
say('  variant | lepton = down in n of 5 | lepton = c x down in n of 5 (c) | zero pattern kept in n of 5 | a zero mass in n of 5 | colour-dependent quark masses in n of 5 | test down -> lepton passes in n of 5 | tied up -> down passes')
for vn, rows in SUMM.items():
    ok = [r for r in rows if not r.get('undefined')]
    if not ok: say(f'  {vn} | undefined (tan m infinite on a leg)'); continue
    cs = sorted({str(r['lepton = c x down']) for r in ok if r['lepton = c x down'] is not False})
    say(f'  {vn} | {sum(r["lepton = down"] for r in ok)} | {sum(1 for r in ok if r["lepton = c x down"] is not False)} {cs} | {sum(all(r["pattern kept (lepton, down, up)"]) for r in ok)} | {sum(any(r["zero mass for all amounts (lepton, down, up)"]) for r in ok)} | {sum(r["colour-dependent down masses"] for r in ok)} | {sum(1 for r in ok if r.get("test pass"))} of {len(ok)} | {sum(1 for r in ok if str(r.get("tied test", "")).startswith("PASS"))}')
say(f'  [{time.time() - T0:.0f} s]')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
