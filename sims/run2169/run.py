"""run2169: what the tick, the frame at E12 and the modem see in a cluster of nucleon roots.
Day of a root g_t(a) = <W^t a, theta>, t = 0..29 (physics.tick.bits); day of a cluster G_t = sum over members.
Exact: integers and Fractions (Q(sqrt5) as pairs r + s sqrt5).  Digits only for mu^2 (lambda_12), square roots,
atanh and the measured guide.  Both orders of the reflections: core's STANDARD_ORDER and LITERAL_ORDER.
Run: PYTHONPATH=. .venv/bin/python sims/run2169/run.py > sims/run2169/out.txt
"""
import sys, os, json, itertools, collections, csv, math
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np, mpmath as mp
from physics import e8, tick, frame as Fm, spacetime as ST
mp.mp.dps = 40
C = collections.Counter
RES = {}; FAILS = []
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)
def fs(x):
    if isinstance(x, Fr): return str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'
    if isinstance(x, float): return f'{x:.5g}'
    return str(x)

R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = (R @ CA @ R.T); GL = G.tolist()
ROOTS = [tuple(int(x) for x in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
NEG = [idx(-R[i]) for i in range(240)]
THETA = np.array(e8.THETA, dtype=np.int64)

# measured guide (run 2162's loader)
CSV = os.path.join(ROOT, 'registry', 'data', 'iaea_ground_states.csv'); B = {}
for r in csv.DictReader(open(CSV)):
    try: Z, Nn = int(r['z']), int(r['n'])
    except ValueError: continue
    if Z + Nn < 2 or Z < 1 or Nn < 1 or not r['binding'].strip() or r['me_systematics'].strip() == 'Y': continue
    B[(Z, Nn)] = float(r['binding']) / 1000 * (Z + Nn)
MEAS = {'d': B[(1, 1)], 't': B[(1, 2)], 'He-3': B[(2, 1)], 'He-4': B[(2, 2)], 'He-5': B[(2, 3)], 'Be-8': B[(4, 4)]}
MR = {k: MEAS[k] / MEAS['d'] for k in MEAS}

# ---------------------------------------------------------------- Q(sqrt5) helpers and the carriers
C5 = {0: (Fr(1), Fr(0)), 1: (Fr(-1, 4), Fr(1, 4)), 2: (Fr(-1, 4), Fr(-1, 4)), 3: (Fr(-1, 4), Fr(-1, 4)), 4: (Fr(-1, 4), Fr(1, 4))}  # cos(2 pi j/5)
def pcorr(g, h):            # periodic cross-correlation, lags 0..29
    return [sum(g[t] * h[(t + l) % 30] for t in range(30)) for l in range(30)]
def carriers(Cl):           # from the periodic autocorrelation C(l): powers P0, P2, P3, P5 (sum = C(0)), and the two lines of period 5 in Q(sqrt5)
    P0 = Fr(sum(Cl), 30)
    P2 = Fr(sum(Cl[l] * (-1) ** l for l in range(30)), 30)
    P3 = Fr(2, 30) * sum(Cl[l] * (Fr(1) if l % 3 == 0 else Fr(-1, 2)) for l in range(30))
    P5a = tuple(Fr(2, 30) * sum(Cl[l] * C5[l % 5][i] for l in range(30)) for i in (0, 1))            # period 5 (k = 6, 24)
    P5b = tuple(Fr(2, 30) * sum(Cl[l] * C5[(2 * l) % 5][i] for l in range(30)) for i in (0, 1))      # period 5/2 (k = 12, 18)
    rest = Cl[0] - P0 - P2 - P3 - P5a[0] - P5b[0]
    assert rest == 0 and P5a[1] + P5b[1] == 0, (rest, P5a, P5b)          # no other harmonic (CRY-1649)
    return {'P0': P0, 'P2': P2, 'P3': P3, 'P5': P5a[0] + P5b[0], 'P5a': P5a, 'P5b': P5b}

# ---------------------------------------------------------------- lambda_12 and the two light-cone vectors (digits)
def storey12(order):
    n = 12; Cn = np.array(ST.cartan(n), dtype=object)
    def refl(i):
        M = np.array([[Fr(int(a == b)) for b in range(n)] for a in range(n)], dtype=object)
        for j in range(n): M[i - 1, j] -= Fr(int(Cn[i - 1, j]))
        return M
    M = np.array([[Fr(int(a == b)) for b in range(n)] for a in range(n)], dtype=object)
    for i in list(order) + [10, 11, 12]:
        M = refl(9 if i == 0 else i).dot(M)
    Mm = mp.matrix([[mp.mpf(int(x.numerator)) / int(x.denominator) for x in row] for row in M.tolist()])
    Cm = mp.matrix([[mp.mpf(int(x)) for x in row] for row in Cn.tolist()])
    E, V = mp.eig(Mm)
    k = max(range(n), key=lambda i: abs(E[i])); k2 = min(range(n), key=lambda i: abs(E[i]))
    lam = mp.re(E[k]); up = mp.matrix([mp.re(V[i, k]) for i in range(n)]); um = mp.matrix([mp.re(V[i, k2]) for i in range(n)])
    def form(x, y): return (x.T * Cm * y)[0]
    return lam, up, um, form
def embed(v):
    return mp.matrix([mp.mpf(int(v[i])) if i < 8 else mp.mpf(0) for i in range(12)])

# ---------------------------------------------------------------- one order of the reflections
def setup(order, name):
    S = {'name': name, 'order': order}
    WT = np.array(tick.tick_matrix(order), dtype=np.int64)
    W = np.array([idx(WT @ R[i]) for i in range(240)])
    F = np.array([tick.day_sum(ROOTS[i], order) for i in range(240)])
    BITS = np.array([tick.bits(ROOTS[i], order) for i in range(240)], dtype=np.int64)
    assert (BITS.sum(axis=1) == F).all()
    def orbit(r):
        o = [int(r)]
        while W[o[-1]] != r: o.append(int(W[o[-1]]))
        return o
    cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
    H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5), (len(cyc5))
    f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1] and F[r] == -3]
    # the changer: the root the tick reverses; kind by <a, c>
    rev = [r for r in range(240) if W[r] == NEG[r]]
    S['rev'] = rev
    slot = {r: frozenset(H5.index(h) for h in H5 if G[r, h] == 0) for r in f3}
    S['f3'] = len(f3)
    def EO(r):          # run 2164's rule (sums over ticks 1, 3, .. and 2, 4, ..): (-9, 6) proton, (6, -9) neutron
        e = int(sum(BITS[r][(t + 1) % 30] for t in range(0, 30, 2))); o = int(sum(BITS[r][(t + 1) % 30] for t in range(1, 30, 2)))
        return (e, o)
    S['EO'] = dict(C(EO(r) for r in f3))
    P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
    assert len(P) == 10 and len(N) == 10, S['EO']
    cset = {idx(R[p] - R[n]) for p in P for n in N if slot[p] == slot[n]}
    assert len(cset) == 1; CH = next(iter(cset)); assert CH in rev
    MOV = sorted({idx(R[a] - R[b]) for a in H5 for b in H5 if a != b})
    FOURS = []
    for k, h in enumerate(H5):
        for pp in itertools.combinations(P, 2):
            for nn in itertools.combinations(N, 2):
                Sx = pp + nn
                if all(G[a, b] == 0 for a, b in itertools.combinations(Sx, 2)) and (R[list(Sx)].sum(axis=0) == 2 * R[h]).all():
                    FOURS.append((k, Sx))
    assert len(FOURS) == 30
    FR4 = {r: tuple(int(x) for x in Fm.frame(ROOTS[r], order)) for r in range(240)}
    lam, up, um, form = storey12(order)
    den = form(up, um)
    KP = [form(embed(R[r]), um) / den for r in range(240)]; KM = [form(embed(R[r]), up) / den for r in range(240)]
    # the bits formula of CRY-1760: k+(a) proportional to sum_{t=1..30} lambda^(30-t) g_t(a)  (g_30 = g_0)
    pol = [sum(lam ** (30 - t) * int(BITS[r][t % 30]) for t in range(1, 31)) for r in range(240)]
    r0 = max(range(240), key=lambda r: abs(pol[r])); kap = KP[r0] / pol[r0]
    dev = max(abs(KP[r] - kap * pol[r]) for r in range(240))
    polm = [sum(lam ** (-(30 - t)) * int(BITS[r][t % 30]) for t in range(1, 31)) for r in range(240)]
    kapm = KM[r0] / polm[r0]; devm = max(abs(KM[r] - kapm * polm[r]) for r in range(240))
    S.update(W=W, F=F, BITS=BITS, H5=H5, P=P, N=N, slot=slot, CH=CH, MOV=MOV, FOURS=FOURS, FR4=FR4, lam=lam, KP=KP, KM=KM, den=den,
             KIND={**{r: 'p' for r in P}, **{r: 'n' for r in N}}, bitdev=(dev, devm), orbit=orbit)
    return S

# ---------------------------------------------------------------- quantities of a set of roots
def single(S, r):
    g = [int(x) for x in S['BITS'][r]]; Cl = pcorr(g, g); car = carriers(Cl)
    fr = S['FR4'][r]; T = sum(fr); m2 = T * T - sum(x * x for x in fr)
    mu2 = float(2 * S['KP'][r] * S['KM'][r] * S['den'])
    return dict(g=g, f=sum(g), ss=Cl[0], E=g.count(0), ab=sum(abs(x) for x in g), Cl=Cl, car=car, fr=fr, T=T, m2=m2, mu2=mu2)
def quant(S, mem):
    one = S['ONE']; A = len(mem)
    Gt = [sum(one[a]['g'][t] for a in mem) for t in range(30)]
    Cl = pcorr(Gt, Gt); car = carriers(Cl)
    q = collections.OrderedDict()
    q['A'] = A; q['G'] = tuple(Gt); q['f'] = sum(Gt)
    q['SS'] = Cl[0]
    q['X'] = Cl[0] - sum(one[a]['ss'] for a in mem)                                   # overlap of days, sum_{a != b} sum_t g(a) g(b)
    for k in ('P0', 'P2', 'P3', 'P5'):
        q[k] = car[k]; q['X' + k[1:]] = car[k] - sum(one[a]['car'][k] for a in mem)
    q['P5a'] = car['P5a']; q['P5b'] = car['P5b']
    q['C'] = tuple(Cl[:16]); q['XC'] = tuple(Cl[l] - sum(one[a]['Cl'][l] for a in mem) for l in range(16))
    E = Gt.count(0); Q = 30 - E; ab = sum(abs(x) for x in Gt)
    q['E'] = E; q['Q'] = Q; q['absum'] = ab; q['maxabs'] = max(abs(x) for x in Gt)
    q['K'] = sum(one[a]['ab'] for a in mem) - ab                                      # bits cancelled inside the cluster
    q['dE'] = E - Fr(sum(one[a]['E'] for a in mem), A)                                # empty ticks gained over the members' mean
    # the modem, shares from empty ticks (the papers' u = (Q - E)/B)
    u = Fr(Q - E, 30); q['u'] = u; q['N'] = Fr(E, Q) if Q else None; q['psi2'] = Fr(2 * Q, 30) ** 2
    q['phi'] = math.atanh(float(u)) if abs(u) < 1 else None
    um = [Fr(30 - 2 * one[a]['E'], 30) for a in mem]
    q['phi_members'] = sum(math.atanh(float(x)) for x in um)
    q['Dphi_mean'] = (q['phi'] - q['phi_members'] / A) if q['phi'] is not None else None        # rapidity of the cluster minus mean rapidity of members
    q['Dphi_sum'] = (q['phi'] - q['phi_members']) if q['phi'] is not None else None             # ... minus the SUM of the members' (additive in phi)
    q['lnN_ratio'] = (-2 * q['Dphi_mean']) if q['phi'] is not None else None                    # ln( N(S) / geometric mean of N(a) )
    # shares by magnitude: omega_b = sum |G_t| / (30 A)
    ob = Fr(ab, 30 * A); q['omega_b'] = ob; ub = 2 * ob - 1; q['u_b'] = ub
    q['phi_b'] = math.atanh(float(ub)) if abs(ub) < 1 else None
    q['Dphi_b'] = (q['phi_b'] - q['phi_members'] / A) if q['phi_b'] is not None else None
    # the frame at E12: frames added link by link (the by-hand rule of CRY-1738)
    fr = tuple(sum(one[a]['fr'][i] for a in mem) for i in range(4)); T = sum(fr); s2 = sum((Fr(x) - Fr(T, 4)) ** 2 for x in fr)
    m2 = T * T - sum(x * x for x in fr); assert m2 == Fr(3, 4) * T * T - s2
    q['frame'] = fr; q['T'] = T; q['s2'] = s2; q['m2'] = m2
    q['m2def'] = m2 - sum(one[a]['m2'] for a in mem)
    q['m'] = math.sqrt(m2) if m2 >= 0 else None
    q['mdef'] = (math.sqrt(m2) - sum(math.sqrt(one[a]['m2']) for a in mem)) if m2 >= 0 and all(one[a]['m2'] >= 0 for a in mem) else None
    kp = sum(S['KP'][a] for a in mem); km = sum(S['KM'][a] for a in mem)
    q['mu2'] = float(2 * kp * km * S['den']); q['mu2def'] = q['mu2'] - sum(one[a]['mu2'] for a in mem)
    q['y'] = float(mp.log(abs(kp / km)) / (2 * mp.log(S['lam']))) if km != 0 and kp != 0 else None    # position along the turn, in turns
    q['A_l'] = tuple(sum(Gt[t] * Gt[t + l] for t in range(30 - l)) for l in range(30))                # aperiodic autocorrelation, cut at t = 0
    return q
SCALARS = ['SS', 'X', 'P0', 'P2', 'P3', 'P5', 'X0', 'X2', 'X3', 'X5', 'E', 'Q', 'absum', 'K', 'dE', 'u', 'N', 'psi2', 'phi', 'Dphi_mean', 'Dphi_sum',
           'lnN_ratio', 'omega_b', 'phi_b', 'Dphi_b', 'T', 's2', 'm2', 'm2def', 'm', 'mdef', 'mu2', 'mu2def', 'y']
def rnd(x): return round(x, 9) if isinstance(x, float) else x
def gram_key(mem, kinds):
    best = None
    for perm in itertools.permutations(range(len(mem))):
        if any(kinds[perm[i]] != kinds[i] for i in range(len(mem))): continue
        key = tuple(GL[mem[perm[i]]][mem[perm[j]]] for i in range(len(mem)) for j in range(i + 1, len(mem)))
        if best is None or key < best: best = key
    return best
def classes(sets, kinds):
    cls = collections.OrderedDict()
    for mem in sets: cls.setdefault(gram_key(mem, kinds), []).append(mem)
    return cls

def run(order, name):
    say('\n' + '#' * 118 + f'\n# ORDER: {name} {order}\n' + '#' * 118)
    S = setup(order, name)
    H5, P, N, CH, MOV, FOURS, slot, KIND = S['H5'], S['P'], S['N'], S['CH'], S['MOV'], S['FOURS'], S['slot'], S['KIND']; F_ = S['F']
    S['ONE'] = {r: single(S, r) for r in range(240)}; one = S['ONE']
    OUT = {}
    check(f'[{name}] 0 five places (one ring of five of W, day sum -6), {S["f3"]} roots with day sum -3 and products 0,0,1,1,1 on the places, 10 proton + 10 neutron roots by run 2164\'s rule, one changer p - n = c (reversed by W; W reverses {len(S["rev"])} roots), 20 movers, 30 closed fours',
          len(P) == 10 and len(N) == 10 and len(MOV) == 20, S['EO'])
    check(f'[{name}] 0 the bits formula of CRY-1760 at E12 for THIS order (digits): k+(a) = kappa sum_(t=1..30) lambda^(30-t) g_t(a) and k-(a) its conjugate, all 240 roots',
          S['bitdev'][0] < mp.mpf(10) ** -25 and S['bitdev'][1] < mp.mpf(10) ** -25, f'lambda_12 = {mp.nstr(S["lam"], 15)}, max deviation {mp.nstr(S["bitdev"][0], 3)}, {mp.nstr(S["bitdev"][1], 3)}')

    # ------------------------------------------------------------ 1. days of single roots
    say(f'\n== 1 [{name}]. days of bits of single roots, g_t = <W^t a, theta>, t = 0..29')
    def row(r):
        o = one[r]; c = o['car']
        return (o['f'], o['ss'], o['E'], fs(c['P0']), fs(c['P2']), fs(c['P3']), fs(c['P5']), f"{fs(c['P5a'][0])}{'+' if c['P5a'][1] >= 0 else ''}{fs(c['P5a'][1])}r5", o['fr'], o['T'], o['m2'], round(o['mu2'], 6))
    groups = [('place', H5), ('proton root', P), ('neutron root', N), ('changer c', [CH]), ('-c', [NEG[CH]]), ('mover', MOV)]
    say('   columns: sum f, sum of squares, empty ticks E, power steady P0 = f^2/30, period 2, period 3, period 5 (P5 = both lines; then the line k = 6 as r + s sqrt5), frame at E12 (four day sums), T, m^2 = T^2 - sum f_i^2, mu^2 (digits)')
    TAB1 = {}
    for nm_, rs in groups:
        cnt = C(row(r) for r in rs)
        TAB1[nm_] = [(list(map(str, k)), v) for k, v in cnt.items()]
        say(f'   {nm_} ({len(rs)}): {len(cnt)} distinct rows')
        for k, v in sorted(cnt.items(), key=lambda kv: str(kv[0])):
            say(f'      x{v}: f {k[0]}, ss {k[1]}, E {k[2]}, P0 {k[3]}, P2 {k[4]}, P3 {k[5]}, P5 {k[6]} (line 1: {k[7]}), frame {k[8]}, T {k[9]}, m^2 {k[10]}, mu^2 {k[11]}')
        cs = C((o['f'], o['ss'], o['E'], o['car']['P0'], o['car']['P2'], o['car']['P3'], o['car']['P5']) for o in (one[r] for r in rs))
        say(f'      without frame and mu^2: {len(cs)} distinct: ' + '; '.join(f'x{v}: f {k[0]}, ss {k[1]}, E {k[2]}, P0 {fs(k[3])}, P2 {fs(k[4])}, P3 {fs(k[5])}, P5 {fs(k[6])}' for k, v in cs.items()))
    OUT['1 single'] = TAB1
    say('   the days themselves (one of each):')
    for nm_, r in (('place h_0', H5[0]), ('place h_1', H5[1]), ('proton root', P[0]), ('neutron root, same slot', next(n for n in N if slot[n] == slot[P[0]])), ('changer', CH), ('mover', MOV[0])):
        say(f'      {nm_:24s} ' + ' '.join(f'{x:+d}' if x else ' 0' for x in one[r]['g']))
    allrows = C((o['f'], o['ss'], o['E']) for o in one.values())
    say('   all 240 roots {(f, sum of squares, empty ticks): roots}: ' + str(dict(sorted(allrows.items()))))
    check(f'[{name}] 1 a place has one bit -1 every fifth tick (f -6, ss 6, 24 empty), steady + period 5 only; the five places have their bits on five disjoint sets of ticks',
          all(one[h]['ss'] == 6 and one[h]['E'] == 24 and one[h]['car']['P2'] == 0 and one[h]['car']['P3'] == 0 for h in H5) and
          all(sum(abs(one[a]['g'][t] * one[b]['g'][t]) for t in range(30)) == 0 for a, b in itertools.combinations(H5, 2)))
    check(f'[{name}] 1 the changer\'s day is +-(-1)^t (period 2 only, ss 30); movers: period 5 only, f 0',
          one[CH]['car']['P2'] == 30 and one[CH]['ss'] == 30 and all(one[m]['car']['P5'] == one[m]['ss'] and one[m]['f'] == 0 for m in MOV), [one[CH]['g'][:4], sorted(C(one[m]['ss'] for m in MOV).items())])
    check(f'[{name}] 1 nucleon roots: f -3, no period-3 part; one sum of squares for all 20',
          all(one[r]['f'] == -3 and one[r]['car']['P3'] == 0 for r in P + N) and len({one[r]['ss'] for r in P + N}) == 1, sorted(C(one[r]['ss'] for r in P + N).items()))
    check(f'[{name}] 1 p and n of one slot differ by the changer\'s day: g(p) - g(n) = g(c)', all(all(one[p]['g'][t] - one[n]['g'][t] == one[CH]['g'][t] for t in range(30)) for p in P for n in N if slot[p] == slot[n]))

    # overlaps of days between pairs
    say(f'\n== 1b [{name}]. overlap of two days, B(a,b) = sum_t g_t(a) g_t(b), and with a lag B_l(a,b) = sum_t g_t(a) g_(t+l)(b)')
    def ov(a, b): return int(sum(one[a]['g'][t] * one[b]['g'][t] for t in range(30)))
    T1b = C()
    for a, b in itertools.combinations(sorted(P + N), 2):
        T1b[(''.join(sorted(KIND[a] + KIND[b])), int(G[a, b]), len(slot[a] & slot[b]), ov(a, b))] += 1
    say('   two nucleon roots {(kinds, product <a,b>, places the slots share, overlap B): pairs}:')
    for k, v in sorted(T1b.items()): say(f'      {k}: {v}')
    OUT['1b pair overlaps'] = {str(k): v for k, v in T1b.items()}
    T1c = C((KIND[r], int(G[r, h]), ov(r, h)) for r in P + N for h in H5)
    say('   nucleon root with a place {(kind, product, overlap B): pairs}: ' + str(dict(sorted(T1c.items()))))
    say('   place with place: B(h,h) = %d, B(h,h\') = %s' % (ov(H5[0], H5[0]), sorted({ov(a, b) for a, b in itertools.combinations(H5, 2)})))
    say('   nucleon root with the changer {(kind, product, B)}: ' + str(dict(sorted(C((KIND[r], int(G[r, CH]), ov(r, CH)) for r in P + N).items()))))
    say('   place with the changer: ' + str(sorted({ov(h, CH) for h in H5})) + '; place with a mover {(product, B)}: ' + str(dict(sorted(C((int(G[h, m]), ov(h, m)) for h in H5 for m in MOV).items()))))
    OUT['1b nucleon-place'] = {str(k): v for k, v in T1c.items()}
    # is the overlap a function of the product alone?  B(a,b) = <a, M b>
    Mq = sum(np.outer(S['BITS'][:, t], S['BITS'][:, t]) for t in range(30))          # 240 x 240 table of overlaps
    byprod = collections.defaultdict(C)
    for a in range(240):
        for b in range(240): byprod[int(G[a, b])][int(Mq[a, b])] += 1
    say('   all 240 x 240 {product: {overlap: ordered pairs}}: ' + '; '.join(f'{k}: {dict(sorted(v.items()))}' for k, v in sorted(byprod.items())))

    # the overlap as the invariant form weighted by the tick's rings: M = sum_t W^-t theta theta^T W^t = 1 Pi_1 + 15 Pi_2 + 10 Pi_3 + 6 Pi_5
    WTm = np.array(tick.tick_matrix(order), dtype=object); Pw = [np.array([[Fr(int(i == j)) for j in range(8)] for i in range(8)], dtype=object)]
    for _ in range(29): Pw.append(WTm.dot(Pw[-1]))
    chi = {1: lambda t: Fr(1), 2: lambda t: Fr((-1) ** t), 3: lambda t: Fr(2) if t % 3 == 0 else Fr(-1), 5: lambda t: Fr(4) if t % 5 == 0 else Fr(-1)}
    PI = {k: sum((chi[k](t) * Pw[t] for t in range(30)), Pw[0] * 0) / 30 for k in chi}
    Mw = PI[1] + 15 * PI[2] + 10 * PI[3] + 6 * PI[5]
    Ro = np.array(R.tolist(), dtype=object); CAo = np.array(CA.tolist(), dtype=object)
    Bform = Ro.dot(CAo).dot(Mw).dot(Ro.T)
    okM = all(Bform[a, b] == int(Mq[a, b]) for a in range(240) for b in range(240))
    ranks = {k: int(np.linalg.matrix_rank(np.array(PI[k].tolist(), dtype=float))) for k in PI}
    check(f'[{name}] 1b the overlap of two days is the invariant form weighted by ring, for all 240 x 240 pairs: B(a,b) = <a, (Pi_1 + 15 Pi_2 + 10 Pi_3 + 6 Pi_5) b>, Pi_k the projection on the tick\'s ring of k (dimensions {ranks})', okM and sum((PI[k] for k in PI), Pw[0] * 0).tolist() == Pw[0].tolist())
    # in charges: Pi_1 = b b^T/30 (f = <a,b>), Pi_2 = c c^T/2
    okc = all(int(Mq[a, b]) == 6 * int(G[a, b]) - Fr(int(F_[a] * F_[b]), 6) + Fr(9, 2) * int(G[a, CH]) * int(G[b, CH]) + 4 * (Ro[a].dot(CAo).dot(PI[3]).dot(Ro[b])) for a in range(240) for b in range(240))
    check(f'[{name}] 1b the same in charges: B(a,b) = 6<a,b> - f_a f_b/6 + (9/2)<a,c><b,c> + 4<a, Pi_3 b>  (f = -6Y the day sum, <a,c> = 2 T3, Pi_3 the colour plane)', okc)

    # ------------------------------------------------------------ 2. clusters
    say(f'\n== 2 [{name}]. clusters: the day G_t = sum of the members\' days')
    CL = collections.OrderedDict()
    CL['d'] = classes([(p, n) for p in P for n in N], 'pn')
    CL['t'] = classes([(p,) + nn for p in P for nn in itertools.combinations(N, 2)], 'pnn')
    CL['He-3'] = classes([pp + (n,) for n in N for pp in itertools.combinations(P, 2)], 'ppn')
    CL['He-4'] = classes([pp + nn for pp in itertools.combinations(P, 2) for nn in itertools.combinations(N, 2)], 'ppnn')
    five = []
    for k, F4 in FOURS:
        for r in sorted(P + N):
            if r not in F4: five.append(F4 + (r,))
    CL['He-5 (closed four + n)'] = classes([m for m in five if KIND[m[4]] == 'n'], 'ppnnn')
    CL['Li-5 (closed four + p)'] = classes([m for m in five if KIND[m[4]] == 'p'], 'ppnnp')
    two = collections.OrderedDict()
    for (k1, A1), (k2, A2) in itertools.combinations(FOURS, 2):
        if set(A1) & set(A2): continue
        links = sum(1 for a in A1 for b in A2 if G[a, b] == -1); ex = sum(1 for a in A1 for b in A2 if G[a, b] == 1)
        two.setdefault(('one place' if k1 == k2 else 'two places', links, ex), []).append(A1 + A2)
    CL['Be-8 (two closed fours)'] = two
    QT = {}; REP = {}; FORM = {'n': 0, 'SS': True, 'mdef': True, 'T': True}
    for cn, cls in CL.items():
        say(f'\n   {cn}: {sum(len(v) for v in cls.values())} choices, {len(cls)} classes')
        QT[cn] = collections.OrderedDict()
        for key, sets in cls.items():
            qs = [quant(S, m) for m in sets]
            vals = {k: sorted({rnd(q[k]) for q in qs if q[k] is not None}, key=float) for k in SCALARS}
            means = {}
            for k in SCALARS:
                xs = [q[k] for q in qs]
                means[k] = None if any(x is None for x in xs) else (float(sum(xs) / len(xs)) if any(isinstance(x, float) for x in xs) else Fr(sum(Fr(x) for x in xs), len(xs)))
            QT[cn][key] = {'n': len(sets), 'vals': vals, 'qs': qs, 'sets': sets, 'means': means}
            for q, m in zip(qs, sets):       # the closed formula and the reverse triangle inequality, every cluster
                Z = sum(1 for a in m if KIND[a] == 'p'); Nn = len(m) - Z; s2_ = int(R[list(m)].sum(axis=0) @ CA @ R[list(m)].sum(axis=0))
                FORM['n'] += 1
                FORM['SS'] &= (q['SS'] == 6 * s2_ - Fr(3, 2) * len(m) ** 2 + Fr(9, 2) * (Nn - Z) ** 2)
                FORM['mdef'] &= (q['mdef'] is None or q['mdef'] > -1e-9)
                FORM['T'] &= (q['T'] == sum(one[a]['T'] for a in m))
            def sh(k):
                v = vals[k]
                return '-' if not v else (fs(v[0]) if len(v) == 1 else '{' + ', '.join(fs(x) for x in v) + '}')
            days = C(tuple(sorted(q['G'])) for q in qs)
            say(f'     {key} x{len(sets)}: SS {sh("SS")}  overlap X {sh("X")}  [P0 {sh("P0")} P2 {sh("P2")} P3 {sh("P3")} P5 {sh("P5")}]  X by carrier [{sh("X0")}, {sh("X2")}, {sh("X3")}, {sh("X5")}]  empty E {sh("E")}  sum|G| {sh("absum")}  cancelled K {sh("K")}')
            mm = QT[cn][key]['means']
            say(f'          class means: T {fs(mm["T"])}  |s|^2 {fs(mm["s2"])}  m^2 {fs(mm["m2"])}  m^2 - sum {fs(mm["m2def"])}  m - sum {fs(mm["mdef"]) if mm["mdef"] is not None else "-"}  mu^2 {fs(mm["mu2"])}  mu^2 - sum {fs(mm["mu2def"])}')
            say(f'          modem: u {sh("u")}  N {sh("N")}  psi^2 {sh("psi2")}  phi {sh("phi")}  phi - mean {sh("Dphi_mean")}  | frame: T {sh("T")}  |s|^2 {sh("s2")}  m^2 {sh("m2")}  m^2 - sum {sh("m2def")}  m - sum {sh("mdef")}  | mu^2 {sh("mu2")}  mu^2 - sum {sh("mu2def")}')
    check(f'[{name}] 2 for every cluster of Z proton and N neutron roots computed ({FORM["n"]}): sum_t G_t^2 = 6 |S|^2 - (3/2) A^2 + (9/2) (N - Z)^2, S the sum of the members', FORM['SS'])
    check(f'[{name}] 2 own time adds, T(S) = sum T(a); and m(S) - sum m(a) >= 0 wherever all are time-like (the reverse triangle inequality: frames added never give a mass defect)', FORM['T'] and FORM['mdef'])
    OUT['2 classes'] = {cn: {str(k): {'n': v['n'], **{kk: [fs(x) for x in vv] for kk, vv in v['vals'].items()}} for k, v in cls.items()} for cn, cls in QT.items()}

    # representatives for the guide
    dkey = (-1,); tkey = (-1, -1, 1); hkey = (1, -1, -1); fkey = (0, 0, 0, 0, 0, 0)
    assert dkey in QT['d'] and tkey in QT['t'] and hkey in QT['He-3'] and fkey in QT['He-4'] and QT['He-4'][fkey]['n'] == 30
    REPS = collections.OrderedDict([('d', QT['d'][dkey]), ('t', QT['t'][tkey]), ('He-3', QT['He-3'][hkey]), ('He-4', QT['He-4'][fkey])])
    for key, v in QT['He-5 (closed four + n)'].items(): REPS[f'He-5 {key[-4:] if len(key) > 4 else key}'] = v
    for key, v in QT['Be-8 (two closed fours)'].items(): REPS[f'Be-8 {key}'] = v
    say(f'\n== 2b [{name}]. the headline clusters: d = p + n = h (30), t and He-3 with two links (30 each), the closed four (30), the closed four + a neutron root, two closed fours')
    check(f'[{name}] 2 the linked deuteron\'s day is its place\'s day; the closed four\'s day is twice its place\'s day (S = h, S = 2h)',
          all(q['G'] == tuple(one[idx(R[m[0]] + R[m[1]])]['g']) for q, m in zip(QT['d'][dkey]['qs'], QT['d'][dkey]['sets'])) and
          all(q['SS'] == 24 and q['E'] == 24 and q['maxabs'] == 2 for q in QT['He-4'][fkey]['qs']))
    for cn, v in REPS.items():
        q = v['qs'][0]
        say(f'   {cn:28s} day: ' + ' '.join(f'{x:+d}' if x else ' 0' for x in q['G']))
    say('   periodic autocorrelation C(l) = sum_t G_t G_(t+l), l = 0..15, and its cross part (first member of the class; "uniform" = one value in the class):')
    for cn, v in REPS.items():
        un = len({q['C'] for q in v['qs']}) == 1; unx = len({q['XC'] for q in v['qs']}) == 1
        say(f'   {cn:28s} C  {list(v["qs"][0]["C"])} {"uniform" if un else "NOT uniform: %d lists" % len({q["C"] for q in v["qs"]})}')
        say(f'   {"":28s} XC {list(v["qs"][0]["XC"])} {"uniform" if unx else "NOT uniform"}')
    say('   aperiodic autocorrelation A_l (cut at t = 0), l = 0..29: mu^2(S) = C_12 sum_l A_l (lambda^l + lambda^-l) [l > 0] + C_12 A_0, in digits below:')
    for cn, v in REPS.items():
        say(f'   {cn:28s} {list(v["qs"][0]["A_l"])}')
    OUT['2b reps'] = {cn: {'n': v['n'], 'G': list(v['qs'][0]['G']), 'C': list(v['qs'][0]['C']), 'XC': list(v['qs'][0]['XC']), **{k: [fs(x) for x in v['vals'][k]] for k in SCALARS}} for cn, v in REPS.items()}

    # ------------------------------------------------------------ 3. exact questions
    say(f'\n== 3 [{name}]. (i) the fifth and the second four; (ii) triton against helium-3; (iii) the closed four among the fours')
    f4 = QT['He-4'][fkey]
    # (i) overlap of the fifth's day with the four's: X(five) - X(four) = 2 sum_{a in F} B(a, r) = 4 B(h, r)
    inc = C()
    for cn in ('He-5 (closed four + n)', 'Li-5 (closed four + p)'):
        for key, v in QT[cn].items():
            for q, m in zip(v['qs'], v['sets']):
                h = H5[next(k for k, F4 in FOURS if F4 == m[:4])]
                assert q['X'] - f4['qs'][0]['X'] == 4 * ov(h, m[4])
                inc[(cn[:4], key, int(G[m[4], h]), ov(h, m[4]), q['X'] - f4['qs'][0]['X'], q['E'], q['SS'], q['K'] - f4['qs'][0]['K'])] += 1
    say('   five = closed four at h + fifth r {(kind, class, <r,h>, B(h,r), X(five) - X(four) = 4 B(h,r), empty ticks, SS, further bits cancelled): choices}:')
    for k, v in sorted(inc.items(), key=str): say(f'      {k}: {v}')
    OUT['3i fifth'] = {str(k): v for k, v in inc.items()}
    inc2 = C()
    for key, v in QT['Be-8 (two closed fours)'].items():
        for q in v['qs']: inc2[(key, q['X'] - 2 * f4['qs'][0]['X'], q['SS'], q['E'], q['K'] - 2 * f4['qs'][0]['K'], round(q['mu2'] - 2 * f4['qs'][0]['mu2'], 6))] += 1
    say('   two closed fours {(class (places, links, exchange pairs), X(8) - 2 X(4) = 8 B(h,h\'), SS, empty, further bits cancelled, mu^2(8) - 2 mu^2(4)): pairs}:')
    for k, v in sorted(inc2.items(), key=str): say(f'      {k}: {v}')
    OUT['3i two fours'] = {str(k): v for k, v in inc2.items()}
    # sign of every scalar's increment: four -> five, relative to three -> four
    # (ii) t against He-3: mirror by s_c (same slots, p <-> n)
    say('   (ii) the headline triton (-1,-1,1) against the headline helium-3 (1,-1,-1): quantity: triton | helium-3')
    diff = []
    for k in SCALARS:
        a, b = REPS['t']['vals'][k], REPS['He-3']['vals'][k]
        if a != b: diff.append(k)
        say(f'      {k:10s} {"{" + ", ".join(fs(x) for x in a) + "}":40s} | {"{" + ", ".join(fs(x) for x in b) + "}"}')
    say('      DIFFERENT: ' + ', '.join(diff))
    OUT['3ii differ'] = diff
    same_periodic = all(REPS['t']['vals'][k] == REPS['He-3']['vals'][k] for k in ('SS', 'X', 'P0', 'P2', 'P3', 'P5'))
    check(f'[{name}] 3(ii) every periodic quadratic quantity (SS, overlap, powers on the carriers) is the same for triton and helium-3 classes, class by class', same_periodic and
          all(sorted((v['n'], tuple(map(tuple, (v['vals'][k] for k in ('SS', 'X', 'P2', 'P5'))))) for v in QT['t'].values()) ==
              sorted((v['n'], tuple(map(tuple, (v['vals'][k] for k in ('SS', 'X', 'P2', 'P5'))))) for v in QT['He-3'].values()) for _ in [0]))
    # signed period-2 amplitude a2 = (1/30) sum (-1)^t G_t
    a2 = lambda q: Fr(sum((-1) ** t * q['G'][t] for t in range(30)), 30)
    say('      signed period-2 amplitude (1/30) sum (-1)^t G_t: d %s, t %s, He-3 %s, closed four %s; p %s, n %s, c %s' % (
        sorted({fs(a2(q)) for q in REPS['d']['qs']}), sorted({fs(a2(q)) for q in REPS['t']['qs']}), sorted({fs(a2(q)) for q in REPS['He-3']['qs']}), sorted({fs(a2(q)) for q in f4['qs']}),
        sorted({fs(Fr(sum((-1) ** t * one[r]['g'][t] for t in range(30)), 30)) for r in P}), sorted({fs(Fr(sum((-1) ** t * one[r]['g'][t] for t in range(30)), 30)) for r in N}),
        fs(Fr(sum((-1) ** t * one[CH]['g'][t] for t in range(30)), 30))))
    # (iii) the closed four among the 25 classes
    say('   (iii) the 25 classes of fours 2p + 2n: {class: n, SS, X, P5, E (empty), sum|G|, K, T, |s|^2, m^2, mu^2}')
    rank = {}
    for key, v in QT['He-4'].items():
        vv = v['vals']
        say(f'      {key} x{v["n"]}{" CLOSED" if key == fkey else ""}: SS {[fs(x) for x in vv["SS"]]} X {[fs(x) for x in vv["X"]]} E {vv["E"]} sum|G| {vv["absum"]} K {vv["K"]} T {vv["T"]} |s|^2 {[fs(x) for x in vv["s2"]]} m^2 {[fs(x) for x in vv["m2"]]} mu^2 [{", ".join(fs(x) for x in vv["mu2"])}]')
    singles = []
    for k in SCALARS:
        mine = set(QT['He-4'][fkey]['vals'][k]); others = set().union(*[set(v['vals'][k]) for kk, v in QT['He-4'].items() if kk != fkey])
        if not mine: continue
        if not (mine & others):
            pos = 'largest' if others and min(map(float, mine)) > max(map(float, others)) else 'least' if others and max(map(float, mine)) < min(map(float, others)) else 'apart, inside the range'
            singles.append((k, [fs(x) for x in sorted(mine, key=float)], pos))
    say('      quantities whose value on the closed four occurs on NO other four: ' + '; '.join(f'{k} = {v} ({p})' for k, v, p in singles))
    OUT['3iii closed four alone'] = singles
    allE = C(q['E'] for v in QT['He-4'].values() for q in v['qs'])
    say('      empty ticks over all 2025 fours: ' + str(dict(sorted(allE.items()))))
    twoh = sum(1 for v in QT['He-4'].values() for m in v['sets'] if idx(R[list(m)].sum(axis=0) // 2) >= 0 and (R[list(m)].sum(axis=0) % 2 == 0).all())
    say(f'      fours whose sum is twice a root: {twoh}')

    # ------------------------------------------------------------ 4/5. the guide
    say(f'\n== 4, 5 [{name}]. GUIDE: ratios against the measured bindings (registry/data/iaea_ground_states.csv): t/d {MR["t"]:.3f}, He-3/d {MR["He-3"]:.3f}, He-4/d {MR["He-4"]:.3f}, He-5/d {MR["He-5"]:.3f}, Be-8/d {MR["Be-8"]:.3f}')
    he5 = [c for c in REPS if c.startswith('He-5')]; be8 = [c for c in REPS if c.startswith('Be-8')]
    say('   headline clusters; a class with several values shows its range lo..hi; ratio to d (dev from measured in per cent); He-5 and Be-8: every class')
    GT = collections.OrderedDict()
    def val(cn, k):
        v = REPS[cn]['vals'][k]
        return None if not v else (float(v[0]), float(v[-1]))
    for k in SCALARS:
        d = val('d', k)
        rowv = {cn: val(cn, k) for cn in REPS}
        GT[k] = rowv
        if d is None or d[0] != d[1] or d[0] == 0:
            say(f'   {k:10s} d = {d}: no ratio. values: ' + ', '.join(f'{cn} {rowv[cn]}' for cn in ('t', 'He-3', 'He-4')))
            continue
        def rr(cn):
            v = rowv[cn]
            if v is None: return '   -   '
            lo, hi = v[0] / d[0], v[1] / d[0]
            m = MR[cn.split()[0]]
            if lo == hi: return f'{lo:8.3f} ({100 * (lo / m - 1):+5.0f}%)'
            return f'{min(lo, hi):.3f}..{max(lo, hi):.3f}'
        say(f'   {k:10s} d {d[0]:10.4g} | t {rr("t")} | He-3 {rr("He-3")} | He-4 {rr("He-4")} | He-5 ' + ' ; '.join(rr(c) for c in he5) + ' | Be-8 ' + ' ; '.join(rr(c) for c in be8))
    OUT['4 guide'] = {k: {cn: v for cn, v in rowv.items()} for k, rowv in GT.items()}
    # lagged: C(l) and XC(l), l = 1..15
    say('   lagged, headline classes with one list only: C(l)/C_d(l) and XC(l)/XC_d(l) for t, He-4:')
    lag_hits = []
    for nm_ in ('C', 'XC'):
        for l in range(0, 16):
            vs = {cn: {q[nm_][l] for q in REPS[cn]['qs']} for cn in ('d', 't', 'He-3', 'He-4')}
            if any(len(v) != 1 for v in vs.values()): say(f'      {nm_}({l}): not uniform {[sorted(v) for v in vs.values()]}'); continue
            d, t, h3, h4 = (next(iter(vs[c])) for c in ('d', 't', 'He-3', 'He-4'))
            if d == 0: say(f'      {nm_}({l}): d 0, t {t}, He-3 {h3}, He-4 {h4}'); continue
            say(f'      {nm_}({l}): d {d}, t {t}, He-3 {h3}, He-4 {h4}: t/d {t / d:.3f} ({100 * (t / d / MR["t"] - 1):+.0f}%), He-4/d {h4 / d:.3f} ({100 * (h4 / d / MR["He-4"] - 1):+.0f}%)')
            if abs(t / d / MR['t'] - 1) < 0.1 and abs(h4 / d / MR['He-4'] - 1) < 0.1: lag_hits.append((nm_, l))
    # the scan.  (a) class functions: a quantity with ONE value on a class, or else its MEAN over the class (marked ~)
    def cval(v, k):
        vv = v['vals'][k]
        if len(vv) == 1: return float(vv[0]), ''
        m = v['means'][k]
        return (None, '') if m is None else (float(m), '~')
    tried = 0; hits = []; near = []
    for k in SCALARS:
        for dk, dv in QT['d'].items():
            d, md = cval(dv, k)
            if d is None or d == 0: continue
            for tk_, tv in QT['t'].items():
                t, mt = cval(tv, k)
                if t is None: continue
                for fk, fv in QT['He-4'].items():
                    f, mf = cval(fv, k)
                    if f is None: continue
                    tried += 1
                    sc = max(abs(t / d / MR['t'] - 1), abs(f / d / MR['He-4'] - 1))
                    near.append((sc, k + (md or mt or mf), dk, tk_, fk, t / d, f / d, d, t, f))
                    if sc < 0.10: hits.append((k + (md or mt or mf), dk, tk_, fk, round(t / d, 4), round(f / d, 4), d, t, f))
    near.sort(key=lambda x: x[0])
    say(f'   scan (a), class functions (one value on the class, or the class MEAN, marked ~): {len(SCALARS)} quantities x 3 classes of d x 7 of t x 25 of fours: {tried} combinations; within 10 per cent on BOTH ratios: {len(hits)}')
    for h in hits: say(f'      HIT {h}')
    say('   nearest ten (largest of the two deviations, quantity, d class, t class, four class, t/d, He-4/d, values):')
    for x in near[:10]: say(f'      {100 * x[0]:5.1f}%  {x[1]:10s} d{x[2]} t{x[3]} four{x[4]}{" CLOSED" if x[4] == fkey else ""}  t/d {x[5]:.3f}  He-4/d {x[6]:.3f}   ({x[7]:.5g}, {x[8]:.5g}, {x[9]:.5g})')
    hl2 = [x for x in near if x[2] == dkey and x[4] == fkey and x[3] == tkey]
    say('   the three headline classes (d = p + n = h, t with two links, the closed four), every quantity, nearest first:')
    for x in hl2[:12]: say(f'      {100 * x[0]:5.1f}%  {x[1]:10s}  t/d {x[5]:.3f} ({100 * (x[5] / MR["t"] - 1):+.0f}%)  He-4/d {x[6]:.3f} ({100 * (x[6] / MR["He-4"] - 1):+.0f}%)   ({x[7]:.5g}, {x[8]:.5g}, {x[9]:.5g})')
    # (b) choice-dependent quantities on the headline classes: every triple of values; and the same count for 25 OTHER targets (a null)
    grid = [(a, b) for a in (2.0, 3.0, 4.5, 6.0, 8.0) for b in (6.0, 9.0, 16.0, 20.0, 30.0)]
    say('   scan (b), quantities that depend on the CHOICE of roots inside a class, headline classes only: triples of values (d, t, closed four) within 10 per cent on both;')
    say('            null: the same count for 25 other targets (t/d in 2, 3, 4.5, 6, 8; He-4/d in 6, 9, 16, 20, 30): how many of the 25 are hit at all, and the mean count')
    chb = {}
    for k in SCALARS:
        dv, tv, fv = REPS['d']['vals'][k], REPS['t']['vals'][k], REPS['He-4']['vals'][k]
        if len(dv) == 1 and len(tv) == 1 and len(fv) == 1: continue
        trip = [(float(d), float(t), float(f)) for d in dv for t in tv for f in fv if float(d) != 0]
        def cnt(a, b): return sum(1 for d, t, f in trip if abs(t / d / a - 1) < 0.1 and abs(f / d / b - 1) < 0.1)
        n = cnt(MR['t'], MR['He-4']); nulls = [cnt(a, b) for a, b in grid]
        chb[k] = {'triples': len(trip), 'hits': n, 'null targets hit': sum(1 for x in nulls if x), 'null mean': sum(nulls) / len(nulls),
                  'hit values': sorted({(d, t, f) for d, t, f in trip if abs(t / d / MR['t'] - 1) < 0.1 and abs(f / d / MR['He-4'] - 1) < 0.1})}
        say(f'      {k:10s} {len(trip):5d} triples of values, {n:3d} within 10 per cent on both; null: {chb[k]["null targets hit"]} of 25 other targets hit, mean count {chb[k]["null mean"]:.1f}' +
            (('; values ' + str(chb[k]['hit values'][:6])) if n else ''))
    OUT['5 scan'] = {'tried': tried, 'hits': [list(map(str, h)) for h in hits], 'lag hits': lag_hits,
                     'nearest': [[round(x[0], 4), x[1], str(x[2]), str(x[3]), str(x[4]), round(x[5], 4), round(x[6], 4)] for x in near[:20]],
                     'headline': [[round(x[0], 4), x[1], round(x[5], 4), round(x[6], 4)] for x in hl2],
                     'choice-dependent': {k: {kk: (vv if kk != 'hit values' else [list(x) for x in vv]) for kk, vv in v.items()} for k, v in chb.items()}}
    # which weights of the carriers WOULD give the measured ratios for the overlap (a guide, two numbers for two numbers: not a result)
    # X_w(S) = w1 (f_S^2 - sum f_a^2)/30 + w2 (period-2 part) + w5 (period-5 part), parts of the overlap by carrier
    xd, xt, x4 = ({k: float(REPS[c]['vals'][k][0]) for k in ('X0', 'X2', 'X5')} for c in ('d', 't', 'He-4'))
    # tick's weights (1, 15, 6) are inside X0, X2, X5; rescale: X = a X0 + b X2 + X5 ; solve a, b from the two ratios
    A2 = np.array([[xt['X0'] - MR['t'] * xd['X0'], xt['X2'] - MR['t'] * xd['X2']], [x4['X0'] - MR['He-4'] * xd['X0'], x4['X2'] - MR['He-4'] * xd['X2']]])
    b2 = -np.array([xt['X5'] - MR['t'] * xd['X5'], x4['X5'] - MR['He-4'] * xd['X5']])
    ab = np.linalg.solve(A2, b2)
    say(f'   a guide to what is lacking: the overlap by carrier is (steady, period 2, period 5) = d ({xd["X0"]:.3g}, {xd["X2"]:.3g}, {xd["X5"]:.3g}), t ({xt["X0"]:.3g}, {xt["X2"]:.3g}, {xt["X5"]:.3g}), closed four ({x4["X0"]:.3g}, {x4["X2"]:.3g}, {x4["X5"]:.3g});')
    say(f'      a X0 + b X2 + X5 has both measured ratios only for a = {ab[0]:.3f}, b = {ab[1]:.3f} (the tick has a = b = 1; in ring weights w1 : w2 : w5 = {ab[0] * 1:.2f} : {ab[1] * 15:.2f} : 6 against the tick\'s 1 : 15 : 6): two numbers for two numbers, NOT a result')
    OUT['5 weights'] = [float(ab[0]), float(ab[1])]
    S['QT'] = QT; S['REPS'] = REPS; S['hits'] = {(h[0], str(h[1]), str(h[2]), str(h[3])) for h in hits}; S['OUT'] = OUT; S['chb'] = chb
    return S

SA = run(tick.STANDARD_ORDER, 'standard')
SB = run(tick.LITERAL_ORDER, 'literal')

say('\n' + '#' * 118 + '\n# THE TWO ORDERS SIDE BY SIDE\n' + '#' * 118)
def cmp_single(k):
    f = lambda S, rs: sorted(C((S['ONE'][r]['f'], S['ONE'][r]['ss'], S['ONE'][r]['E'], S['ONE'][r]['car']['P0'], S['ONE'][r]['car']['P2'], S['ONE'][r]['car']['P3'], S['ONE'][r]['car']['P5']) for r in rs).items())
    return f(SA, SA[k]) == f(SB, SB[k])
check('orders: single roots by class (f, sum of squares, empty ticks, carriers): the same tables for places, proton roots, neutron roots, movers',
      all(cmp_single(k) for k in ('H5', 'P', 'N', 'MOV')), {k: cmp_single(k) for k in ('H5', 'P', 'N', 'MOV')})
all240 = lambda S: sorted(C((o['f'], o['ss'], o['E']) for o in S['ONE'].values()).items())
check('orders: all 240 roots, multiset of (f, sum of squares, empty ticks) the same', all240(SA) == all240(SB))
check('orders: all 240 roots, multiset of mu^2 the same (CRY-1761)', sorted(round(o['mu2'], 8) for o in SA['ONE'].values()) == sorted(round(o['mu2'], 8) for o in SB['ONE'].values()))
same_fr = sorted(tuple(sorted(o['fr'])) for o in SA['ONE'].values()) == sorted(tuple(sorted(o['fr'])) for o in SB['ONE'].values())
say(f'   all 240 roots, multiset of frames at E12 (four day sums) the same in both orders: {same_fr}; multiset of own times T: {sorted(C(o["T"] for o in SA["ONE"].values()).items()) == sorted(C(o["T"] for o in SB["ONE"].values()).items())}; multiset of m^2: {sorted(C(o["m2"] for o in SA["ONE"].values()).items()) == sorted(C(o["m2"] for o in SB["ONE"].values()).items())}')
say('      m^2 of the 240 roots, standard: ' + str(sorted(C(o['m2'] for o in SA['ONE'].values()).items())))
say('      m^2 of the 240 roots, literal:  ' + str(sorted(C(o['m2'] for o in SB['ONE'].values()).items())))
RES['orders frames same'] = same_fr
say('   headline clusters, quantity: standard | literal   (* = differs)')
ndiff = []
for cn in SA['REPS']:
    if cn not in SB['REPS']: say(f'   {cn}: class not present in the literal order'); continue
    for k in SCALARS:
        a, b = SA['REPS'][cn]['vals'][k], SB['REPS'][cn]['vals'][k]
        if a != b: ndiff.append((cn, k))
for cn in [c for c in SB['REPS'] if c not in SA['REPS']]: say(f'   {cn}: class only in the literal order')
for cn in ('d', 't', 'He-3', 'He-4'):
    say(f'   {cn}:')
    for k in SCALARS:
        a, b = SA['REPS'][cn]['vals'][k], SB['REPS'][cn]['vals'][k]
        say(f'      {"*" if a != b else " "} {k:10s} {"{" + ", ".join(fs(x) for x in a) + "}":44s} | {"{" + ", ".join(fs(x) for x in b) + "}"}')
say('   differing (cluster, quantity): ' + str(ndiff))
cls_same = {cn: sorted((str(k), v['n'], tuple(tuple(v['vals'][q]) for q in ('SS', 'X', 'E', 'absum', 'K', 'P2', 'P5'))) for k, v in SA['QT'][cn].items()) ==
                sorted((str(k), v['n'], tuple(tuple(v['vals'][q]) for q in ('SS', 'X', 'E', 'absum', 'K', 'P2', 'P5'))) for k, v in SB['QT'][cn].items()) for cn in SA['QT']}
say('   the tick\'s own quantities (SS, X, E, sum|G|, K, P2, P5), class by class, the same in both orders: ' + str(cls_same))
cls_same2 = {cn: sorted((str(k), v['n'], tuple(tuple(v['vals'][q]) for q in ('T', 's2', 'm2'))) for k, v in SA['QT'][cn].items()) ==
                 sorted((str(k), v['n'], tuple(tuple(v['vals'][q]) for q in ('T', 's2', 'm2'))) for k, v in SB['QT'][cn].items()) for cn in SA['QT']}
say('   the frame at E12 (T, |s|^2, m^2), class by class, the same in both orders: ' + str(cls_same2))
cls_same3 = {cn: sorted((str(k), v['n'], tuple(v['vals']['mu2'])) for k, v in SA['QT'][cn].items()) == sorted((str(k), v['n'], tuple(v['vals']['mu2'])) for k, v in SB['QT'][cn].items()) for cn in SA['QT']}
say('   mu^2, class by class, the same in both orders: ' + str(cls_same3))
both = SA['hits'] & SB['hits']
say(f'   scan (a) hits (class functions) within 10 per cent on both ratios: standard {len(SA["hits"])}, literal {len(SB["hits"])}, the same (quantity, classes) in BOTH orders: {len(both)}')
for k in SA['chb']:
    va = set(SA['chb'][k]['hit values']); vb = set(SB['chb'].get(k, {}).get('hit values', []))
    say(f'   scan (b) {k}: choice-dependent hits standard {SA["chb"][k]["hits"]}, literal {SB["chb"].get(k, {}).get("hits")}; the same triple of values in both orders: {len(va & vb)}')
for h in sorted(both, key=str): say(f'      BOTH {h}')
RES['orders'] = {'differ': ndiff, 'tick same': cls_same, 'frame same': cls_same2, 'mu2 same': cls_same3, 'hits std': len(SA['hits']), 'hits lit': len(SB['hits']), 'hits both': [list(map(str, h)) for h in sorted(both, key=str)]}
RES['standard'] = SA['OUT']; RES['literal'] = SB['OUT']; RES['measured'] = MEAS
say(f'\n{len([k for k, v in RES.items() if isinstance(v, dict) and "ok" in v])} checks, failing: {FAILS}')
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
