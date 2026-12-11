"""Run 1988: one mass through the modem? The walk's mixing angle m (inside), the frame's m_f (outside), the amount on a joining
root (in the modem), tested as exact identities. Exact (integers, Fractions, sympy); digits only where a miss is quoted (mpmath).
src/python/physics/ read-only. The bracket's sign, Tits' lift, the tables and the sectors are run 1968's code (its lines up to its own part 1),
executed from that file unchanged (read only). Writes only into this folder."""
import sys, os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
src = open(os.path.join(ROOT, 'sims/run1968/run.py')).read()
cut = src.index('# ---------------------------------------------------------------- 1')
src = src.replace('HERE = os.path.dirname(os.path.abspath(__file__))', 'HERE = HERE')
exec(compile(src[:cut], 'run1968-preamble', 'exec'))
LOG.clear()
import mpmath as mp
KQ_ = {("i", "1"), ("1", "i"), ("1", "1")}; KU_ = {("-i", "1"), ("1", "-i"), ("1", "1")}
from physics import frame as FRM, walk
mp.mp.dps = 40
Q_ = lambda q: sp.Rational(q.numerator, q.denominator) if isinstance(q, Fr) else sp.Rational(q)

C4 = tick.turn_of_four()
CNT = {r: tick.counts(r) for r in ROOTS}
BITS = {r: tick.bits(r) for r in ROOTS}
FR = {r: tuple(FRM.frame(r)) for r in ROOTS}
def days(r):
    out, x = [], r
    for _ in range(4):
        out.append(x); x = act(C4, x)
    return out
assert all(tuple(inner(d, BVEC) for d in days(r)) == FR[r] for r in ROOTS)
Tt = lambda v: sum(v)
m2f = lambda v: Tt(v) ** 2 - sum(x * x for x in v)                      # m_f^2 = -<v,v>
s2f = lambda v: sum(x * x for x in v) - Fr(Tt(v) ** 2, 4)               # |s|^2
EPSX = ((1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1))
qvec = lambda v: tuple(sum(a * b for a, b in zip(v, e)) for e in EPSX)  # <v, x>, <v, y>, <v, z>; |s|^2 = sum q^2 / 4
assert all(Fr(sum(q * q for q in qvec(FR[r])), 4) == s2f(FR[r]) and Fr(3, 4) * Tt(FR[r]) ** 2 - s2f(FR[r]) == m2f(FR[r]) for r in ROOTS)
MAT128 = set(labels.matter_roots())

say('Run 1988. One mass through the modem? Exact. Kinds: the tick\'s own labels unless a line says older labels. Standard order of the tick; the turn of four of physics.tick.')

# =============================================================================================== 1
say('\n=== 1. Inside = in the modem: sin^2 m = omega = Q/30 (the READING: a tick with a bit is a meeting, a meeting flips the hand) ===')
classes = sorted(set(CNT.values()))
say('  class (E,Q): roots | sin^2 m = Q/30 | cos m | tan m = sqrt(Q/E) = e^phi = N^(-1/2) | u = -cos 2m | m (rad) | band of the walk omega in [m, pi - m] | kinds (tick\'s labels) | kinds (older labels)')
for c in classes:
    E, Qc = c; rs = [r for r in ROOTS if CNT[r] == c]
    om = Fr(Qc, 30); m = sp.asin(sp.sqrt(Q_(om)))
    tk = Counter(TL[r].kind for r in rs); ok = Counter(OL[r].kind.lstrip('-') if r in MAT128 else OL[r].kind for r in rs)
    say(f'  {c}: {len(rs)} | {om} | {sp.sqrt(Q_(1 - om))} | {sp.sqrt(Q_(Fr(Qc, E))) if E else "infinite"} | {2 * om - 1} | {sp.nsimplify(m) if c in ((15, 15), (0, 30)) else mp.nstr(mp.mpf(sp.N(m, 30)), 10)} | gap 2m = {mp.nstr(2 * mp.mpf(sp.N(m, 30)), 8)} | {dict(tk)} | {dict(ok)}')
say('  the walk with this m (CRY-623/726): cos(w) = cos(m) cos(phi_k) = sqrt(E/30) cos(phi_k); rest energy w_0 = m; slow motion w - m = phi^2/(2 tan m): inertia tan m = sqrt(Q/E) = e^phi = 1/sqrt(N) (exact, by the modem\'s tan(lambda) = e^phi).')
say('  (b) a unit coin needs cos^2 + sin^2 = 1: alpha + Q/30 = 1 on all 240:', all(Fr(CNT[r][0], 30) + Fr(CNT[r][1], 30) == 1 for r in ROOTS), '; alpha + (mean square bit) by class:',
    {str(c): str(sorted(set(Fr(CNT[r][0], 30) + Fr(sum(b * b for b in BITS[r]), 30) for r in ROOTS if CNT[r] == c))) for c in classes})
say('  (c) a root and its opposite have the same counts on all 240:', all(CNT[r] == CNT[neg(r)] for r in ROOTS))
# two angles in one coin
mL, mR = sp.symbols('m_L m_R', real=True)
coin = sp.Matrix([[sp.cos(mL), -sp.sin(mR)], [sp.sin(mL), sp.cos(mR)]])
say('  a coin with two angles, [[cos m_L, -sin m_R], [sin m_L, cos m_R]]: coin^T coin - 1 =', sp.simplify(coin.T * coin - sp.eye(2)).tolist(), ': unitary only for m_L = m_R (mod pi)')
K = walk.K_swap(); U = walk.pair_tick((0.3, 0.5, 0.7))
def W2(a, b):
    C = np.diag([math.cos(a)] * 8 + [math.cos(b)] * 8); S_ = np.diag([math.sin(a)] * 8 + [math.sin(b)] * 8)
    return (C - S_ @ K) @ U
dev = lambda M: float(np.max(np.abs(M @ M.T - np.eye(16))))
say(f'  the 16 x 16 step of physics.walk with (C - S K) U, C, S diagonal with m_L on one hand and m_R on the other (digits): |W W^T - 1| = {dev(W2(0.7, 0.7)):.1e} at m_L = m_R; {dev(W2(math.asin(math.sqrt(1/2)), math.asin(math.sqrt(1/5)))):.3f} at the lepton\'s (15,15), (24,6); also with S K -> (S K + K S)/2:',
    f'{dev((np.diag([math.cos(0.7)] * 8 + [math.cos(0.4)] * 8) - (np.diag([math.sin(0.7)] * 8 + [math.sin(0.4)] * 8) @ K + K @ np.diag([math.sin(0.7)] * 8 + [math.sin(0.4)] * 8)) / 2) @ U):.3f}')
# mass triples by kind
JOIN = set(L0.values()) | set(LB0.values())
say('  the ten joining roots (neutral lepton-doublet roots) and their opposites, counts:', sorted(Counter(CNT[r] for r in JOIN).items()), '; the twenty movers:', sorted(Counter(CNT[r] for r in MOV.values()).items()))
trip = defaultdict(Counter)
for a in ROOTS:
    if cls(a) != 'matter': continue
    for h in JOIN:
        if inner(a, h) == -1:
            b = neg(add(a, h))
            if cls(b) == 'matter' and TL[a].kind < TL[b].kind: trip[(TL[a].kind, TL[b].kind)][(CNT[a], CNT[b])] += 1
say('  mass triples a + b + h = 0, h a joining root or its opposite, by the two kinds: classes | omega_a + omega_b | mean share -> sin^2 m | N_a N_b = e^(-2(phi_a+phi_b)) | sin^2(lambda_a + lambda_b) | geometric mean sqrt(omega_a omega_b)')
for (ka, kb), cn in sorted(trip.items()):
    for (ca, cb), n in sorted(cn.items()):
        oa, ob = Fr(ca[1], 30), Fr(cb[1], 30)
        NN = Fr(ca[0], ca[1]) * Fr(cb[0], cb[1])
        sl = sp.nsimplify(sp.expand((sp.sqrt(Q_(oa * (1 - ob))) + sp.sqrt(Q_(ob * (1 - oa)))) ** 2))
        say(f'    {ka} + {kb}: {n} triples, classes {ca}, {cb} | {oa + ob} | {(oa + ob) / 2} | {NN} | {sl} | {sp.sqrt(Q_(oa * ob))}')
say('  the joining root: (15,15), lambda = pi/4, phi = 0, N = 1 for all. Heights close (phi_a + phi_b + phi_h = 0, i.e. N_a N_b N_h = 1) exactly when the two classes are complementary.')

# =============================================================================================== 2
say('\n=== 2. Outside = the map applied to the body\'s own counts? (a body = the four days a, C4 a, C4^2 a, C4^3 a; 120 ticks) ===')
def four(r):
    ds = days(r); E4 = sum(CNT[d][0] for d in ds); Q4 = 120 - E4
    bb = [b for d in ds for b in BITS[d]]
    return E4, Q4, sum(1 for b in bb if b == 1), sum(1 for b in bb if b == -1), sum(1 for b in bb if b == 2), sum(1 for b in bb if b == -2), sum(b * b for b in bb)
F4 = {r: four(r) for r in ROOTS}
assert all(Tt(FR[r]) == F4[r][2] - F4[r][3] + 2 * (F4[r][4] - F4[r][5]) and F4[r][1] == sum(F4[r][2:6]) for r in ROOTS)
say('  bit sizes over all roots and ticks:', sorted(Counter(b for r in ROOTS for b in BITS[r]).items()))
say('  identity on all 240: T = P - M + 2 (P2 - M2), Q_4 = P + M + P2 + M2 (P, M: ticks with bit +1, -1; P2, M2: with +2, -2): True')
say('  one day: |f| = Q holds on', sum(1 for r in ROOTS if abs(inner(r, BVEC)) == CNT[r][1]), 'roots; classes of those:', sorted(Counter(CNT[r] for r in ROOTS if abs(inner(r, BVEC)) == CNT[r][1]).items()),
    '; days with bits of one sign only:', sum(1 for r in ROOTS if len(set(b > 0 for b in BITS[r] if b)) <= 1), '(classes', sorted(Counter(CNT[r] for r in ROOTS if len(set(b > 0 for b in BITS[r] if b)) <= 1).items()), ')')
say('  four days: |T| = Q_4 holds on', sum(1 for r in ROOTS if abs(Tt(FR[r])) == F4[r][1]), 'of 240 roots')
def tanh2(r):
    t = Tt(FR[r]); return None if t == 0 else s2f(FR[r]) / (Fr(3, 4) * t * t)
say('  table over the 128 matter roots (older labels), by (|T|, |s|^2): n | frame (sorted days) | tanh^2 eta = |s|^2/((3/4)T^2) | m_f^2 | (E_4, Q_4) values | u_4 = (Q_4-E_4)/120 | (P, M, P2, M2) | sum of bits^2 over 120 ticks | of which drift (sum f^2)/30 = (T^2 - m_f^2)/30')
tab = defaultdict(list)
for r in MAT128: tab[(abs(Tt(FR[r])), s2f(FR[r]))].append(r)
for (t, s), rs in sorted(tab.items()):
    say(f'    |T| = {t}, |s|^2 = {s}: {len(rs)} | {sorted(set(tuple(sorted(map(abs, FR[r]))) if Tt(FR[r]) < 0 else tuple(sorted(FR[r])) for r in rs))} | {tanh2(rs[0])} | {m2f(FR[rs[0]])} | {sorted(set(F4[r][:2] for r in rs))} | {sorted(set(str(Fr(F4[r][1] - F4[r][0], 120)) for r in rs))} | {sorted(set(F4[r][2:6] for r in rs))} | {sorted(set(F4[r][6] for r in rs))} | {sorted(set(str(Fr(sum(x * x for x in FR[r]), 30)) for r in rs))}')
say('  all 240 roots by (|T|, |s|^2, m_f^2): n; (E_4, Q_4) values')
tab = defaultdict(list)
for r in ROOTS: tab[(abs(Tt(FR[r])), s2f(FR[r]), m2f(FR[r]))].append(r)
for k, rs in sorted(tab.items()):
    say(f'    |T| = {k[0]}, |s|^2 = {k[1]}, m_f^2 = {k[2]}: {len(rs)}; {sorted(Counter(F4[r][:2] for r in rs).items())}')
def isfun(xs, f, g):
    d = defaultdict(set)
    for r in xs: d[f(r)].add(g(r))
    return all(len(v) == 1 for v in d.values()), {str(k): sorted(map(str, v)) for k, v in sorted(d.items(), key=str)}
for nmX, xs in (('128 matter roots', MAT128), ('all 240', ROOTS)):
    a1 = isfun(xs, lambda r: F4[r][1], lambda r: abs(Tt(FR[r]))); a2 = isfun(xs, lambda r: abs(Tt(FR[r])), lambda r: F4[r][1])
    a3 = isfun(xs, lambda r: F4[r][1], lambda r: tanh2(r)); a4 = isfun(xs, lambda r: F4[r][1], lambda r: m2f(FR[r]))
    say(f'  on the {nmX}: |T| a function of Q_4: {a1[0]} {a1[1] if len(a1[1]) < 12 else ""}; Q_4 a function of |T|: {a2[0]} {a2[1] if len(a2[1]) < 12 else ""}; tanh^2 eta a function of Q_4: {a3[0]}; m_f^2 a function of Q_4: {a4[0]}')
# drift + ripple over four days (CRY-1652 summed)
n60 = lambda r: sum(1 for d in days(r) if any(abs(b) == 2 for b in BITS[d]))
say('  CRY-1652 summed over the four days, on all 240: sum of bits^2 = Q_4 + 3 (days with a size-two bit):', all(F4[r][6] == F4[r][1] + 3 * n60(r) for r in ROOTS),
    '; so Q_4 = (T^2 - m_f^2)/30 + R_4 - 3 n_2, R_4 = 30 x (the four days\' ripple) = sum bits^2 - (sum f^2)/30. On matter: (|T|, drift part (T^2 - m_f^2)/30, R_4, n_2):',
    sorted(set((abs(Tt(FR[r])), str(Fr(sum(x * x for x in FR[r]), 30)), str(F4[r][6] - Fr(sum(x * x for x in FR[r]), 30)), n60(r)) for r in MAT128)))
# candidates for tanh^2
def cands(E, Qc):
    B = E + Qc; al, om = Fr(E, B), Fr(Qc, B); u = om - al
    d = {'u': u, '-u': -u, 'u^2': u * u, '1-u^2': 1 - u * u, 'alpha': al, 'omega': om}
    if Qc: d['N'] = al / om; d['N^2'] = (al / om) ** 2
    if E: d['1/N'] = om / al
    return d
hits = Counter(); hitroots = defaultdict(list)
for r in ROOTS:
    t2 = tanh2(r)
    if t2 is None: continue
    for nmS, cnt in (('day', CNT[r]), ('four days', F4[r][:2])):
        for k, v in cands(*cnt).items():
            for nmT, val in (('tanh^2 eta', t2), ('1 - tanh^2 eta = m_f^2/E^2', 1 - t2)):
                if v == val: hits[(nmT, k, nmS)] += 1; hitroots[(nmT, k, nmS)].append(r)
say('  rational coincidences, all 240 roots with T != 0: tanh^2 eta or m_f^2/E^2 against u, -u, u^2, 1-u^2, alpha, omega, N, N^2, 1/N of the day\'s and of the four days\' counts: hits:', {str(k): v for k, v in hits.items()})
for k, rs in hitroots.items():
    say(f'    {k}: {len(rs)} roots; |T| {sorted(set(abs(Tt(FR[r])) for r in rs))}; classes {sorted(Counter(CNT[r] for r in rs).items())}; tick kinds {dict(Counter(TL[r].kind for r in rs))}; older kinds {dict(Counter(OL[r].kind for r in rs))}; of all roots with that |T| and class: {sum(1 for r in ROOTS if abs(Tt(FR[r])) in set(abs(Tt(FR[x])) for x in rs) and CNT[r] in set(CNT[x] for x in rs))}')
say('  tanh eta itself: sqrt of', sorted(set(str(tanh2(r)) for r in MAT128 if tanh2(r) < 1)), ': irrational on every time-like matter root; u, alpha, omega, N are rational: tanh eta = u_4 (or u) holds on no matter root.')

# =============================================================================================== 3
say('\n=== 3. The three tied: (m = lambda from the day\'s counts; lambda_4 from the four days; eta from the frame) and the modem\'s identities ===')
say('  modem: u = sin(theta) = tanh(phi), theta = 2 lambda - pi/2, tan(lambda) = e^phi, N = e^(-2 phi). With lambda := m and phi := eta the identities read: -cos 2m = tanh eta; tan m = e^eta; alpha/omega = e^(-2 eta).')
say('  by tick kind (time-like roots; the day is the root itself): |T|, class, u, u_4 values, tanh eta, miss u - tanh eta and u_4 - tanh eta (exact; digits)')
rowsK = defaultdict(set)
for r in ROOTS:
    t2 = tanh2(r)
    if t2 is None or t2 >= 1 or cls(r) == 'gauge': continue
    sg = 1 if Tt(FR[r]) > 0 else -1
    rowsK[TL[r].kind].add((abs(Tt(FR[r])), CNT[r], Fr(CNT[r][1] - CNT[r][0], 30), Fr(F4[r][1] - F4[r][0], 120), t2, sg))
for k, v in sorted(rowsK.items()):
    for (t, c, u, u4, t2, sg) in sorted(v):
        th = sp.sqrt(Q_(t2))
        say(f'    {k}: |T| = {t} (sign {sg:+d}), class {c}, u = {u}, u_4 = {u4}, tanh eta = {th} = {mp.nstr(mp.mpf(sp.N(th, 20)), 6)}; |u| - tanh eta = {mp.nstr(mp.mpf(sp.N(abs(Q_(u)) - th, 20)), 6)}; |u_4| - tanh eta = {mp.nstr(mp.mpf(sp.N(abs(Q_(u4)) - th, 20)), 6)}')
say('  older labels, the 128 matter roots: (kind without sign: {(|T|, class of the day, u, u_4, tanh^2)})')
rowsO = defaultdict(set)
for r in MAT128:
    rowsO[OL[r].kind.lstrip('-')].add((abs(Tt(FR[r])), CNT[r], str(Fr(CNT[r][1] - CNT[r][0], 30)), str(Fr(F4[r][1] - F4[r][0], 120)), str(tanh2(r))))
for k, v in sorted(rowsO.items()): say(f'    {k}: {sorted(v)}')
tests = Counter(); tot = 0
for r in ROOTS:
    t2 = tanh2(r)
    if t2 is None or t2 >= 1: continue
    tot += 1
    for nmS, (E, Qc) in (('day', CNT[r]), ('four days', F4[r][:2])):
        al, om = Fr(E, E + Qc), Fr(Qc, E + Qc); u = om - al
        # squared forms (all rational) of the identities and their neighbours
        for nmI, lhs, rhs in (('sin(theta) = tanh(eta)  [u^2 = t^2]', u * u, t2), ('sin(m) = tanh(eta)  [omega = t^2]', om, t2), ('cos(m) = tanh(eta)  [alpha = t^2]', al, t2),
                              ('cos(m) = 1/cosh(eta)  [alpha = 1 - t^2]', al, 1 - t2), ('sin(m) = 1/cosh(eta)  [omega = 1 - t^2]', om, 1 - t2), ('cos(theta) = 1/cosh(eta)  [4 alpha omega = 1 - t^2]', 4 * al * om, 1 - t2),
                              ('sin(theta) = tanh(2 eta)  [u^2 (1+t^2)^2 = 4 t^2]', u * u * (1 + t2) ** 2, 4 * t2), ('sin(2 theta) = tanh(eta)  [4 u^2 (1-u^2) = t^2]', 4 * u * u * (1 - u * u), t2)):
            if lhs == rhs: tests[(nmI, nmS)] += 1
say(f'  the identities squared (so that both sides are rational), on the {tot} time-like roots; number of roots on which each holds, for the day\'s and the four days\' counts:')
say('   ', {str(k): v for k, v in tests.items()} or 'none holds on any root')
say('  tan(m) = e^eta, N = e^(-2 eta): e^(2 eta) = (1 + t)/(1 - t) is a quadratic irrational for irrational t, N is rational: fails on every time-like root with irrational tanh eta:', all(not sp.sqrt(Q_(tanh2(r))).is_rational for r in ROOTS if tanh2(r) is not None and tanh2(r) < 1 and tanh2(r) != 0),
    '; roots at rest (T != 0, s = 0):', sum(1 for r in ROOTS if tanh2(r) == 0), 'with classes', sorted(Counter(CNT[r] for r in ROOTS if tanh2(r) == 0).items()), 'and four-day counts', sorted(Counter(F4[r][:2] for r in ROOTS if tanh2(r) == 0).items()))

# =============================================================================================== 4
say('\n=== 4. The mass shell from the frame: is a matter root\'s frame a point on the walk\'s shell with m from its counts? ===')
say('  walk: cos(w) = cos(m) cos(phi_k), two branches of phi_k: cos(phi) = prod cos(k_a/2) [A]; cos(2 phi) = prod cos(k_a) [B] (the brief\'s (1 - cos kx cos ky cos kz)/2 = sin^2 phi).')
say('  frame: E^2 = m_f^2 + p^2, E = (sqrt3/2)|T|, p^2 = |s|^2 = (q_x^2 + q_y^2 + q_z^2)/4, q_a = <v, x_a> whole. Spatial parts q of the matter roots (sorted sizes):', sorted(Counter(tuple(sorted(map(abs, qvec(FR[r])))) for r in MAT128).items()))
units = {'2pi/30': 2 * mp.pi / 30, '2pi/60': mp.pi / 30, '2pi/120': mp.pi / 60, '2pi/240': mp.pi / 120}
best = []
for nu_, uw in units.items():
    for nk, uk in units.items():
        for nmE, fE in (('T', lambda r: abs(Tt(FR[r]))), ('(sqrt3/2) T', lambda r: mp.sqrt(3) / 2 * abs(Tt(FR[r])))):
            for nmM, fM in (('day', lambda r: CNT[r]), ('four days', lambda r: F4[r][:2])):
                for br in 'AB':
                    res = []
                    for r in MAT128:
                        E, Qc = fM(r); cm = mp.sqrt(mp.mpf(E) / (E + Qc)); q = qvec(FR[r])
                        if br == 'A': cph = mp.fprod(mp.cos(uk * x / 2) for x in q)
                        else: cph = mp.cos(mp.acos(mp.fprod(mp.cos(uk * x) for x in q)) / 2)
                        res.append(abs(mp.cos(uw * fE(r)) - cm * cph))
                    best.append((max(res), min(res), sum(1 for x in res if x < mp.mpf(10) ** -30), nu_, nk, nmE, nmM, br))
best.sort(key=lambda t: t[0])
say(f'  {len(best)} assignments (w = unit x T or unit x (sqrt3/2)T; k_a = unit x q_a; units 2pi/30, 2pi/60, 2pi/120, 2pi/240; m from the day or the four days; branch A or B): assignments exact on all 128: {sum(1 for b in best if b[0] < mp.mpf(10) ** -30)}; assignments exact on at least one root: {sum(1 for b in best if b[2] > 0)}')
for b in best[:4]: say(f'    smallest largest-miss: |cos w - cos m cos phi| max {mp.nstr(b[0], 5)}, min {mp.nstr(b[1], 5)}: w = {b[3]} x {b[5]}, k = {b[4]} x q, m from {b[6]}, branch {b[7]}')
b = min(best, key=lambda t: t[1]); say(f'    smallest single-root miss over all: {mp.nstr(b[1], 5)} (w = {b[3]} x {b[5]}, k = {b[4]} x q, m from {b[6]}, branch {b[7]})')
say('  the shell as sin^2(w) = sin^2(m) + cos^2(m) Phi with sin(w) := own time per tick; Phi = (sin^2 w - omega)/alpha should then be ONE number on all matter (p^2 = 5 on all):')
for nmW, fW in (('|T|/30', lambda r: Fr(abs(Tt(FR[r])), 30) ** 2), ('|T|/120', lambda r: Fr(abs(Tt(FR[r])), 120) ** 2), ('(sqrt3/2)|T|/30', lambda r: Fr(3, 4) * Fr(abs(Tt(FR[r])), 30) ** 2), ('|T|/Q_4', lambda r: Fr(abs(Tt(FR[r])), F4[r][1]) ** 2), ('|f|/Q of the day', lambda r: Fr(abs(inner(r, BVEC)), CNT[r][1]) ** 2)):
    for nmM, fM in (('day', lambda r: CNT[r]), ('four days', lambda r: F4[r][:2])):
        vals = set()
        for r in MAT128:
            E, Qc = fM(r); vals.add((fW(r) - Fr(Qc, E + Qc)) / Fr(E, E + Qc))
        say(f'    sin w = {nmW}, m from the {nmM}: {len(vals)} values of Phi, from {min(vals)} to {max(vals)}; all >= 0: {min(vals) >= 0}')
say('  the frame\'s own shell in the walk\'s form: 1/cosh^2(eta) = m_f^2/E^2, i.e. cos(gd eta) = m_f/E (gd the modem\'s theta of phi = eta); the walk\'s is cos(w) = cos(m) cos(phi): the frame\'s has one factor, the walk\'s two.')
say('  with cos(w) := m_f/E and cos(m) = sqrt(alpha): cos(phi) = (m_f/E)/sqrt(alpha) on the time-like matter roots (must be <= 1 for a real k): values', sorted(set(mp.nstr(mp.sqrt(mp.mpf(1) - mp.mpf(tanh2(r).numerator) / tanh2(r).denominator) / mp.sqrt(mp.mpf(CNT[r][0]) / 30), 5) for r in MAT128 if tanh2(r) < 1)))

# =============================================================================================== 5
say('\n=== 5. The amount as an amplitude: equal amounts v on the ten joining roots (all (15,15)), w on the twenty movers (all (18,12)) ===')
say('  sin(lambda): v = sqrt(1/2), w = sqrt(2/5), w/v = 2/sqrt5;  tan(lambda) = e^phi (one and the same number): v = 1, w = sqrt(2/3), w/v = sqrt(2/3).')
say('  STRUCTURE asked first: are equal amounts kept by the mirrors? the lifted mirror on the ten joining root vectors (sign, image):')
for P in (('1', '2'), ('3', '4'), ('1', '4'), ('2', '3')):
    n = mirror(*P)
    say(f'    mirror {P[0]}~{P[1]}: fixed with sign +1: {sum(1 for p in PAIRS if n.img[LB0[p]] == (1, LB0[p]))}; carried to another joining root: {sum(1 for p in PAIRS if n.img[LB0[p]][1] != LB0[p])} (signs {sorted(Counter(n.img[LB0[p]][0] for p in PAIRS if n.img[LB0[p]][1] != LB0[p]).items())}); sign -1 on itself: {sum(1 for p in PAIRS if n.img[LB0[p]] == (-1, LB0[p]))}')
t_ = sp.Symbol('t', positive=True)
def herm(amounts):
    phi = dict(amounts); phi.update(conj_field(amounts, eps)); return phi
def sector_table(charge, colour, phi):
    rows = sector_rows(charge, colour); cols = [neg(r) for r in rows]
    return rows, form(rows, cols, phi, eps)
def charpoly_fast(G):
    from sympy.polys.matrices import DomainMatrix
    dM = DomainMatrix.from_Matrix(G).convert_to(sp.ZZ[t_]) if G.free_symbols else DomainMatrix.from_Matrix(G).convert_to(sp.ZZ)
    co = dM.charpoly()
    dom = dM.domain
    return sp.factor(sum(dom.to_sympy(c) * xx ** (len(co) - 1 - i) for i, c in enumerate(co)))
MOVP = {p: MOV[p] for p in MOV if IDX[p[0]] < IDX[p[1]]}
def all_tables(tag):
    out = {}
    phiJ = herm({LB0[p]: sp.Integer(1) for p in PAIRS}); phiJM = herm({**{LB0[p]: sp.Integer(1) for p in PAIRS}, **{MOVP[p]: t_ for p in MOVP}})
    for nmS, (ch, col) in SECT.items():
        for nmF, phi in (('joining roots only (v = 1)', phiJ), ('joining roots v = 1 and movers w = t', phiJM)):
            rows, F = sector_table(ch, col, phi)
            G = (F * F.T).applyfunc(sp.expand)
            cp = charpoly_fast(G)
            out[(nmS, nmF)] = (len(rows), Counter(TL[r].kind for r in rows), F.rank() if not F.free_symbols else F.subs(t_, sp.Rational(7, 5)).rank(), cp, G)
            say(f'    [{tag}] {nmS}, {nmF}: {len(rows)} states {dict(Counter(TL[r].kind for r in rows))}; rank {out[(nmS, nmF)][2]}; mass^2 polynomial (x in units of v^2): {cp}')
    return out
say('  (i) no mirrors: the whole sector of each charge (one colour), rows = all matter and mover roots of that charge, columns their opposites; table entry = bracket sign x amount; mass^2 = eigenvalues of F F^T. Each Dirac mass appears twice (the table holds both orders).')
T0 = time.time()
tabs = all_tables('standard sign')
say(f'  [{time.time() - T0:.0f} s]')
def numroots(G, tv):
    A = mp.matrix(G.rows, G.cols)
    for i in range(G.rows):
        for j in range(G.cols): A[i, j] = mp.mpf(sp.N(G[i, j].subs(t_, tv), 40))
    ev = mp.eigsy(A, eigvals_only=True)
    out = Counter(mp.nstr(mp.sqrt(abs(z)) if abs(z) > mp.mpf(10) ** -25 else mp.mpf(0), 8) for z in ev)
    return sorted(out.items(), key=lambda kv: -float(kv[0]))
for key, (n, kinds, rk, cp, G) in tabs.items():
    if 'movers' in key[1]:
        for nmA, tv in (('sin: t = 2/sqrt5', 2 / sp.sqrt(5)), ('tan = e^phi: t = sqrt(2/3)', sp.sqrt(sp.Rational(2, 3)))):
            say(f'    {key[0]}, {nmA}: masses in units of v (value: multiplicity; digits): {numroots(G, tv)}')
    else:
        say(f'    {key[0]}, joining roots only: masses in units of v (digits): {numroots(G, 1)}')
say('    exact, joining roots only: x^2 - 10x + 5 = 0: x = 5 +- 2 sqrt5 = tan^2(72 deg), tan^2(36 deg):', sp.simplify(sp.tan(2 * sp.pi / 5) ** 2 - (5 + 2 * sp.sqrt(5))) == 0, sp.simplify(sp.tan(sp.pi / 5) ** 2 - (5 - 2 * sp.sqrt(5))) == 0, '; x^2 - 20x + 80: x = 10 +- 2 sqrt5; x^2 - 24x + 16: x = 12 +- 8 sqrt2')
upq = [f for f, _ in sp.factor_list(tabs[('up (charge +2/3, one colour)', 'joining roots v = 1 and movers w = t')][3])[1] if f.has(t_)]
for nmA, tv in (('sin: t = 2/sqrt5', 2 / sp.sqrt(5)), ('tan = e^phi: t = sqrt(2/3)', sp.sqrt(sp.Rational(2, 3)))):
    say(f'    up with movers, exact mass^2/v^2, {nmA}:', [str(sp.sqrtdenest(sp.radsimp(sp.simplify(z)))) for f in upq for z in sp.solve(f.subs(t_, tv), xx)])
# signs of the amounts: another sign convention of the bracket = other signs of 'equal' amounts
eps_keep = eps
random.seed(1988); o1 = list(range(8)); random.shuffle(o1); fl = {r: random.choice((1, -1)) for r in ROOTS}
eps = make_eps(o1, fl)
say('  (ii) the same with another sign convention of the bracket (a random order of the nodes and random signs of the 240 root vectors): "equal amounts" then means other relative signs.')
tabs2 = all_tables('other sign')
say('    same polynomials as with the standard sign:', {f'{k[0]} / {k[1]}': sp.expand(tabs[k][3] - tabs2[k][3]) == 0 for k in tabs})
say('    other-sign polynomials, joining roots only:', {k[0]: str(tabs2[k][3]) for k in tabs2 if 'only' in k[1]})
eps = eps_keep
# (iii) two mirrors
say('  (iii) with two mirrors (three generations kept; sectors as in run 1966/1968: Q, e^c: i and 1; u^c, five-bars: -i and 1). Only joining amounts enter these tables: the ratios are pure numbers, the same for sin, tan, e^phi.')
UALL, DALL, EALL = tables({LB0[p]: KSYM[p] for p in PAIRS})
def masses(poly):
    p = sp.Poly(sp.expand(poly), xx); out = []
    for f, m in p.factor_list()[1]:
        if f.degree() <= 2:
            for z in sp.roots(f): out.append((float(sp.N(z)), str(sp.sqrtdenest(sp.sqrt(z))) + (f' (x{m})' if m > 1 else '')))
        else:
            for z in f.nroots(n=20): out.append((float(sp.re(z)), f'{float(sp.sqrt(abs(sp.re(z)))):.8f}' + (f' (x{m})' if m > 1 else '')))
    return [t for _, t in sorted(out, reverse=True)]
# no mirrors, the charged tables between the two hands only, all relative signs of the ten equal amounts
def svals(M):
    return tuple(round(float(x), 5) for x in sorted(np.linalg.svd(np.array(M.tolist(), dtype=complex), compute_uv=False), reverse=True))
spN = Counter()
for sg in itertools.product((1, -1), repeat=9):
    phi = {p: sp.Integer(s_) for p, s_ in zip(PAIRS, (1,) + sg)}
    spN[(svals(subsK(UALL, phi)), svals(subsK(DALL, phi)), svals(subsK(EALL, phi)))] += 1
say(f'  (ii b) no mirrors, the 5 x 5 table Q with u^c and the 5 x 10 tables Q with d^c, e^c with the doublets, all 512 relative signs of ten equal amounts (digits): {len(spN)} different spectra (masses / v):')
for k, n in sorted(spN.items(), key=lambda kv: -kv[1]): say(f'      {n} x: up {k[0]}; down {k[1]}; lepton {k[2]}')
for (P1, P2) in ((('1', '2'), ('3', '4')), (('1', '4'), ('2', '3'))):
    n1, n2 = mirror(*P1), mirror(*P2); two = [(n1, 4), (n2, 4)]
    sQ, sU, sQD, sDC, sEC, sLM = (sector_basis(two, st) for st in (QU, UC, QD, DC, EC, LM))
    Qk, Uk, QDk, DCk, ECk, LMk = keep(sQ, KQ_), keep(sU, KU_), keep(sQD, KQ_), keep(sDC, KU_), keep(sEC, KQ_), keep(sLM, KU_)
    gn = [gname(v) for _, v in Qk]
    UpA, DnA, LeA = proj(UALL, QU, UC, Qk, Uk), proj(DALL, QD, DC, QDk, DCk), proj(EALL, EC, LM, ECk, LMk)
    kleft = [k for k in PN if k not in P1 + P2][0]
    say(f'    mirrors {"".join(P1)}, {"".join(P2)}; generations {gn}:')
    cases = [('ALL TEN amounts = v', {p: sp.Integer(1) for p in PAIRS})]
    for Jp in (P1, (P1[0], P2[0]), tuple(sorted((P1[0], kleft), key=IDX.get))):
        c = 'A' if Jp in (P1, P2) else 'C' if kleft in Jp else 'B'
        cases.append((f'class {c}: v on the joining pair {"".join(Jp)} and on the two mirror pairs only', {Jp: sp.Integer(1), P1: sp.Integer(1), P2: sp.Integer(1)}))
    for nmC, phi in cases:
        U_, D_, E_ = cl(subsK(UpA, phi)), cl(subsK(DnA, phi)), cl(subsK(LeA, phi))
        su, sd, sl = spec(U_), spec(D_), spec(E_)
        say(f'      {nmC}: ranks (up, down, lepton) {(crank(U_), crank(D_), crank(E_))}; up mass^2: {su}; down: {sd}; lepton: {sl}')
        say(f'         masses / v: up {masses(su)}; down {masses(sd)}; lepton {masses(sl)}')
        if nmC.startswith('ALL'):
            say(f'         up table: {[[str(x) for x in U_.row(i)] for i in range(U_.rows)]}')
    # signs: all 2^10 sign choices of the ten equal amounts, up type only (numbers)
    specs = Counter()
    for sg in itertools.product((1, -1), repeat=9):
        phi = {p: sp.Integer(s) for p, s in zip(PAIRS, (1,) + sg)}
        U_ = subsK(UpA, phi); D_ = subsK(DnA, phi)
        Gu = np.array((U_ * U_.H).applyfunc(sp.nsimplify).tolist(), dtype=complex); Gd = np.array((D_ * D_.H).applyfunc(sp.nsimplify).tolist(), dtype=complex)
        specs[(tuple(round(float(x), 5) for x in sorted(np.sqrt(np.abs(np.linalg.eigvalsh(Gu))), reverse=True)), tuple(round(float(x), 5) for x in sorted(np.sqrt(np.abs(np.linalg.eigvalsh(Gd))), reverse=True)))] += 1
    say(f'      all 512 choices of the relative signs of the ten equal amounts (digits): {len(specs)} different (up, down) spectra:')
    for k, n in sorted(specs.items(), key=lambda kv: -kv[1]): say(f'         {n} x: up {k[0]}, down {k[1]}')
say(f'  [{time.time() - T0:.0f} s]')

# =============================================================================================== 6
say('\n=== 6. Does any of it depend on the generation? ===')
gt = defaultdict(lambda: defaultdict(set))
for r in ROOTS:
    if cls(r) != 'matter': continue
    gt[TL[r].kind][places(r)].add((CNT[r], abs(Tt(FR[r])), str(s2f(FR[r])), F4[r][1]))
say('  tick\'s labels, by kind and place(s): (class of the day, |T|, |s|^2, Q_4):')
for k, d in sorted(gt.items()):
    say(f'    {k}: class the same at every place: {len(set(c for v in d.values() for (c, _, _, _) in v)) == 1}; (|T|, |s|^2, Q_4) the same at every place: {len(set(frozenset((a, b, c) for (_, a, b, c) in v) for v in d.values())) == 1}')
    for p, v in sorted(d.items(), key=lambda kv: [IDX[x] for x in kv[0]]): say(f'       {"".join(p)}: {sorted(v)}')
go = defaultdict(lambda: defaultdict(set))
for r in MAT128: go[OL[r].kind.lstrip('-')][abs(OL[r].generation)].add((CNT[r], abs(inner(r, BVEC)), abs(Tt(FR[r])), F4[r][1]))
say('  older labels, by kind and copy: (class of the day, |f|, |T|, Q_4):')
for k, d in sorted(go.items()):
    say(f'    {k}: ' + '; '.join(f'copy {g}: {sorted(v)}' for g, v in sorted(d.items())))
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
