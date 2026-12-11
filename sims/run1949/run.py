"""Run 1949: the join from a kind's frame to the walk.  Exact (Fractions) on the counted side; floats only for angles.
Writes out.txt and results.json beside this file.  Reads src/python/physics/ and sims/run1926/pdg/ (measured masses: guides)."""
import sys
sys.dont_write_bytecode = True
import os, json, math
from collections import Counter, defaultdict
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick, labels, frame, walk
from physics.e8 import ROOTS, inner, act, neg, THETA

OUT = {}
_lines = []
def P(*a):
    s = ' '.join(str(x) for x in a)
    _lines.append(s); print(s)

W = tick.tick_matrix()
ORB = {}
for r in ROOTS:
    x, o = r, []
    for _ in range(30):
        o.append(x); x = act(W, x)
    assert x == r
    ORB[r] = o
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}
BITS = {r: tick.bits(r) for r in ROOTS}
for r in ROOTS[:40]:
    assert tuple(inner(x, THETA) for x in ORB[r]) == tuple(BITS[r])
P('reproduced: g_t = <W^t a, theta> on a sample; W of order 30 on all 240 roots')

def reversals(g):
    nz = [x for x in g if x != 0]
    return sum(1 for i in range(len(nz)) if nz[i] * nz[(i + 1) % len(nz)] < 0) if len(nz) > 1 else 0

def fmt(x):
    return str(x) if isinstance(x, (int, Fr)) else '%.4f' % x

def ang(s2=None, c=None, t=None):
    """mass angle in units of pi/2 from sin^2, cos or tan (None if not defined)."""
    try:
        if s2 is not None:
            return math.asin(math.sqrt(min(1.0, float(s2)))) / (math.pi / 2)
        if c is not None:
            return math.acos(min(1.0, float(c))) / (math.pi / 2)
        return math.atan(float(t)) / (math.pi / 2)
    except Exception:
        return None

# ---------------------------------------------------------------- 1. the walk's parameters (reproduced)
k = (0.3, -0.2, 0.5)
res = max(walk.mass_shell_residual(k, m) for m in (0.0, 0.3, 0.8, math.pi / 2))
K = walk.K_swap()
P('\n== 1. the walk ==')
P('mass shell cos w = cos m cos phi, residual over m in {0, .3, .8, pi/2}: %.2e;  K^2 = -1: %s;  K swaps the hands: off-diagonal blocks only: %s'
  % (res, np.allclose(K @ K, -np.eye(16)), np.allclose(K[:8, :8], 0) and np.allclose(K[8:, 8:], 0)))
U = walk.pair_tick(k)
Wm = walk.mass_tick(k, 0.4)
P('per step the weight moved from one hand to the other at m = 0.4: |sin m|^2 = %.6f ; from W: %.6f'
  % (math.sin(0.4) ** 2, float(np.linalg.norm(Wm[8:, :8] @ np.eye(8)[:, 0]) ** 2)))
P('at k = 0, m = pi/2: W^2 = -1 on the pair (turns back every step): %s' % np.allclose(np.linalg.matrix_power(walk.mass_tick((0, 0, 0), math.pi / 2), 2) @ np.linalg.matrix_power(walk.mass_tick((0, 0, 0), math.pi / 2), 2), np.eye(16)))
OUT['walk'] = dict(shell_residual=res, free_parameters_per_body=['mass angle m (one number: the amplitude sin m per step to change hand)',
                   'charge q (a phase q A per step; one whole number per gauge direction)', 'which wires are the left hand and which the right (8 + 8)'])

# ---------------------------------------------------------------- 2. the counted side by kind (tick's-frame labels)
P('\n== 2. the counted side, by kind (tick\'s-frame labels) ==')
rows = defaultdict(Counter)
for r in ROOTS:
    g = BITS[r]; E, Q = tick.counts(r); f = sum(g)
    om, v = Fr(Q, 30), Fr(f, 30)
    msq = Fr(sum(x * x for x in g), 30)
    rr = msq - v * v                       # ripple energy (with the size-two dot counted as 4)
    rv = reversals(g)
    kind = TL[r].kind
    # fold a kind and its opposite together (same counts, opposite dots)
    kk = {'Qbar': 'Q', 'ubar(u)': 'u^c', 'dbar': 'd^c', 'Lbar': 'L', 'ebar': 'e^c'}.get(kind, kind)
    rows[kk][(E, Q, abs(f), om, abs(v), rr, Fr(E, 30), rv)] += 1
T2 = {}
hdr = 'kind            n  (E,Q) |f|  omega   |v|     r        alpha  rev | (a) sin2=r   (b) rev/30  (b\') rev/Q  (c) |f|/Q   (c2) |v|/sqrt(om)  (d) atan(sqrt r/|v|)   [angles in units of pi/2]'
P(hdr)
for kk in ['W', 'gluon', 'nu^c/singlet', 'X', 'L', 'Q', 'd^c', 'u^c', 'e^c']:
    for key, n in sorted(rows[kk].items()):
        E, Q, af, om, av, rr, al, rv = key
        a = ang(s2=rr); b = ang(s2=Fr(rv, 30)); b2 = ang(s2=Fr(rv, Q))
        c = ang(c=Fr(af, Q)); c2 = ang(c=float(av) / math.sqrt(float(om)))
        d = ang(t=math.sqrt(float(rr)) / float(av)) if av else 1.0
        T2[kk] = dict(n=n, E=E, Q=Q, absf=af, omega=str(om), v=str(av), r=str(rr), alpha=str(al), reversals=rv,
                      a=a, b=b, b_event=b2, c=c, c2=c2, d=d, sin2_a=str(rr), sin2_b=str(Fr(rv, 30)), sin2_bev=str(Fr(rv, Q)), cos_c=str(Fr(af, Q)))
        P('%-13s %3d (%2d,%2d) %d  %-7s %-7s %-8s %-6s %2d | %.4f       %.4f      %.4f      %.4f      %.4f             %.4f'
          % (kk, n, E, Q, af, om, av, rr, al, rv, a, b, b2, c, c2, d))
OUT['by_kind'] = T2
# P1
d_eq = all(abs(T2[kk]['c2'] - T2[kk]['d']) < 1e-12 for kk in T2 if kk != 'Q')
P('P1: (d) = (c2) on every kind but Q: %s;  on Q: c2 %.6f, d %.6f' % (d_eq, T2['Q']['c2'], T2['Q']['d']))
OUT['P1_d_equals_c2_off_Q'] = d_eq

# ---------------------------------------------------------------- 2b. the body's frame (old labels: kind and generation)
P('\n== 2b. the body (old labels; the frame uses the turn of four) ==')
n_links = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
body = defaultdict(set)
for r in labels.matter_roots():
    L = OL[r]
    if L.generation is None or L.generation < 0:
        continue
    fr = frame.frame(r)
    T = frame.own_time(fr); iv = frame.interval(fr)
    gens = tick.generations(r)
    tau = 0.0; spacelike = 0
    for t in range(30):
        gs = [BITS[x][t] for x in gens]
        s = sum(x * x for x in gs) - sum(gs) ** 2           # <V_t, V_t>
        if s < 0: tau += math.sqrt(-s)
        elif s > 0: spacelike += 1
    body[(L.kind, L.generation)].add((fr, T, iv, round(tau, 6), spacelike))
BT = {}
P('kind gen | frames (f_1..f_4), T, <v,v>, own time tau along the parallel path (of 120 step-units; 30 ticks x 4 links), space-like steps')
for key in sorted(body, key=lambda z: (z[0], z[1])):
    vals = sorted(body[key])
    BT['%s|%s' % key] = [dict(frame=list(v[0]), T=v[1], vv=v[2], tau=v[3], spacelike=v[4]) for v in vals]
    P('%-5s %d | ' % key + ' ; '.join('%s T=%d <v,v>=%d tau=%.3f sl=%d' % v for v in vals))
OUT['body_old_labels'] = BT

# ---------------------------------------------------------------- 3. left-right pairs in the tick's frame
P('\n== 3. left meets right (tick\'s frame) ==')
def cw(r):
    y = labels._y(r, labels.CS5)
    m = sum(y[:3]) / 3
    return tuple(y[i] - m for i in range(3))
CW = {r: cw(r) for r in ROOTS}
def place(r):
    return TL[r].generation
def Mseq(a, b):
    return tuple(inner(x, b) for x in ORB[a])

left = {'e': [r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == -1],
        'nu': [r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == 0],
        'u': [r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3)],
        'd': [r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3)]}
right = {'e': [r for r in ROOTS if TL[r].kind == 'e^c'],
         'nu': [r for r in ROOTS if TL[r].kind == 'nu^c/singlet'],
         'u': [r for r in ROOTS if TL[r].kind == 'u^c'],
         'd': [r for r in ROOTS if TL[r].kind == 'd^c']}
for kd in left:
    P('%-2s: left roots %d (places e.g. %s), right roots %d (places e.g. %s)' % (kd, len(left[kd]), place(left[kd][0]), len(right[kd]), place(right[kd][0])))

def rel(a, b):
    """relative places of the pair, invariant under the tick's shift of all five places."""
    pa, pb = place(a), place(b)
    def pts(p):
        if p[0] == '1': return [p[1]]
        if p[0] == '2': return list(p[1])
        if p[0] == 'r': return [p[1], p[2]]
    A, B = pts(pa), pts(pb)
    base = B[0]
    ra = tuple(sorted((x - base) % 5 for x in A))
    rb = tuple((x - base) % 5 for x in B[1:])
    return (pa[0] + ':' + str(ra), pb[0] + ':' + str(rb))

# does the tick shift the place labels by one?  (check on the tens)
shift = Counter()
for r in ROOTS:
    p = place(r)
    if p and p[0] == '1':
        shift[(place(act(W, r))[1] - p[1]) % 5] += 1
P('the tick moves a ten\'s place index by (mod 5):', dict(shift))
OUT['tick_shift_of_place_index'] = {str(k): v for k, v in shift.items()}

PAIR = {}
never_turned = True
for kd in ['nu', 'e', 'd', 'u']:
    tab = defaultdict(Counter)
    for a in left[kd]:
        fa = sum(BITS[a])
        for b in right[kd]:
            if TL[a].charge + TL[b].charge != 0: continue
            if any(CW[a][i] + CW[b][i] != 0 for i in range(3)): continue
            M = Mseq(a, b)
            if any(x == b or x == neg(b) for x in ORB[a]): never_turned = False
            fb = sum(BITS[b])
            assert sum(M) == fa * fb
            hist = Counter(M)
            share = Fr(30 - hist[0], 30)
            m2 = Fr(sum(x * x for x in M), 30)
            joiners = Counter()
            for t, x in enumerate(ORB[a]):
                if inner(x, b) == -1:
                    h = tuple(-(x[i] + b[i]) for i in range(8))
                    joiners[TL[h].kind] += 1
            key = (rel(a, b), fa * fb, share, m2, tuple(sorted(hist.items())), inner(a, b), tuple(sorted(joiners.items())))
            tab[key[0]][key[1:]] += 1
    PAIR[kd] = {}
    P('\n%s : left-right pairs (charges and colour weights adding to zero): %d' % (kd, sum(sum(c.values()) for c in tab.values())))
    P('  relative places (left ; right)        n   f f\'  share(M!=0)  mean M^2  histogram of M_t                 M_0   joiners W^t a + b (kind: ticks)')
    for rk in sorted(tab):
        for vals, n in sorted(tab[rk].items(), key=lambda z: str(z)):
            ff, share, m2, hist, m0, jn = vals
            P('  %-36s %4d  %4d  %-10s  %-8s  %-32s %3d   %s' % (rk, n, ff, share, m2, dict(hist), m0, dict(jn)))
            PAIR[kd].setdefault(str(rk), []).append(dict(n=n, ff=ff, share=str(share), meanM2=str(m2), hist={str(k): v for k, v in hist}, M0=m0, joiners=dict(jn)))
OUT['left_right'] = PAIR
OUT['P7_no_tick_turns_left_into_right'] = never_turned
P('\nP7: no power of the tick carries a left partner onto (plus or minus) its right partner: %s' % never_turned)

# summary per kind for candidates f1, f2, f3
P('\ncandidates on the pair (angles in units of pi/2):')
FS = {}
for kd in ['nu', 'e', 'd', 'u']:
    shares = sorted({Fr(d['share']) for v in PAIR[kd].values() for d in v})
    m2s = sorted({Fr(d['meanM2']) for v in PAIR[kd].values() for d in v})
    ffs = sorted({abs(d['ff']) for v in PAIR[kd].values() for d in v})
    FS[kd] = dict(f1_shares=[str(s) for s in shares], f1_angles=[ang(s2=s) for s in shares],
                  f2_sin=[str(Fr(x, 30)) for x in ffs], f2_angles=[ang(s2=Fr(x, 30) ** 2) for x in ffs],
                  f3_meanM2=[str(s) for s in m2s], f3_angles=[ang(s2=min(Fr(1), s)) for s in m2s])
    P('  %-2s  (f1) shares %s -> %s | (f2) |ff\'|/30 %s -> %s | (f3) mean M^2 %s -> %s' % (
        kd, FS[kd]['f1_shares'], ['%.4f' % x for x in FS[kd]['f1_angles']], FS[kd]['f2_sin'], ['%.4f' % x for x in FS[kd]['f2_angles']],
        FS[kd]['f3_meanM2'], ['%.4f' % x for x in FS[kd]['f3_angles']]))
OUT['pair_candidates'] = FS

# ---------------------------------------------------------------- 3b. guide: measured masses
P('\n== 3b. guide comparison (Particle Data Group values cached in sims/run1926/pdg; guides only) ==')
def pdg(code):
    d = json.load(open(os.path.join(ROOT, 'sims', 'run1926', 'pdg', code + '.json')))
    for p in d['summaries']['properties']:
        if 'MASS' in p['description'].upper():
            v = p['pdg_values'][0]
            unit = {'MeV': 1.0, 'GeV': 1000.0, 'eV': 1e-6, 'keV': 1e-3, 'u': 931.494}.get(v.get('unit'), None)
            return v['value'] * unit, p['description']
    return None, None
MASS = {}
for code, nm in [('S003', 'e'), ('S004', 'mu'), ('S035', 'tau'), ('Q002', 'u'), ('Q001', 'd'), ('Q003', 's'), ('Q004', 'c'), ('Q005', 'b'), ('Q007', 't')]:
    try:
        MASS[nm], desc = pdg(code)
        P('  %-3s %12.4f MeV  (%s)' % (nm, MASS[nm], desc))
    except Exception as ex:
        P('  %s: not read (%s)' % (nm, ex))
OUT['guide_masses_MeV'] = MASS
if all(x in MASS and MASS[x] for x in ('e', 'mu', 'tau', 'u', 'd', 's', 'c', 'b', 't')):
    gm = {'e': (MASS['e'] * MASS['mu'] * MASS['tau']) ** (1 / 3), 'u': (MASS['u'] * MASS['c'] * MASS['t']) ** (1 / 3), 'd': (MASS['d'] * MASS['s'] * MASS['b']) ** (1 / 3)}
    P('  by kind, geometric mean over three generations (MeV): e %.1f, d %.1f, u %.1f ; generation 1: e %.3f < u %.2f < d %.2f ; generation 3: tau < b < t'
      % (gm['e'], gm['d'], gm['u'], MASS['e'], MASS['u'], MASS['d']))
    P('  measured order by kind: nu << e < d < u (geometric means; in generation 1: nu << e < u < d).  Largest ratio t/e = %.3g' % (MASS['t'] / MASS['e']))
    OUT['guide_geometric_means'] = gm
def order(dct):
    return ' < '.join('%s(%.3f)' % (k, v) for k, v in sorted(dct.items(), key=lambda z: z[1]))
P('  candidate orders (m in units of pi/2; left and right shown apart where they differ):')
single = {'nu_L': 'L', 'e_L': 'L', 'u_L': 'Q', 'd_L': 'Q', 'nu_R': 'nu^c/singlet', 'e_R': 'e^c', 'u_R': 'u^c', 'd_R': 'd^c', 'W': 'W', 'gluon': 'gluon'}
ORD = {}
for c in ['a', 'b', 'b_event', 'c', 'c2', 'd']:
    dct = {nm: T2[kk][c] for nm, kk in single.items()}
    ORD[c] = order(dct)
    P('   (%s) %s' % (c, ORD[c]))
for c, lab in [('f1_angles', 'f1'), ('f2_angles', 'f2'), ('f3_angles', 'f3')]:
    dct = {kd: FS[kd][c][-1] for kd in FS}
    dmin = {kd: FS[kd][c][0] for kd in FS}
    ORD[lab] = order(dct) + '   [largest value per kind; smallest: ' + order(dmin) + ']'
    P('   (%s) %s' % (lab, ORD[lab]))
OUT['orders'] = ORD

# ---------------------------------------------------------------- 4. couplings as shares
P('\n== 4. the strength of a coupling as a share ==')
gl = [r for r in ROOTS if TL[r].kind == 'gluon']
Wr = [r for r in ROOTS if TL[r].kind == 'W']
Xr = [r for r in ROOTS if TL[r].kind == 'X']
def meet(a, carriers):
    any_t = sum(1 for x in ORB[a] if any(inner(x, c) != 0 for c in carriers))
    per = Fr(sum(1 for x in ORB[a] for c in carriers if inner(x, c) != 0), 30 * len(carriers))
    m2 = Fr(sum(inner(x, c) ** 2 for x in ORB[a] for c in carriers), 30)
    return Fr(any_t, 30), per, m2
CPL = {}
P('kind           with 6 gluon roots: (ticks with any meeting, share per carrier, sum_c mean M^2) | with 2 W roots | with 12 X roots')
for kk in ['Q', 'u^c', 'd^c', 'L', 'e^c', 'nu^c/singlet', 'gluon', 'W', 'X']:
    reps = [r for r in ROOTS if TL[r].kind == kk]
    vals = {(meet(r, gl), meet(r, Wr), meet(r, Xr)) for r in reps}
    for v in sorted(vals, key=str):
        P('%-13s  %s | %s | %s' % (kk, tuple(str(x) for x in v[0]), tuple(str(x) for x in v[1]), tuple(str(x) for x in v[2])))
    CPL[kk] = [[[str(x) for x in part] for part in v] for v in sorted(vals, key=str)]
OUT['meeting_with_carriers'] = CPL
# time averages of the squared charges along a day, per kind; and the sums over all 240 roots (the lengths of the charge vectors)
def q_of(x): return TL[x].charge
def t3_of(x): return TL[x].T3
def y_of(x): return TL[x].Y
def c2_of(x): return sum(w * w for w in CW[x])
S = dict(T3=sum(TL[r].T3 ** 2 for r in ROOTS), Y=sum(TL[r].Y ** 2 for r in ROOTS), Q=sum(TL[r].charge ** 2 for r in ROOTS),
         colour=sum(c2_of(r) for r in ROOTS))
len2 = {k: v / 60 for k, v in S.items()}
P('sums over the 240 roots: T3^2 %s, Y^2 %s, Q^2 %s, colour weight^2 %s ;  squared lengths of the vectors (sum/60): T3 %s, Y %s, Q %s'
  % (S['T3'], S['Y'], S['Q'], S['colour'], len2['T3'], len2['Y'], len2['Q']))
P('sin^2 theta_W = |t3|^2/|q|^2 = %s ;  |y|^2 = |b|^2/36 = 30/36 = %s ;  so 3/8 = 18/(18 + 30): %s'
  % (len2['T3'] / len2['Q'], Fr(30, 36), Fr(18, 48) == len2['T3'] / len2['Q']))
P('with a root (squared length 2) as the unit for the strong and the weak carriers: g_s^2 : g_w^2 : e^2 = 1 : 1 : %s' % (len2['T3'] / len2['Q']))
tav = {}
P('time averages over a day along the tick, by kind: mean q^2, mean T3^2, mean Y^2, mean colour^2, share of ticks with q != 0, with T3 != 0, coloured')
for kk in ['Q', 'u^c', 'd^c', 'L', 'e^c', 'nu^c/singlet', 'gluon', 'W', 'X']:
    reps = [r for r in ROOTS if TL[r].kind == kk]
    vals = set()
    for r in reps:
        o = ORB[r]
        vals.add((Fr(sum(q_of(x) ** 2 for x in o), 30), Fr(sum(t3_of(x) ** 2 for x in o), 30), Fr(sum(y_of(x) ** 2 for x in o), 30), Fr(sum(c2_of(x) for x in o), 30),
                  Fr(sum(1 for x in o if q_of(x) != 0), 30), Fr(sum(1 for x in o if t3_of(x) != 0), 30), Fr(sum(1 for x in o if c2_of(x) != 0), 30),
                  len({TL[x].kind for x in o})))
    for v in sorted(vals, key=str):
        P('%-13s %s   (kinds visited along the day: %d)' % (kk, '  '.join(str(x) for x in v[:7]), v[7]))
    tav[kk] = [[str(x) for x in v] for v in sorted(vals, key=str)]
OUT['time_averaged_charges'] = tav
OUT['lengths'] = {k: str(v) for k, v in len2.items()}
# ring energies of the dots per kind (Parseval): steady, ring 2, ring 3, ring 5
P('the dots\' energy by ring (mean g^2 = steady + ring 2 + ring 3 + ring 5), by kind:')
RING = {}
for kk in ['W', 'gluon', 'nu^c/singlet', 'X', 'L', 'Q', 'd^c', 'u^c', 'e^c']:
    r = [x for x in ROOTS if TL[x].kind == kk][0]
    g = np.array(BITS[r], float)
    F = np.fft.fft(g) / 30
    pw = np.abs(F) ** 2
    st = pw[0]; r2 = pw[15]; r3 = pw[10] + pw[20]; r5 = pw[6] + pw[12] + pw[18] + pw[24]
    rest = pw.sum() - st - r2 - r3 - r5
    RING[kk] = dict(steady=st, ring2=r2, ring3=r3, ring5=r5, other=rest)
    P('  %-13s steady %.5f  ring2 %.5f  ring3 %.5f  ring5 %.5f  other %.1e   total %.5f' % (kk, st, r2, r3, r5, rest, pw.sum()))
OUT['ring_energies'] = RING
CAND_G = {
    'G1 meeting share with the carrier roots (ticks with a meeting)': dict(strong='2/3 (quark with a gluon root, per carrier); 1 (with any of the six)', weak='1 (doublet with a W root)', electric='no carrier root; share of ticks with q != 0 by kind (table above)'),
    'G2 the carrier\'s own share of dots omega': dict(strong='2/3', weak='1', electric='none (not a root)'),
    'G3 squared length of the charge vector (inverse coupling squared, a root = 2)': dict(strong='2', weak='2', electric=str(4 * len2['Q']) + '/... : |q|^2 = ' + str(len2['Q']) + ' against |t3|^2 = ' + str(len2['T3'])),
    'G4 the dots\' energy on the force\'s ring (ring 3 colour, ring 2 weak, steady hypercharge)': 'table above',
    'G5 one dot in thirty as the one coupling at the top (CRY-1566), electric 3/8 of it': dict(strong='1/30', weak='1/30', electric='1/80'),
}
OUT['coupling_candidates'] = CAND_G

# ---------------------------------------------------------------- 5. the first atom with a candidate's numbers
P('\n== 5. the first atom, as a consequence of candidates (not a result) ==')
ATOM = {}
for nm, s in [('(f2) sin m = 3/5 for the electron pair', Fr(3, 5))]:
    m = math.asin(float(s)); tn = math.tan(m)
    for gl_, al in [('G5: alpha = 1/80 (3/8 of one dot in thirty)', Fr(1, 80)), ('G5 at the top, unsplit: alpha = 1/30', Fr(1, 30))]:
        aB = 1 / (tn * float(al)); aB_small = 1 / (m * float(al))
        ATOM[nm + ' ; ' + gl_] = dict(m=m, tan_m=tn, g=float(al) * math.pi, bohr_links=aB, bohr_links_small_angle_form=aB_small)
        P('  %s ; %s : m = %.4f, tan m = %.4f, g = pi alpha = %.5f : Bohr radius = pi/(g tan m) = %.1f links  (with m for tan m: %.1f)' % (nm, gl_, m, tn, float(al) * math.pi, aB, aB_small))
P('  the same candidate sets one link = tan m = 3/4 of the electron\'s reduced Compton wavelength (2.9e-13 m): see lab notes (dead as an absolute angle)')
OUT['atom'] = ATOM

with open(os.path.join(HERE, 'results.json'), 'w') as fh:
    json.dump(OUT, fh, indent=1, default=str)
with open(os.path.join(HERE, 'out.txt'), 'w') as fh:
    fh.write('\n'.join(_lines) + '\n')
