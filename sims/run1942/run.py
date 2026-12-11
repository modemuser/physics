import sys, os, itertools, json
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
import numpy as np
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from physics import e8, tick, labels
HERE = os.path.dirname(os.path.abspath(__file__))
out = open(os.path.join(HERE, 'results.txt'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n')

ROOTS = e8.ROOTS
neg = lambda r: tuple(-x for x in r)
classes = defaultdict(list)
for r in ROOTS: classes[tick.counts(r)].append(r)
G = {r: np.array(tick.bits(r), float) for r in ROOTS}
# P1
P('P1 g(-r) = -g(r) all roots:', all((G[neg(r)] == -G[r]).all() for r in ROOTS),
  '| same support:', all(((G[neg(r)] != 0) == (G[r] != 0)).all() for r in ROOTS))

def Rseq(g):  # R(s) = (1/30) sum g_t g_{t+s}
    return np.array([np.dot(g, np.roll(g, -s)) / 30 for s in range(30)])
def chsh_best(E):  # E(d), d=a-b mod 30 ; maximise E(a-b)+E(a-b')+E(a'-b)-E(a'-b')
    best = -9; arg = None
    for a, a2, b, b2 in itertools.product(range(30), repeat=4) if False else []:
        pass
    # reduce: shifts only matter by differences; fix a=0
    Ev = np.array(E)
    for a2 in range(30):
        for b in range(30):
            for b2 in range(30):
                v = Ev[(0 - b) % 30] + Ev[(0 - b2) % 30] + Ev[(a2 - b) % 30] - Ev[(a2 - b2) % 30]
                if v > best: best, arg = v, (0, a2, b, b2)
    return best, arg

def classical(r):
    g = G[r]; gmax = np.abs(g).max()
    R = Rseq(g)
    # closed form check of R (CRY-1556): f/30 mean squared etc.
    f = g.sum() / 30
    # N1: outcomes g/gmax, E = -R/gmax^2
    s1, arg = chsh_best(-R / gmax**2)
    # N2: E = -R/R(0)
    s2, _ = chsh_best(-R / R[0])
    # sign outcomes sgn(g): 0 on empty
    sg = np.sign(g); Rs = Rseq(sg)
    s3, _ = chsh_best(-Rs)
    return s1, s2, s3, gmax

def entropy(p):
    p = np.array([x for x in p if x > 0]); return float(-(p * np.log(p)).sum())

def qS(w):  # lower bound from two largest weights
    w = sorted(w, reverse=True)
    a, b = w[0], w[1]; t = a + b
    a, b = a / t, b / t
    return 2 * np.sqrt(1 + 4 * a * b)

rows = []
P('\nclass (E,Q) n | gmax | classical S_max N1 (max over roots, min) | N2 | sgn | quantum 2sqrt(1+4aw) | outcomes joint | entropy | rank | Schmidt-bound S')
for cl, rs in sorted(classes.items()):
    E, Q = cl; al, om = E / 30, Q / 30
    res = [classical(r) for r in rs]
    # cache by bit sequence class to save time: fine, small
    s1 = [x[0] for x in res]; s2 = [x[1] for x in res]; s3 = [x[2] for x in res]
    gm = sorted(set(x[3] for x in res))
    # joint record
    ents = []; ranks = []; qb = []; jn = []
    for r in rs:
        g = G[r]; cnt = Counter(zip(g.astype(int), (-g).astype(int)))
        pw = [v / 30 for v in cnt.values()]
        ents.append(entropy(pw)); ranks.append(len(pw)); qb.append(qS(pw)); jn.append(sorted(cnt.items()))
    quant = 2 * np.sqrt(1 + 4 * al * om)
    P(cl, len(rs), '| gmax', gm, '| N1 max %.4f min %.4f' % (max(s1), min(s1)), '| N2 max %.4f min %.4f' % (max(s2), min(s2)),
      '| sgn max %.4f' % max(s3), '| quantum %.4f' % quant, '| entropy %.4f..%.4f' % (min(ents), max(ents)), '| rank', sorted(set(ranks)),
      '| Schmidt-bound S %.4f..%.4f' % (min(qb), max(qb)), '| shannon(alpha,omega) %.4f' % entropy([al, om]))
    rows.append(dict(cls=cl, n=len(rs), N1=max(s1), N2=max(s2), sgn=max(s3), quant=quant))
P('all N1 <= 2 (tol 1e-9):', all(r['N1'] <= 2 + 1e-9 for r in rows), ' all sgn<=2:', all(r['sgn'] <= 2 + 1e-9 for r in rows))
P('classes with N1 == 2:', [r['cls'] for r in rows if abs(r['N1'] - 2) < 1e-9], ' N2 > 2:', [r['cls'] for r in rows if r['N2'] > 2 + 1e-9])

# joint distribution examples
P('\nJoint record example per class (value pair counts of (g(chi), g(-chi))):')
for cl, rs in sorted(classes.items()):
    r = rs[0]; cnt = Counter(zip(G[r].astype(int), (-G[r]).astype(int)))
    P(cl, dict(sorted(cnt.items())))

# autocorrelation closed form check and ring phases for one root per class
P('\nDFT of bits per class (first root): |c_k|^2 by period, phases (arg) of c_2,c_3,c_5; same for -root (phase + pi)')
for cl, rs in sorted(classes.items()):
    r = rs[0]; c = np.fft.fft(G[r]) / 30
    # period 2: k=15; period 3: k=10,20; period 5: k=6,12,18,24
    ph = {k: round(float(np.angle(c[k])), 4) for k in (15, 10, 6, 12)}
    P(cl, 'f/30=%.4f' % c[0].real, '|c15|^2=%.4f |c10|^2=%.4f |c6|^2=%.4f |c12|^2=%.4f' % (abs(c[15])**2, abs(c[10])**2, abs(c[6])**2, abs(c[12])**2), 'phases', ph)
    # verify R closed form: R(s) = sum_k |c_k|^2 cos(2 pi k s/30)
    R = Rseq(G[r]); Rc = np.array([sum(abs(c[k])**2 * np.cos(2*np.pi*k*s/30) for k in range(30)) for s in range(30)])
    assert np.allclose(R, Rc)
P('R closed-form (DFT) check passed for all classes')

# phase differences among a class's roots: do the roots of a class share phases mod shifts?
P('\nphase spread of c_5-ring (arg c_6 - 6*(shift)) not tested; distinct dot sequences per class up to cyclic shift:')
for cl, rs in sorted(classes.items()):
    seqs = set()
    for r in rs:
        g = tuple(G[r].astype(int)); seqs.add(min(g[i:] + g[:i] for i in range(30)))
    P(cl, len(seqs), 'sequences up to shift')

# 5 other pairs
def pair_stats(name, pairs):
    best = []; ents = []; rk = Counter(); cls = Counter()
    for r, s in pairs:
        gr, gs = G[r], G[s]
        cr = np.correlate  # not used
        # classical CHSH with outcome g/gmax each, joint over t with shifts: E(a,b)=1/30 sum gr[t+a] gs[t+b]/(mr*ms)
        mr, ms = np.abs(gr).max(), np.abs(gs).max()
        if mr == 0 or ms == 0: continue
        C = np.array([np.dot(np.roll(gr, -s_), gs) / 30 for s_ in range(30)])/(mr*ms)  # C(a-b) with a-b = s_
        # E(a,b) = C(a-b)?  sum_t gr[t+a] gs[t+b] = sum_u gr[u+(a-b)] gs[u]
        s1, _ = chsh_best(C)
        s1m, _ = chsh_best(-C)
        best.append(max(s1, s1m))
        cnt = Counter(zip(gr.astype(int), gs.astype(int))); ents.append(entropy([v/30 for v in cnt.values()])); rk[len(cnt)] += 1
        cls[(tick.counts(r), tick.counts(s))] += 1
    P(name, 'pairs', len(pairs), '| classical N1 S max %.4f min %.4f mean %.4f' % (max(best), min(best), float(np.mean(best))),
      '| joint entropy %.3f..%.3f' % (min(ents), max(ents)), '| joint outcomes', dict(rk), '| class pairs', dict(cls))
P('\nOther pairs:')
C4 = tick.turn_of_four()
pair_stats('(i) root and C4 image', [(r, tick.act(C4, r)) for r in ROOTS])
pair_stats('(i2) root and C4^2 image', [(r, tick.act(C4, tick.act(C4, r))) for r in ROOTS])
# weak doublets
tf = {r: labels.tick_frame_label(r) for r in ROOTS}
dbl = []
for r in ROOTS:
    for s_ in ROOTS:
        if r < s_ and e8.inner(r, s_) == 1:
            a, b = tf[r], tf[s_]
            if a.kind not in ('gluon', 'W', '?') and abs(a.T3) == Fr(1, 2) and a.T3 == -b.T3 and a.Y == b.Y and a.colour == b.colour:
                dbl.append((r, s_))
pair_stats('(ii) weak-doublet members', dbl)
pair_stats('(iii) chi with itself a day apart: identical sequence, E=g(t)g(t) -> perfectly correlated; S from R: see N1 of -(-R)', [(r, r) for r in ROOTS])
theta = tick.THETA if hasattr(tick, 'THETA') else e8.THETA
pair_stats('(iv) chi and theta (reader): static theta bits', [(r, tuple(theta)) for r in ROOTS if r != tuple(theta) and r != neg(tuple(theta))])
P('theta bits', list(tick.bits(tuple(theta))))
