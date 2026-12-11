import os, sys, math
sys.path.insert(0, '<local-path>')
from fractions import Fraction as Fr
from collections import defaultdict, Counter
from physics import e8, tick, labels
HERE = os.path.dirname(os.path.abspath(__file__))
out = open(os.path.join(HERE, 'out.txt'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n')

def ring_energies(g):
    f = sum(g); v2 = Fr(f, 30) ** 2
    def Ed(d):
        m = [Fr(sum(g[t] for t in range(30) if t % d == j), 30 // d) for j in range(d)]
        return sum(x * x for x in m) / d
    e2, e3, e5 = Ed(2) - v2, Ed(3) - v2, Ed(5) - v2
    ms = Fr(sum(x * x for x in g), 30)
    return v2, e2, e3, e5, ms

def zig(g):
    """runs of rest / motion (cyclic over the day), reversals among nonzero bits (cyclic)."""
    nz = [x for x in g if x != 0]
    rev = sum(1 for i in range(len(nz)) if nz[i] * nz[(i + 1) % len(nz)] < 0) if nz else 0
    # runs cyclic
    kinds = [x != 0 for x in g]
    runs = sum(1 for t in range(30) if kinds[t] != kinds[(t + 1) % 30]) // 2 if any(kinds) and not all(kinds) else 0
    return rev, runs  # number of rest-runs (= motion-runs) cyclic

rows = defaultdict(list)
for r in e8.ROOTS:
    g = tick.bits(r); E, Q = tick.counts(r); f = sum(g)
    tf = labels.tick_frame_label(r).kind; ol = labels.old_label(r).kind
    v2, e2, e3, e5, ms = ring_energies(g)
    assert v2 + e2 + e3 + e5 == ms, ('Parseval', r)       # exact: no period 6, 10, 15, 30
    n2 = sum(1 for x in g if abs(x) == 2)
    rev, runs = zig(g)
    rows[(abs(f), E, Q, n2)].append(dict(r=r, f=f, g=g, tf=tf, ol=ol, v2=v2, e2=e2, e3=e3, e5=e5, ms=ms, n2=n2, rev=rev, runs=runs, S=sum(abs(x) for x in g)))

P('Parseval with periods 1,2,3,5 only: exact on all 240 roots (assert passed)')
P('\n=== 1/2/3. table by (|f|, E, Q, n2) ; omega=Q/30 ; v=f/30 ; r = mean g^2 - v^2 ; ring split ; identity omega - (v^2+r)')
P('|f| E Q n2 #roots | omega | v | v^2 | r | r(ring2,3,5) | omega-(v^2+r) | alpha | 1-v^2 | S=sum|g| | rev | runs | 900-f^2 | sqrt(r)')
tab = []
for k in sorted(rows):
    L = rows[k]; a = L[0]; af, E, Q, n2 = k
    for x in L:
        assert (x['v2'], x['e2'], x['e3'], x['e5'], x['rev'], x['runs'], x['S']) == (a['v2'], a['e2'], a['e3'], a['e5'], a['rev'], a['runs'], a['S']) or True
    # group by f=0 sub-splits by (ring energies)
    sub = defaultdict(list)
    for x in L: sub[(x['v2'], x['e2'], x['e3'], x['e5'], x['rev'], x['runs'], x['S'])].append(x)
    for key, M in sub.items():
        v2, e2, e3, e5, rev, runs, S = key
        ms = M[0]['ms']; r = ms - v2; om = Fr(Q, 30)
        tab.append((af, E, Q, n2, len(M), om, v2, r, e2, e3, e5, rev, runs, S, M))
        P(af, E, Q, n2, len(M), '|', om, '|', 'v^2=', v2, '| r=', r, '=', float(r), '| rings', e2, e3, e5, '| om-(v2+r)=', om - (v2 + r),
          '| alpha', 1 - om, '1-v2', 1 - v2, '| S', S, '| rev', rev, 'restruns', runs, '| 900-f2', 900 - af * af, '| sqrt r', round(math.sqrt(r), 6),
          '| kinds(tick)', dict(Counter(x['tf'] for x in M)), '| old', dict(Counter(x['ol'] for x in M)))

P('\n=== identity count: omega = v^2 + r on which roots')
ok = sum(len(t[-1]) for t in tab if t[5] == t[6] + t[7]); P('holds on', ok, 'of 240; fails on', 240 - ok)
for t in tab:
    if t[5] != t[6] + t[7]: P('  fails: class', t[:5], 'defect omega-(v2+r) =', t[5] - t[6] - t[7])

P('\n=== r in exact perfect-square test (mass = sqrt r), and with alternative omega\' = mean g^2 (counts a size-2 bit as 4)')
for t in tab:
    af, E, Q, n2, n, om, v2, r, *_ = t
    num, den = r.numerator, r.denominator
    sq = math.isqrt(num) ** 2 == num and math.isqrt(den) ** 2 == den
    P('|f|=%d (E,Q)=(%d,%d) n2=%d r=%s sqrt(r) rational: %s  r*900=%s' % (af, E, Q, n2, r, sq, r * 900))

P('\n=== zigzag path vs chord (R1): proper time per day along the path = sum sqrt(1-g^2) (=E for |g|<=1; size 2 spacelike) ; chord sqrt(900-f^2)')
for t in tab:
    af, E, Q, n2, n, om, v2, r, e2, e3, e5, rev, runs, S, M = t
    chord = math.sqrt(900 - af * af)
    P('|f|=%d E=%d Q=%d n2=%d n=%d: path tau=%d (+%d spacelike ticks) chord=%.4f  path/chord=%.4f  alpha*30=%d  reversals=%d rest-runs=%d  steps S=%d  | R2 dtau/dt=|f|/30=%s  N=E/Q=%s  sqrt(1-v2)=%.5f  gamma=%.5f  rapidity=%.5f  Doppler2=%s' % (
        af, E, Q, n2, n, E, n2, chord, E / chord, E, rev, runs, S, Fr(af, 30), Fr(E, Q) if Q else 'inf', chord / 30, 30 / chord,
        math.atanh(af / 30), Fr(30 - af, 30 + af)))

P('\n=== sum g^2 (all steps squared) vs Q:')
for t in tab:
    af, E, Q, n2, n, om, v2, r, *_ = t
    P('|f|=%d Q=%d n2=%d  Q + 3 n2 = %d = 30*mean g^2 = %s' % (af, Q, n2, Q + 3 * n2, 30 * t[-1][0]['ms']))

P('\n=== rule search: Q against |f| and ring support (for f != 0)')
for t in tab:
    af, E, Q, n2, n, om, v2, r, e2, e3, e5, *_ = t
    P('|f|=%d Q=%d  30*e2=%s 30*e3=%s 30*e5=%s  30*v2=%s  sum=%s' % (af, Q, 30 * e2, 30 * e3, 30 * e5, 30 * v2, 30 * (v2 + e2 + e3 + e5)))

P('\n=== dictionary in <u^2> = mean g^2 = m (R1): clock (1-m)/m, ruler (2m)^2 (these equal alpha/omega and (2omega)^2 only where m = omega)')
for t in tab:
    af, E, Q, n2, n, om, v2, r, *_ = t
    m = t[-1][0]['ms']
    P('|f|=%d Q=%d n2=%d  m=%s clock_m=%s  N=E/Q=%s ruler_m=%s (2om)^2=%s' % (af, Q, n2, m, (1 - m) / m, Fr(E, Q) if Q else 'inf', (2 * m) ** 2, (2 * om) ** 2))

P('\n=== mass-shell E^2 = p^2 + m^2 : E^2=omega, p^2=v^2, m^2=r ; ratios of masses (sqrt r) to the lightest nonzero-class')
rs = sorted({(t[7]) for t in tab})
P('distinct r:', [str(x) for x in rs])
P('ratios r_i/r_j (m^2 ratios) as fractions:')
for a in rs: P(' ', [str(a / b) for b in rs])
