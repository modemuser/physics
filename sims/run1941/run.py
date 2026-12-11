import sys, os
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
import numpy as np, json
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from physics import e8, tick, labels, frame, hinge
from physics.spacetime import form

HERE = os.path.dirname(os.path.abspath(__file__))
out = open(os.path.join(HERE, 'results.txt'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n')

ROOTS = e8.ROOTS
BITS = {r: tick.bits(r) for r in ROOTS}
GEN = {r: tick.generations(r) for r in ROOTS}
OLD = {r: labels.old_label(r) for r in ROOTS}
TF = {r: labels.tick_frame_label(r) for r in ROOTS}
CNT = {r: tick.counts(r) for r in ROOTS}
def ismatter(r): return OLD[r].generation is not None
def okind(r): return OLD[r].kind if ismatter(r) else 'class:' + OLD[r].kind
def G(r): return sum((BITS[x] for x in GEN[r]), ())

# exact ring sums of one day of bits
z5 = [0]*5
def S_parts(g):
    S0 = sum(g); S2 = sum(((-1)**t) * g[t] for t in range(30))
    c3 = [sum(g[t] for t in range(30) if t % 3 == k) for k in range(3)]
    S3sq = c3[0]**2+c3[1]**2+c3[2]**2-c3[0]*c3[1]-c3[1]*c3[2]-c3[0]*c3[2]
    S3 = complex(sum(c3[k]*np.exp(-2j*np.pi*k/3) for k in range(3)))
    c5 = [sum(g[t] for t in range(30) if t % 5 == k) for k in range(5)]
    A = [sum(c5[(k+d) % 5]*c5[k] for k in range(5)) for d in range(5)]
    # |S_1|^2 = (2A0-A1-A2)/2 + (A1-A2) sqrt5/2 ; |S_2|^2 conjugate (sqrt5 -> -sqrt5)
    p = Fr(2*A[0]-A[1]-A[2], 2); q = Fr(A[1]-A[2], 2)
    S5 = complex(sum(c5[k]*np.exp(-2j*np.pi*k/5) for k in range(5)))
    return dict(S0=S0, S2=S2, S3sq=S3sq, S3=S3, p5=p, q5=q, S5=S5)
def ms(g):  # exact mean squares per ring (Fractions), sum = mean square of g
    s = S_parts(g)
    return dict(r1=Fr(s['S0']**2, 900), r2=Fr(s['S2']**2, 900), r3=Fr(2*s['S3sq'], 900), r5=Fr(4*s['p5'], 900))
for r in ROOTS[:240]:
    m = ms(BITS[r]); assert sum(m.values()) == Fr(sum(x*x for x in BITS[r]), 30), r
P('check: Parseval of the exact ring parts holds for all 240 single days')

# ---------------- 1 orbits, counts
orbits = {}
for r in ROOTS:
    orbits.setdefault(frozenset(GEN[r]), GEN[r])
P('\n== 1. orbits of C4:', len(orbits), 'orbits; sizes', Counter(len(o) for o in orbits.values()), '(sizes with repeats; distinct roots:', Counter(len(set(o)) for o in orbits.values()), ')')
P('4 roots of each C4 orbit, distinct-root size over the 240:', Counter(len(set(GEN[r])) for r in ROOTS))
tab = defaultdict(list)
for key, o in orbits.items():
    r0 = o[0]
    E = sum(CNT[x][0] for x in o); Q = sum(CNT[x][1] for x in o)
    okinds = tuple(sorted(set(okind(x) for x in o)))
    tab[okinds].append((E, Q, o))
P('\nby OLD kind of the orbit (a tuple of kinds if the four differ):')
P('kind | orbits | E_body,Q_body list (count) | N=E/Q | 4 alpha omega')
for k in sorted(tab, key=str):
    c = Counter((E, Q) for E, Q, o in tab[k])
    desc = '; '.join(f'({E},{Q})x{n}' for (E, Q), n in sorted(c.items()))
    Ns = sorted(set(str(Fr(E, Q)) if Q else 'inf' for (E, Q) in c))
    Fs = sorted(set(str(4*Fr(E, 120)*Fr(Q, 120)) for (E, Q) in c))
    P(f'{k} | {len(tab[k])} | {desc} | N {Ns} | 4aw {Fs}')
# four generations: are they one old kind?
P('\nmatter orbits whose four members carry one old kind:', sum(1 for o in orbits.values() if all(ismatter(x) for x in o) and len(set(OLD[x].kind for x in o)) == 1),
  'of', sum(1 for o in orbits.values() if any(ismatter(x) for x in o)))
P('matter orbit generation tuples:', Counter(tuple(OLD[x].generation for x in o) for o in orbits.values() if ismatter(o[0])).most_common(8))
# tick's-frame classes of the four
pat = Counter(); pk = Counter()
for o in orbits.values():
    if len(set(o)) < 2: continue
    pat[tuple(CNT[x] for x in o)] += 1
P('\ntick-frame: orbits with >=2 distinct roots whose four members share one (E,Q) class:', sum(1 for o in orbits.values() if len(set(o))>=2 and len(set(CNT[x] for x in o))==1), 'of', sum(1 for o in orbits.values() if len(set(o))>=2))
cl_by = defaultdict(Counter)
for o in orbits.values():
    if len(set(o)) < 2 or not ismatter(o[0]): continue
    cl_by[okind(o[0])][tuple(sorted(Counter(CNT[x] for x in o).items()))] += 1
P('matter orbits: the multiset of the four (E,Q) classes, by old kind of the orbit:')
for k in sorted(cl_by): P(' ', k, dict(cl_by[k]))
tfk = Counter()
for o in orbits.values():
    if len(set(o)) < 2 or not ismatter(o[0]): continue
    tfk[tuple(sorted(Counter(TF[x].kind for x in o).items()))] += 1
P('matter orbits: the multiset of four tick-frame kinds (all patterns):', len(tfk), 'patterns; most common', tfk.most_common(6))
P('matter orbits with all four of one tick-frame kind:', sum(n for k, n in tfk.items() if len(k) == 1))
P('non-matter orbits (old class) tick-frame classes (E,Q) multiset:')
nm = defaultdict(Counter)
for o in orbits.values():
    if ismatter(o[0]): continue
    nm[tuple(sorted(set(okind(x) for x in o)))][tuple(sorted(Counter(CNT[x] for x in o).items()))] += 1
for k in sorted(nm, key=str): P(' ', k, dict(nm[k]))

# body counts per kind table for matter in the old labels already above; E_body distribution overall
P('\nE_body/Q_body over all 240 roots (counted per root, i.e. per day-start):', Counter((sum(CNT[x][0] for x in GEN[r]), sum(CNT[x][1] for x in GEN[r])) for r in ROOTS))

# ---------------- 2 day-level Fourier part
P('\n== 2. day-level part: the four day sums f_i = f(C4^i alpha), their DFT over days i (exact in Z[i])')
fpat = Counter()
for r in ROOTS:
    f = frame.frame(r)
    fpat[(okind(r)[:0] + ('matter' if ismatter(r) else 'class'), tuple(x - min(f) for x in f) if len(set(f)) == 4 else 'rep:' + str(tuple(x - min(f) for x in f)))] += 1
for k, n in sorted(fpat.items(), key=lambda kv: -kv[1])[:30]: P(' ', n, k)
def dft4(f):
    c0 = Fr(sum(f), 4); c2 = Fr(sum(((-1)**i) * f[i] for i in range(4)), 4)
    re1 = Fr(f[0] - f[2], 4); im1 = Fr(-(f[1] - f[3]), 4)  # c1 = (1/4) sum f_i (-i)^i
    return c0, (re1, im1), c2
mat_lad = Counter()
for r in ROOTS:
    f = frame.frame(r)
    if len(set(f)) == 4:
        # relative to min, orientation of order
        g = tuple(x - min(f) for x in f)
        c0, c1, c2 = dft4(f)
        amp1sq = 4*(c1[0]**2 + c1[1]**2); amp2 = abs(c2)
        mat_lad[(g, 'climb F+' + str(c0 - min(f)), 'amp1^2=' + str(amp1sq), 'amp2=' + str(amp2))] += 1
P('ladder roots (4 distinct day sums): (offsets from min | mean-min | period-4 line amplitude^2 | period-2 line amplitude) x count:')
for k, n in sorted(mat_lad.items(), key=lambda kv: -kv[1]): P(' ', n, k)
P('is the cyclic order monotone (0,1,2,3 up to rotation) anywhere? ', any(set(k[0]) == {0,1,2,3} and any(k[0] == tuple((s+i) % 4 for i in range(4)) for s in range(4)) for k in mat_lad))
# the other patterns
oth = Counter()
for r in ROOTS:
    f = frame.frame(r)
    if len(set(f)) < 4:
        c0, c1, c2 = dft4(f)
        oth[(ismatter(r), f if len(set(f)) == 1 else tuple(f), 'mean', str(c0), 'a1^2', str(4*(c1[0]**2+c1[1]**2)), 'a2', str(abs(c2)))] += 1
P('non-ladder frames (matter?, f, mean, a1^2, a2) x count:'); 
for k, n in sorted(oth.items(), key=lambda kv: (-kv[1], str(kv[0])))[:40]: P(' ', n, k)
# 120-point spectrum: power at k mod 4 == 0 (the within-day lines) vs elsewhere, for ladder roots
spec = defaultdict(lambda: [0.0, 0.0, 0]) 
for r in ROOTS:
    s = np.array(G(r), dtype=float); Fk = np.fft.fft(s)/120
    pw = np.abs(Fk)**2
    k4 = pw[0::4].sum(); tot = pw.sum()
    key = 'ladder' if len(set(frame.frame(r))) == 4 else 'other'
    spec[key][0] += k4/tot if tot else 0; spec[key][1] += tot; spec[key][2] += 1
P('\n120-point spectrum: mean share of power on bins k = 0 mod 4 (lines k/120 = m/30, the day rings and DC):', {k: round(v[0]/v[2], 4) for k, v in spec.items()})
# the amplitude of each ring line as a function of the day index i (sidebands): for a ladder root list |S3|^2 over days, S0 over days
P('\nfrequencies present in one day: 0, 1/2 (ring 2), 1/3 (ring 3), 1/5 and 2/5 (ring 5) per tick; so over 120 dots a line sits at k/120 with k = 60 (ring 2), 40 (ring 3), 24, 48 (ring 5), 0; each is modulated from day to day by C4 (a period-4-day ripple: sidebands at +- 30/120 k... i.e. +- 1, 2 cycles per 4 days)')

# ---------------- 3 rings along C4
P('\n== 3. ring parts of the four frames; C4 on a ring')
rows = defaultdict(list)
for key, o in orbits.items():
    if len(set(o)) < 2: continue
    ss = [S_parts(BITS[x]) for x in o]
    m3 = [s['S3sq'] for s in ss]; m5 = [(s['p5'], s['q5']) for s in ss]; m2 = [s['S2']**2 for s in ss]; m1 = [s['S0'] for s in ss]
    ph3 = [abs(ss[(i+1) % 4]['S3']) / abs(ss[i]['S3']) if abs(ss[i]['S3']) > 1e-9 else None for i in range(4)]
    ang3 = [(np.angle(ss[(i+1) % 4]['S3']) - np.angle(ss[i]['S3'])) / (2*np.pi) % 1 if abs(ss[i]['S3']) > 1e-9 and abs(ss[(i+1) % 4]['S3']) > 1e-9 else None for i in range(4)]
    ang5 = [(np.angle(ss[(i+1) % 4]['S5']) - np.angle(ss[i]['S5'])) / (2*np.pi) % 1 if abs(ss[i]['S5']) > 1e-9 and abs(ss[(i+1) % 4]['S5']) > 1e-9 else None for i in range(4)]
    rows[okind(o[0]) if ismatter(o[0]) else 'class'].append((m1, m2, m3, m5, ang3, ang5))
for k in sorted(rows):
    R = rows[k]
    same = lambda idx: sum(1 for x in R if len(set(x[idx])) == 1)
    P(f'{k}: {len(R)} orbits; |S| constant along the orbit for ring2: {same(1)}, ring3: {same(2)}, ring5: {same(3)}; day sum constant: {same(0)}')
# detail examples for matter, one orbit per matter kind
P('\nexamples (one matter orbit per kind): day sums, S2^2, |S3|^2, |S5_1|^2 = p+q sqrt5, phase step of ring3 and ring5 (fraction of a turn) from frame i to i+1')
seen = set()
for key, o in orbits.items():
    if len(set(o)) < 4 or not ismatter(o[0]): continue
    kk = okind(o[0])
    if kk in seen: continue
    seen.add(kk)
    ss = [S_parts(BITS[x]) for x in o]
    P(' ', kk, 'f', [s['S0'] for s in ss], 'S2^2', [s['S2']**2 for s in ss], '|S3|^2', [s['S3sq'] for s in ss],
      '|S5|^2', [f"{s['p5']}+{s['q5']}r5" for s in ss],
      'ph3', [None if a is None else round(a, 4) for a in [(np.angle(ss[(i+1)%4]['S3']) - np.angle(ss[i]['S3']))/(2*np.pi) % 1 if abs(ss[i]['S3'])>1e-9 and abs(ss[(i+1)%4]['S3'])>1e-9 else None for i in range(4)]],
      'ph5', [None if a is None else round(a, 4) for a in [(np.angle(ss[(i+1)%4]['S5']) - np.angle(ss[i]['S5']))/(2*np.pi) % 1 if abs(ss[i]['S5'])>1e-9 and abs(ss[(i+1)%4]['S5'])>1e-9 else None for i in range(4)]])
# distribution of the phase steps over all matter orbits
def hist(lst): return Counter(round(a, 3) for a in lst if a is not None)
a3 = [a for k in rows for x in rows[k] for a in x[4]]; a5 = [a for k in rows for x in rows[k] for a in x[5]]
P('phase step histogram ring3 (all orbits):', sorted(hist(a3).items())[:20], ' ring5:', sorted(hist(a5).items())[:20])
# summed over the four frames, tick by tick
def shares(g):
    m = ms(g); tot = sum(m.values())
    return None if tot == 0 else {k: float(v/tot) for k, v in m.items()}, tot
P('\nsum over the four frames S_t = sum_i g_t(C4^i alpha) (aligned days): exact ring mean squares, against the mean over the four single frames')
agg = defaultdict(list)
for key, o in orbits.items():
    if len(set(o)) < 2: continue
    S = tuple(sum(BITS[x][t] for x in o) for t in range(30))
    mS = ms(S); tS = sum(mS.values())
    mf = [ms(BITS[x]) for x in o]
    # purity = max ring share
    pur_S = max(mS.values())/tS if tS else None
    pur_f = float(sum(max(m.values())/sum(m.values()) for m in mf)/4)
    surv = tuple(k for k, v in mS.items() if v > 0)
    agg[okind(o[0]) if ismatter(o[0]) else 'class'].append((surv, float(pur_S) if pur_S is not None else None, pur_f, tS, sum(sum(m.values()) for m in mf)/4))
for k in sorted(agg):
    R = agg[k]
    P(f'{k}: {len(R)} orbits; rings surviving in S: {dict(Counter(x[0] for x in R))}; mean top-ring share of S {np.mean([x[1] for x in R if x[1] is not None]):.3f} vs single frames {np.mean([x[2] for x in R]):.3f}; mean-square of S/16 vs mean frame ms: {np.mean([float(x[3])/16 for x in R]):.3f} vs {np.mean([float(x[4]) for x in R]):.3f}')
fixed = [r for r in ROOTS if len(set(GEN[r])) == 1]
P('fixed roots S = 4g exactly:', all(tuple(sum(BITS[x][t] for x in GEN[r]) for t in range(30)) == tuple(4*b for b in BITS[r]) for r in fixed), len(fixed))

# ---------------- 4 own time
P('\n== 4. own time E_body/120 (CRY-1557 reading) and clock E_body/Q_body by old kind (matter orbit), fixed roots')
P('single frame alpha = E/30 vs body alpha_b = E_body/120: mean over matter roots', float(np.mean([CNT[r][0]/30 for r in ROOTS if ismatter(r)])), float(np.mean([sum(CNT[x][0] for x in GEN[r])/120 for r in ROOTS if ismatter(r)])))
byk = defaultdict(list)
for r in ROOTS:
    E = sum(CNT[x][0] for x in GEN[r]); Q = sum(CNT[x][1] for x in GEN[r])
    byk[okind(r)].append((E, Q, CNT[r]))
P('kind | roots | alpha_b = E_body/120 set | N=E/Q set | single (E,Q) set')
for k in sorted(byk):
    v = byk[k]
    P(f"{k} | {len(v)} | {sorted(set(str(Fr(E,120)) for E,Q,_ in v))} | {sorted(set((str(Fr(E,Q)) if Q else 'inf') for E,Q,_ in v))} | {sorted(set(c for _,_,c in v))}")
P('fixed (40): body = 4 x frame E_body == 4E:', all(sum(CNT[x][0] for x in GEN[r]) == 4*CNT[r][0] for r in fixed), Counter(CNT[r] for r in fixed), Counter(okind(r) for r in fixed))

# ---------------- 5 parallel path
P('\n== 5. the parallel path V_t = sum_i g_t(C4^i alpha) n_i on the four null links; <V,V> = -2 e2_t')
# check against the actual E12 form for all roots/ticks
bad = 0
for r in ROOTS:
    for t in range(30):
        v = [BITS[x][t] for x in GEN[r]]
        e2 = sum(v[i]*v[j] for i in range(4) for j in range(i+1, 4))
        if t % 7 == 0:
            if form(12, frame.on_links(v), frame.on_links(v)) != -2*e2: bad += 1
P('form(12) check on a spread of 240x5 steps: mismatches', bad)
res = {}
kinds = defaultdict(lambda: Counter())
tau = {}
for r in ROOTS:
    kc = Counter(); sq = Counter()
    for t in range(30):
        v = [BITS[x][t] for x in GEN[r]]
        e2 = sum(v[i]*v[j] for i in range(4) for j in range(i+1, 4))
        k = 'zero' if not any(v) else ('time-like' if e2 > 0 else 'null' if e2 == 0 else 'space-like')
        kc[k] += 1
        if e2 > 0: sq[2*e2] += 1
    tau[r] = sq
    res[r] = kc
    assert all(sum(BITS[x][t] for t in range(30)) == frame.frame(r)[i] for i, x in enumerate(GEN[r]))
def tauval(sq): return sum(n*np.sqrt(v) for v, n in sq.items())
P('kind | roots | mean steps zero/time/null/space per day | pure light (no time-like, no space-like step, not all zero) | mean tau | mean E_body, Q_body')
grp = defaultdict(list)
for r in ROOTS: grp[okind(r)].append(r)
pure = []
for k in sorted(grp):
    rs = grp[k]
    mc = {z: np.mean([res[r][z] for r in rs]) for z in ('zero', 'time-like', 'null', 'space-like')}
    pl = [r for r in rs if res[r]['time-like'] == 0 and res[r]['space-like'] == 0 and res[r]['null'] > 0]
    pure += pl
    P(f"{k} | {len(rs)} | zero {mc['zero']:.2f} time {mc['time-like']:.2f} null {mc['null']:.2f} space {mc['space-like']:.2f} | pure light {len(pl)} | tau {np.mean([tauval(tau[r]) for r in rs]):.3f} | E_b {np.mean([sum(CNT[x][0] for x in GEN[r]) for r in rs]):.1f} Q_b {np.mean([sum(CNT[x][1] for x in GEN[r]) for r in rs]):.1f}")
P('pure light roots (all steps null or zero, at least one null):', len(pure), [(r, okind(r), frame.frame(r)) for r in pure][:20])
P('roots with every step zero or null OR space-like (no time-like step at all):', sum(1 for r in ROOTS if res[r]['time-like'] == 0), Counter(okind(r) for r in ROOTS if res[r]['time-like'] == 0))
P('fixed roots: kinds', Counter(tuple(sorted(res[r].items())) for r in fixed).most_common(4))
P('histogram of tick kinds over all 240 roots x 30 ticks:', sum((res[r] for r in ROOTS), Counter()))
# tau against counts and against T
P('\ntau vs counts: tau = sum over time-like steps of sqrt(-<V,V>); T = sum f_i (observer time); matter roots by frame type')
for tpe in ('ladder', 'other'):
    rs = [r for r in ROOTS if (len(set(frame.frame(r))) == 4) == (tpe == 'ladder')]
    P(tpe, len(rs), 'tau mean', np.mean([tauval(tau[r]) for r in rs]), 'T mean', np.mean([sum(frame.frame(r)) for r in rs]), 'E_b mean', np.mean([sum(CNT[x][0] for x in GEN[r]) for r in rs]), 'steps time-like mean', np.mean([res[r]['time-like'] for r in rs]))
ex = [r for r in ROOTS if len(set(frame.frame(r))) == 4][:3]
for r in ex:
    P('ex', okind(r), 'frame', frame.frame(r), 'sq counts', dict(tau[r]), 'tau', tauval(tau[r]), 'T', sum(frame.frame(r)), 'steps', dict(res[r]))
# single frame light: one link, always null
P('\nlight check: one frame on one link V_t = g_t n_i is null at every step:', all(form(12, frame.on_links([BITS[r][t], 0, 0, 0]), frame.on_links([BITS[r][t], 0, 0, 0])) == 0 for r in ROOTS[:20] for t in range(0, 30, 5)))
# full path vector distribution of norms
nn = Counter()
for r in ROOTS:
    for t in range(30):
        v = [BITS[x][t] for x in GEN[r]]
        nn[-2*sum(v[i]*v[j] for i in range(4) for j in range(i+1, 4))] += 1
P('histogram of <V,V> over all steps:', sorted(nn.items()))
# is T=sum f in time sense: bits pattern of tuples
P('distinct per-tick 4-vectors (g^0..g^3) up to permutation, histogram:', Counter(tuple(sorted(tuple(BITS[x][t] for x in GEN[r]))) for r in ROOTS for t in range(30)).most_common(15))
P('\n== extra: patterns along the four days of the 32 matter orbits (exact)')
pat2 = Counter(); pat3 = Counter(); pat5 = Counter(); pat3v = Counter()
for key, o in orbits.items():
    if not ismatter(o[0]): continue
    ss = [S_parts(BITS[x]) for x in o]
    pat2[tuple(s['S2']**2 for s in ss) in ((0,225,0,225),(225,0,225,0))] += 1
    pat3v[tuple(sorted(s['S3sq'] for s in ss))] += 1
    pat5[tuple(sorted(f"{s['p5']}+{s['q5']}r5" for s in ss))] += 1
P('ring 2: amplitude 1/2 on alternate days and 0 on the others (S2^2 = 225/0/225/0 in some phase):', dict(pat2), '; amplitude = |S2|/30 = 1/2')
P('ring 3: sorted |S3|^2 over the four days (amplitude = 2|S3|/30; 100 -> 2/3, 300 -> 2/sqrt3):', dict(pat3v))
P('ring 5: sorted |S5_1|^2 over the four days (amplitude of the 1/5 line = 2|S5_1|/30):', dict(pat5))
P('exact path own time tau = sum n_v sqrt(v) (v = -<V,V> of time-like steps), one root per matter kind:')
seenk = set()
for r in ROOTS:
    if not ismatter(r) or okind(r) in seenk or len(set(frame.frame(r))) < 4: continue
    seenk.add(okind(r))
    P(' ', okind(r), {int(v): n for v, n in sorted(tau[r].items())}, 'E_b', sum(CNT[x][0] for x in GEN[r]), 'Q_b', sum(CNT[x][1] for x in GEN[r]))
P('space-like steps in matter: always the three ticks of type (-1,0,0,1)? matter roots with other space-like types:', sum(1 for r in ROOTS if ismatter(r) and any(((lambda v: sum(v[i]*v[j] for i in range(4) for j in range(i+1,4)))([BITS[x][t] for x in GEN[r]])) < 0 and sorted(BITS[x][t] for x in GEN[r]) != [-1,0,0,1] for t in range(30))))
out.close()
