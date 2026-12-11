"""Run 1934 Part A: how thirty shows through the map (exact). Writes out_a.txt and results_a.json next to this file."""
import os, sys, json, math, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
from physics import e8, tick, labels, hinge
import common  # run 1930's helpers (components, reps)

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []
def p(*a):
    s = ' '.join(str(x) for x in a); print(s); OUT.append(s)

# ---- A1: the 31 values of one day
cls = Counter(tick.counts(r) for r in e8.ROOTS)
kinds = defaultdict(Counter)
for r in e8.ROOTS:
    kinds[tick.counts(r)][labels.tick_frame_label(r).kind] += 1
real_k = {}
for (E, Q), n in cls.items():
    real_k[(Q - E) // 2] = (E, Q, n)
p('A1. one day: Q = 15 + k, E = 15 - k, u = k/15; shares are multiples of 1/30 (alpha = E/30, omega = Q/30)')
p('  k   E  Q   u        theta(deg)  phi=1/2 ln(Q/E)   N=E/Q      4 a w = EQ/225   sqrt(alpha) sqrt(omega)   ruler (2w)^2   realised (roots, kinds in the tick frame)')
rows = []
for k in range(-15, 16):
    E, Q = 15 - k, 15 + k
    u = Fr(k, 15)
    th = math.degrees(math.asin(float(u)))
    ph = 0.5 * math.log(Q / E) if abs(k) < 15 else (math.inf if k == 15 else -math.inf)
    N = f'{E}/{Q}' if Q else 'inf'
    aw = Fr(E * Q, 225)
    real = ''
    if k in real_k:
        E_, Q_, n = real_k[k]
        real = f'YES {n} roots {dict(kinds[(E_, Q_)])}'
    p(f'  {k:3d} {E:2d} {Q:2d}  {str(u):>6}  {th:9.4f}  {ph:10.5f}   {N:>6}   {str(aw):>8}   ({math.sqrt(E/30):.4f}, {math.sqrt(Q/30):.4f})   {str(Fr(Q,15)**2):>8}   {real}')
    rows.append(dict(k=k, E=E, Q=Q, u=str(u), theta_deg=th, phi=ph if math.isfinite(ph) else str(ph), alpha_omega=str(aw), realised=k in real_k))
p('  realised: k =', sorted(real_k, reverse=True), '-> u =', [str(Fr(k, 15)) for k in sorted(real_k, reverse=True)], f'; {len(real_k)} of 31; never: {31-len(real_k)}')
p('  never realised k:', [k for k in range(-15, 16) if k not in real_k])
p('  smallest steps: du = 1/15 per dot (k -> k+1). d theta, d phi per step:')
for k in (-15, -14, -9, -3, -1, 0, 1, 5, 13, 14):
    th = lambda kk: math.asin(kk / 15)
    ph = lambda kk: math.atanh(kk / 15) if abs(kk) < 15 else (math.inf if kk > 0 else -math.inf)
    p(f'    k={k:3d}->{k+1:3d}:  d theta = {th(k+1)-th(k):.5f} rad   d phi = {ph(k+1)-ph(k):.5f}')
p(f'  at equal shares: d theta = asin(1/15) = {math.asin(1/15):.6f},  d phi = atanh(1/15) = 1/2 ln(8/7) = {0.5*math.log(8/7):.6f},  ratio {math.atanh(1/15)/math.asin(1/15):.6f} (cubic: 1 + 1.5/225...)')
p('  at the ends: phi(k)=1/2 ln((15+k)/(15-k)): phi(14/15)=1/2 ln 29 =', f'{0.5*math.log(29):.5f}', '; last step 14->15 is infinite in phi (omega = 1 has no clock), theta step',
  f'{math.pi/2 - math.asin(14/15):.5f}')
p('  amplitudes: (sqrt alpha, sqrt omega) = (cos lam, sin lam), tan lam = e^phi; lam in multiples of nothing: sin^2 lam = Q/30.')

# ---- A2: one dot
p('\nA2. one dot in thirty (omega = 1/30) and one in a frame of four days (1/120)')
for name, B, Qd in (('day, one dot', 30, 1), ('frame, one dot', 120, 1), ('day, one empty tick', 30, 29), ('frame, one empty tick', 120, 119)):
    E = B - Qd
    om, al = Fr(Qd, B), Fr(E, B)
    u = om - al
    p(f'  {name}: E={E}, Q={Qd}, alpha={al}, omega={om}, u={u} = {float(u):.6f}, theta={math.degrees(math.asin(float(u))):.4f} deg, phi={0.5*math.log(Qd/E):.5f}, N=E/Q={Fr(E,Qd)}, 4aw={4*al*om} = {float(4*al*om):.6f}, ruler (2w)^2={(2*om)**2} = {float((2*om)**2):.3e}, sqrt(omega)={math.sqrt(om):.5f}')
p('  frame grid: shares k/120, u = (Q-E)/120 = (Q-60)/60 in steps of 1/60; N = E/Q; one dot has u = -59/60.')
p('  one dot in thirty is the second step of the k/15 grid from the end (k = -14): phi = -1/2 ln 29; it is not the first step near the middle.')

# frame classes: Q summed over the four C4 images
fcls = Counter(); fkinds = defaultdict(Counter)
for r in e8.ROOTS:
    Qs = sum(tick.counts(x)[1] for x in tick.generations(r))
    fcls[Qs] += 1; fkinds[Qs][labels.tick_frame_label(r).kind] += 1
p('\n  frame (the four turns of C4 summed, 120 ticks): Q_frame -> roots ; u = (2Q-120)/120')
for Qs in sorted(fcls):
    p(f'    Q={Qs:3d} E={120-Qs:3d}  u={Fr(2*Qs-120,120)}  {fcls[Qs]} roots  {dict(fkinds[Qs])}')
p(f'  {len(fcls)} frame classes (the four generations of matter, and the orbits of length 2, 1 of the others)')

# ---- A3: the comb
p('\nA3. the waves. Lines at multiples of 1/30 of a tick; rings of 2, 3, 5 (frequencies 1/2, 1/3, 1/5; beats 1/6, 1/10, 1/15, 1/30).')
p('  the bit sequence of a root has only periods 1, 2, 3, 5 (run 1930, exact): the beats 1/6, 1/10, 1/15, 1/30 occur in no root\'s bit sequence.')
p('  Product N(t) = prod over rings of exp(-2 kappa rho_ring(t mod d)): line m = 15a + 10b + 6c + 12d (units 1/30) by Jacobi-Anger; the order in kappa of line m is the least |a|+|b|+|c|+|d| with that sum = m mod 30 and with each ring present only where the root has it.')
def minorder(rings):
    """least total |n| for each line m mod 30; rings subset of {'2','3','51','52'}"""
    coef = {'2': 15, '3': 10, '51': 6, '52': 12}
    best = {}
    rng = range(-6, 7)
    for ns in itertools.product(*[rng if r in rings else [0] for r in ('2', '3', '51', '52')]):
        m = sum(n * coef[r] for n, r in zip(ns, ('2', '3', '51', '52'))) % 30
        o = sum(abs(n) for n in ns)
        if m not in best or o < best[m][0]:
            best[m] = (o, ns)
    return best
# support per type from run 1930 types
reps = common.reps()
types = []
for key, r in reps:
    f, comps, g = common.components(r)
    amps = {name: abs(A) for name, A, w, c in comps}
    present = set()
    if amps['2'] > 1e-9: present.add('2')
    if amps['3'] > 1e-9: present.add('3')
    if amps['5.1'] > 1e-9: present.add('51')
    if amps['5.2'] > 1e-9: present.add('52')
    types.append((key, r, f, present))
res = []
for key, r, f, present in types:
    bo = minorder(present)
    lines = sorted(m for m in bo if m != 0)
    low = lines[0] if lines else None
    k = labels.tick_frame_label(r).kind
    p(f'  type (E,Q,|f|)={key} {k:<14} rings {sorted(present)}  lowest line m={low}/30 at order {bo[low][0] if low else None}; line 1/30: {"order "+str(bo[1][0]) if 1 in bo else "absent"}; set of present lines (mod 30): {sorted(bo)}')
    res.append(dict(type=list(key), kind=k, rings=sorted(present), lowest=low, order_lowest=bo[low][0] if low else None, order_line1=bo[1][0] if 1 in bo else None))

# weight of the lowest lines as function of kappa (periodic part: drift removed; DFT over one day; ratio to the mean)
p('\n  weight w_m(kappa) = |DFT_m| / DFT_0 of the periodic part P(t) = exp(-2 kappa r(t)), r the zero-mean ripple of the level (drift f/30 removed; the drift is a growth, not a line); t=0..29')
kappas = [0.01, 0.0812, 0.16236, 0.5, 1.0, 2.0]
weights = {}
def ripple(r):
    f, comps, g = common.components(r)
    nbar, rp = common.ripple_params(f, comps)
    t = np.arange(30)
    rr = sum(B * np.cos(w * t + psi) for name, B, w, psi, A, c in rp)
    return rr
for key, r, f, present in types:
    rr = ripple(r)
    row = {}
    for kap in kappas:
        P = np.exp(-2 * kap * rr)
        F = np.fft.fft(P) / 30
        row[kap] = {m: abs(F[m]) / abs(F[0]) for m in (1, 2, 3, 5, 6, 10, 15)}
    weights[str(key)] = row
    p(f'  type {key} {labels.tick_frame_label(r).kind}:  ' + '; '.join(f'k={kap}: w1={row[kap][1]:.2e} w2={row[kap][2]:.2e} w6={row[kap][6]:.2e} w10={row[kap][10]:.2e} w15={row[kap][15]:.2e}' for kap in (0.0812, 0.16236, 1.0)))
# small-kappa exponent of line 1 for the quark type
p('\n  exponent of w_1 in kappa for the quark type (log-log slope between kappa = 0.002 and 0.004; predicted 3):')
for key, r, f, present in types:
    if key[:2] == (14, 16) and key[2] == 1:
        rr = ripple(r)
        w = []
        for kap in (0.002, 0.004):
            P = np.exp(-2 * kap * rr); F = np.fft.fft(P) / 30
            w.append(abs(F[1]) / abs(F[0]))
        slope = math.log(w[1] / w[0]) / math.log(2)
        p(f'    slope = {slope:.3f}   (w1 at 0.002 = {w[0]:.3e}, at 0.004 = {w[1]:.3e})')
        res.append(dict(quark_slope=slope))
        # coefficient: w1 ~ c kappa^3
        p(f'    w1 / kappa^3 -> {w[0]/0.002**3:.4f} (kappa -> 0); exact order-3 coefficient is a sum of products of B_2 B_3 B_5 with phases')
p('  who can show a 1/30 line: only the 60 roots with all three rings (the quarks Q, Qbar of CRY-1509); u^c, d^c have no ring of 2 (lowest line 1/15); L has no ring of 3; e^c, singlets, X, W, gluons are lower.')
p('  the 1/30 line is a product of one factor from each ring (a CRT necessity: Z_30 = Z_2 x Z_3 x Z_5): nothing else makes it; it is the fundamental of the day only through the product.')
p('  steady part f/30: roots with f != 0 have a drift (exp(2 kappa f t/30)), the line at m = 0 mod 30 here is the drift, not a ripple. The 1/30 is NOT in any bit sequence (period 30 beats absent: run 1930).')

# ---- A4: plain list
p('\nA4. coupling-like pure numbers offered without choosing (a count each):')
Qtot = sum(n * (Q) for (E, Q), n in cls.items())
mean_dot = Fr(Qtot, 240 * 30)
ms = tick.mean_square_bit()
Es = sum(n * E for (E, Q), n in cls.items())
fam = Counter()
# matter of one generation: the 16 roots (copy 1 under the old labels): average dot probability
mat = [r for r in labels.matter_roots() if labels.old_label(r).generation == 1]
Qm = Fr(sum(tick.counts(r)[1] for r in mat), len(mat) * 30)
# matter all 128
mat128 = labels.matter_roots()
Q128 = Fr(sum(tick.counts(r)[1] for r in mat128), len(mat128) * 30)
# tick-frame matter kinds (Q,u^c,d^c,L,e^c and opposites)
mk = ('Q', 'Qbar', 'u^c', 'ubar(u)', 'd^c', 'dbar', 'L', 'Lbar', 'e^c', 'ebar')
tm = [r for r in e8.ROOTS if labels.tick_frame_label(r).kind in mk]
Qtm = Fr(sum(tick.counts(r)[1] for r in tm), len(tm) * 30)
items = [
    ('P(tick carries a dot), mean over all 240 roots = 19/40', mean_dot, 'count: the share omega averaged over the 240 roots; Q_total/7200'),
    ('P(empty tick) over the 240 = 21/40', 1 - mean_dot, 'count: alpha averaged'),
    ('P(dot), the 128 matter roots (old labels)', Q128, 'count: omega averaged over matter'),
    ('P(dot), one generation (old labels copy 1, 16 roots)', Qm, 'count: omega averaged over one sixteen'),
    ('P(dot), the matter kinds in the tick frame (Q,u^c,d^c,L,e^c +opposites)', Qtm, 'count: omega averaged'),
    ('mean square of the dot (bit^2), 240 roots x 30 ticks', ms, 'count: g^2 averaged; 4/rank'),
    ('1/30', Fr(1, 30), 'one dot in a day'),
    ('1/120', Fr(1, 120), 'one dot in a frame of four days (= 1/(4 x 30); the 120 of the marks)'),
    ('1/h, h = 30 (Coxeter number of E8)', Fr(1, 30), 'the same number as 1/30; the day is the Coxeter number (Coxeter element has another order-30 turn)'),
    ('2/9', Fr(2, 9), 'alpha omega of the six gluon roots (1/3 x 2/3)'),
    ('3/8', Fr(3, 8), 'sin^2 theta_W at full symmetry: det E4/det E3 = 5/6 -> 3/8 (CRY-010)'),
    ('(3/8)(1/30) = 1/80', Fr(3, 8) / 30, 'electric share of one dot in a day'),
    ('(3/8)(1/120) = 1/320', Fr(3, 8) / 120, 'electric share of one dot in a frame'),
    ('1/15', Fr(1, 15), 'step of u per dot: u = k/15'),
    ('5/8 x 3/8 = 15/64', Fr(15, 64), 'alpha omega at the hinge position of sin^2 theta = 3/8'),
    ('2/30 = 1/15 x ... mean shares of the quarks: not listed', None, ''),
]
for name, v, what in items:
    if v is None: continue
    p(f'  {name:<70} = {v} = {float(v):.6f}   [{what}]')
p(f'  checks: Q_total = {Qtot} (sum over roots of dots), E_total = {Es}; Q_total/7200 = {mean_dot}')
p(f'  1/alpha candidates if the count is alpha: 30, 60, 120, 15, 80/ (electric: 80, 160, 320, 40); if the count is g^2 = 4 pi alpha: 1/alpha = 4 pi x 30 = {4*math.pi*30:.2f}, 4 pi x 60, 4 pi x 120; for 2/9: {4*math.pi/(2/9):.2f}; 19/40: {4*math.pi/(19/40):.2f}')
json.dump(dict(rows=rows, realised=[dict(k=k, E=v[0], Q=v[1], roots=v[2]) for k, v in sorted(real_k.items())], comb=res, frame={str(k): v for k, v in sorted(fcls.items())},
               means=dict(all=str(mean_dot), matter128=str(Q128), gen1=str(Qm), tickframe_matter=str(Qtm), ms=str(ms))), open(os.path.join(HERE, 'results_a.json'), 'w'), indent=1, default=str)
open(os.path.join(HERE, 'out_a.txt'), 'w').write('\n'.join(OUT))
