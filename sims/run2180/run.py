"""run2180: the particle zoo on the map, by charges and sums of roots: kaons and the two meson nonets as quark-antiquark
sums, baryons (octet, decuplet, strange) as sums of three quark roots of three colours, the 248 directions of E8 by
class against what is observed, three one-liners on nuclei, and the recount of even-even ground states.
Labels: the tick's frame (reading A, CRY-1885, CRY-1931) first; the older labels (reading B, CRY-213) as they are and
via the Weyl element g of CRY-1567.  Standard order.  Exact integers / Fractions.  Setup copied from sims/run2177/run.py.
Run: PYTHONPATH=. .venv/bin/python sims/run2180/run.py > sims/run2180/out.txt
"""
import sys, os, json, itertools, collections, csv, random
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick
from physics.labels import tick_frame_label, old_label

C = collections.Counter
RES = {}; FAILS = []
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)
def fs(x):
    x = Fr(x); return str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'

R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
ip = lambda u, v: int(np.asarray(u) @ CA @ np.asarray(v))
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)]); NEG = np.array([idx(-R[i]) for i in range(240)])
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
LAB = [tick_frame_label(ROOTS[i]) for i in range(240)]
OLD = [old_label(ROOTS[i]) for i in range(240)]
def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o

# ---------------------------------------------------------------- 0. places, nucleon roots, changer, movers (as run 2177)
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
J6 = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
eights = [H5 + list(T) for T in itertools.combinations(J6, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))]
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(R[s] @ CA @ np.array(e8.THETA, dtype=np.int64))
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
slot = {r: frozenset(k for k, h in enumerate(H5) if G[r, h] == 0) for r in f3}
cset = {idx(R[p] - R[n]) for p in P for n in N if slot[p] == slot[n]}
assert len(P) == 10 and len(N) == 10 and len(cset) == 1 and len(J6) == 6 and len(eights) == 2
CH = next(iter(cset))
MOVPAIR = {idx(R[H5[i]] - R[H5[j]]): (j, i) for i in range(5) for j in range(5) if i != j}   # mover h_i - h_j: from place j to place i
MOV = sorted(MOVPAIR)
s5 = R[H5].sum(axis=0); cv = R[CH]
X3 = eights[0][5:]
GLU = sorted({idx(R[a] - R[b]) for a in X3 for b in X3 if a != b})
kind = {r: LAB[r].kind for r in range(240)}
for h in H5: kind[h] = 'place'; kind[NEG[h]] = '-place'
for p in P: kind[p] = 'p'; kind[NEG[p]] = 'e'
for n in N: kind[n] = 'n'; kind[NEG[n]] = 'nu'
for m in MOV: kind[m] = 'mover'
kind[CH] = 'c'; kind[NEG[CH]] = '-c'
Yv = lambda v: Fr(ip(v, s5), 6); T3v = lambda v: Fr(ip(v, cv), 2); Qv = lambda v: Yv(v) + T3v(v)
colourless = lambda v: all(ip(v, R[g]) == 0 for g in GLU)
norm = lambda v: ip(v, v)
Pk = lambda v: tuple(Fr(ip(v, R[h])) - Fr(ip(v, s5), 5) for h in H5)
check('0 setup as run 2177: five places, 10 + 10 nucleon roots, changer, 20 movers, 6 gluons; Y = <x, s5>/6, T3 = <x, c>/2 on all 240',
      len(H5) == 5 and len(MOV) == 20 and len(GLU) == 6 and all(LAB[r].Y == Yv(R[r]) and LAB[r].T3 == T3v(R[r]) and (LAB[r].colour == '1') == colourless(R[r]) for r in range(240)))
def nm(r):
    k = kind[r]
    if k in ('place', '-place'): return k + str([i for i, h in enumerate(H5) if abs(G[r, h]) == 2][0])
    if k == 'mover': return 'mover%d>%d' % MOVPAIR[r]
    if k in ('p', 'n', 'e', 'nu'): return k + ''.join(str(i) for i in sorted(slot[r] if r in slot else slot[NEG[r]]))
    return k
def two_ways(v):
    """unordered pairs of roots {a, b} with a + b = v, by the kinds of the two"""
    out = C()
    for a in range(240):
        b = idx(v - R[a])
        if b >= a: out[tuple(sorted((kind[a], kind[b])))] += 1
    return out
def obj(v, short=True):
    """what a lattice vector is: zero / a root (its name) / a sum of two roots (how many ways) / more"""
    v = np.asarray(v); n = norm(v)
    if n == 0: return 'zero (weight 0: a Cartan direction)'
    r = idx(v)
    if r >= 0: return 'ROOT ' + (kind[r] if short else nm(r))
    tw = two_ways(v); w = sum(tw.values())
    if w: return '|v|^2=%d, two roots in %d ways' % (n, w)
    return '|v|^2=%d, no two roots (three or more)' % n

# ---------------------------------------------------------------- quark roots (reading A)
QK = [r for r in range(240) if LAB[r].colour == '3' and LAB[r].kind != 'X']
qtype = {}
for r in QK:
    k = LAB[r].kind; pr = [int(x) for x in G[r, H5]]
    if k == 'Q': qtype[r] = ('uL' if LAB[r].T3 == Fr(1, 2) else 'dL', (pr.index(1),))
    elif k == 'ubar(u)': qtype[r] = ('uR', (pr.index(0),))
    else: qtype[r] = ('dR', tuple(i for i in range(5) if pr[i] == -1))
colour_of = {}
for r in QK:
    v = tuple(int(x) for x in G[r, X3])
    colour_of[r] = {(-1, 0, 0): 0, (0, -1, 0): 1, (0, 0, -1): 2, (0, 1, 1): 0, (1, 0, 1): 1, (1, 1, 0): 2}[v]
QA = {(qtype[r][0], qtype[r][1], colour_of[r]): r for r in QK}
check('0 quark roots: 75 = 15 u_L + 15 d_L + 15 u_R (one ring place) + 30 d_R (a pair of places), each (kind, places, colour) once',
      len(QA) == 75 and C(t for t, _, _ in QA) == C(uL=15, dL=15, uR=15, dR=30))
hand = {'uL': 'L', 'dL': 'L', 'uR': 'R', 'dR': 'R'}

# convention C1: the sixteen of (k0 left out, generation j): Q(j) 6, u^c(j) 3, e^c(j) 1, d^c({j,k0}) 3, L({j,k0}) 2, one singlet
def sixteen(k0, j):
    pair = tuple(sorted((j, k0)))
    s = [QA[(t, (j,), c)] for t in ('uL', 'dL') for c in range(3)] + [NEG[QA[('uR', (j,), c)]] for c in range(3)] + [H5[j]]
    s += [NEG[QA[('dR', pair, c)]] for c in range(3)] + [NEG[x] for x in P + N if slot[x] == frozenset(pair)]
    return s
ok16 = True; sing = C()
for k0 in range(5):
    for j in range(5):
        if j == k0: continue
        s = sixteen(k0, j)
        ok15 = all(sorted(C(int(G[a, b]) for b in s).items()) in ([(0, 5), (1, 9), (2, 1)], [(0, 4), (1, 10), (2, 1)]) for a in s)
        m = [x for x in MOV if all(G[x, a] in (0, 1) for a in s) and sum(int(G[x, a]) for a in s) == 10]
        ok15 &= all(sorted(C(int(G[a, b]) for b in s + m).items()) == [(0, 5), (1, 10), (2, 1)] for a in s + m)
        ok16 &= ok15 and len(m) == 1
        if m: sing[(MOVPAIR[m[0]] == (j, k0), MOVPAIR[m[0]] == (k0, j))] += 1
check('0 convention C1 is a sixteen: for each place k0 left out and each j != k0 the 15 roots Q(j), u^c(j), e^c(j), d^c({j,k0}), L({j,k0}) have products 0 or 1, and exactly one mover completes them to sixteen roots each with product 1 with ten and 0 with five of the others (a sixteen; 20 of them, CRY-978)',
      ok16, 'the singlet is the mover (from j to k0, from k0 to j): ' + str(dict(sing)))

# ================================================================ 1. mesons
say('\n== 1. MESONS: q + qbar\' of one colour, reading A.  v = q - q\'')
def rel(a, b):
    """how the ring places of two quark names sit: (sizes, shared)"""
    return (len(a), len(b), len(set(a) & set(b)))
mes = collections.defaultdict(C); mes_ex = {}
for (t1, p1, c1), q in QA.items():
    for (t2, p2, c2), q2 in QA.items():
        if c1 != c2: continue
        v = R[q] - R[q2]
        key = (t1, t2 + '~', rel(p1, p2))
        o = obj(v)
        if o.startswith('|v|^2') and 'two roots' in o: o += ' ' + str(sorted(two_ways(v).items()))
        mes[key][(o, fs(Qv(v)), fs(Yv(v)), fs(T3v(v)))] += 1
        mes_ex.setdefault(key, v)
check('1 for each (quark kind, antiquark kind, how their ring places overlap) the sum is ONE kind of object (the places\' S_5): 33 patterns', all(len(v) == 1 for v in mes.values()), len(mes))
say('   quark  antiquark  places (n, n\', shared)  ->  object  (Q, Y, T3)   [number of ordered pairs of one colour, x3 colours]')
for key in sorted(mes, key=lambda k: (hand[k[0]] + hand[k[1][:-1]], k)):
    for (o, q, y, t), n in mes[key].items():
        say('   %-3s %-4s %-10s %s  -> %s   (Q %s, Y %s, T3 %s)  [%d]' % (key[0], key[1], key[2], hand[key[0]] + hand[key[1][:-1]], o, q, y, t, n // 3))
RES['meson_patterns'] = {str(k): {str(o): n for o, n in v.items()} for k, v in mes.items()}
# headline rules
def mv(t1, p1, t2, p2): return R[QA[(t1, p1, 0)]] - R[QA[(t2, p2, 0)]]
rule = True; n4 = C()
for k0 in range(5):
    for j in range(5):
        for j2 in range(5):
            if len({k0, j, j2}) < 3: continue
            d = lambda g: tuple(sorted((g, k0)))
            # hand-keeping
            rule &= idx(mv('uL', (j,), 'dL', (j,))) == CH and idx(mv('uR', (j,), 'dR', d(j))) == H5[k0]                       # pi+
            rule &= kind.get(idx(mv('dL', (j,), 'dL', (j2,)))) == 'mover' and idx(mv('dL', (j,), 'dL', (j2,))) == idx(mv('dR', d(j2), 'dR', d(j)))   # K0 (note: d_R carries -f)
            vL = mv('uL', (j,), 'dL', (j2,)); vR = mv('uR', (j,), 'dR', d(j2))                                                # K+
            rule &= idx(vL) < 0 and norm(vL) == 4 and idx(vL - cv) in MOV and ip(vL - cv, cv) == 0
            rule &= idx(vR) < 0 and norm(vR) == 4 and idx(vR - R[H5[k0]]) in MOV and ip(vR - R[H5[k0]], R[H5[k0]]) == 0
            n4[(sum(two_ways(vL).values()), sum(two_ways(vR).values()))] += 1
            # hand-flipping
            rule &= idx(mv('uL', (j,), 'dR', d(j))) < 0 and norm(mv('uL', (j,), 'dR', d(j))) == 4 and norm(mv('uR', (j,), 'dL', (j,))) == 4      # pi+ flipping: no root
            rule &= norm(mv('uL', (j,), 'uR', (j,))) == 4 and norm(mv('dL', (j,), 'dR', d(j))) == 4                                             # u ubar, d dbar flipping, one generation
            a = idx(mv('uL', (j,), 'dR', d(j2))); b = idx(mv('uR', (j,), 'dL', (j2,)))                                                           # K+ flipping: proton roots
            rule &= a in P and slot[a] == frozenset(range(5)) - {j, j2, k0} and b in P and slot[b] == frozenset((j, j2))
            a = idx(mv('dL', (j,), 'dR', d(j2))); b = idx(mv('dR', d(j), 'dL', (j2,)))                                                           # K0 flipping: neutron / neutrino root
            rule &= a in N and slot[a] == frozenset(range(5)) - {j, j2, k0} and NEG[b] in N
check('1 kaons, convention C1, all 60 (k0, j, j\'): HAND-KEEPING pi+ = one root (changer on the left hand, the place h_k0 on the right), K0 = d sbar = a mover between the two generations (a root; on the right hand the OPPOSITE mover, the one K0bar is on the left: right-handed quarks carry -f), K+ = u sbar = pi+\'s root + that mover at right angles, |v|^2 = 4, no root; HAND-FLIPPING reversed: one-generation u dbar, u ubar, d dbar have |v|^2 = 4 and are no roots, K+ = a proton root, K0 = a neutron root (or the opposite: a neutrino root)',
      rule, 'ways K+ (left, right) is a sum of two roots: ' + str(dict(n4)))
k0, j, j2 = 4, 0, 1; dj = (0, 4); dj2 = (1, 4)
vK = mv('uL', (j,), 'dL', (j2,))
say('   K+ on the left hand, v = c + mover: its', sum(two_ways(vK).values()), 'ways as two roots by kinds:', dict(two_ways(vK)))
say('   K+ on the right hand, v = h_k0 + mover:', dict(two_ways(mv('uR', (j,), 'dR', dj2))))
say('   pi+ flipping, u_L(j) + dbar_R(j):', dict(two_ways(mv('uL', (j,), 'dR', dj))), '| u_L(j) + ubar_R(j):', dict(two_ways(mv('uL', (j,), 'uR', (j,)))))
n4all = len({tuple(int(x) for x in R[a] + R[b]) for a in range(240) for b in range(240) if G[a, b] == 0})
check('1 a vector of squared length 4 is a sum of two roots at right angles in exactly 7 ways (E8 has 2160 of them)', n4all == 2160 and set(n4) == {(7, 7)}, n4all)

# neutral directions: sums over the three colours of h_q, as vectors (weight 0 directions of the Cartan part)
say('\n   neutral, flavour-diagonal, hand-keeping: weight 0; the Cartan direction sum_colours (h_q - ...):')
g1, g2 = R[GLU[0]], next(R[g] for g in GLU if G[g, GLU[0]] in (1, -1))
def blocks(v):
    """shares of |v|^2 over (Y, T3, the places' four, colour's two), and the share along Q"""
    n = Fr(norm(v))
    if n == 0: return None
    y = Fr(ip(v, s5) ** 2, 30); t = Fr(ip(v, cv) ** 2, 2)
    a, b = ip(v, g1), ip(v, g2); gg = ip(g1, g2); col = Fr(2 * a * a - 2 * gg * a * b + 2 * b * b, 4 - gg * gg)
    q = Qv(v) ** 2 / Fr(4, 3)
    return tuple(fs(x) for x in (n, y / n, t / n, (n - y - t - col) / n, col / n, q / n))
def hsum(t, p): return sum(R[QA[(t, p, c)]] for c in range(3))
dirs = {}
uL, dL, sL, uR, dR_, sR = hsum('uL', (j,)), hsum('dL', (j,)), hsum('dL', (j2,)), hsum('uR', (j,)), hsum('dR', dj), hsum('dR', dj2)
cL, cR = hsum('uL', (j2,)), hsum('uR', (j2,))          # the up-type of generation j' (for the full two-generation sums)
for name, v in (('pi0 / rho0  L: u ubar - d dbar', uL - dL), ('pi0 / rho0  R', uR - dR_),
                ('rho0 vector  L + R', uL - dL + uR - dR_), ('pi0 axial  R - L', uR - dR_ - uL + dL),
                ('eta8 / omega8  L: u ubar + d dbar - 2 s sbar', uL + dL - 2 * sL), ('eta8  R', uR + dR_ - 2 * sR),
                ('eta1  L: u ubar + d dbar + s sbar', uL + dL + sL), ('eta1  R', uR + dR_ + sR),
                ('phi  L: s sbar', sL), ('phi  R', sR), ('omega  L: u ubar + d dbar', uL + dL), ('omega  R', uR + dR_),
                ('omega vector L + R', uL + dL + uR + dR_), ('phi vector L + R', sL + sR)):
    b = blocks(v); dirs[name] = b
    say('     %-48s |v|^2 %-4s shares Y %-6s T3 %-6s places %-6s colour %-3s | along Q %s' % ((name,) + b))
RES['neutral_directions'] = dirs
check('1 pi0 on the left hand = 3 h_c (T3 only); on the right hand = 3 h_k0 (the left-out place); the octet direction u ubar + d dbar - 2 s sbar on the left hand = 3 h_c + 6 (h_j - h_j\') (PREDICTED 6 x the mover alone: WRONG, that is the two whole doublets, u ubar + d dbar - c cbar - s sbar); on the right hand 3 h_k0 - 6 x the mover',
      tuple(uL - dL) == tuple(3 * cv) and tuple(uR - dR_) == tuple(3 * R[H5[k0]]) and tuple(uL + dL - 2 * sL) == tuple(3 * cv + 6 * (R[H5[j]] - R[H5[j2]]))
      and tuple(uL + dL - cL - sL) == tuple(6 * (R[H5[j]] - R[H5[j2]])), 'right hand: ' + str(tuple(uR + dR_ - 2 * sR) == tuple(3 * R[H5[k0]] - 6 * (R[H5[j]] - R[H5[j2]]))))

# the textbook table (C1, k0 = 4, generation j = 0 for u, d and j' = 1 for s); masses from memory, a GUIDE
QN = {'u': {'L': ('uL', (j,)), 'R': ('uR', (j,))}, 'd': {'L': ('dL', (j,)), 'R': ('dR', dj)}, 's': {'L': ('dL', (j2,)), 'R': ('dR', dj2)}}
MES = [('pi+ / rho+', 'u', 'd', '139.57 / 775.1'), ('K+ / K*+', 'u', 's', '493.68 / 891.7'), ('K0 / K*0', 'd', 's', '497.61 / 895.6'),
       ('K0bar', 's', 'd', '497.61'), ('K-', 's', 'u', '493.68'), ('pi-', 'd', 'u', '139.57'),
       ('u ubar (pi0, eta, eta\', rho0, omega, sigma)', 'u', 'u', '134.98, 547.86, 957.78 / 775.3, 782.7 / ~500'),
       ('d dbar (same)', 'd', 'd', ''), ('s sbar (eta, eta\', phi)', 's', 's', '547.86, 957.78 / 1019.46')]
say('\n   TEXTBOOK TABLE (content and masses from memory; C1 with k0 = 4, u, d at place 0, s = d-type at place 1)')
say('   particle | content | hand-keeping LL | RR | hand-flipping LR | RL | Q | masses MeV (memory, guide)')
tab = []
for name, a, b, mass in MES:
    row = [name, a + ' ' + b + 'bar']
    for h1, h2 in ('LL', 'RR', 'LR', 'RL'):
        v = mv(*QN[a][h1], *QN[b][h2]); r = idx(v)
        row.append(('ROOT ' + nm(r)) if r >= 0 else obj(v))
    row += [fs(Qv(mv(*QN[a]['L'], *QN[b]['L']))), mass]; tab.append(row)
    say('   ' + ' | '.join(row))
RES['meson_table'] = tab

# ================================================================ 2. baryons
say('\n== 2. BARYONS: three quark roots, one of each colour, reading A.  v = q0 + q1 + q2')
perms5 = list(itertools.permutations(range(5)))
def canon(names):
    best = None
    for pm in perms5:
        k = tuple(sorted((t, tuple(sorted(pm[x] for x in p))) for t, p in names))
        if best is None or k < best: best = k
    return best
byc = [[k for k in QA if k[2] == c] for c in range(3)]
canon_cache = {}
bar = collections.defaultdict(C); roots3 = collections.defaultdict(C); tot = C(); byhands = collections.defaultdict(C)
for a in byc[0]:
    for b in byc[1]:
        for c in byc[2]:
            v = R[QA[a]] + R[QA[b]] + R[QA[c]]
            names = tuple(sorted(((a[0], a[1]), (b[0], b[1]), (c[0], c[1]))))
            if names not in canon_cache: canon_cache[names] = canon(names)
            key = canon_cache[names]
            r = idx(v); n = norm(v)
            o = ('ROOT ' + kind[r]) if r >= 0 else ('|v|^2=%d' % n)
            bar[key][(o, fs(Qv(v)))] += 1
            hk = ''.join(sorted(t[0] for t, _ in names)) + ' ' + ''.join(sorted(hand[t] for t, _ in names))
            byhands[hk][o] += 1
            tot[o] += 1
            if r >= 0: roots3[r][' '.join(t for t, _ in names)] += 1
assert all(colourless(R[r]) for r in roots3)
check('2 every pattern (kinds and ring places up to the places\' S_5) gives one kind of object', all(len(v) == 1 for v in bar.values()), len(bar))
say('   25^3 = 15625 threes (colour-ordered):', dict(sorted(tot.items(), key=str)))
say('   by (flavours, hands): what the sum is, counts')
for hk in sorted(byhands): say('     %-8s %s' % (hk, dict(sorted(byhands[hk].items(), key=str))))
RES['baryon_by_hands'] = {k: dict(v) for k, v in byhands.items()}; RES['baryon_totals'] = dict(tot)
got = C(kind[r] for r in roots3)
check('2 the sums of three quark roots that are roots are ALL 72 colourless roots', set(roots3) == {r for r in range(240) if LAB[r].colour == '1'}, dict(got))
say('   ways one root of each kind is a sum of three quark roots (colour-ordered), by the three quark kinds:')
for nmk, s in (('proton root', P[0]), ('neutron root', N[0]), ('place', H5[0]), ('changer', CH), ('mover', MOV[0]), ('-changer', NEG[CH]), ('electron root', NEG[P[0]]), ('neutrino root', NEG[N[0]]), ('-place', NEG[H5[0]])):
    say('     %-14s %-9s ways %3d  %s' % (nmk, nm(s), sum(roots3[s].values()), dict(roots3[s])))
waysk = collections.defaultdict(set)
for r in roots3: waysk[kind[r]].add(sum(roots3[r].values()))
RES['ways3'] = {k: sorted(v) for k, v in waysk.items()}
check('2 the number of ways is the same for every root of a kind', all(len(v) == 1 for v in waysk.values()), {k: sorted(v) for k, v in waysk.items()})
# rules by hand
def bv(*names): return sum(R[QA[(t, p, c)]] for c, (t, p) in enumerate(names))
rule = True
for tri in itertools.permutations(range(5), 3):
    a, b, c_ = tri; rest = frozenset(range(5)) - set(tri)
    r = idx(bv(('uL', (a,)), ('uL', (b,)), ('dL', (c_,)))); rule &= r in P and slot[r] == rest
    r = idx(bv(('uL', (a,)), ('dL', (b,)), ('dL', (c_,)))); rule &= r in N and slot[r] == rest
for a in range(5):
    for b in range(5):
        rule &= idx(bv(('uL', (a,)), ('uL', (a,)), ('dL', (b,)))) < 0 and idx(bv(('uL', (a,)), ('uL', (b,)), ('dL', (a,)))) < 0
check('2 three left-handed: u_L u_L d_L is a root exactly when the three ring places are different, and then it is the proton root whose slot is the two places NOT used (u_L d_L d_L: the neutron root); with a place used twice it is no root (|v|^2 = 4), with one place three times |v|^2 = 8',
      rule and norm(bv(('uL', (0,)), ('uL', (0,)), ('dL', (0,)))) == 8 and norm(bv(('uL', (0,)), ('uL', (0,)), ('dL', (1,)))) == 4)

GEN = {'u': {'L': ('uL', (j,)), 'R': ('uR', (j,))}, 'd': {'L': ('dL', (j,)), 'R': ('dR', dj)}, 's': {'L': ('dL', (j2,)), 'R': ('dR', dj2)}}
BAR = [('p / Delta+', 'uud', '938.27 / 1232'), ('n / Delta0', 'udd', '939.57 / 1232'), ('Delta++', 'uuu', '1232'), ('Delta-', 'ddd', '1232'),
       ('Lambda / Sigma0 / Sigma*0', 'uds', '1115.68 / 1192.64 / 1383.7'), ('Sigma+ / Sigma*+', 'uus', '1189.37 / 1382.8'), ('Sigma- / Sigma*-', 'dds', '1197.45 / 1387.2'),
       ('Xi0 / Xi*0', 'uss', '1314.86 / 1531.8'), ('Xi- / Xi*-', 'dss', '1321.71 / 1535.0'), ('Omega-', 'sss', '1672.45')]
say('\n   TEXTBOOK TABLE (content and masses from memory; C1 with k0 = 4, u, d at place 0, s = d-type at place 1; hands in the order of the content)')
btab = []
for name, cont, mass in BAR:
    seen = {}
    for hs in itertools.product('LR', repeat=3):
        key = tuple(sorted(zip(cont, hs)))
        if key in seen: continue
        v = bv(*[GEN[f][h] for f, h in zip(cont, hs)]); r = idx(v)
        seen[key] = (''.join(hs), ('ROOT ' + nm(r)) if r >= 0 else obj(v), fs(Qv(v)), fs(Yv(v)), fs(T3v(v)))
    rts = [(h, o) for h, o, *_ in seen.values() if o.startswith('ROOT')]
    say('   %-26s %s  Q %s  masses %s (memory, guide)' % (name, cont, list(seen.values())[0][2], mass))
    for h, o, q, y, t in seen.values(): say('        hands %s -> %-40s (Y %s, T3 %s)' % (h, o, y, t))
    btab.append([name, cont, mass, list(seen.values())])
RES['baryon_table'] = btab
def brow(cont, k0_, j_, j2_):
    g = {'u': {'L': ('uL', (j_,)), 'R': ('uR', (j_,))}, 'd': {'L': ('dL', (j_,)), 'R': ('dR', tuple(sorted((j_, k0_))))}, 's': {'L': ('dL', (j2_,)), 'R': ('dR', tuple(sorted((j2_, k0_))))}}
    out = {}
    for hs in itertools.product('LR', repeat=3):
        v = bv(*[g[f][h] for f, h in zip(cont, hs)]); r = idx(v)
        out[tuple(sorted(zip(cont, hs)))] = (r, kind[r]) if r >= 0 else (-1, norm(v))
    return out
ref = {cont: {k: v[1] for k, v in brow(cont, 4, 0, 1).items()} for _, cont, _ in BAR}
same_all = True; ident = True
for k0_ in range(5):
    for j_ in range(5):
        for j2_ in range(5):
            if len({k0_, j_, j2_}) < 3: continue
            rows_ = {cont: brow(cont, k0_, j_, j2_) for _, cont, _ in BAR}
            same_all &= all({k: v[1] for k, v in rows_[c_].items()} == ref[c_] for c_ in rows_)
            pS = next(x for x in P if slot[x] == frozenset((j_, k0_))); nS = next(x for x in N if slot[x] == frozenset((j_, k0_)))
            pS2 = next(x for x in P if slot[x] == frozenset((j2_, k0_))); nS2 = next(x for x in N if slot[x] == frozenset((j2_, k0_)))
            U, D, S_ = 'u', 'd', 's'
            ident &= rows_['uud'][tuple(sorted(((U, 'L'), (U, 'R'), (D, 'R'))))][0] == pS and rows_['udd'][tuple(sorted(((U, 'R'), (D, 'L'), (D, 'R'))))][0] == nS
            ident &= rows_['uss'][tuple(sorted(((U, 'R'), (S_, 'L'), (S_, 'R'))))][0] == nS                 # Xi0 = the neutron's own root
            ident &= rows_['uus'][tuple(sorted(((U, 'L'), (U, 'R'), (S_, 'R'))))][0] == pS2 and rows_['uds'][tuple(sorted(((U, 'R'), (D, 'L'), (S_, 'R'))))][0] == nS2
            ident &= rows_['uud'][tuple(sorted(((U, 'L'), (U, 'R'), (D, 'L'))))][0] == H5[j_] and rows_['uus'][tuple(sorted(((U, 'L'), (U, 'R'), (S_, 'L'))))][0] == H5[j2_]
            ident &= rows_['udd'][tuple(sorted(((U, 'L'), (D, 'L'), (D, 'R'))))][0] == idx(R[H5[j_]] - R[H5[k0_]]) and rows_['uss'][tuple(sorted(((U, 'L'), (S_, 'L'), (S_, 'R'))))][0] == idx(R[H5[j_]] - R[H5[k0_]])
            ident &= rows_['uds'][tuple(sorted(((U, 'L'), (D, 'R'), (S_, 'L'))))][0] == idx(R[H5[j2_]] - R[H5[k0_]])
hasroot = {c_: sorted(''.join(h for _, h in k) + ':' + str(v) for k, v in ref[c_].items() if isinstance(v, str)) for c_ in ref}
check('2 one generation (C1), all 60 (k0, j, j\'): which contents are roots on some hands: uud, udd, uds, uus, uss (Q = 1 or 0) yes; uuu, ddd, dds, dss, sss (Q = 2 or -1) on NO hands; so the line runs by charge, not by octet against decuplet',
      same_all and {c_ for c_, v in hasroot.items() if v} == {'uud', 'udd', 'uds', 'uus', 'uss'}, hasroot)
check('2 one generation (C1): p = u_L u_R d_R = the proton root of slot {j, k0}; n = u_R d_L d_R = the neutron root of {j, k0}; Xi0 = u_R s_L s_R = the SAME root as the neutron; Sigma+ = u_L u_R s_R = the proton root of {j\', k0}; Lambda / Sigma0 = u_R d_L s_R = the neutron root of {j\', k0}; u_L u_R d_L = the place h_j, u_L u_R s_L = h_j\'; u_L d_L d_R = u_L s_L s_R = the mover h_j - h_k0; u_L d_R s_L = h_j\' - h_k0: a left and a right quark at one ring place cancel the place, so the sum keeps the name of one quark only', ident)
dpp = bv(('uL', (0,)), ('uL', (1,)), ('uR', (0,)))
check('2 Delta++ (uuu, Q = 2) is never a root (no root has |Q| > 4/3); least |v|^2 is 4: u_L u_L u_R = 2 e_3 + f = a place + the changer at right angles',
      max(abs(LAB[r].charge) for r in range(240)) == Fr(4, 3) and all(o[0] != 'ROOT' for k in byhands if k.startswith('uuu') for o in [x.split() for x in byhands[k]])
      and min(int(x.split('=')[1]) for k in byhands if k.startswith('uuu') for x in byhands[k]) == 4 and norm(dpp) == 4 and idx(dpp - cv) == H5[1] and G[H5[1], CH] == 0,
      {k: dict(v) for k, v in byhands.items() if k.startswith('uuu')})
ddd = {k: dict(v) for k, v in byhands.items() if k.startswith('ddd')}
check('2 Delta- (ddd, Q = -1) with the three d at DIFFERENT ring places (not one generation) is a root on three of the four hand contents: d_L d_L d_R = -changer, d_L d_R d_R = an electron root, d_R d_R d_R = the opposite of a place; d_L d_L d_L never',
      set(x for x in ddd['ddd LLR'] if x.startswith('ROOT')) == {'ROOT -c'} and set(x for x in ddd['ddd LRR'] if x.startswith('ROOT')) == {'ROOT e'}
      and set(x for x in ddd['ddd RRR'] if x.startswith('ROOT')) == {'ROOT -place'} and not any(x.startswith('ROOT') for x in ddd['ddd LLL']), ddd)
uud = {k: dict(v) for k, v in byhands.items() if k.startswith('duu')}
say('   uud by hands (all places):', uud)
say('   udd by hands (all places):', {k: dict(v) for k, v in byhands.items() if k.startswith('ddu')})

# ================================================================ 1b/2b. reading B
say('\n== reading B')
gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
GP = np.array([idx(gN @ R[i]) for i in range(240)])
check('B via g: g of CRY-1567 is an isometry of the roots carrying A\'s T3, Y onto the older ones on 240: every sum, length and \'root or not\' above is unchanged; only the generation\'s name changes',
      all(GP[i] >= 0 for i in range(240)) and all(G[GP[a], GP[b]] == G[a, b] for a in range(0, 240, 7) for b in range(240)) and all(OLD[GP[i]].T3 == LAB[i].T3 and OLD[GP[i]].Y == LAB[i].Y for i in range(240)))
gmap = collections.defaultdict(C)
for (t, p, c), q in QA.items(): gmap[(t, p)][(OLD[GP[q]].kind, OLD[GP[q]].generation)] += 1
say('   A\'s quark (kind, ring places) -> older label of g q (kind, copy):')
for k in sorted(gmap): say('     %-3s %-7s -> %s' % (k[0], k[1], dict(gmap[k])))
xpl = [k for k in range(5) if OLD[GP[H5[k]]].generation is None]
say('   the ring place g sends to no matter (X):', xpl)
okc1 = len(xpl) == 1
if okc1:
    X = xpl[0]
    for jj in range(5):
        if jj == X: continue
        cps = {abs(OLD[GP[QA[(t, p, c)]]].generation or 0) for c in range(3) for t, p in (('uL', (jj,)), ('dL', (jj,)), ('uR', (jj,)), ('dR', tuple(sorted((jj, X)))))}
        okc1 &= len(cps) == 1 and 0 not in cps
check('B via g: convention C1 with k0 = the place g sends to no matter IS the older labels\' copy: u_L, d_L, u_R at place j and d_R at {j, k0} are the twelve quark roots of one copy, for the four j', okc1)

say('   B as it is (old_label, CRY-213): 48 quark roots = 4 copies x (u_L, d_L, u_R, d_R) x 3 colours')
bq = {}
for r in range(240):
    o = OLD[r]
    t = {'u': 'uL', 'd': 'dL', '-u^c': 'uR', '-d^c': 'dR'}.get(o.kind)
    if t: bq[(t, abs(o.generation), o.colour)] = r
cols = sorted({k[2] for k in bq})
check('B raw: 48 quark roots, three colour labels', len(bq) == 48 and len(cols) == 3, cols)
oY = lambda v: Fr(int(v[4])) - Fr(5, 6) * int(v[3])
bm = collections.defaultdict(C)
for (t1, g1_, c1), q in bq.items():
    for (t2, g2_, c2), q2 in bq.items():
        if c1 != c2: continue
        v = R[q] - R[q2]; r = idx(v); n = norm(v)
        o = 'zero' if n == 0 else (('ROOT ' + OLD[r].kind) if r >= 0 else '|v|^2=%d' % n)
        bm[(t1, t2 + '~', 'same copy' if g1_ == g2_ else 'two copies')][o] += 1
for k in sorted(bm, key=lambda k: (hand[k[0]] + hand[k[1][:-1]], k)): say('     %-3s %-4s %-10s -> %s' % (k[0], k[1], k[2], dict(bm[k])))
RES['B_raw_mesons'] = {str(k): dict(v) for k, v in bm.items()}
def one(k): return set(bm[k])
check('B raw: the same headlines: pi+ = u dbar of one copy is one root on each hand (the W on the left); K0 = d sbar a root on both hands for all pairs of copies; K+ = u sbar across copies |v|^2 = 4, no root; hand-flipping: one copy never a root (|v|^2 = 4), two copies always a root',
      one(('uL', 'dL~', 'same copy')) == {'ROOT W_boson'} and len(one(('uR', 'dR~', 'same copy'))) == 1 and all(x.startswith('ROOT') for x in one(('uR', 'dR~', 'same copy')))
      and all(x.startswith('ROOT') for k in (('dL', 'dL~', 'two copies'), ('dR', 'dR~', 'two copies'), ('uL', 'uL~', 'two copies'), ('uR', 'uR~', 'two copies')) for x in one(k))
      and one(('uL', 'dL~', 'two copies')) == {'|v|^2=4'} and one(('uR', 'dR~', 'two copies')) == {'|v|^2=4'}
      and all(one((a, b, 'same copy')) == {'|v|^2=4'} and all(x.startswith('ROOT') for x in one((a, b, 'two copies'))) for a, b in (('uL', 'dR~'), ('uL', 'uR~'), ('dL', 'dR~'), ('dL', 'uR~'), ('uR', 'dL~'), ('dR', 'dL~'), ('uR', 'uL~'), ('dR', 'uL~'))))
bb = collections.defaultdict(C)
for a in [k for k in bq if k[2] == cols[0]]:
    for b in [k for k in bq if k[2] == cols[1]]:
        for c in [k for k in bq if k[2] == cols[2]]:
            v = R[bq[a]] + R[bq[b]] + R[bq[c]]; r = idx(v); n = norm(v)
            ok_col = ip(v, e8.ROOTS[0]) is not None
            o = ('ROOT ' + OLD[r].kind) if r >= 0 else '|v|^2=%d' % n
            ncop = len({a[1], b[1], c[1]})
            bb[(''.join(sorted(x[0][0] for x in (a, b, c))) + ' ' + ''.join(sorted(hand[x[0]] for x in (a, b, c))), ncop)][o] += 1
say('   B raw, three quark roots of three colours: (flavours hands, number of different copies) -> what the sum is')
for k in sorted(bb): say('     %-8s copies %d -> %s' % (k[0], k[1], dict(sorted(bb[k].items()))))
RES['B_raw_baryons'] = {str(k): dict(v) for k, v in bb.items()}
b1 = {k[0]: set(v) for k, v in bb.items() if k[1] == 1}
say('   B raw, one copy: the hand contents that give a root:', {k: sorted(x for x in v if x.startswith('ROOT')) for k, v in b1.items() if any(x.startswith('ROOT') for x in v)})
check('B raw, as in A: a one-copy uud is a root on the hand contents L L R (B\'s e^c = a place) and L R R (B\'s positron-type doublet member = a proton root), udd on L L R (nu^c = a mover) and L R R; three left-handed of ONE copy never a root, of three different copies a root; uuu never; one-copy ddd never',
      not any(x.startswith('ROOT') for x in bb[('duu LLL', 1)]) and any(x.startswith('ROOT') for x in bb[('duu LLL', 3)]) and not any(x.startswith('ROOT') for k in bb if k[0].startswith('uuu') for x in bb[k]) and not any(x.startswith('ROOT') for k in bb if k[0].startswith('ddd') and k[1] == 1 for x in bb[k])
      and {k: sorted(x for x in v if x.startswith('ROOT')) for k, v in b1.items() if any(x.startswith('ROOT') for x in v)} == {'ddu LLR': ['ROOT nu^c'], 'duu LLR': ['ROOT e^c'], 'ddu LRR': ['ROOT -nu'], 'duu LRR': ['ROOT -e']},
      {k: dict(v) for k, v in bb.items() if k[0].startswith('duu') and k[1] == 1})

# ================================================================ 3. the 248 by class
say('\n== 3. THE 248 DIRECTIONS BY CLASS (reading A), with charges, and what nucleon and lepton roots feel')
NUC = P + N; LEP = [NEG[x] for x in NUC]
OBS = {'p': 'READING-dependent: lepton anti-doublet member Q=+1 (5 ring pairs x2: observed 3 + Higgs-type; surplus 6 pairs) / nucleus picture: proton root',
       'n': 'anti-doublet member Q=0 (antineutrino / Higgs-type slot) / neutron root', 'e': 'left electron-type (observed: e, mu, tau; 10 pairs here)',
       'nu': 'neutrino / neutral Higgs-type slot', 'place': 'e^c right-handed positron-type (observed 3; 5 here)', '-place': 'right-handed electron-type',
       'mover': 'NONE OBSERVED as a particle (nu^c / sterile-neutrino type; neutral under Y, T3, colour)', 'c': 'W+', '-c': 'W-',
       'Q': 'left quarks (observed 3 generations x 6; 5 ring places here)', 'Qbar': 'their antiquarks', 'ubar(u)': 'right up-type quarks (3 observed; 5 here)',
       'u^c': 'their antiquarks', 'dbar': 'right down-type quarks (3 observed; 10 pairs here)', 'd^c': 'their antiquarks', 'gluon': 'gluons (6 of 8; 2 in the Cartan part)',
       'X': 'NONE OBSERVED (the (3, 2, 5/6) leptoquark carriers of SU(5), textbook from memory)'}
cls = collections.defaultdict(list)
for r in range(240): cls[kind[r]].append(r)
say('   class: count | colour, Y, T3, Q | places\' charges P_k (sorted) | products with the 20 nucleon roots {value: count over (root, nucleon root)} | what a nucleon root becomes when the root is added | observed (textbook, memory)')
ctab = []
for k in ['p', 'n', 'e', 'nu', 'place', '-place', 'mover', 'c', '-c', 'Q', 'Qbar', 'ubar(u)', 'u^c', 'dbar', 'd^c', 'gluon', 'X']:
    rs = cls[k]
    ch = C((LAB[r].colour, fs(LAB[r].Y), fs(LAB[r].T3), fs(LAB[r].charge)) for r in rs)
    pk = C(tuple(sorted(fs(x) for x in Pk(R[r]))) for r in rs)
    pr = C(int(G[r, a]) for r in rs for a in NUC)
    becomes = C(kind[idx(R[r] + R[a])] for r in rs for a in NUC if G[r, a] == -1)
    becl = C(kind[idx(R[r] + R[a])] for r in rs for a in LEP if G[r, a] == -1)
    row = (k, len(rs), dict(ch), dict(pk), dict(sorted(pr.items())), dict(becomes), dict(becl), OBS[k]); ctab.append(row)
    say('   %-8s %3d | %s | P_k %s | <r, nucleon> %s | nucleon + r -> %s | lepton + r -> %s | %s' % row)
RES['classes'] = [list(map(str, r)) for r in ctab]
check('3 counts: 72 colourless = 20 + 20 doublet roots + 10 places and opposites + 20 movers + 2 changer; 168 coloured = 150 quark type (30 + 30 + 15 + 15 + 30 + 30) + 6 gluons + 12 X; 240 + 8 = 248',
      [len(cls[k]) for k in ['p', 'n', 'e', 'nu', 'place', '-place', 'mover', 'c', '-c', 'Q', 'Qbar', 'ubar(u)', 'u^c', 'dbar', 'd^c', 'gluon', 'X']] == [10, 10, 10, 10, 5, 5, 20, 1, 1, 30, 30, 15, 15, 30, 30, 6, 12] and sum(map(len, cls.values())) == 240)
xr = cls['X']
xch = C((LAB[r].colour, fs(LAB[r].Y), fs(LAB[r].T3), fs(LAB[r].charge)) for r in xr)
xact = C((kind[a], kind[idx(R[r] + R[a])]) for r in xr for a in NUC + LEP + H5 if G[r, a] == -1)
say('   X added to a nucleon, lepton or place root:', dict(xact))
check('3 X roots: colour 3 or 3bar, Y = +-5/6, Q = +-4/3 or +-1/3, no places\' charge (P_k = 0); each has product +-1 with 10 of the 20 nucleon roots and turns a nucleon root into a right-handed down-type quark root (or antiquark), a lepton root likewise: ordinary matter of the nucleus picture is charged under it, and it is coloured',
      all(all(x == 0 for x in Pk(R[r])) for r in xr) and all(C(int(G[r, a]) for a in NUC) == C({0: 10, 1: 10}) or C(int(G[r, a]) for a in NUC) == C({0: 10, -1: 10}) for r in xr), dict(xch))
mact = C((kind[a], kind[idx(R[m] + R[a])]) for m in MOV for a in range(240) if G[m, a] == -1)
say('   a mover added to a root: (kind -> kind): count', dict(mact))
check('3 movers: every charge 0 but the places\' (P_k = +1, -1, 0, 0, 0); a mover keeps the kind of every root it can be added to (it only changes ring places): it has product +-1 with 112 roots (114 with itself and its opposite, CRY-1933), all matter kinds, quarks included, never the changer, gluons, X',
      all(k1 == k2 for (k1, k2) in mact) and all(sorted(Pk(R[m])) == [-1, 0, 0, 0, 1] for m in MOV) and not any(k in mact for k in (('c', 'c'), ('gluon', 'gluon'), ('X', 'X'))),
      'roots a mover can be added to or has product +-1 with: %d' % len({a for a in range(240) if G[MOV[0], a] != 0 and a not in (MOV[0], NEG[MOV[0]])}))
# the eight Cartan directions: charges of each class
say('   the eight weight-0 directions: Y (s5), T3 (c), colour two, the places\' four P_k.  Which classes carry each (number of roots with charge != 0):')
carr = {'Y': [r for r in range(240) if LAB[r].Y != 0], 'T3': [r for r in range(240) if LAB[r].T3 != 0], 'Q (photon)': [r for r in range(240) if LAB[r].charge != 0],
        'Z (6Y - 10 T3)': [r for r in range(240) if 6 * LAB[r].Y - 10 * LAB[r].T3 != 0], 'colour': [r for r in range(240) if LAB[r].colour != '1'],
        'places\' four': [r for r in range(240) if any(x != 0 for x in Pk(R[r]))]}
for k, v in carr.items(): say('     %-16s %3d roots: %s' % (k, len(v), dict(C(kind[r] for r in v))))
RES['cartan_carriers'] = {k: dict(C(kind[r] for r in v)) for k, v in carr.items()}
check('3 the places\' four directions are carried by 220 roots: all but the changer, the gluons and X; every matter root, nucleon roots (2/5 x3, -3/5 x2), places, movers, quarks',
      len(carr['places\' four']) == 220 and {kind[r] for r in range(240)} - {kind[r] for r in carr['places\' four']} == {'c', '-c', 'gluon', 'X'})
# surplus of ring places
say('   five ring places against three observed generations (C1: four copies per left-out place, CRY-978; B: three copies and a fourth): per class, roots in three generations of C1 / all:')
for kq, n3, na in (('left quarks Q', 18, 30), ('right up-type', 9, 15), ('right down-type', 9, 30), ('lepton doublets L', 6, 20), ('e^c', 3, 5)): say('     %-18s %d of %d' % (kq, n3, na))

# ================================================================ 4. nuclei, one line each
say('\n== 4. NUCLEI: three one-liners')
allsum = sum(R[a] for a in NUC)
check('4 holes: the 20 nucleon roots sum to 2 s5, so the complement of a set S (Z, N) is (10 - Z, 10 - N) with sum 2 s5 - S (run 2174)', tuple(allsum) == tuple(2 * s5))
W5 = lambda r: orbit(r)[5 % len(orbit(r))]
tw = all((W5(a) in N if a in P else W5(a) in P) and slot[W5(a)] == slot[a] and G[a, W5(a)] == 1 and norm(R[a] + R[W5(a)]) == 6 for a in NUC)
vtw = R[P[0]] + R[W5(P[0])]
check('4 slot twins: W^5 a is the nucleon root of the OTHER kind in the same slot (p_S, n_S): product +1, sum of |v|^2 = 6 with (Y, T3, Q) = (1, 0, 1), not a closed object; two LIKE nucleon roots never share a slot',
      tw and (Yv(vtw), T3v(vtw), Qv(vtw)) == (1, 0, 1), 'two roots: ' + str(dict(two_ways(vtw))))
likeok = True; lk = C()
for S_ in (P, N):
    for a, b in itertools.combinations(S_, 2):
        if slot[a] & slot[b]: likeok &= G[a, b] == 1; lk['share a place: product 1, |sum|^2 = 6'] += 1
        else:
            e = (set(range(5)) - slot[a] - slot[b]).pop(); v = R[a] + R[b]
            likeok &= G[a, b] == 0 and tuple(v) == tuple(R[H5[e]] + (cv if S_ is P else -cv)) and Pk(v) == Pk(R[H5[e]])
            lk['disjoint slots: product 0, sum = place +- changer'] += 1
vpp = R[P[0]] + R[next(b for b in P if not slot[b] & slot[P[0]])]
check('4 pairing: two like nucleon roots on disjoint slots (15 pairs a kind) sum to h_e +- c, e the fifth place: |v|^2 = 4, the same vector for all three ways of pairing the four places, its places\' charge that of the place e alone; p p gives (Y, T3, Q) = (1, 1, 2) (the Delta++ vector), n n (1, -1, 0); a p p pair and an n n pair at one e sum to 2 h_e (the closed four, CRY-1886)',
      likeok and (Yv(vpp), T3v(vpp), Qv(vpp)) == (1, 1, 2), str(dict(lk)) + ' | two roots: ' + str(dict(two_ways(vpp))))
random.seed(2180); dip = True
for _ in range(2000):
    S_ = random.sample(NUC, random.randint(1, 20)); Z = sum(1 for a in S_ if a in P); Nn = len(S_) - Z
    dip &= sum(int(G[a, CH]) for a in S_) == Z - Nn
    dip &= sum(1 for a in S_ if idx(R[a] - cv) >= 0 and idx(R[a] - cv) not in S_) == sum(1 for a in S_ if a in P and W5(a) not in S_)
check('4 the changer on a whole set: sum over members <a, c> = Z - N (2000 random sets); -c can be added to exactly the proton roots whose slot twin is absent (each to its twin n_S), so the changer\'s collective sum is the neutron excess and nothing of the slots', dip)

# ================================================================ 5. even-even ground states (a published fact, recounted)
say('\n== 5. even-even ground states in registry/data/iaea_ground_states.csv')
rows = list(csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_ground_states.csv'))))
ee = [r for r in rows if int(r['z']) % 2 == 0 and int(r['n']) % 2 == 0 and int(r['z']) > 0 and int(r['n']) > 0]
jpc = C(r['jp'].strip() for r in ee)
say('   rows', len(rows), '| even-even (Z, N > 0):', len(ee), '| jp values:', dict(jpc.most_common()))
ee0 = [r for r in rows if int(r['z']) % 2 == 0 and int(r['n']) % 2 == 0]
say('   with Z = 0 or N = 0 allowed:', len(ee0), dict(C(r['jp'].strip() for r in ee0).most_common()))
RES['even_even'] = {'rows': len(rows), 'even_even': len(ee), 'jp': dict(jpc), 'with_zero': len(ee0), 'jp_with_zero': dict(C(r['jp'].strip() for r in ee0))}
check('5 every even-even ground state with a spin and parity in the file is 0+: 849 firm and 1 in brackets (850 of 850); 9 more rows have no entry',
      set(jpc) == {'0+', '(0+)', ''} and jpc['0+'] + jpc['(0+)'] == 850, dict(jpc))
say('   the one in brackets and the nine without:', [(r['z'], r['n'], r['symbol'], r['jp']) for r in ee if r['jp'].strip() != '0+'])

say('\nchecks: %d, failing: %d %s' % (len(RES), len(FAILS), FAILS))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
