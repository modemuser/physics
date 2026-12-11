"""run2188: a bigger body in more frames.  Units of four frames (closed fours) stacked up the levels of E9,
capacity of k frames, and the 8-frame window as the unit.  See predictions.md (written first).
Labels: the tick's frame (CRY-1885), standard order, five places, 20 nucleon roots (objects as run 2175).
Exact integers only.  Run: PYTHONPATH=. .venv/bin/python sims/run2188/run.py > sims/run2188/out.txt
"""
import sys, os, json, itertools, collections
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick

C = collections.Counter
RES = {}; FAILS = []
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

# ================================================================ 0. objects (copied from run 2175, section 0)
R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)])
TH = np.array(e8.THETA, dtype=np.int64); BIT = R @ CA @ TH
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(BIT[s])
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
assert len(P) == 10 and len(N) == 10
NUC = P + N
G20 = G[np.ix_(NUC, NUC)].astype(np.int64)
KIND = ['p'] * 10 + ['n'] * 10

GB = np.zeros((20, 30), dtype=np.int64)          # g_t for t = 1..30
for i, r in enumerate(NUC):
    cur = r
    for t in range(30):
        cur = int(W[cur]); GB[i, t] = BIT[cur]
CUM = GB.cumsum(axis=1)                            # running level after tick t (t = 1..30), start level 0
assert (GB.sum(axis=1) == -3).all()
DM = 8
BS = np.zeros((20, 20, 2 * DM + 1), dtype=np.int64)   # B_same(a, b; d), d = m_a - m_b
COP = np.zeros((20, 20, 2 * DM + 1), dtype=np.int64)
for a in range(20):
    for b in range(20):
        rel = CUM[a] - CUM[b]
        for d in range(-DM, DM + 1):
            same = (rel + d == 0)
            COP[a, b, d + DM] = same.sum(); BS[a, b, d + DM] = (GB[a] * GB[b] * same).sum()
bs = lambda a, b, d: int(BS[a, b, d + DM]) if -DM <= d <= DM else 0
FOURS = [f for f in itertools.combinations(range(20), 4) if all(G20[i, j] == 0 for i, j in itertools.combinations(f, 2))]
assert len(FOURS) == 30
NF = len(FOURS)

# ================================================================ 1. checks against run 2175
say('== 1. reproduced from run 2175 (CRY-1929)')
check('1 B_same is never negative for like kinds, never positive for unlike',
      all((BS[a, b] >= 0).all() if KIND[a] == KIND[b] else (BS[a, b] <= 0).all() for a in range(20) for b in range(20) if a != b))
check('1 two nucleon roots d levels apart never share a frame when |d| >= 4 (so B_same = 0 there)',
      all(COP[a, b, d + DM] == 0 for a in range(20) for b in range(20) for d in range(-DM, DM + 1) if abs(d) >= 4))
# the free chain: one linked pair alternating up the levels
def chain_value(seq):
    return sum(bs(seq[i], seq[j], i - j) for i in range(len(seq)) for j in range(i + 1, len(seq)))
links = [(p, n) for p in range(10) for n in range(10, 20) if G20[p, n] == -1]
best_chain = {}
for A in range(2, 13):
    v = min(min(chain_value([(p if i % 2 == 0 else n) for i in range(A)]), chain_value([(n if i % 2 == 0 else p) for i in range(A)])) for p, n in links)
    best_chain[A] = v
say('   linked pair alternating up the levels, least B_same by A:', best_chain)
check('1 the chain reaches -6(A - 1) for A <= 6 (CRY-1929)', all(best_chain[A] == -6 * (A - 1) for A in range(2, 7)), best_chain)
RES['chain'] = best_chain

# ================================================================ 2. the unit: a closed four in one frame
say('\n== 2. the unit: a closed four with its four members in one frame')
def window_of(members_levels, upto=30):
    """frames touched by the members over ticks 0..upto (start state included)"""
    lv = set()
    for a, m in members_levels:
        lv.add(m); lv.update(int(m + x) for x in CUM[a, :upto])
    return lv
e_int = [sum(bs(a, b, 0) for a, b in itertools.combinations(f, 2)) for f in FOURS]
win = [len(window_of([(a, 0) for a in f], 30)) for f in FOURS]
win29 = [len(window_of([(a, 0) for a in f], 29)) for f in FOURS]
say('   internal B_same of the 30 closed fours (one frame):', dict(sorted(C(e_int).items())))
say('   frames touched by a four over ticks 0..30:', dict(C(win)), '| over ticks 0..29 (30 states):', dict(C(win29)))
E_ALPHA = min(e_int)
say('   least internal value e_alpha =', E_ALPHA, '| the free chain at A = 4:', best_chain[4])
RES['e_int'] = dict(C(e_int)); RES['win'] = dict(C(win)); RES['win29'] = dict(C(win29))

# bonds between two units at base offset s (unit g s levels above unit f): d = m_f - m_g = -s
def bond(f, g, s): return sum(bs(a, b, -s) for a in FOURS[f] for b in FOURS[g])
BOND = {s: np.array([[bond(f, g, s) for g in range(NF)] for f in range(NF)], dtype=np.int64) for s in range(0, 9)}
disj = np.array([[len(set(FOURS[f]) & set(FOURS[g])) == 0 for g in range(NF)] for f in range(NF)])
for s in range(0, 9):
    M = BOND[s] if s else np.where(disj, BOND[0], 10 ** 6)
    vals = C(int(x) for x in M.flatten() if x < 10 ** 6)
    say('   two units, offset s = %d: bond values' % s, dict(sorted(vals.items())), '| least', int(M.min()))
    RES['bond_s%d' % s] = dict(sorted(vals.items()))
check('2 units 4 or more frames apart have bond exactly 0 (P1.1, P3.1)', all((BOND[s] == 0).all() for s in range(4, 9)))

# ================================================================ 3. chains of n units at spacing s (dynamic programme over the last 3 units)
say('\n== 3. n units at bases 0, s, 2s, ...: least total B_same (internal + bonds), every choice of fours')
def chain_units(s, nmax):
    mem = 3 // s if s <= 3 else 0         # units further back than 3 levels never meet
    out = {}
    if mem == 0:
        for n in range(1, nmax + 1): out[n] = n * E_ALPHA
        return out, None
    E = np.array(e_int, dtype=np.int64)
    B1 = BOND[s]; B2 = BOND[2 * s] if 2 * s <= 8 else np.zeros_like(B1); B3 = BOND[3 * s] if 3 * s <= 8 else np.zeros_like(B1)
    BIG = 10 ** 9
    # state = the last min(mem, n) fours; pad with a dummy index NF (no bond)
    pad = lambda M: np.pad(M, ((0, 1), (0, 1)))
    B1p, B2p, B3p = pad(B1), pad(B2), pad(B3)
    K = NF + 1
    dp = np.full((K, K, K), BIG, dtype=np.int64)       # (x3, x2, x1) = third last, second last, last
    for f in range(NF): dp[NF, NF, f] = E[f]
    out[1] = int(dp.min())
    arg = []
    for n in range(2, nmax + 1):
        new = np.full((K, K, K), BIG, dtype=np.int64)
        # new state (x2, x1, y) = min over x3 of dp[x3, x2, x1] + E[y] + B1[x1, y] + B2[x2, y] + B3[x3, y]
        for y in range(NF):
            add = dp + B3p[:, y][:, None, None]
            m = add.min(axis=0)                           # over x3 -> (x2, x1)
            new[:, :, y] = m + E[y] + B1p[:, y][None, :] + B2p[:, y][:, None]
        if mem < 3:     # bonds of reach beyond mem are zero anyway; state keeps 3 for simplicity
            pass
        dp = new; out[n] = int(dp.min())
    return out, None
CHAINS = {}
for s in (1, 2, 3, 4):
    o, _ = chain_units(s, 16)
    CHAINS[s] = o
    per = {n: (v, str(np.round(v / (4 * n), 3))) for n, v in o.items()}
    inc = [o[n] - o[n - 1] for n in range(2, 17)]
    say('   s = %d: least total by n units (A = 4n):' % s, o)
    say('          increments:', inc, '| per nucleon at n = 16:', round(o[16] / 64, 4), '| free chain at A = 4n (-6(A-1)):', [-6 * (4 * n - 1) for n in (1, 2, 3, 4)])
RES['chains'] = {str(s): v for s, v in CHAINS.items()}
# binding beyond the units' own: least total - n e_alpha, against the measured excess of n alphas
meas = {2: -0.092, 3: 7.275, 4: 14.437, 5: 19.17, 6: 24.2, 7: 32.0}   # MeV, B(nucleus) - n B(He-4); a guide only, from the textbook masses
say('   excess over the units (least total - n e_alpha) for n = 2..7:', {s: [CHAINS[s][n] - n * E_ALPHA for n in range(2, 8)] for s in (1, 2, 3, 4)})
say('   (guide, not compared quantitatively: measured excess of Be-8, C-12, O-16, Ne-20, Mg-24, Si-28 over their alphas, MeV:', meas, ')')

# does the least chain of units beat the free chain? (P1.4)
check('3 the stacked units bind less than the free chain at A = 8 (s = 1 is the tightest spacing)', CHAINS[1][2] > -6 * 7, (CHAINS[1][2], -42))

# ================================================================ 4. A = 5 and Be-8 in the construction
say('\n== 4. a unit plus one nucleon; two units')
best5 = {}
for d in range(-6, 7):
    v = min(sum(bs(x, a, d) for a in FOURS[f]) for f in range(NF) for x in range(20) if not (d == 0 and x in FOURS[f]))
    best5[d] = v
say('   least B_same between a unit (level 0) and one more nucleon at level d:', best5)
check('4 A = 5: a unit plus a nucleon in its window binds (P1.5: bound, fails the measured A = 5 gap)', min(best5[d] for d in range(-3, 4)) < 0, min(best5.values()))
check('4 A = 5: with the nucleon in its own window (|d| >= 4) it is exactly at threshold', all(best5[d] == 0 for d in best5 if abs(d) >= 4))
for s in range(0, 5):
    M = BOND[s] if s else np.where(disj, BOND[0], 10 ** 6)
    say('   Be-8 as two units at offset %d: least excess %d' % (s, int(M.min())))
RES['A5'] = best5

# ================================================================ 5. capacity of k frames
say('\n== 5. capacity of k frames (levels 0..k-1), k = 1..16')
from scipy.optimize import milp, LinearConstraint, Bounds
INC = np.zeros((20, NF), dtype=np.int64)
for j, f in enumerate(FOURS):
    for a in f: INC[a, j] = 1
def pack(caps):
    """most closed fours (with repeats) with root a used at most caps[a] times: exact integer programme"""
    if sum(caps) < 4: return 0
    res = milp(c=-np.ones(NF), constraints=LinearConstraint(INC, -np.inf, np.array(caps, dtype=float)),
               integrality=np.ones(NF), bounds=Bounds(0, np.inf))
    assert res.success
    return int(round(-res.fun))
# disjoint closed fours on one level, by brute force as a check of the integer programme
best1 = 0
for r in range(1, 6):
    if any(all(len(set(FOURS[x]) & set(FOURS[y])) == 0 for x, y in itertools.combinations(c, 2)) for c in itertools.combinations(range(NF), r)): best1 = r
say('   most disjoint closed fours on one level (brute force):', best1)
check('5 integer programme agrees at k = 1', pack([1] * 20) == best1)
# footprints: frames a nucleon touches in a day, two conventions
def span(a, upto):
    lv = {0} | {int(x) for x in CUM[a, :upto]}
    return min(lv), max(lv)
FP = {upto: [span(a, upto) for a in range(20)] for upto in (29, 30)}
for upto in (29, 30):
    w = [hi - lo + 1 for lo, hi in FP[upto]]
    say('   frames a nucleon touches over ticks 0..%d: p' % upto, sorted(w[:10]), '| n', sorted(w[10:]))
def usable(a, k, upto):
    lo, hi = FP[upto][a]; return max(0, k - (hi - lo))      # starting levels m with m+lo >= 0 and m+hi <= k-1
CAP = {}
rows = []
for k in range(1, 17):
    r0 = 20 * k
    r1 = 4 * best1 * k
    r2 = 4 * pack([k] * 20)
    r3 = {u: sum(usable(a, k, u) for a in range(20)) for u in (29, 30)}
    r3p = {u: sum(usable(a, k, u) for a in range(10)) for u in (29, 30)}
    r4 = {u: 4 * pack([usable(a, k, u) for a in range(20)]) for u in (29, 30)}
    CAP[k] = dict(R0=r0, R1=r1, R2=r2, R3=r3[30], R3p=r3p[30], R3_29=r3[29], R3p_29=r3p[29], R4=r4[30], R4_29=r4[29])
    rows.append((k, r0, r1, r2, r3[29], r3p[29], r3[30], r3p[30], r4[29], r4[30]))
say('   k | R0 distinct | R1 fours in one frame | R2 fours across frames | R3 footprint 0..29 (p) | R3 footprint 0..30 (p) | R4 fours+footprint 0..29, 0..30')
for k, r0, r1, r2, a, ap, b, bp, c29, c30 in rows:
    say('  %2d | %4d | %4d | %4d | %4d (%3d) | %4d (%3d) | %4d %4d' % (k, r0, r1, r2, a, ap, b, bp, c29, c30))
RES['capacity'] = CAP
MAGIC = (2, 8, 20, 28, 50, 82, 126)
hits = {}
for key in ('R0', 'R1', 'R2', 'R3', 'R3_29', 'R4', 'R4_29'):
    per_kind = [CAP[k][key] // 2 for k in range(1, 17)]
    jumps = [CAP[k][key] - CAP[k - 1][key] for k in range(2, 17)]
    hits[key] = sorted(set(per_kind) & set(MAGIC))
    say('   %-6s a kind (half): %s | jumps: %s | magic numbers met: %s' % (key, per_kind, jumps, hits[key]))
for key in ('R3p', 'R3p_29'):
    say('   %-6s protons alone: %s | magic met: %s' % (key, [CAP[k][key] for k in range(1, 17)], sorted(set(CAP[k][key] for k in range(1, 17)) & set(MAGIC))))
RES['magic_hits'] = hits
check('5 no capacity rule meets 28, 82 or 126 a kind (P2)', not any(m in hits[k] for k in hits for m in (28, 82, 126)), hits)

# ================================================================ 6. the 8-frame window
say('\n== 6. the 8-frame window as the unit (a place returns to itself in 8 frames, CRY-774)')
say('   capacity of one 8-frame window:', CAP[8])
check('6 units 8 frames apart: bond 0 (same as s >= 4)', (BOND[8] == 0).all())
# inside one 8-frame window: most closed fours each in one frame on any of the 8 levels, with bonds between levels:
# the least total B_same of the full 8-level window when each level holds best1 disjoint fours (s = 1 between levels)
say('   (a full 8-frame window holds R1 = %d nucleons in one-frame fours, R2 = %d across frames; a kind %d, %d)' % (CAP[8]['R1'], CAP[8]['R2'], CAP[8]['R1'] // 2, CAP[8]['R2'] // 2))

# ================================================================ 7. free spacing: n one-frame units, at most one a level, gaps chosen by the least total
say('\n== 7. n units placed freely up the stack (one unit a level at most; each a closed four in one frame): least total B_same')
def free_units(nmax, L):
    E = np.array(e_int, dtype=np.int64); K = NF + 1; BIG = 10 ** 9
    pad = lambda M: np.pad(M, ((0, 1), (0, 1)))
    B1p, B2p, B3p = pad(BOND[1]), pad(BOND[2]), pad(BOND[3])
    Ep = np.append(E, 0)
    # dp[n][x3, x2, x1]: contents of the last three levels (NF = empty); start: all empty, n = 0
    dp = np.full((nmax + 1, K, K, K), BIG, dtype=np.int64); dp[0, NF, NF, NF] = 0
    best = {n: BIG for n in range(1, nmax + 1)}; span = {}
    for lev in range(L):
        new = np.full_like(dp, BIG)
        # next level empty
        new[:, :, :, NF] = np.minimum(new[:, :, :, NF], dp.min(axis=1)[:, :, :])
        # next level holds four y
        for y in range(NF):
            add = dp + B3p[:, y][None, :, None, None]
            m = add.min(axis=1)                                   # (n, x2, x1)
            val = m + Ep[y] + B1p[:, y][None, None, :] + B2p[:, y][None, :, None]
            new[1:, :, :, y] = np.minimum(new[1:, :, :, y], val[:-1])
        dp = new
        for n in range(1, nmax + 1):
            v = int(dp[n].min())
            if v < best[n]: best[n] = v; span[n] = lev + 1   # first number of levels at which the least is reached
    return best, span
FREE, SPAN = free_units(12, 40)
say('   least total by n units:', FREE)
say('   increments:', [FREE[n] - FREE[n - 1] for n in range(2, 13)])
say('   fewest frames (levels from the first unit\'s window start, counted as levels scanned) at which it is reached:', SPAN)
say('   against uniform spacing s = 1, 2:', [CHAINS[1][n] for n in range(1, 13)], [CHAINS[2][n] for n in range(1, 13)])
RES['free_units'] = FREE; RES['free_span'] = SPAN
check('7 free placement reaches no lower than the uniform s = 1 chain (the body packs one unit a frame)', all(FREE[n] >= CHAINS[1][n] for n in range(1, 13)) and all(FREE[n] == CHAINS[1][n] for n in range(1, 13)), [(FREE[n], CHAINS[1][n]) for n in range(1, 13)])

say('\nFAILS:', FAILS)
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
