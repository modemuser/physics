"""run2175: the second unit: clusters of nucleon roots with members on neighbouring levels of the stack (E9).
Affine real root (a, m) = a + m delta.  Criteria (a1) (a2) (b) (b-all) (c) (d) of predictions.md, against the measured
table of run 2174 (read from its results.json; nothing fitted).
Labels: the tick's frame (CRY-1885), standard order, five places.  Exact integers.
Run: PYTHONPATH=. .venv/bin/python sims/run2175/run.py > sims/run2175/out.txt
"""
import sys, os, json, itertools, collections, csv, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick

C = collections.Counter
RES = {}; FAILS = []
T0 = time.time()
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

# ================================================================ 0. objects (as runs 2172, 2174)
R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)]); NEG = np.array([idx(-R[i]) for i in range(240)])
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
slot = {r: frozenset(k for k, h in enumerate(H5) if G[r, h] == 0) for r in f3}
cset = {idx(R[p] - R[n]) for p in P for n in N if slot[p] == slot[n]}
assert len(P) == 10 and len(N) == 10 and len(cset) == 1
CH = next(iter(cset)); s5 = R[H5].sum(axis=0)
NUC = P + N; POS = {r: i for i, r in enumerate(NUC)}
G20 = G[np.ix_(NUC, NUC)].astype(np.int64); V20 = R[NUC]
assert not any(int(NEG[r]) in NUC for r in NUC)          # no nucleon root is the opposite of another

# the group on the 20 nucleon roots (run 2174): S_5 (kinds kept) and S_5 x Z_2
def refl_perm(a): return np.array([idx(R[r] - G[r, a] * R[a]) for r in range(240)])
def generate(gens):
    seen = {tuple(range(len(gens[0])))}; front = list(seen)
    while front:
        new = []
        for g in front:
            for h in gens:
                k = tuple(int(h[x]) for x in g)
                if k not in seen: seen.add(k); new.append(k)
        front = new
    return seen
perp = [r for r in range(240) if all(G[r, h] == 0 for h in H5)]
FULL = generate([refl_perm(idx(R[H5[i]] - R[H5[i + 1]])) for i in range(4)] + [refl_perm(a) for a in perp])
ACT = {tuple(POS[g[r]] for r in NUC) for g in FULL}
G240 = sorted(ACT); G120 = [a for a in G240 if all(a[i] < 10 for i in range(10))]
assert len(FULL) == 1440 and len(G240) == 240 and len(G120) == 120

# the day: g_t(a) = <W^t a, theta>, t = 1..30; running level relative to the start (CRY-1875's convention)
GB = np.zeros((20, 30), dtype=np.int64)
for i, r in enumerate(NUC):
    cur = r
    for t in range(30):
        cur = int(W[cur]); GB[i, t] = BIT[cur]
CUM = GB.cumsum(axis=1)
assert (GB.sum(axis=1) == -3).all() and ((GB ** 2).sum(axis=1) == 15).all()
assert (GB[:, :10] == GB[:, 10:20]).all() and (GB[:, :10] == GB[:, 20:]).all()      # period 10
DM = 6
COP = np.zeros((20, 20, 2 * DM + 1), dtype=np.int64); BS = np.zeros((20, 20, 2 * DM + 1), dtype=np.int64)
for a in range(20):
    for b in range(20):
        rel = CUM[a] - CUM[b]
        for d in range(-DM, DM + 1):
            same = (rel + d == 0)
            COP[a, b, d + DM] = same.sum(); BS[a, b, d + DM] = (GB[a] * GB[b] * same).sum()
BFULL = GB @ GB.T
FOURS = [f for f in itertools.combinations(range(20), 4) if all(G20[i, j] == 0 for i, j in itertools.combinations(f, 2))]
assert len(FOURS) == 30 and all(sum(1 for i in f if i < 10) == 2 for f in FOURS)

# ================================================================ 1. the setting
say('== 1. the setting: affine real roots (a, m) = a + m delta')
relrange = C(int(x) for a in range(20) for b in range(20) if a != b for x in (CUM[a] - CUM[b]))
check('1 the running level difference of two nucleon roots that start in one frame stays within -3..3 over the day (+-3 on 18 + 18 of 11,400 pair-ticks), so offsets beyond +-3 never meet',
      min(relrange) == -3 and max(relrange) == 3, dict(sorted(relrange.items())))
check('1 full-day overlap of bits (CRY-1910): like kinds 6<a,b> + 3, unlike 6<a,b> - 6',
      all(BFULL[a, b] == 6 * G20[a, b] + (3 if (a < 10) == (b < 10) else -6) for a in range(20) for b in range(20)))
spread = C()
per4 = []
for f in FOURS:
    L = CUM[list(f)]; sp = L.max(axis=0) - L.min(axis=0); spread.update(int(x) for x in sp); per4.append(int((sp == 0).sum()))
check('1 CRY-1875 reproduced: the 30 closed fours started in one frame: all four in one frame on 162 of 900 ticks, one apart 378, two apart 360',
      dict(spread) == {0: 162, 1: 378, 2: 360}, (dict(spread), 'per four:', dict(C(per4))))
say('   pair classes of two nucleon roots (finite parts): product: ordered pairs', dict(sorted(C(int(G20[a, b]) for a in range(20) for b in range(20) if a != b).items())),
    '| -1 a link, +1 an exchange pair, 0 orthogonal; +2 only for the same root on two levels (a null pair: difference (m - m\') delta)')
say('   co-presence c(a,b;d) of two DIFFERENT nucleon roots (ticks of 30 in one frame), by product and offset d = m_a - m_b:')
for kind, sel in (('p-p', lambda a, b: a < 10 and b < 10), ('n-n', lambda a, b: a >= 10 and b >= 10), ('p-n', lambda a, b: a < 10 <= b)):
    for g in (-1, 0, 1):
        rows = {d: dict(sorted(C(int(COP[a, b, d + DM]) for a in range(20) for b in range(20) if a != b and sel(a, b) and G20[a, b] == g).items())) for d in range(-3, 4)}
        if any(rows[d] for d in rows): say('     %s product %2d: ' % (kind, g) + ' | '.join('d=%d %s' % (d, rows[d]) for d in range(-3, 4)))
say('   B_same(a,b;d) = sum of g_t(a) g_t(b) over the ticks in one frame:')
for kind, sel in (('p-p', lambda a, b: a < 10 and b < 10), ('n-n', lambda a, b: a >= 10 and b >= 10), ('p-n', lambda a, b: a < 10 <= b)):
    for g in (-1, 0, 1):
        rows = {d: dict(sorted(C(int(BS[a, b, d + DM]) for a in range(20) for b in range(20) if a != b and sel(a, b) and G20[a, b] == g).items())) for d in range(-2, 3)}
        if any(rows[d] for d in rows): say('     %s product %2d: ' % (kind, g) + ' | '.join('d=%d %s' % (d, rows[d]) for d in range(-2, 3)))
check('1 the same root on two levels is never in one frame (difference of levels constant): c = 0, B_same = 0', all(COP[a, a, d + DM] == 0 for a in range(20) for d in range(-DM, DM + 1) if d))
# closed fours: best offsets
best4 = []
for f in FOURS:
    bst = (-1, None)
    for off in itertools.product(range(-2, 3), repeat=3):
        o = np.array((0,) + off)[:, None]; L = CUM[list(f)] + o
        v = int(((L.max(axis=0) - L.min(axis=0)) == 0).sum())
        if v > bst[0]: bst = (v, off)
    best4.append(bst[0])
say('   closed fours: ticks with all four in one frame, at offsets 0:', dict(sorted(C(per4).items())), '| greatest over offsets:', dict(sorted(C(best4).items())))
RES['four_Call'] = dict(offset0=dict(C(per4)), best=dict(C(best4)))

# ================================================================ 2. the enumeration over clusters on K levels
def node_tables(LV):
    K = len(LV); n = 20 * K
    root = np.repeat(np.arange(20), K); lev = np.tile(np.array(LV), 20)
    g = G20[np.ix_(root, root)]; same = (root[:, None] == root[None, :]); dd = lev[:, None] - lev[None, :]
    dup = same & (dd != 0); diff = ~same
    Wm = {}
    Wm['a1'] = np.where(diff, (g == 1).astype(np.int64) - (g == -1).astype(np.int64), 0)
    Wm['a2'] = Wm['a1'] + 2 * dup
    Wm['b'] = -np.where(diff, COP[root[:, None], root[None, :], dd + DM], 0)
    Wm['c'] = np.where(diff, BS[root[:, None], root[None, :], dd + DM], 0)
    Wm['bad'] = np.where(diff, (g != 0).astype(np.int64), 0)
    for k in Wm: np.fill_diagonal(Wm[k], 0)
    # level trajectories for C_all: U[node, t, l]
    traj = lev[:, None] + CUM[root]                       # (n, 30)
    lo, hi = int(traj.min()), int(traj.max())
    U = np.zeros((n, 30 * (hi - lo + 1)), dtype=np.float32)
    for t in range(30): U[np.arange(n), t * (hi - lo + 1) + traj[:, t] - lo] = 1
    return dict(K=K, LV=LV, root=root, lev=lev, W=Wm, U=U, traj=traj)
def combos(n, k):
    if k == 0: return np.zeros((1, n), dtype=np.float32)
    idxs = np.array(list(itertools.combinations(range(n), k)), dtype=np.int32)
    X = np.zeros((len(idxs), n), dtype=np.float32); X[np.arange(len(idxs))[:, None], idxs] = 1
    return X
OFF = 1024; CRITS = ['a1', 'a2', 'b', 'c', 'bad']
def enum(NT, Z, Nn, do_four=True, crits=None, do_call=True):
    crits = crits or CRITS
    K = NT['K']; h = 10 * K
    Xp = combos(h, Z); Xn = combos(h, Nn); cp, cn = len(Xp), len(Xn)
    out = {}
    # masks: subsets holding both protons (neutrons) of a closed four, on any level
    Rp = Xp.reshape(cp, 10, K).sum(axis=2) > 0; Rn = Xn.reshape(cn, 10, K).sum(axis=2) > 0
    fm = []
    if do_four and Z >= 2 and Nn >= 2:
        for f in FOURS:
            pm = np.nonzero(Rp[:, f[0]] & Rp[:, f[1]])[0]; nmk = np.nonzero(Rn[:, f[2] - 10] & Rn[:, f[3] - 10])[0]
            fm.append((pm, nmk))
    step = max(1, int(2e7 // max(cn, 1)))
    for cr in crits:
        Wf = NT['W'][cr].astype(np.float32)
        Wpp, Wnn, Wpn = Wf[:h, :h], Wf[h:, h:], Wf[:h, h:]
        vp = 0.5 * np.einsum('ki,ij,kj->k', Xp, Wpp, Xp); vn = 0.5 * np.einsum('ki,ij,kj->k', Xn, Wnn, Xn)
        XnW = (Wpn @ Xn.T)                                  # (h, cn)
        hist = np.zeros(2 * OFF, dtype=np.int64); best = (10 ** 9, None); fbest = (10 ** 9, None); zeros = []
        for s in range(0, cp, step):
            tot = np.rint(Xp[s:s + step] @ XnW + vp[s:s + step, None] + vn[None, :]).astype(np.int32)
            hist += np.bincount((tot + OFF).ravel(), minlength=2 * OFF)
            m = int(tot.min())
            if m < best[0]:
                i, j = np.unravel_index(int(tot.argmin()), tot.shape); best = (m, (s + int(i), int(j)))
            if cr == 'bad':
                ii, jj = np.nonzero(tot == 0); zeros += [(s + int(i), int(j)) for i, j in zip(ii, jj)]
            elif fm:
                for fi, (pm, nmk) in enumerate(fm):
                    q = pm[(pm >= s) & (pm < s + step)] - s
                    if len(q) == 0 or len(nmk) == 0: continue
                    sub = tot[np.ix_(q, nmk)]; mm = int(sub.min())
                    if mm < fbest[0]:
                        i, j = np.unravel_index(int(sub.argmin()), sub.shape); fbest = (mm, (s + int(q[i]), int(nmk[j])))
        def cl(ij):
            if ij is None: return None
            i, j = ij
            return tuple(int(x) for x in np.nonzero(Xp[i])[0]) + tuple(int(x) + h for x in np.nonzero(Xn[j])[0])
        out[cr] = dict(min=best[0], arg=cl(best[1]), hist={int(v) - OFF: int(c) for v, c in enumerate(hist) if c}, fmin=fbest[0] if fbest[1] else None, farg=cl(fbest[1]),
                       zeros=[cl(z) for z in zeros] if cr == 'bad' else None)
    # C_all: ticks on which all members share a frame
    U = NT['U']; out['n'] = cp * cn
    if not do_call: return out
    if Z == 0: call = (Xn @ U[h:] >= Nn - 0.5).sum(axis=1); cm = int(call.max()); out['call'] = dict(max=cm, fmax=None)
    elif Nn == 0: call = (Xp @ U[:h] >= Z - 0.5).sum(axis=1); cm = int(call.max()); out['call'] = dict(max=cm, fmax=None)
    else:
        Ap = (Xp @ U[:h] >= Z - 0.5).astype(np.float32); An = (Xn @ U[h:] >= Nn - 0.5).astype(np.float32)
        cm = 0; fmx = None; arg = None
        for s in range(0, cp, step):
            tot = Ap[s:s + step] @ An.T
            m = int(tot.max())
            if m > cm: cm = m; i, j = np.unravel_index(int(tot.argmax()), tot.shape); arg = (s + int(i), int(j))
            if fm:
                for pm, nmk in fm:
                    q = pm[(pm >= s) & (pm < s + step)] - s
                    if len(q) == 0 or len(nmk) == 0: continue
                    mm = int(tot[np.ix_(q, nmk)].max()); fmx = mm if fmx is None else max(fmx, mm)
        out['call'] = dict(max=cm, fmax=fmx, arg=(tuple(int(x) for x in np.nonzero(Xp[arg[0]])[0]) + tuple(int(x) + h for x in np.nonzero(Xn[arg[1]])[0])) if arg else None)
    out['n'] = cp * cn
    return out
def desc(NT, cl):
    """a cluster as text: p3@0 n7@1 ...; plus links / exchange pairs / null pairs"""
    if cl is None: return '-'
    root, lev = NT['root'], NT['lev']
    mem = ['%s%d@%d' % ('p' if root[x] < 10 else 'n', root[x] % 10, lev[x]) for x in cl]
    lk = sum(1 for x, y in itertools.combinations(cl, 2) if root[x] != root[y] and G20[root[x], root[y]] == -1)
    ex = sum(1 for x, y in itertools.combinations(cl, 2) if root[x] != root[y] and G20[root[x], root[y]] == 1)
    du = sum(1 for x, y in itertools.combinations(cl, 2) if root[x] == root[y])
    fr = [set(f) for f in FOURS if set(f) <= {int(root[x]) for x in cl}]
    return ' '.join(mem) + '  [links %d, exchange %d, null %d, closed fours inside %d]' % (lk, ex, du, len(fr))

# measured table (run 2174's results; names as there)
GS = {}
for row in csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_ground_states.csv'))):
    GS[(int(row['z']), int(row['n']))] = row
def nm(k): return '%s-%d' % (GS[k]['symbol'] if k in GS else '?', k[0] + k[1])
M74 = json.load(open(os.path.join(ROOT, 'sims/run2174/results.json')))['measured']
KEYS = sorted([k for k in GS if 1 <= k[0] + k[1] <= 8 and nm(k) in M74 and M74[nm(k)]['n'] is not None], key=lambda k: (k[0] + k[1], k[0]))
MEAS = {k: M74[nm(k)]['n'] for k in KEYS}
check('2 the measured table of run 2174 read back: 27 nuclides with A <= 8, 13 bound, Li-7, Be-7, Li-8 with one bound excited state, all of A = 5 and Be-8 unbound',
      len(KEYS) == 27 and sum(1 for k in KEYS if MEAS[k]) == 13 and sorted(nm(k) for k in KEYS if MEAS[k] > 1) == ['Be-7', 'Li-7', 'Li-8']
      and all(MEAS[k] == 0 for k in KEYS if k[0] + k[1] == 5) and MEAS[(4, 4)] == 0, {nm(k): MEAS[k] for k in KEYS})
F14 = [k for k in KEYS if k[0] >= 2 and k[1] >= 2 and k[0] + k[1] >= 5]
cls = lambda x: 0 if x == 0 else 1 if x == 1 else 2

ALLZN = [(z, a - z) for a in range(1, 9) for z in range(0, a + 1)]
def run_levels(LV, tag, amax=8):
    NT = node_tables(LV); E = {}
    for (z, n) in ALLZN:
        if z + n > amax: continue
        E[(z, n)] = enum(NT, z, n)
        print('   .. %s (%d,%d) %d clusters, %.0f s' % (tag, z, n, E[(z, n)]['n'], time.time() - T0), file=sys.stderr, flush=True)
    return NT, E
def thresholds(E, cr):
    e = {k: E[k][cr]['min'] for k in E}; thr = {}
    for (z, n) in E:
        best = None
        for z1 in range(0, z + 1):
            for n1 in range(0, n + 1):
                if (z1, n1) in ((0, 0), (z, n)) or (z1, n1) > (z - z1, n - n1): continue
                v = e[(z1, n1)] + e[(z - z1, n - n1)]
                if best is None or v < best[0]: best = (v, (z1, n1))
        thr[(z, n)] = best
    return e, thr
def predict(E, cr):
    e, thr = thresholds(E, cr); pr = {}
    for k in E:
        if thr[k] is None: pr[k] = 1; continue
        pr[k] = sum(1 for v in E[k][cr]['hist'] if v < thr[k][0])
    return e, thr, pr
def score(pr, label, keys=None):
    keys = keys or KEYS; ch = cn = bh = 0; miss = []
    for k in keys:
        p, m = pr[k], MEAS[k]
        if cls(p) == cls(m): ch += 1; bh += (m >= 1)
        else: miss.append('%s %d/%d' % (nm(k), p, m))
        cn += (p == m)
    bt = sum(1 for k in keys if MEAS[k] >= 1)
    say('   %-58s class %2d/%d | count %2d/%d | bound ones %2d/%d | misses (predicted/measured): %s' % (label, ch, len(keys), cn, len(keys), bh, bt, '; '.join(miss) or 'none'))
    RES['score ' + label] = dict(cls=ch, count=cn, bound=bh, n=len(keys), misses=miss)
    return ch

CRTXT = {'a1': '(a1) exchange - links, a null pair 0', 'a2': '(a2) exchange - links + 2 null = (|S|^2 - 2A)/2', 'b': '(b) minus co-presence of pairs', 'c': '(c) B_same summed over pairs'}
SCORES = {}
def report(LV, tag, NT, E):
    say('\n== %s: members on levels %s (%d nodes; a cluster = distinct affine roots)' % (tag, LV, 20 * len(LV)))
    say('   least value e(Z,N) per criterion, threshold (least sum over two fragments) and its split, number of distinct values below it; C_all = most ticks with all members in one frame')
    PR = {}
    for cr in ('a1', 'a2', 'b', 'c'):
        e, thr, pr = predict(E, cr); PR[cr] = pr
        say('   -- %s' % CRTXT[cr])
        for k in KEYS:
            say('      %-5s (%d,%d) e %5d | thr %5s %-6s | states below %3d | measured %d | least cluster: %s' % (nm(k), k[0], k[1], e[k], thr[k][0] if thr[k] else '-', str(thr[k][1]) if thr[k] else '',
                pr[k], MEAS[k], desc(NT, E[k][cr]['arg'])))
        RES['%s e %s' % (tag, cr)] = {nm(k): dict(e=e[k], thr=thr[k][0] if thr[k] else None, states=pr[k]) for k in KEYS}
    PR['ball'] = {k: (1 if E[k]['call']['max'] > 0 else 0) for k in E}
    say('   -- (b-all) C_all (greatest over placements) by (Z,N):')
    for a in range(1, 9):
        say('      A=%d: ' % a + '  '.join('(%d,%d) %d' % (z, a - z, E[(z, a - z)]['call']['max']) for z in range(0, a + 1)))
    RES['%s C_all' % tag] = {'%d,%d' % k: E[k]['call']['max'] for k in E}
    # d2 : one block on the stack
    say('   -- (d2) every pair orthogonal or null (one block on the stack): clusters | finite multisets | orbits under S_5 (S_5 x Z_2 at N = Z)')
    root = NT['root']; PR['d2'] = {}
    for k in sorted(E, key=lambda k: (k[0] + k[1], k[0])):
        zs = E[k]['bad']['zeros']; mults = set()
        for cl_ in zs:
            v = [0] * 20
            for x in cl_: v[int(root[x])] += 1
            mults.add(tuple(v))
        grp = G240 if k[0] == k[1] else G120
        orbs = {min(tuple(sorted((g[i], v[i]) for i in range(20) if v[i])) for g in grp) for v in mults}
        PR['d2'][k] = len(orbs)
        if zs: say('      (%d,%d) %-6s: %6d | %5d | %3d   multiplicity patterns: %s' % (k[0], k[1], nm(k) if k in GS else '', len(zs), len(mults), len(orbs), dict(C(tuple(sorted((x for x in v if x), reverse=True)) for v in mults))))
    RES['%s d2 orbits' % tag] = {'%d,%d' % k: PR['d2'][k] for k in E}
    say('\n   SCORE %s over the 27 nuclides with A <= 8 (class = unbound / one / some; as run 2174)' % tag)
    for cr in ('a1', 'a2', 'b', 'c'): SCORES[(tag, cr)] = score(PR[cr], '%s %s' % (tag, CRTXT[cr]))
    SCORES[(tag, 'ball')] = score(PR['ball'], '%s (b-all) bound iff all members share a frame on some tick' % tag)
    SCORES[(tag, 'd2')] = score(PR['d2'], '%s (d2) one block on the stack, states = orbits' % tag)
    SCORES[(tag, 'one')] = score({k: 1 for k in KEYS}, 'baseline: exactly one state')
    # four plus rest
    say('\n   FOUR PLUS REST %s (clusters holding a closed four; Delta_F = least value - least value of a closed four alone; bound iff < 0), the 14 nuclides with Z, N >= 2, A = 5..8' % tag)
    for cr in ('a1', 'a2', 'b', 'c'):
        e4 = E[(2, 2)][cr]['fmin']; prF = {}
        say('   -- %s; closed four alone: %d (%s)' % (CRTXT[cr], e4, desc(NT, E[(2, 2)][cr]['farg'])))
        for k in F14:
            dF = E[k][cr]['fmin'] - e4; prF[k] = 1 if dF < 0 else 0
            say('      %-5s (%d,%d) Delta_F %4d  %-7s measured %-7s %s | %s' % (nm(k), k[0], k[1], dF, 'bound' if dF < 0 else 'unbound', 'bound' if MEAS[k] else 'unbound', 'ok' if (dF < 0) == (MEAS[k] > 0) else 'MISS', desc(NT, E[k][cr]['farg'])))
        hits = sum(1 for k in F14 if prF[k] == (1 if MEAS[k] else 0)); SCORES[(tag, 'F' + cr)] = hits
        say('      hits %d of 14; misses: %s' % (hits, ', '.join(nm(k) for k in F14 if prF[k] != (1 if MEAS[k] else 0)) or 'none'))
        RES['%s F %s' % (tag, cr)] = dict(hits=hits, delta={nm(k): E[k][cr]['fmin'] - e4 for k in F14}, misses=[nm(k) for k in F14 if prF[k] != (1 if MEAS[k] else 0)])
    # added after the first pass (see lab notes, slips): the same against the four AND the rest held together
    say('   -- the stricter threshold: Delta_F2 = least value of a cluster holding a closed four - (closed four alone + least value e of the rest as a cluster of its own); bound iff < 0')
    for cr in ('a1', 'a2', 'b', 'c'):
        e, thr, _ = predict(E, cr); e4 = E[(2, 2)][cr]['fmin']
        d2 = {k: E[k][cr]['fmin'] - e4 - e[(k[0] - 2, k[1] - 2)] for k in F14}
        hits = sum(1 for k in F14 if (d2[k] < 0) == (MEAS[k] > 0)); SCORES[(tag, 'F2' + cr)] = hits
        say('      %-4s ' % cr + '  '.join('%s %d' % (nm(k), d2[k]) for k in F14) + ' | hits %d of 14' % hits)
        RES['%s F2 %s' % (tag, cr)] = dict(hits=hits, delta={nm(k): d2[k] for k in F14})
    c4 = E[(2, 2)]['call']['fmax']
    say('   -- C_all of clusters holding a closed four: the four alone %d; ' % c4 + '  '.join('%s %s' % (nm(k), E[k]['call']['fmax']) for k in F14))
    RES['%s F C_all' % tag] = dict(four=c4, **{nm(k): E[k]['call']['fmax'] for k in F14})
    return PR

# ================================================================ 3. K = 2 (levels 0, 1), the main table
NT2, E2 = run_levels([0, 1], 'K=2')
PR2 = report([0, 1], 'K=2', NT2, E2)

# ================================================================ 4. (d1) closure: S in the lattice of the places
say('\n== (d1) closure on the stack: S_affine = S + m(S) delta; delta is central, so the level sum is free and closure is a statement about the finite sum')
Hm = R[H5]
def in_lat(S):
    pr = [int(S @ CA @ R[h]) for h in H5]; t = sum(pr)
    if t % 6: return False
    a = [x - t // 6 for x in pr]
    return bool((sum(a[i] * Hm[i] for i in range(5)) == S).all())
d1 = {}
for (z, n) in ALLZN:
    if z + n > 8 or z > n: continue
    tot = hit = 0
    for mp in itertools.combinations_with_replacement(range(10), z):
        if max(C(mp).values(), default=0) > 2: continue
        Sp = V20[list(mp)].sum(axis=0) if z else np.zeros(8, dtype=np.int64)
        for mn in itertools.combinations_with_replacement(range(10, 20), n):
            if max(C(mn).values(), default=0) > 2: continue
            if z + n > 6 and (len(set(mp)) < z - 1 or len(set(mn)) < n - 1) and False: continue
            tot += 1; hit += in_lat(Sp + (V20[list(mn)].sum(axis=0) if n else 0))
        if tot > 400000: break
    d1[(z, n)] = (hit, tot)
say('   finite multisets (a root at most twice), in the lattice / all (the first 400,000 where more):', '  '.join('(%d,%d) %d/%d' % (k[0], k[1], v[0], v[1]) for k, v in d1.items()))
check('d1 with copies as without: the sum is in the integer lattice of the places exactly when N = Z (A >= 3; at A = 2 only N = Z)',
      all((v[0] == v[1]) if k[0] == k[1] else v[0] == 0 for k, v in d1.items() if k[0] + k[1] >= 2), '')
RES['d1'] = {'%d,%d' % k: v for k, v in d1.items()}
score({k: (1 if k[0] == k[1] else 0) for k in KEYS}, '(d1) closed iff S in the places\' lattice (iff N = Z), one state')

# ================================================================ 5. excited states that differ only in frames
say('\n== 5. the same finite roots on other levels: values of the least cluster\'s finite multiset over ALL level placements (one member held at 0, the others at -3..3 for A <= 6, at -2..2 for A = 7, 8)')
def frame_states(cl, NT, cr, thr):
    root = NT['root']; fin = [int(root[x]) for x in cl]; A = len(fin); vals = C()
    Wt = COP if cr == 'b' else BS; sg = -1 if cr == 'b' else 1
    rng = range(-3, 4) if A <= 6 else range(-2, 3)
    for off in itertools.product(rng, repeat=A - 1):
        lv = (0,) + off
        if len({(fin[i], lv[i]) for i in range(A)}) < A: continue
        v = 0
        for i in range(A):
            for j in range(i + 1, A):
                if fin[i] != fin[j] and abs(lv[i] - lv[j]) <= DM: v += sg * int(Wt[fin[i], fin[j], lv[i] - lv[j] + DM])
        vals[v] += 1
    return vals
for cr in ('b', 'c'):
    e, thr, pr = predict(E2, cr)
    say('   -- %s (K = 2 least cluster; threshold of K = 2)' % CRTXT[cr])
    for k in KEYS:
        if k[0] + k[1] < 2 or k[0] + k[1] > 7 and False: continue
        if thr[k] is None: continue
        cl_ = E2[k][cr]['arg']; vals = frame_states(cl_, NT2, cr, thr[k][0])
        below = sorted(v for v in vals if v < thr[k][0])
        say('      %-5s thr %5d | distinct values over placements %3d | below threshold %2d: %s%s | placements at the least value %d | measured bound levels %d' % (
            nm(k), thr[k][0], len(vals), len(below), below[:8], ' ..' if len(below) > 8 else '', vals[min(vals)], MEAS[k]))
        RES['frames %s %s' % (cr, nm(k))] = dict(below=len(below), values=below[:12], least=min(vals), n_least=vals[min(vals)])
say('   (a1), (a2): the value does not depend on levels at all (products are those of the finite parts): every placement of a multiset has one value; no candidate.')

# ================================================================ 6. the gamma: what a change of level sheds
say('\n== 6. what is shed when one member changes level: (a, m) - (a, m\') = (m - m\') delta')
# the affine reflections on (alpha, n): s_0 (alpha, n) = (s_theta alpha, n + <alpha, theta>); the others act on alpha only (physics.tick.stack_level_after)
def aff_tick(a, n):
    a = np.array(a, dtype=np.int64)
    for k in tick.STANDARD_ORDER:
        if k == 0: n += int(TH @ CA @ a)
        a = np.array(e8.S[k], dtype=np.int64) @ a
    return a, n
z8 = np.zeros(8, dtype=np.int64)
ok = True
for kk in (1, 2, -1):
    a, n = z8, kk
    for _ in range(30):
        a, n = aff_tick(a, n); ok &= (a == 0).all() and n == kk
check('6 k delta = (0, k) is fixed by every tick: it has no bits (a day of thirty zeros), product 0 with every root and with itself: null, no charge',
      bool(ok))
a, n = np.array(ROOTS[NUC[0]]), 0
for _ in range(30): a, n = aff_tick(a, n)
check('6 a nucleon root over a day by the same action: itself, three levels away (|3| = its day sum)', tuple(int(x) for x in a) == ROOTS[NUC[0]] and abs(n) == 3, n)
say('   k delta is the sum of the two halves of ANY chronon k levels apart: (a, m) + (-a, k - m) = k delta for each of the 120 pairs {a, -a}; it is not a real root (a lone chronon in one frame is (a, m), norm 2).')
say('   run 2172\'s two readings: a mover m (real root, norm 2, 12 bits a day, day sum 0, changes the finite set: a -> a + m), and at E12 a shedding of one link\'s frame c n_j. k delta is neither: norm 0, no bits, finite set unchanged.')
mov = [r for r in range(240) if all(G[r, h] in (-1, 0, 1) for h in H5) and int(R[r] @ CA @ s5) == 0 and int(G[r, CH]) == 0 and sum(abs(int(G[r, h])) for h in H5) == 2]
check('6 the 20 movers (difference of two places): each has 12 non-zero bits a day', len(mov) == 20 and all(sum(1 for t in range(30) if tick.bits(ROOTS[r])[t]) == 12 for r in mov))

# ================================================================ 7. K = 3 (levels -1, 0, 1), the check
if '--k2only' not in sys.argv:
    NT3, E3 = run_levels([-1, 0, 1], 'K=3', amax=int(os.environ.get('K3AMAX', '8')))
    if len(E3) == len(E2): PR3 = report([-1, 0, 1], 'K=3', NT3, E3)

# ================================================================ 8. the whole window: levels -3..3 (offsets beyond +-3 never meet), criterion (c) only, A <= 6
# added after the first pass: sections 3 and 5 showed that two levels do not exhaust the placements for (c)
if '--k2only' not in sys.argv and '--no7' not in sys.argv:
    say('\n== 8. the whole window, levels -3..3 (70 + 70 nodes), criterion (c) B_same, all (Z,N) with Z, N <= 4 and A <= 6')
    NT7 = node_tables([-3, -2, -1, 0, 1, 2, 3]); E7 = {}
    for (z, n) in ALLZN:
        if z + n > 6 or z > 4 or n > 4: continue
        E7[(z, n)] = enum(NT7, z, n, crits=['c'], do_call=False)
        print('   .. K=7 (%d,%d) %d clusters, %.0f s' % (z, n, E7[(z, n)]['n'], time.time() - T0), file=sys.stderr, flush=True)
    e7, thr7, pr7 = predict(E7, 'c'); e4 = E7[(2, 2)]['c']['fmin']
    K6 = [k for k in KEYS if k in E7]
    for k in K6:
        say('      %-5s (%d,%d) e %5d | thr %5s %-6s | states below %3d | measured %d | least cluster: %s' % (nm(k), k[0], k[1], e7[k], thr7[k][0] if thr7[k] else '-', str(thr7[k][1]) if thr7[k] else '',
            pr7[k], MEAS[k], desc(NT7, E7[k]['c']['arg'])))
    SCORES[('K=7', 'c A<=6')] = score(pr7, 'K=7 (c) B_same, the %d nuclides with A <= 6, Z, N <= 4' % len(K6), K6)
    for tag_, PRx, Ex in (('K=2', PR2, E2),) + ((('K=3', PR3, E3),) if 'PR3' in globals() else ()):
        score(PRx['c'], '%s (c) on the same %d nuclides' % (tag_, len(K6)), K6)
    say('   closed four alone at K = 7: %d (%s)' % (e4, desc(NT7, E7[(2, 2)]['c']['farg'])))
    for k in [k for k in F14 if k in E7]:
        dF = E7[k]['c']['fmin'] - e4; dF2 = dF - e7[(k[0] - 2, k[1] - 2)]
        say('      %-5s Delta_F %4d  Delta_F2 %4d  measured %s | %s' % (nm(k), dF, dF2, 'bound' if MEAS[k] else 'unbound', desc(NT7, E7[k]['c']['farg'])))
    RES['K=7 c'] = {nm(k): dict(e=e7[k], thr=thr7[k][0] if thr7[k] else None, states=pr7[k]) for k in K6}
    RES['K=7 c F'] = {nm(k): dict(dF=E7[k]['c']['fmin'] - e4, dF2=E7[k]['c']['fmin'] - e4 - e7[(k[0] - 2, k[1] - 2)]) for k in F14 if k in E7}

say('\n== summary of scores (class hits of 27; F: bound/unbound hits of 14)')
for k, v in SCORES.items(): say('   %-6s %-6s %d' % (k[0], k[1], v))
RES['scores'] = {'%s %s' % k: v for k, v in SCORES.items()}
say('\nchecks: %d, failing: %d %s' % (len([k for k in RES if isinstance(RES[k], dict) and 'ok' in RES[k]]), len(FAILS), FAILS))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
