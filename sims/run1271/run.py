"""Run 1271: BOT-193, BOT-192, BOT-203 counts. Exhaustive; no random numbers.
nor_step, ring_gates, classify copied exactly from sims/run1265/run.py."""
import json, os, sys, math, time
from collections import Counter
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
T0 = time.time()

def nor_step(gates, nbits):
    def step(S):
        out = np.zeros_like(S)
        for g, (a, b) in enumerate(gates):
            v = ((S >> a) | (S >> b)) & 1
            out |= ((1 - v) << g).astype(S.dtype)
        return out
    return step

def ring_gates(n, wiring, off=0):
    G = []
    for i in range(n):
        p = off + (i - 1) % n; nx = off + (i + 1) % n; p2 = off + (i - 2) % n; me = off + i
        G.append({'W1': (p, p), 'W2': (p, nx), 'W3': (p, me), 'W4': (p, p2)}[wiring])
    return G

def classify(gates, nbits, parts=(), starts=None, T=None, Pmax=4096):
    step = nor_step(gates, nbits)
    dt = np.int64
    N = 1 << nbits
    nxt = step(np.arange(N, dtype=dt))
    P = nxt.copy()
    for _ in range(nbits + 1):
        P = P[P]
    att = P
    adv = lambda X: nxt[X]
    U = np.unique(att)
    cur = adv(U); per = np.zeros(len(U), dt); mn = U.copy()
    alive = np.ones(len(U), bool)
    for t in range(1, Pmax + 1):
        back = alive & (cur == U)
        per[back] = t; alive &= ~back
        mn = np.where(alive, np.minimum(mn, cur), mn)
        if not alive.any(): break
        cur = adv(cur)
    assert not alive.any()
    info = {}
    for u, p, m in zip(U.tolist(), per.tolist(), mn.tolist()):
        if m in info: continue
        orbit = [m]; x = np.array([m], dtype=dt)
        for _ in range(p - 1):
            x = adv(x); orbit.append(int(x[0]))
        info[m] = (p, (), orbit)
    ids = mn[np.searchsorted(U, att)]
    return dict(att=att, ids=ids, info=info, nstarts=N)

def tally(C, key=lambda p, pp: (p,) + pp):
    cnt = Counter()
    uniq, c = np.unique(C['ids'], return_counts=True)
    for m, k in zip(uniq.tolist(), c.tolist()):
        p, pp, _ = C['info'][m]
        cnt[key(p, pp)] += k
    return cnt

R = {}
# ------------------------------------------------------------ box 1: BOT-193
def order(n): return n if n % 2 == 0 else 2 * n
def lcm(a, b): return a * b // math.gcd(a, b)
B1 = {}
single = {}
for n in range(1, 11):
    C = classify(ring_gates(n, 'W1'), n)
    single[n] = tally(C, key=lambda p, pp: p)       # period -> number of starts
    # also per-start period array for joint check
    per_of_state = np.zeros(1 << n, np.int64)
    for m, (p, _, orb) in C['info'].items(): pass
    ids = C['ids']
    per_of_state = np.array([C['info'][i][0] for i in ids.tolist()], dtype=np.int64)
    single[n] = (single[n], per_of_state)
bad_pairs = []
for a in range(1, 11):
    for b in range(a, 11):
        nb = a + b
        G = ring_gates(a, 'W1', 0) + ring_gates(b, 'W1', a)
        C = classify(G, nb, Pmax=1024)
        cnt = tally(C, key=lambda p, pp: p)
        # per-start joint period
        jp = np.array([C['info'][i][0] for i in C['ids'].tolist()], dtype=np.int64)
        S = np.arange(1 << nb, dtype=np.int64)
        pa = single[a][1][S & ((1 << a) - 1)]
        pb = single[b][1][S >> a]
        lc = np.array([lcm(x, y) for x, y in zip(pa.tolist(), pb.tolist())]) if nb <= 14 else None
        if lc is None:
            g = np.gcd(pa, pb); lc = pa // g * pb
        every_lcm = bool((lc == jp).all())
        top = max(cnt)
        L = lcm(order(a), order(b))
        # product of the two rings' own shares at their longest cycles
        sa = Fraction = None
        from fractions import Fraction
        shA = Fraction(single[a][0].get(order(a), 0), 1 << a)
        shB = Fraction(single[b][0].get(order(b), 0), 1 << b)
        share_top = Fraction(cnt[top], 1 << nb)
        # share of starts whose joint period equals L
        share_L = Fraction(cnt.get(L, 0), 1 << nb)
        row = dict(a=a, b=b, starts=1 << nb, joint_periods={int(k): int(v) for k, v in sorted(cnt.items())},
                   largest=int(top), lcm_of_orders=L, largest_equals_lcm_of_orders=(top == L),
                   every_start_joint_equals_lcm_of_own_periods=every_lcm,
                   starts_at_lcm_of_orders=int(cnt.get(L, 0)), share_at_lcm=str(share_L),
                   product_of_own_shares_at_order=str(shA * shB), share_equals_product=(share_L == shA * shB),
                   least_common_period_of_any_start_set_min=int(min(cnt)))
        B1[f'{a},{b}'] = row
        if not (row['largest_equals_lcm_of_orders'] and every_lcm and row['share_equals_product']):
            bad_pairs.append((a, b, row['largest_equals_lcm_of_orders'], every_lcm, row['share_equals_product']))
R['box1'] = dict(pairs=B1, deviations=bad_pairs,
                 ring_period_counts={n: {int(k): int(v) for k, v in sorted(single[n][0].items())} for n in single})
print('box1 done', time.time() - T0, 'deviations', bad_pairs, flush=True)

# ------------------------------------------------------------ box 2: BOT-192
B2 = {}
for w in ('W3', 'W4'):
    B2[w] = {}
    for n in range(1, 21):
        if w == 'W4' and n < 3: continue
        C = classify(ring_gates(n, w), n)
        cnt = tally(C, key=lambda p, pp: p)
        ncyc = Counter(v[0] for v in C['info'].values())
        B2[w][n] = dict(starts=1 << n, still_states=int(ncyc.get(1, 0)), starts_ending_still=int(cnt.get(1, 0)),
                        starts_ticking=int((1 << n) - cnt.get(1, 0)),
                        starts_by_period={int(k): int(v) for k, v in sorted(cnt.items())},
                        cycles_by_period={int(k): int(v) for k, v in sorted(ncyc.items())})
    print('box2', w, time.time() - T0, flush=True)
R['box2'] = B2

# ------------------------------------------------------------ box 3: BOT-203
def x_step(x, f, N, mask):
    """gate 0 <- NOR(x_{N-1}, f); gate i <- NOT x_{i-1}."""
    top = (x >> (N - 1)) & 1
    b0 = 1 - (top | f)
    return ((~(x << 1)) & mask & ~np.int64(1)) | b0

def run_loop(N, P):
    mask = np.int64((1 << N) - 1)
    ns = (1 << N) * P
    # state index = ph * 2^N + x ; phase ph = (t + s) mod P is the clock's current phase
    xs = np.arange(1 << N, dtype=np.int64)
    nxt = np.empty(ns, dtype=np.int64)
    for ph in range(P):
        f = 1 if ph < P // 2 else 0
        nxt[ph * (1 << N):(ph + 1) * (1 << N)] = ((ph + 1) % P) * (1 << N) + x_step(xs, f, N, mask)
    Pt = nxt.copy()
    for _ in range(int(math.ceil(math.log2(ns))) + 2):
        Pt = Pt[Pt]
    att = Pt
    U = np.unique(att)
    cur = nxt[U]; per = np.zeros(len(U), np.int64); mn = U.copy(); alive = np.ones(len(U), bool)
    t = 0
    while alive.any():
        t += 1
        back = alive & (cur == U)
        per[back] = t; alive &= ~back
        mn = np.where(alive, np.minimum(mn, cur), mn)
        cur = nxt[cur]
        assert t < 5000
    # one class per cycle: x-period of the x-sequence along the cycle
    reps, first = np.unique(mn, return_index=True)
    info = {}
    for r, i in zip(reps.tolist(), first.tolist()):
        p = int(per[i]); orb = [r]
        for _ in range(p - 1): orb.append(int(nxt[orb[-1]]))
        xo = [s & ((1 << N) - 1) for s in orb]
        q = next(q for q in range(1, p + 1) if p % q == 0 and all(xo[j] == xo[(j + q) % p] for j in range(p)))
        g0 = [s & 1 for s in xo]
        q0 = next(q for q in range(1, p + 1) if p % q == 0 and all(g0[j] == g0[(j + q) % p] for j in range(p)))
        info[r] = (p, q, q0)
    ids = mn[np.searchsorted(U, att)]
    uniq, c = np.unique(ids, return_counts=True)
    byx = Counter(); by0 = Counter(); bycyc = Counter()
    for m, k in zip(uniq.tolist(), c.tolist()):
        p, q, q0 = info[m]
        byx[q] += k; by0[q0] += k; bycyc[p] += k
    still = byx.get(1, 0)
    # starts ticking: counts per phase are averaged over all phases by using every (x, s)
    return dict(states=ns, still=int(still), ticking=int(ns - still), still_fraction=str(__import__('fractions').Fraction(int(still), ns)),
                x_period_starts={int(k): int(v) for k, v in sorted(byx.items())},
                gate0_period_starts={int(k): int(v) for k, v in sorted(by0.items())},
                joint_cycle_length_starts={int(k): int(v) for k, v in sorted(bycyc.items())},
                n_cycles=len(info))

B3 = {}
NMAX = int(os.environ.get('NMAX', 20))
for P in (6, 12, 18):
    B3[P] = {}
    for N in range(1, NMAX + 1):
        t1 = time.time()
        row = run_loop(N, P)
        pred_still_all = (N % 2 == 0 and N % P != 0)
        row['rule_even_not_multiple_all_still'] = pred_still_all
        row['rule_holds'] = ((row['still'] == row['states']) if pred_still_all else True) and \
                            ((row['still'] == 0) if N % 2 == 1 else True) and \
                            ((row['still'] < row['states'] and row['ticking'] > 0) if (N % P == 0) else True)
        row['seconds'] = round(time.time() - t1, 1)
        B3[P][N] = row
        print('box3 P', P, 'N', N, row['still_fraction'], row['x_period_starts'], row['seconds'], flush=True)
R['box3'] = B3
R['seconds'] = round(time.time() - T0, 1)
json.dump(R, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
