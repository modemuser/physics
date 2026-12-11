"""Run 1265: the tower's clocks redone exactly; ring sizes read from the register as variables.

Machine: plain NOR gates, all firing together each tick. A gate reads one or two wires
(a one-input NOR is NOR(x, x) = NOT x, as in our wiring of runs 679-680 / run 921).
Every count is over ALL starts of the stated network unless a restriction is named.
No random numbers.
"""
import json, os, sys, math, itertools
from collections import Counter
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from sims.params import var, variables_used

FLOOR_RING = var('FLOOR_RING'); ROOF_RING = var('ROOF_RING')
FLOOR_CLOCK = var('FLOOR_CLOCK'); ROOF_CLOCK = var('ROOF_CLOCK'); DAY = var('DAY')
RETURN_KEPT = var('RETURN_LENGTHS_KEPT'); BRIDGE_DAY = var('BRIDGE_LENGTHS_DAY'); ONE_WAY = var('ONE_WAY_BRIDGES')

# ---------------------------------------------------------------- networks
def nor_step(gates, nbits):
    """gates[g] = (a, b): gate g writes NOR(bit a, bit b). Returns a vectorised step on int arrays."""
    def step(S):
        out = np.zeros_like(S)
        for g, (a, b) in enumerate(gates):
            v = ((S >> a) | (S >> b)) & 1
            out |= ((1 - v) << g).astype(S.dtype)
        return out
    return step

def ring_gates(n, wiring, off=0):
    """A ring of n gates on bits off..off+n-1."""
    G = []
    for i in range(n):
        p = off + (i - 1) % n; nx = off + (i + 1) % n; p2 = off + (i - 2) % n; me = off + i
        G.append({'W1': (p, p), 'W2': (p, nx), 'W3': (p, me), 'W4': (p, p2)}[wiring])
    return G

WIRINGS = {
    'W1': 'predecessor twice: x_i <- NOR(x_{i-1}, x_{i-1}) = NOT x_{i-1} (the tower\'s, run 921)',
    'W2': 'both neighbours: x_i <- NOR(x_{i-1}, x_{i+1})',
    'W3': 'predecessor and itself: x_i <- NOR(x_{i-1}, x_i)',
    'W4': 'two predecessors: x_i <- NOR(x_{i-1}, x_{i-2})',
}

# ---------------------------------------------------------------- exact classification
def classify(gates, nbits, parts=(), starts=None, T=None, Pmax=4096):
    """Every start of the network (or the named starts). Returns per-start attractor class.
    Full space: next-state table and pointer doubling (exact: 2^(nbits+1) ticks pass any lead-in).
    Restricted starts: direct ticks T, then the first return within Pmax (asserted)."""
    step = nor_step(gates, nbits)
    dt = np.int64
    if starts is None:
        N = 1 << nbits
        nxt = step(np.arange(N, dtype=dt))
        P = nxt.copy()
        for _ in range(nbits + 1):
            P = P[P]
        att = P                       # every start moved 2^(nbits+1) ticks: on its cycle
        adv = lambda X: nxt[X]
        starts_arr = np.arange(N, dtype=dt)
        # lead-in lengths
        oncyc = np.zeros(N, bool); oncyc[np.unique(att)] = True
        depth = np.where(oncyc, 0, -1); cur = np.arange(N, dtype=dt); d = 0
        unknown = ~oncyc
        while unknown.any():
            d += 1; cur = nxt[cur]
            hit = unknown & oncyc[cur]
            depth[hit] = d; unknown &= ~hit
        maxlead = int(depth.max()); n_oncycle = int(oncyc.sum())
    else:
        starts_arr = np.asarray(starts, dtype=dt)
        X = starts_arr.copy()
        for _ in range(T):
            X = step(X)
        att = X; adv = step; maxlead = None; n_oncycle = None
    U = np.unique(att)
    cur = adv(U); per = np.zeros(len(U), dt); mn = U.copy()
    alive = np.ones(len(U), bool)
    for t in range(1, Pmax + 1):
        back = alive & (cur == U)
        per[back] = t; alive &= ~back
        mn = np.where(alive, np.minimum(mn, cur), mn)
        if not alive.any(): break
        cur = adv(cur)
    assert not alive.any(), 'a cycle longer than Pmax'
    # one class per distinct cycle
    cyc_id = dict()
    info = {}
    for u, p, m in zip(U.tolist(), per.tolist(), mn.tolist()):
        cyc_id[u] = m
        if m in info: continue
        orbit = [m]
        x = np.array([m], dtype=dt)
        for _ in range(p - 1):
            x = adv(x); orbit.append(int(x[0]))
        pp = []
        for (lo, w) in parts:
            seq = [(s >> lo) & ((1 << w) - 1) for s in orbit]
            q = next(q for q in range(1, p + 1) if p % q == 0 and all(seq[i] == seq[(i + q) % p] for i in range(p)))
            pp.append(q)
        info[m] = (p, tuple(pp), orbit)
    ids = mn[np.searchsorted(U, att)]
    return dict(att=att, ids=ids, info=info, maxlead=maxlead, n_oncycle=n_oncycle, nstarts=len(starts_arr))

def tally(C, key=lambda p, pp: (p,) + pp):
    cnt = Counter()
    ids, info = C['ids'], C['info']
    uniq, c = np.unique(ids, return_counts=True)
    for m, k in zip(uniq.tolist(), c.tolist()):
        p, pp, _ = info[m]
        cnt[key(p, pp)] += k
    return cnt

R = {'wirings': WIRINGS}
QUICK = os.environ.get('QUICK')

# ---------------------------------------------------------------- A1: rings, every start, n = 1..16
def w1_count_law(n):
    """By hand: T^k x = x  <=>  x_i = x_{i-k} xor (k odd). Number of fixed points of T^k:
    k even: 2^gcd(k,n); k odd: 2^gcd(k,n) if n/gcd(k,n) even else 0. Exact period counts by Moebius over divisors."""
    order = n if n % 2 == 0 else 2 * n
    def fix(k):
        g = math.gcd(k, n)
        if k % 2 == 0: return 2 ** g
        return 2 ** g if (n // g) % 2 == 0 else 0
    divs = [d for d in range(1, order + 1) if order % d == 0]
    exact = {}
    for d in divs:
        exact[d] = fix(d) - sum(exact[e] for e in divs if e < d and d % e == 0)
    return {d: v for d, v in exact.items() if v}

A1 = {}
for w in WIRINGS:
    A1[w] = {}
    for n in range(1, 9 if QUICK else 17):
        if w == 'W4' and n < 3: continue
        C = classify(ring_gates(n, w), n)
        cnt = tally(C, key=lambda p, pp: p)
        ncyc = Counter(v[0] for v in C['info'].values())
        row = dict(starts=2 ** n, fixed_states=ncyc.get(1, 0), starts_to_fixed=cnt.get(1, 0),
                   starts_by_period={int(k): int(v) for k, v in sorted(cnt.items())},
                   cycles_by_period={int(k): int(v) for k, v in sorted(ncyc.items())},
                   max_period=max(cnt), max_lead_in=C['maxlead'], states_on_cycles=C['n_oncycle'],
                   share_ticking=f"{2**n - cnt.get(1,0)}/{2**n}")
        if w == 'W1':
            law = w1_count_law(n)
            row['count_law_by_hand'] = {int(k): int(v) for k, v in sorted(law.items())}
            row['count_law_matches'] = (law == {k: v for k, v in cnt.items()})
        A1[w][n] = row
R['A1'] = A1
if QUICK:
    for w in A1:
        for n, r in A1[w].items(): print(w, n, r['fixed_states'], r['starts_to_fixed'], r['starts_by_period'], r['max_lead_in'], r.get('count_law_matches'))
    sys.exit()

# ---------------------------------------------------------------- A2: what makes an even ring tick with period n
A2 = {}
for n in (4, 6, 8, 10):
    row = {}
    for w in WIRINGS:
        r = A1[w][n]
        row[w] = dict(max_period=r['max_period'], starts_at_period_n=r['starts_by_period'].get(n, 0),
                      fixed_states=r['fixed_states'])
    A2[n] = row
R['A2'] = A2

# ---------------------------------------------------------------- A3: the rotor
C = classify(ring_gates(FLOOR_RING, 'W1'), FLOOR_RING)
main = [v for v in C['info'].values() if v[0] == 2 * FLOOR_RING][0][2]
start = 1  # x0 = 1, others 0
X = [start]; st = nor_step(ring_gates(FLOOR_RING, 'W1'), FLOOR_RING)
for _ in range(2 * FLOOR_RING - 1):
    X.append(int(st(np.array([X[-1]]))[0]))
bits = lambda s, n: ''.join(str((s >> i) & 1) for i in range(n))
stream0 = [s & 1 for s in X]
# colour phase: x as the complex number sum_k x_k w^k with w = exp(2 pi i k/3); computed as a reading
ph = []
for s in X:
    z = sum(((s >> k) & 1) * complex(math.cos(2 * math.pi * k / FLOOR_RING), math.sin(2 * math.pi * k / FLOOR_RING)) for k in range(FLOOR_RING))
    ph.append(round(math.degrees(math.atan2(z.imag, z.real)) % 360, 6))
# BOT-147's machine for comparison: x(t+1) = NOR(x(t), x(t-1))
b147 = {}
for a, b in itertools.product((0, 1), repeat=2):
    s = [a, b]
    for _ in range(10): s.append(1 - (s[-1] | s[-2]))
    b147[f'{a}{b}'] = s
R['A3'] = dict(cycle_states_gate0_first=[bits(s, FLOOR_RING) for s in X], stream_gate0=stream0,
               share_of_ones_gate0=f"{sum(stream0)}/{len(stream0)}", colour_phase_deg=ph,
               phase_steps_deg=[round((ph[(i + 1) % len(ph)] - ph[i]) % 360, 6) for i in range(len(ph))],
               bot147_streams=b147,
               same_machine_as_bot147=False)

# ---------------------------------------------------------------- B1: two rings unlinked
def two_rings(a, b, w='W1'):
    return ring_gates(a, w, 0) + ring_gates(b, w, a)
def day_census(a, b, gates, nbits, starts=None, T=None):
    C = classify(gates, nbits, parts=[(0, a), (a, b)], starts=starts, T=T)
    cnt = tally(C)
    return C, cnt
def summarise(cnt, nstarts, clockA, clockB):
    day = math.lcm(clockA, clockB)
    def share(pred): return sum(v for k, v in cnt.items() if pred(k))
    return dict(
        starts=nstarts,
        day=day,
        at_day_both_clocks=share(lambda k: k[0] == day and k[1] == clockA and k[2] == clockB),
        whole_period_is_day=share(lambda k: k[0] == day),
        A_keeps_clock=share(lambda k: k[1] == clockA),
        B_keeps_clock=share(lambda k: k[2] == clockB),
        frozen=share(lambda k: k[0] == 1),
        classes={f'P{k[0]} A{k[1]} B{k[2]}': int(v) for k, v in sorted(cnt.items())})

B1 = {}
a, b = FLOOR_RING, ROOF_RING
for w in ('W1', 'W2', 'W3', 'W4'):
    C, cnt = day_census(a, b, two_rings(a, b, w), a + b)
    clA = A1[w][a]['max_period']; clB = A1[w][b]['max_period']
    B1[w] = summarise(cnt, 2 ** (a + b), clA, clB)
R['B1'] = B1

# ---------------------------------------------------------------- B2: links
def linked(a, b, k_up, k_down, tap_up=0, entry_up=0, tap_down=0, entry_down=0):
    """Floor ring A (bits 0..a-1), roof ring B (a..a+b-1), W1. k_up = None: no upward link; k_up = 0: a direct
    wire from A's gate tap_up into the second input of B's gate entry_up; k_up = k > 0: a chain of k NOT gates
    between. Same downward (B's tap_down into A's entry_down)."""
    G = ring_gates(a, 'W1', 0) + ring_gates(b, 'W1', a)
    nb = a + b
    def chain(src, k):
        nonlocal nb
        last = src
        for _ in range(k):
            G.append((last, last)); last = nb; nb += 1
        return last
    if k_up is not None:
        src = chain(tap_up, k_up)
        j = a + entry_up; G[j] = (a + (entry_up - 1) % b, src)
    if k_down is not None:
        src = chain(a + tap_down, k_down)
        j = entry_down; G[j] = ((entry_down - 1) % a, src)
    return G, nb

B2 = {'one_way_up': {}, 'one_way_down': {}, 'two_way': {}}
for k in range(0, 9):
    G, nb = linked(a, b, k, None); C, cnt = day_census(a, b, G, nb)
    B2['one_way_up'][k] = summarise(cnt, 2 ** nb, FLOOR_CLOCK, ROOF_CLOCK)
    G, nb = linked(a, b, None, k); C, cnt = day_census(a, b, G, nb)
    B2['one_way_down'][k] = summarise(cnt, 2 ** nb, FLOOR_CLOCK, ROOF_CLOCK)
# two-way: every pair of offsets (tap on B relative to B's entry, entry on A relative to A's tap)
for k in range(0, 9):
    rows = {}
    full = (a + b + 2 * k) <= 19
    for tb in range(b):
        for ea in range(a):
            G, nb = linked(a, b, k, k, tap_up=0, entry_up=0, tap_down=tb, entry_down=ea)
            if full:
                C, cnt = day_census(a, b, G, nb)
                rows[f'tapB{tb}_entryA{ea}'] = summarise(cnt, 2 ** nb, FLOOR_CLOCK, ROOF_CLOCK)
            else:  # restriction named: every start of the two rings, every chain gate starting at 0
                C, cnt = day_census(a, b, G, nb, starts=np.arange(2 ** (a + b)), T=4096)
                rows[f'tapB{tb}_entryA{ea}'] = summarise(cnt, 2 ** (a + b), FLOOR_CLOCK, ROOF_CLOCK)
    tot = {key: sum(r[key] for r in rows.values()) for key in ('starts', 'at_day_both_clocks', 'whole_period_is_day', 'A_keeps_clock', 'B_keeps_clock', 'frozen')}
    B2['two_way'][k] = dict(all_starts=full, totals_over_offsets=tot,
                            offsets_keeping_any_day=sorted(n for n, r in rows.items() if r['whole_period_is_day'] > 0),
                            by_offset={n: {kk: r[kk] for kk in ('at_day_both_clocks', 'whole_period_is_day', 'A_keeps_clock', 'B_keeps_clock', 'frozen')} for n, r in rows.items()})

# the tower's named bridge: a five-ring passing the beat up (W1 ring of 5; its gate 0 reads A's gate 0;
# B's gate 0 reads the five-ring's gate t), every tap t; and downward the same way
def five_bridge(a, b, t, up=True, L=5):
    G = ring_gates(a, 'W1', 0) + ring_gates(b, 'W1', a) + ring_gates(L, 'W1', a + b)
    f0 = a + b
    if up:
        G[f0] = (f0 + L - 1, 0); G[a] = (a + b - 1, f0 + t)
    else:
        G[f0] = (f0 + L - 1, a); G[0] = (a - 1, f0 + t)
    return G, a + b + L
B2['ring_bridge'] = {}
for L in (3, 5, 7):
    for up in (True, False):
        for t in range(L):
            G, nb = five_bridge(a, b, t, up, L)
            C, cnt = day_census(a, b, G, nb)
            B2['ring_bridge'][f'L{L}_{"up" if up else "down"}_tap{t}'] = summarise(cnt, 2 ** nb, FLOOR_CLOCK, ROOF_CLOCK)
R['B2'] = B2

# ---------------------------------------------------------------- B3: return wires into one ring
def returned(n, r, m):
    """W1 ring of n; gate j=0 reads NOR(x_{n-1}, f); f is gate r's output after a chain of m NOT gates.
    Loop length (gates in the closed loop through the return) L = r + 1 + m."""
    G = ring_gates(n, 'W1', 0); nb = n; last = r
    for _ in range(m):
        G.append((last, last)); last = nb; nb += 1
    G[0] = (n - 1, last)
    return G, nb
B3 = {}
for n in sorted({FLOOR_RING, 5}):
    clock = 2 * n
    rows = {}
    for L in range(1, 19):
        for r in range(n):
            m = L - r - 1
            if m < 0: continue
            G, nb = returned(n, r, m)
            if nb > 20:
                continue
            C = classify(G, nb, parts=[(0, n)])
            cnt = tally(C)
            tot = 2 ** nb
            keep = sum(v for kk, v in cnt.items() if kk[1] == clock)
            frz = sum(v for kk, v in cnt.items() if kk[1] == 1)
            rp = Counter()
            for kk, v in cnt.items(): rp[int(kk[1])] += int(v)
            rows.setdefault(L, {})[f'r{r}_m{m}'] = dict(starts=tot, ring_keeps_clock=keep, ring_frozen=frz,
                                                         ring_periods=dict(sorted(rp.items())))
    B3[n] = rows
R['B3'] = B3

# ---------------------------------------------------------------- C1: the variables as parameters
C1 = []
for fa in (3, 5, 7):
    for rb in (4, 6, 8, 10):
        clA = 2 * fa if fa % 2 else fa
        clB = 2 * rb if rb % 2 else rb
        day = math.lcm(clA, clB)
        G = two_rings(fa, rb)
        Cc, cnt = day_census(fa, rb, G, fa + rb)
        s = summarise(cnt, 2 ** (fa + rb), clA, clB)
        row = dict(floor=fa, roof=rb, floor_clock=clA, roof_clock=clB, day=day,
                   side_by_side_at_day=f"{s['at_day_both_clocks']}/{s['starts']}",
                   side_by_side_share=round(s['at_day_both_clocks'] / s['starts'], 6),
                   day_div_3=day % 3 == 0, day_div_8=day % 8 == 0,
                   day_div_by_both_rings=(day % fa == 0 and day % rb == 0))
        for k in (0, 1, 2, 3):
            if fa + rb + k > 20: continue
            for direction in ('up', 'down'):
                Gl, nb = linked(fa, rb, k if direction == 'up' else None, k if direction == 'down' else None)
                Cc, cnt = day_census(fa, rb, Gl, nb)
                sl = summarise(cnt, 2 ** nb, clA, clB)
                row[f'{direction}_k{k}_at_day'] = f"{sl['at_day_both_clocks']}/{sl['starts']}"
        C1.append(row)
R['C1'] = C1


# ---------------------------------------------------------------- C1b: ring bridges for other pairs (added after the
# first pass, same round: the ring bridge is the only link that carried the day for (3, 8); does it for other pairs?)
def c1b():
    out = []
    for fa in (3, 5, 7):
        for rb in (4, 6, 8, 10):
            clA = 2 * fa; clB = rb
            for L in (3, 5, 7):
                if fa + rb + L > 20: continue
                row = dict(floor=fa, roof=rb, bridge_ring=L, day=math.lcm(clA, clB))
                for t in range(L):
                    G, nb = five_bridge(fa, rb, t, True, L)
                    Cc, cnt = day_census(fa, rb, G, nb)
                    sl = summarise(cnt, 2 ** nb, clA, clB)
                    row[f'up_tap{t}'] = f"{sl['at_day_both_clocks']}/{sl['starts']}"
                out.append(row)
    return out
R['C1b_ring_bridges'] = c1b()

R['variables_used'] = variables_used()
json.dump(R, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print('done')
