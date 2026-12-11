"""Run 1268: the tower's arm rule, the law of a loop fed the triangle, the hub, the closed E8 machine.

Machine: plain gates, all firing together each tick, one global tick. A ring of L NOT gates: gate i is the
NOT of gate i-1. A loop LISTENS when its gate 0 is ENTRY(own last gate, one gate of the driver).
Every count is over ALL starts (exhaustive) unless a line says 'slot count'. No random numbers.
Settings come from the register (sims/params.py); the scans vary them from the register's value.
Usage: .venv/bin/python sims/run1268/run.py
"""
import json, os, sys, itertools, time
from fractions import Fraction as F
from collections import Counter
from math import gcd, comb
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from sims.params import var, variables_used

E8_ARMS = var('E8_ARMS')            # [1, 2, 4]
LISTEN_WIRING = var('LISTEN_WIRING')  # 'triangle drives, nothing writes back'
FLOOR_RING = var('FLOOR_RING')      # 3: the driver (the colour triangle)
FLOOR_CLOCK = var('FLOOR_CLOCK')    # 6: its clock
GEN_RING = var('GEN_RING')          # 3: the hub's feeding ring
HUB_RING = var('HUB_RING')          # 5
E8_RANK = var('E8_RANK')            # 8
ON_SHARE = var('ON_SHARE')          # 1/3 (the tower's, to compare)
SHARE_PRODUCT = var('SHARE_PRODUCT')  # 2/9 (the tower's, to compare)
assert LISTEN_WIRING.startswith('triangle drives'), LISTEN_WIRING
THIRDS = {ON_SHARE, 1 - ON_SHARE}
OUT = {}

# ---------------------------------------------------------------- engine
KINDS = {
    'not': lambda a: 1 - a[0],
    'nor': lambda a: 1 - np.bitwise_or.reduce(a),
    'nand': lambda a: 1 - np.bitwise_and.reduce(a),
    'xnor': lambda a: 1 - (a[0] ^ a[1]),
}


class Net:
    def __init__(self):
        self.g = []  # (name, kind, inputs)

    def add(self, name, kind='not', ins=()):
        self.g.append([name, kind, list(ins)]); return len(self.g) - 1

    def set(self, i, kind, ins):
        self.g[i][1] = kind; self.g[i][2] = list(ins)

    def ring(self, L, name):
        idx = [self.add(f'{name}{i}') for i in range(L)]
        for i in range(L):
            self.set(idx[i], 'not', [idx[(i - 1) % L]])
        return idx

    @property
    def n(self):
        return len(self.g)

    def table(self):
        n = self.n; S = np.arange(1 << n, dtype=np.int64)
        bits = [(S >> i) & 1 for i in range(n)]
        out = np.zeros_like(S)
        for i, (_, kind, ins) in enumerate(self.g):
            out |= KINDS[kind](np.array([bits[j] for j in ins])) << i
        return out


def analyse(net, starts=None):
    """Every start (or the given ones): its cycle. Returns per-start cycle id and per-cycle data."""
    T = net.table(); n = net.n
    P = T.copy()
    for _ in range(n + 1):
        P = P[P]  # T^(2^(n+1)): on the cycle
    st = np.arange(1 << n) if starts is None else np.asarray(starts)
    on = P[st]
    cyc_of = {}; cycles = []
    for s in np.unique(on):
        s = int(s)
        if s in cyc_of: continue
        c = [s]; x = int(T[s])
        while x != s:
            c.append(x); x = int(T[x])
        cid = len(cycles)
        for x in c: cyc_of[x] = cid
        arr = np.array(c, dtype=np.int64)
        ons = [int(((arr >> i) & 1).sum()) for i in range(n)]
        cycles.append(dict(states=c, period=len(c), shares=[F(o, len(c)) for o in ons]))
    cid = np.array([cyc_of[int(x)] for x in on])
    return T, cid, cycles


def frac(x):
    return str(x) if isinstance(x, F) else x

# ---------------------------------------------------------------- the arm rule


def arm_net(arms, reading='own', driver_len=None, drive_latch=True, talk=False, entry='nor', tap=0):
    """The arm rule: each arm of the branch node closed through it into a loop.
    reading 'own': each loop owns a copy of the branch node (a ring of arm + 1 gates);
    reading 'shared': one hub gate; the driver arm and the hub form the driver loop; every other arm is a
    ring of its own gates whose first gate reads (hub, own last).
    The driver: the first loop of length driver_len (FLOOR_RING). Listeners: gate 0 = ENTRY(own last, driver
    gate `tap`). talk: the driver's gate 0 also reads every listener's last gate (one many-input NOR)."""
    driver_len = driver_len or FLOOR_RING
    net = Net(); loops = []
    if reading == 'own':
        L = [a + 1 for a in arms]
        if driver_len not in L: return None
        d = L.index(driver_len)
        for j, l in enumerate(L):
            loops.append(net.ring(l, f'L{j}_'))
        D = loops[d]
        for j, idx in enumerate(loops):
            if j == d: continue
            if (not drive_latch) and len(idx) == 2: continue
            net.set(idx[0], entry, [idx[-1], D[tap]])
        if talk:
            net.set(D[0], 'nor', [D[-1]] + [loops[j][-1] for j in range(len(loops)) if j != d])
        return dict(net=net, loops=loops, driver=d, lengths=L)
    # shared hub
    if driver_len - 1 not in arms: return None
    d = arms.index(driver_len - 1)
    h = net.add('hub')
    for j, a in enumerate(arms):
        idx = [net.add(f'A{j}_{i}') for i in range(a)]
        loops.append(idx)
        for i in range(a):
            net.set(idx[i], 'not', [h if i == 0 else idx[i - 1]])
        if j != d:
            net.set(idx[0], entry, [idx[-1], h])
    net.set(h, 'not', [loops[d][-1]])
    loops[d] = [h] + loops[d]
    return dict(net=net, loops=loops, driver=d, lengths=[len(l) for l in loops])


def summarise_tree(built):
    net = built['net']; T, cid, cycles = analyse(net)
    N = len(cid); cnt = Counter(cid.tolist())
    third_some = sum(v for c, v in cnt.items() if any(p in THIRDS for p in cycles[c]['shares']))
    per = Counter(); shares = set()
    loop_shares = {j: set() for j in range(len(built['loops']))}
    for c, v in cnt.items():
        per[cycles[c]['period']] += v
        for j, idx in enumerate(built['loops']):
            for i in idx: loop_shares[j].add(cycles[c]['shares'][i])
    return dict(gates=net.n, starts=N, thirds_share=F(third_some, N), periods={k: frac(F(v, N)) for k, v in sorted(per.items())},
                joint_period=int(np.lcm.reduce([cycles[c]['period'] for c in cnt])),
                n_cycles=len(cnt), loop_shares={str(built['lengths'][j]) + ('d' if j == built['driver'] else ''): sorted(frac(s) for s in v) for j, v in loop_shares.items()})


def shares_on_driver_cycle(built, want_ticking=True):
    """Shares of each listener loop over the starts where the driver is (or is not) on its six-tick cycle."""
    net = built['net']; T, cid, cycles = analyse(net)
    D = built['loops'][built['driver']]
    out = {}
    for j, idx in enumerate(built['loops']):
        if j == built['driver']: continue
        s = set()
        for c in set(cid.tolist()):
            st = cycles[c]['states'][0]
            dstate = [(st >> i) & 1 for i in D]
            dper = cycles[c]['period']
            # the driver ticks iff its own sub-state changes after 2 ticks
            x = st
            for _ in range(2): x = int(T[x])
            ticking = [(x >> i) & 1 for i in D] != dstate
            if ticking == want_ticking:
                for i in idx: s.add(cycles[c]['shares'][i])
        out[str(len(idx))] = sorted(frac(v) for v in s)
    return out

# ---------------------------------------------------------------- Part B: one loop fed the triangle


def fed_loop(L, entry='nor', drv=None, tap=0):
    drv = drv or FLOOR_RING
    net = Net(); D = net.ring(drv, 'd'); R = net.ring(L, 'r')
    net.set(R[0], entry, [R[-1], D[tap]])
    return net, D, R


def part_B_exhaustive(L, entry='nor'):
    net, D, R = fed_loop(L, entry)
    T, cid, cycles = analyse(net)
    N = len(cid); cnt = Counter(cid.tolist())
    th = sum(v for c, v in cnt.items() if any(cycles[c]['shares'][i] in THIRDS for i in R))
    allth = sum(v for c, v in cnt.items() if all(cycles[c]['shares'][i] in THIRDS for i in R))
    # forgetting: per driver start (8), how many distinct cycles over the loop's starts
    nd = 1 << len(D); per_driver = []
    S = np.arange(N)
    dpart = sum(((S >> D[i]) & 1) << i for i in range(len(D)))
    for ds in range(nd):
        per_driver.append(len(set(cid[dpart == ds].tolist())))
    shares = sorted({cycles[c]['shares'][i] for c in cnt for i in R})
    periods = sorted({cycles[c]['period'] for c in cnt})
    return dict(L=L, gcd6=gcd(L, 6), starts=N, some_gate_third=F(th, N), every_loop_gate_third=F(allth, N),
                loop_cycles_per_driver_start=per_driver, loop_shares=[str(s) for s in shares], periods=periods)


def law_prediction(L):
    """The law (Lean ArmLoops + RingLinks): share of all starts on which some loop gate sits on a third."""
    g = gcd(L, 6)
    tick = F(6, 8)  # the triangle's six-tick cycle: 6 of 8 starts (RingClocks.count_three_six)
    if g == 1: return tick, 'forgets its start; entry on at (t+s) mod 6 in {0,4}: thirds at every gate'
    if g == 3: return F(0), 'forgets its start; entry = NOT of the stream one tick back: halves'
    if g == 2: return F(0), 'freezes when the triangle ticks (RingLinks.return_even_freezes); keeps one parity of slots on 000/111'
    # 6 | L: keeps the quiet half of its slots (on either triangle cycle); thirds iff exactly L/3 of the L/2 kept slots are 1
    return F(comb(L // 2, L // 3), 2 ** (L // 2)), 'keeps the quiet half of its slots: thirds when L/3 of them are 1'


def part_B_slot(L):
    """Slot count, resting on the proven lap law (entry_lap) and on the first lap's slots being independent
    and uniform where the stream is 0 (by hand): share of starts with some loop gate on a third."""
    tot = F(0)
    for ds in range(8):
        d = [(ds >> i) & 1 for i in range(3)]
        f = []
        x = d[:]
        for t in range(14 * L + 24):
            f.append(x[0]); x = [1 - x[2], 1 - x[0], 1 - x[1]]
        # slot start values y(0..L-1): y(0) free; y(t) = 0 if f(t-1) = 1 else free
        free = [0] + [t for t in range(1, L) if f[t - 1] == 0]
        fixed0 = [t for t in range(1, L) if f[t - 1] == 1]
        # each slot evolves alone: y(t+L) = NOR(y(t) xor (L even), f(t+L-1)); count, over the free slot values,
        # the settled gate-0 share; thirds iff share in {1/3, 2/3} at gate 0 or at an odd gate (1 - share).
        # Enumerate per free slot its settled lap pattern over a window of 12 laps (period divides 6 laps here).
        def settle(t, y):
            hist = []
            for k in range(12):
                hist.append(y)
                y = 1 - ((y ^ (1 if L % 2 == 0 else 0)) | f[t + k * L + L - 1]) if t + k * L + L - 1 < len(f) else y
            return hist[6:12]  # six laps after settling
        # share of gate 0 over 6 laps: (1/(6L)) * sum over slots of ones in their 6-lap pattern
        base = sum(sum(settle(t, 0)) for t in fixed0)
        opts = [(sum(settle(t, 0)), sum(settle(t, 1))) for t in free]
        dist = Counter({base: 1})
        for a, b in opts:
            nd = Counter()
            for k, v in dist.items():
                nd[k + a] += v; nd[k + b] += v
            dist = nd
        tot_free = 2 ** len(free)
        good = sum(v for k, v in dist.items() if F(k, 6 * L) in THIRDS)
        tot += F(good, tot_free) / 8
    return tot

# ---------------------------------------------------------------- run


def main():
    t0 = time.time()
    # ---------------- B
    B = []
    for L in range(1, 25):
        pred, why = law_prediction(L)
        row = dict(L=L, gcd6=gcd(L, 6), law=why, law_share_of_starts_with_a_third=str(pred), slot_count=str(part_B_slot(L)))
        if L <= 16:
            ex = part_B_exhaustive(L)
            row.update(exhaustive={k: (str(v) if isinstance(v, F) else v) for k, v in ex.items() if k != 'L'})
        B.append(row)
        print('B', L, row['gcd6'], pred, row['slot_count'], row.get('exhaustive', {}).get('some_gate_third'), flush=True)
    OUT['B_table'] = B
    ent = []
    for kind in ['nor', 'nand', 'xnor']:
        for L in range(1, 14):
            ex = part_B_exhaustive(L, kind)
            ent.append(dict(entry=kind, L=L, some_gate_third=str(ex['some_gate_third']), loop_shares=ex['loop_shares']))
    OUT['B_entry_kinds'] = ent
    print('B entries done', time.time() - t0, flush=True)

    # ---------------- A: storeys
    storeys = [('E5 = D5', (1, 1, 2)), ('E6', (1, 2, 2)), ('E7', (1, 2, 3)), ('E8', tuple(E8_ARMS)), ('closing (affine E8)', (1, 2, 5))]
    A = []
    for name, arms in storeys:
        for reading in ['own', 'shared']:
            for talk in [False, True]:
                b = arm_net(list(arms), reading, talk=talk)
                s = summarise_tree(b)
                row = dict(storey=name, arms=list(arms), reading=reading, talk_back=talk, **{k: (frac(v) if isinstance(v, F) else v) for k, v in s.items()})
                if reading == 'own' and not talk:
                    row['listener_shares_triangle_ticking'] = shares_on_driver_cycle(b, True)
                    row['listener_shares_triangle_000_111'] = shares_on_driver_cycle(b, False)
                A.append(row)
    # E4 and lower: the options
    e4 = []
    # triangle + hanging node (gate = NOT of a triangle gate), triangle + latch (arm rule forced at node 4), square alone
    net = Net(); Dg = net.ring(3, 'd'); h = net.add('h', 'not', [Dg[0]])
    e4.append(dict(drawing='triangle + hanging node', **{k: frac(v) for k, v in summarise_tree(dict(net=net, loops=[Dg, [h]], driver=0, lengths=[3, 1])).items()}))
    b = arm_net([1, 2], 'own')
    e4.append(dict(drawing='triangle + latch (node 4 closed anyway: arms 2 and 1)', **{k: frac(v) for k, v in summarise_tree(b).items()}))
    net = Net(); Q = net.ring(4, 'q')
    e4.append(dict(drawing='square alone', **{k: frac(v) for k, v in summarise_tree(dict(net=net, loops=[Q], driver=0, lengths=[4])).items()}))
    net = Net(); Dg = net.ring(3, 'd')
    e4.append(dict(drawing='E3: triangle alone', **{k: frac(v) for k, v in summarise_tree(dict(net=net, loops=[Dg], driver=0, lengths=[3])).items()}))
    OUT['A_storeys'] = A; OUT['A_low_storeys'] = e4
    print('A done', time.time() - t0, flush=True)

    # ---------------- C: all one-branch trees
    def name_of(arms):
        a = tuple(sorted(arms))
        if len(a) == 3:
            if a[0] == 1 and a[1] == 1: return f'D{a[2] + 3}'
            if a == (1, 2, 2): return 'E6'
            if a == (1, 2, 3): return 'E7'
            if a == (1, 2, 4): return 'E8'
            if a == (1, 2, 5): return 'affine E8 (E9)'
            if a == (2, 2, 2): return 'affine E6'
            if a == (1, 3, 3): return 'affine E7'
            if a[0] == 1 and a[1] == 2: return f'E{a[2] + 4}'
        if a == (1, 1, 1, 1): return 'affine D4'
        return ''

    def coxeter(arms):
        a = tuple(sorted(arms)); n = sum(a) + 1
        if len(a) != 3: return None
        if a[0] == 1 and a[1] == 1: return 2 * n - 2
        return {(1, 2, 2): 12, (1, 2, 3): 18, (1, 2, 4): 30}.get(a)

    C = []
    for deg, nmax in [(3, 12), (4, 9)]:
        for n in range(deg + 1, nmax + 1):
            for arms in itertools.combinations_with_replacement(range(1, n), deg):
                if sum(arms) + 1 != n: continue
                loops = [a + 1 for a in arms]
                inv = sum(F(1, l) for l in loops)
                row = dict(n=n, arms=list(arms), name=name_of(arms), loops=loops, triangle=FLOOR_RING in loops,
                           sum_inverse_loops=str(inv), finite_type=(inv > len(loops) - 2) if deg == 3 else None,
                           pairwise_coprime=all(gcd(loops[i], loops[j]) == 1 for i in range(deg) for j in range(i + 1, deg)),
                           free_joint_period=int(np.lcm.reduce([2 * l if l % 2 else l for l in loops])), coxeter=coxeter(arms))
                b = arm_net(list(arms), 'own')
                if b is None:
                    row['listen'] = 'no triangle: rule undefined'
                    # for comparison: the best driver of any length
                    best = F(0)
                    for dl in sorted(set(loops)):
                        bb = arm_net(list(arms), 'own', driver_len=dl)
                        if bb['net'].n <= 16:
                            best = max(best, summarise_tree(bb)['thirds_share'])
                    row['any_driver_best_thirds'] = str(best)
                else:
                    s = summarise_tree(b)
                    row['listen'] = dict(thirds_share=str(s['thirds_share']), joint_period=s['joint_period'], periods=s['periods'], n_cycles=s['n_cycles'])
                    # the law's prediction: some listener coprime to 6 -> 3/4 from that loop; multiples of 6 add
                    lis = [l for j, l in enumerate(loops) if j != b['driver']]
                    row['law_listeners'] = {str(l): gcd(l, 6) for l in lis}
                    bs = arm_net(list(arms), 'shared')
                    row['shared_hub_thirds_share'] = str(summarise_tree(bs)['thirds_share']) if bs and bs['net'].n <= 16 else None
                C.append(row)
                print('C', n, arms, row['name'], row.get('listen'), flush=True)
    OUT['C_trees'] = C
    # (3): properties of the nets against the finite-type set and against E8 alone (three-arm trees)
    three = [r for r in C if len(r['arms']) == 3]
    def key(r):
        return tuple(r['arms'])
    fin = {key(r) for r in three if r['finite_type']}
    props = {
        'listen thirds share > 0': lambda r: isinstance(r['listen'], dict) and F(r['listen']['thirds_share']) > 0,
        'listen thirds share = 3/4': lambda r: isinstance(r['listen'], dict) and r['listen']['thirds_share'] == '3/4',
        'listen joint period = 6': lambda r: isinstance(r['listen'], dict) and r['listen']['joint_period'] == 6,
        'listen summary equal to E8 (thirds share, joint period, periods)': lambda r: isinstance(r['listen'], dict) and (r['listen']['thirds_share'], r['listen']['joint_period'], r['listen']['periods']) == ('3/4', 6, {2: '1/4', 6: '3/4'}),
        'triangle present': lambda r: r['triangle'],
        'loops pairwise coprime': lambda r: r['pairwise_coprime'],
        'free joint period = Coxeter number': lambda r: r['coxeter'] is not None and r['free_joint_period'] == r['coxeter'],
        'no listen thirds and triangle present': lambda r: isinstance(r['listen'], dict) and F(r['listen']['thirds_share']) == 0,
    }
    pc = []
    for name, fn in props.items():
        S = {key(r) for r in three if fn(r)}
        pc.append(dict(property=name, trees=sorted(S), equals_finite_type_set=(S == fin), equals_E8_alone=(S == {(1, 2, 4)}),
                       holds_for_E8=((1, 2, 4) in S)))
    OUT['C_properties'] = pc
    OUT['C_finite_type_set'] = sorted(fin)
    print('C done', time.time() - t0, flush=True)

    # ---------------- D: the hub
    def hub_boxes(gen, H, taps, entries):
        sig = {}
        for g in taps:
            for e in entries:
                net = Net(); G = net.ring(gen, 'g'); Hh = net.ring(H, 'h')
                net.set(Hh[e % H], 'nor', [Hh[(e - 1) % H], G[g % gen]])
                starts = [(1 << G[0]) | sum(((k >> j) & 1) << Hh[j] for j in range(H)) for k in range(1 << H)]
                T, cid, cycles = analyse(net, starts)
                sigs = set()
                for c in set(cid.tolist()):
                    st = cycles[c]['states']
                    i0 = [i for i, x in enumerate(st) if sum(((x >> G[j]) & 1) << j for j in range(gen)) == 1]
                    i0 = i0[0] if i0 else st.index(min(st))
                    seq = st[i0:] + st[:i0]
                    sigs.add(tuple(sum(((x >> Hh[j]) & 1) << j for j in range(H)) for x in seq))
                sig[(g, e)] = frozenset(sigs)
        keys = list(sig)
        shared = sum(1 for i in range(len(keys)) for j in range(i + 1, len(keys)) if sig[keys[i]] & sig[keys[j]])
        return dict(gen=gen, hub=H, distinct_boxes=len(set(sig.values())), attractors_per_box=[len(sig[k]) for k in keys], pairs_sharing_an_attractor=shared)
    D = []
    for gen in [GEN_RING, 5]:
        for H in range(1, 16):
            r = hub_boxes(gen, H, range(3), range(3)); D.append(r)
            print('D', gen, H, r['distinct_boxes'], r['attractors_per_box'], flush=True)
    OUT['D_hub'] = D
    # the hub at the register's values is the E8 pentagon fed by the triangle: same Net, tap a2, entry 0
    print('D done', time.time() - t0, flush=True)

    # ---------------- E: NandLoop as the E8 loops closed
    def nandloop(valve='nand', full=True):
        net = Net(); A_ = net.ring(3, 'a'); B_ = net.ring(5, 'b'); L_ = net.ring(2, 'l')
        net.set(B_[0], 'nor', [B_[4], A_[2]])
        net.set(L_[0], valve, [L_[1], B_[4]])
        if full: net.set(A_[0], 'nor', [A_[2], L_[1]])
        return net, A_, B_, L_
    E = {}
    for valve in ['nand', 'nor']:
        net, A_, B_, L_ = nandloop(valve)
        T, cid, cycles = analyse(net)
        cnt = Counter(cid.tolist()); rows = Counter()
        for c, v in cnt.items():
            cy = cycles[c]
            # triangle on its six-tick cycle: gate a0 period 6 (not 2)
            a0 = [(x >> A_[0]) & 1 for x in cy['states']]
            per_a0 = next(p for p in range(1, len(a0) + 1) if all(a0[k] == a0[(k + p) % len(a0)] for k in range(len(a0))))
            latch_pinned = all(((x >> L_[0]) & 1) == 1 and ((x >> L_[1]) & 1) == 0 for x in cy['states'])
            pent = tuple(sorted({str(cy['shares'][i]) for i in B_}))
            rows[(f'triangle period {per_a0}', 'latch pinned' if latch_pinned else 'latch not pinned', 'pentagon shares ' + ', '.join(pent))] += v
        E[valve] = [dict(case=list(k), starts=v) for k, v in sorted(rows.items(), key=lambda kv: -kv[1])]
        print('E', valve, E[valve], flush=True)
    OUT['E_closed_machine'] = E
    # side probe: E6's fifths with two triangles talking (every way of one cross wire each way)
    fifths = []
    for i, j, k, l in itertools.product(range(3), repeat=4):
        net = Net(); A_ = net.ring(3, 'a'); B_ = net.ring(3, 'b')
        net.set(A_[i], 'nor', [A_[(i - 1) % 3], B_[j]]); net.set(B_[k], 'nor', [B_[(k - 1) % 3], A_[l]])
        T, cid, cycles = analyse(net)
        sh = sorted({str(s) for c in set(cid.tolist()) for s in cycles[c]['shares']})
        pers = sorted({cycles[c]['period'] for c in set(cid.tolist())})
        fifths.append(dict(wires=[i, j, k, l], shares=sh, periods=pers))
    OUT['E_side_fifths_wirings'] = [dict(wires=r['wires'], rule='triangle A entry i reads (A i-1, B j); triangle B entry k reads (B k-1, A l)', periods=r['periods']) for r in fifths if '2/5' in r['shares']]
    OUT['E_side_two_triangles_talking'] = dict(any_fifths=any(('2/5' in r['shares']) for r in fifths), share_sets=sorted({tuple(r['shares']) for r in fifths}), period_sets=sorted({tuple(r['periods']) for r in fifths}))
    print('E side', OUT['E_side_two_triangles_talking'], flush=True)

    OUT['variables_used'] = variables_used()
    OUT['seconds'] = round(time.time() - t0, 1)
    json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
