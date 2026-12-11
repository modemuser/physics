"""Run 1306: gate loops and memory, the rest of the gray circles BOT-154..162 (numpy only).
Parts A (BOT-158), B (BOT-160, runs 792/793), C (BOT-161, run 799/800), D (BOT-162, recount).
Old code (notes/tower-code/runs/run699, 702, 792, 793, 799, 679, 680) was read, then rewritten here."""
import itertools, json, sys, time
from collections import Counter, defaultdict
import numpy as np

out = {}

def canon(seq):
    seq = list(seq)
    return min(tuple(seq[i:] + seq[:i]) for i in range(len(seq)))

# ---------------------------------------------------------------- A
def held(ins, n, gate):
    f = (lambda v: int(not any(v))) if gate == 'NOR' else (lambda v: int(not all(v)))
    return [''.join(map(str, s)) for s in itertools.product([0, 1], repeat=n)
            if all(s[i] == f([s[j] for j in ins[i]]) for i in range(n))]

def stepg(ins, g, s):
    return tuple(int(not any(s[j] for j in ins[i])) if g[i] == 'NOR' else int(not all(s[j] for j in ins[i]))
                 for i in range(len(ins)))

def survey(ins, g):
    h = Counter(); per = Counter()
    for s in itertools.product([0, 1], repeat=len(ins)):
        seen = {}
        while s not in seen:
            seen[s] = len(seen); s = stepg(ins, g, s)
        p = len(seen) - seen[s]
        if p == 1: h[''.join(map(str, s))] += 1
        else: per[p] += 1
    return h, per

def partA():
    res = {}
    # A1: mutual n under NOR and NAND
    for n in (3, 4, 5):
        ins = [[j for j in range(n) if j != i] for i in range(n)]
        res[f'mutual{n}'] = {g: held(ins, n, g) for g in ('NOR', 'NAND')}
    # A2: every 5-node digraph (loops allowed) as a NOR net; fixed states, vectorised over graphs
    t0 = time.time()
    one_hot = [tuple(int(i == k) for i in range(4)) for k in range(4)]
    compl = [tuple(1 - x for x in p) for p in one_hot]
    states = list(itertools.product([0, 1], repeat=5))
    CH = 1 << 22
    tot = 1 << 25
    cnt = Counter()
    for base in range(0, tot, CH):
        g = np.arange(base, base + CH, dtype=np.int64)
        ins = [((g >> (5 * i)) & 31).astype(np.int32) for i in range(5)]   # in-neighbour mask of node i
        fixed = {}
        for s in states:
            sm = sum(b << j for j, b in enumerate(s))
            ok = np.ones(CH, dtype=bool)
            for i in range(5):
                ok &= (((ins[i] & sm) == 0) == bool(s[i]))
            fixed[s] = ok
        def has(p):   # pattern on nodes 0..3, node 4 free
            return fixed[p + (0,)] | fixed[p + (1,)]
        a = np.ones(CH, bool); b = np.ones(CH, bool)
        for p in one_hot: a &= has(p)
        for p in compl: b &= has(p)
        cnt['holds_four_one_hots'] += int(a.sum())
        cnt['holds_four_complements'] += int(b.sum())
        cnt['holds_all_eight'] += int((a & b).sum())
        # stricter: the same value of node 4 in all eight
        for v in (0, 1):
            aa = np.ones(CH, bool)
            for p in one_hot + compl: aa &= fixed[p + (v,)]
            cnt[f'all_eight_with_node4_{v}'] += int(aa.sum())
    cnt['graphs'] = tot
    res['five_node_digraphs'] = dict(cnt)
    res['five_node_seconds'] = round(time.time() - t0, 1)
    # A3: run 699 hexagon with a chord
    hexa = {}
    for chord in ((0, 3), (3, 0)):
        ins = [[] for _ in range(6)]
        for i in range(6): ins[(i + 1) % 6].append(i)
        ins[chord[1]].append(chord[0])
        for g in ('NOR', 'NAND'):
            h, per = survey(ins, [g] * 6)
            hexa[f'{chord}-{g}'] = {'held': dict(h), 'clocks': dict(per)}
    res['hexagon_chord'] = hexa
    # A4: run 702 joins and the mutual four joined (run 700 rebuilt from its words)
    joins = {}
    g = ['NOR'] * 3 + ['NAND'] * 3
    shapes = {'directed ring': [[2], [0], [1]], 'mutual': [[1, 2], [0, 2], [0, 1]]}
    for sn, sh in shapes.items():
        base = [list(x) for x in sh] + [[j + 3 for j in x] for x in sh]
        for name, w in [('apart', []), ('one wire NAND->NOR', [(3, 0)]),
                        ('matched NAND->NOR', [(3 + i, i) for i in range(3)]),
                        ('matched both ways', [(3 + i, i) for i in range(3)] + [(i, 3 + i) for i in range(3)])]:
            ins = [list(x) for x in base]
            for a, b in w: ins[b].append(a)
            h, per = survey(ins, g)
            joins[f'{sn} | {name}'] = {'held_states': len(h), 'held_starts': sum(h.values()), 'held': dict(h),
                                        'clocks': dict(per)}
    res['run702_joins'] = joins
    four = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]
    j4 = {}
    gg = ['NOR'] * 4 + ['NAND'] * 4
    base = [list(x) for x in four] + [[j + 4 for j in x] for x in four]
    for name, w in [('apart', []), ('one wire NAND->NOR', [(4, 0)]),
                    ('matched NAND->NOR', [(4 + i, i) for i in range(4)]),
                    ('matched NOR->NAND', [(i, 4 + i) for i in range(4)]),
                    ('matched both ways', [(4 + i, i) for i in range(4)] + [(i, 4 + i) for i in range(4)])]:
        ins = [list(x) for x in base]
        for a, b in w: ins[b].append(a)
        h, per = survey(ins, gg)
        j4[name] = {'held_states': len(h), 'held_starts': sum(h.values()), 'held': dict(h), 'clocks': dict(per)}
    res['mutual_four_joins'] = j4
    return res

# ---------------------------------------------------------------- B
def ring(n, off): return [[off + (i - 1) % n] for i in range(n)]

def build792(spots):
    ins = ring(3, 0) + [[4, 5, 6], [3, 5, 6], [3, 4, 6], [3, 4, 5]] + [[3 + k] for k in range(4)] \
        + [[0, 7 + k] for k in range(4)]
    h0 = len(ins); ins += ring(3, h0)
    for k, sp in enumerate(spots):
        if sp is not None: ins[h0 + sp].append(11 + k)
    return ins, h0

def adj(ins):
    n = len(ins); A = np.zeros((n, n), np.int32)
    for i, l in enumerate(ins):
        for j in l: A[j, i] = 1
    return A

def run_steps(S, A, T):
    for _ in range(T):
        S = ((S @ A) == 0).astype(np.int32)
    return S

def partB():
    res = {}
    for name, spots in (('colours at 0,1,2; lepton none (run 793)', [0, 1, 2, None]),
                        ('four spots squeezed (0,0,1,2) (run 792)', [0, 0, 1, 2])):
        ins, h0 = build792(spots); n = len(ins); A = adj(ins)
        free = [i for i in range(n) if not (3 <= i <= 6)]
        N = 1 << len(free)
        per = {}
        for m in range(4):
            S = np.zeros((N, n), np.int32)
            idx = np.arange(N)
            for b, i in enumerate(free): S[:, i] = (idx >> b) & 1
            S[:, 3 + m] = 1
            S = run_steps(S, A, 400)
            uniq, counts = np.unique(S, axis=0, return_counts=True)
            c = Counter()
            for u, k in zip(uniq, counts):
                s = tuple(int(x) for x in u); seen = {}; orb = []
                while s not in seen:
                    seen[s] = len(orb); orb.append(s); s = tuple(int(x) for x in ((np.array(s) @ A) == 0))
                cyc = orb[seen[s]:]
                c[canon([x[0:3] + x[h0:h0 + 3] for x in cyc])] += int(k)
            per[m] = c
        allc = sorted(set().union(*[set(c) for c in per.values()]), key=lambda c: (len(c), c))
        labs = ['red', 'green', 'blue', 'lepton']
        rows = []
        for m in range(4):
            own = [c for c in per[m] if sum(c in per[x] for x in range(4)) == 1]
            rows.append({'memory': labs[m], 'cycles': len(per[m]), 'own': len(own),
                         'periods': sorted({len(c) for c in per[m]})})
        det = []
        for c in allc:
            clock_live = len(set(x[0:3] for x in c)) > 2
            hub_live = len(set(x[3:6] for x in c)) > 2
            where = [labs[m] for m in range(4) if c in per[m]]
            det.append({'period': len(c), 'clock': 'ticks' if clock_live else 'blinks',
                        'hub': 'ticks' if hub_live else 'blinks/off', 'in': where,
                        'lepton_share': f'{per[3][c]}/{N}'})
        res[name] = {'free_bits': len(free), 'starts_per_memory': N, 'rows': rows, 'total_joint_cycles': len(allc),
                     'cycles': det}
    return res

# ---------------------------------------------------------------- C
def build799(pos, d, H=5):
    ins = ring(3, 0) + [[4, 5], [3, 5], [3, 4]] + [[7, 8], [6, 8], [6, 7]]
    ins += [[3 + i] for i in range(3)] + [[6 + j] for j in range(3)]
    ins += [[i, 9 + i] for i in range(3)] + [[15, 16, 17]] + [[18, 12 + j] for j in range(3)]
    h0 = len(ins); ins += ring(H, h0)
    for j in range(3): ins[h0 + (j * H) // 3].append(19 + j)
    src = h0 + pos
    first = None
    for _ in range(d):
        ins.append([src]); src = len(ins) - 1
    ins[18].append(src)
    return ins, h0

def partC(seed=75, S0=300, T=600, W=360, H=5, dmax=18):
    rng = np.random.default_rng(seed)
    rows = []
    for d in range(0, dmax + 1):
        for pos in range(H):
            ins, h0 = build799(pos, d, H); n = len(ins); A = adj(ins)
            hubcols = list(range(h0, h0 + H)) + list(range(h0 + H, n))
            for a in range(3):
                for b in range(3):
                    S = rng.integers(0, 2, size=(S0, n)).astype(np.int32)
                    S[:, 3:9] = 0; S[:, 3 + a] = 1; S[:, 6 + b] = 1
                    S = run_steps(S, A, T)
                    tail = []
                    for _ in range(W):
                        S = ((S @ A) == 0).astype(np.int32); tail.append(S[:, hubcols].copy())
                    tail = np.stack(tail)                       # (W, S0, k)
                    nd = np.array([len({tuple(r) for r in tail[:, s, :]}) for s in range(S0)])
                    e = (b * H) // 3
                    L = ((pos - e) % H) + 1 + d + 2
                    rows.append({'d': d, 'pos': pos, 'a': a, 'b': b, 'L': L,
                                 'frozen_share': float((nd <= 2).mean()),
                                 'still_share': float((nd <= 1).mean())})
    byL = defaultdict(list)
    for r in rows: byL[r['L']].append(r['frozen_share'])
    summ = {str(L): {'rows': len(v), 'min': min(v), 'max': max(v), 'mean': round(sum(v) / len(v), 3)}
            for L, v in sorted(byL.items())}
    return {'settings': {'seed': seed, 'starts_per_row': S0, 'transient': T, 'window': W, 'hub': H},
            'by_loop_length': summ, 'rows': rows}

# ---------------------------------------------------------------- D
def nandloop(valve, full):
    def step(S):
        a0, a1, a2, b0, b1, b2, b3, b4, l0, l1 = [S[:, i] for i in range(10)]
        nor = lambda x, y: 1 - (x | y)
        na0 = nor(a2, l1) if full else 1 - a2
        lv = nor(l1, b4) if valve == 'NOR' else 1 - (l1 & b4)
        return np.stack([na0, 1 - a0, 1 - a1, nor(b4, a2), 1 - b0, 1 - b1, 1 - b2, 1 - b3, lv, 1 - l0], 1)
    return step

def step13(S, full=True):
    x = [S[:, i] for i in range(13)]
    nor = lambda p, q: 1 - (p | q)
    n = [nor(x[2], x[9]) if full else 1 - x[2], 1 - x[0], 1 - x[1], nor(x[7], x[2]), 1 - x[3], 1 - x[4], 1 - x[5],
         1 - x[6], nor(x[12], x[12]), 1 - x[8], nor(x[9], x[9]), nor(x[7], x[7]), nor(x[10], x[11])]
    return np.stack(n, 1)

def attractors(step, nb):
    N = 1 << nb
    idx = np.arange(N)
    S = np.stack([(idx >> b) & 1 for b in range(nb)], 1).astype(np.int64)
    for _ in range(400): S = step(S)
    code = lambda M: (M * (1 << np.arange(nb))).sum(1)
    c = code(S); uniq, cnt = np.unique(c, return_counts=True)
    atts = []
    for u, k in zip(uniq, cnt):
        s = np.array([[(int(u) >> b) & 1 for b in range(nb)]]); cyc = [int(u)]
        s = step(s); v = int(code(s)[0])
        while v != cyc[0]:
            cyc.append(v); s = step(s); v = int(code(s)[0])
        atts.append((min(cyc), len(cyc), int(k), cyc))
    return atts

def partD():
    res = {}
    for valve in ('NAND', 'NOR'):
        for full in (False, True):
            atts = attractors(nandloop(valve, full), 10)
            def tri_period(cyc):
                seq = [(c & 7) for c in cyc]
                for p in range(1, len(seq) + 1):
                    if len(seq) % p == 0 and all(seq[i] == seq[(i + p) % len(seq)] for i in range(len(seq))): return p
            pinned = lambda cyc: all(((c >> 8) & 3) == 1 for c in cyc)
            surv = sum(k for _, P, k, cyc in atts if tri_period(cyc) == 6 and pinned(cyc))
            res[f'{valve} {"full loop" if full else "one-way"}'] = {
                'attractors': len(atts), 'colour_clock_6_and_latch_pinned_starts': surv,
                'by_period': dict(Counter({P: 0 for _, P, _, _ in atts}) + Counter()) if False else
                {str(P): sum(k for _, PP, k, _ in atts if PP == P) for P in sorted({P for _, P, _, _ in atts})}}
    atts = attractors(lambda S: step13(S, True), 13)
    def tri_period(cyc):
        seq = [(c & 7) for c in cyc]
        for p in range(1, len(seq) + 1):
            if len(seq) % p == 0 and all(seq[i] == seq[(i + p) % len(seq)] for i in range(len(seq))): return p
    pinned = lambda cyc: all(((c >> 8) & 3) == 1 for c in cyc)
    res['four NORs one tick each (13 nodes), full loop'] = {
        'attractors': len(atts),
        'by_period': {str(P): sum(k for _, PP, k, _ in atts if PP == P) for P in sorted({P for _, P, _, _ in atts})},
        'colour_period_6_and_latch_pinned_starts': sum(k for _, P, k, cyc in atts if tri_period(cyc) == 6 and pinned(cyc)),
        'colour_period_by_attractor': sorted(Counter(tri_period(cyc) for _, P, k, cyc in atts).items()),
        'pinned_attractors': sum(1 for _, P, k, cyc in atts if pinned(cyc)),
        'pinned_starts': sum(k for _, P, k, cyc in atts if pinned(cyc)),
        'pinned_periods': sorted({P for _, P, k, cyc in atts if pinned(cyc)})}
    return res

if __name__ == '__main__':
    which = sys.argv[1:] or ['A', 'B', 'C', 'D']
    if which == ['C7']:   # the one variation: hub of 7 (seed 76, 200 starts a row, d up to 14)
        r = partC(seed=76, S0=200, H=7, dmax=14)
        json.dump({'C7': r}, open('<local-path>', 'w'), indent=1)
        print('C7 done'); sys.exit()
    for w in which:
        t = time.time()
        out[w] = {'A': partA, 'B': partB, 'C': partC, 'D': partD}[w]()
        print(w, 'done', round(time.time() - t, 1), 's', flush=True)
        json.dump(out, open(f'<local-path>', 'w'), indent=1, default=str)
