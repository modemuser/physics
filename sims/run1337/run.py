"""Run 1337: the tower's own loops, counted (BOT-217, BOT-205). Exhaustive stepping, no random numbers.

M1: NandLoop's closed tower generalised (floor ring F, roof ring R, latch ring K, valve, taps, entries).
M2: the hub net of tower runs 794/797/800 with its return wire: cycle count only.
"""
import itertools, json, math, sys
from collections import Counter
import numpy as np

# ---------------------------------------------------------------- graph tools
def simple_cycles(ins):
    """ins[i] = list of gates read by gate i (edge j -> i). Simple directed cycles as node lists, each once."""
    n = len(ins)
    succ = [[] for _ in range(n)]
    for i, js in enumerate(ins):
        for j in js:
            succ[j].append(i)
    out = []
    def dfs(start, v, path, onpath):
        for w in succ[v]:
            if w == start:
                out.append(list(path))
            elif w > start and w not in onpath:
                onpath.add(w); path.append(w)
                dfs(start, w, path, onpath)
                path.pop(); onpath.discard(w)
    for s in range(n):
        dfs(s, s, [s], {s})
    return out

# ---------------------------------------------------------------- M1
def build_m1(F=3, R=5, K=2, pF=None, tR=None, valve='NAND', full=True, side_const=None):
    """Nodes: a0..a(F-1), b0..b(R-1), l0..l(K-1). Returns (ins, kinds, names).
    a0 = NOR(a_{F-1}, l_{K-1}) if full else NOT a_{F-1}; ai = NOT a_{i-1}.
    b0 = NOR(b_{R-1}, a_pF); bi = NOT b_{i-1}. l0 = valve(l_{K-1}, b_tR); li = NOT l_{i-1}.
    NandLoop: F=3 R=5 K=2 pF=2 tR=4 valve NAND."""
    pF = F - 1 if pF is None else pF
    tR = R - 1 if tR is None else tR
    A = list(range(F)); B = [F + i for i in range(R)]; L = [F + R + i for i in range(K)]
    n = F + R + K
    ins = [None] * n; kind = [None] * n
    for i in range(F):
        if i == 0:
            if full: ins[A[0]] = [A[F - 1], L[K - 1]]; kind[A[0]] = 'NOR'
            else: ins[A[0]] = [A[F - 1]]; kind[A[0]] = 'NOT'
        else: ins[A[i]] = [A[i - 1]]; kind[A[i]] = 'NOT'
    for i in range(R):
        if i == 0: ins[B[0]] = [B[R - 1], A[pF]]; kind[B[0]] = 'NOR'
        else: ins[B[i]] = [B[i - 1]]; kind[B[i]] = 'NOT'
    for i in range(K):
        if i == 0: ins[L[0]] = [L[K - 1], B[tR]]; kind[L[0]] = valve
        else: ins[L[i]] = [L[i - 1]]; kind[L[i]] = 'NOT'
    names = [f'a{i}' for i in range(F)] + [f'b{i}' for i in range(R)] + [f'l{i}' for i in range(K)]
    return ins, kind, names, (A, B, L)

def gate(kind, vals):
    if kind in ('NOT', 'NOR'):
        return (~np.bitwise_or.reduce(vals)) & 1
    if kind == 'NAND':
        return (~np.bitwise_and.reduce(vals)) & 1
    raise ValueError(kind)

def table(ins, kind):
    n = len(ins)
    x = np.arange(2 ** n, dtype=np.int64)
    bits = [((x >> i) & 1) for i in range(n)]
    nxt = np.zeros_like(x)
    for i in range(n):
        v = [bits[j] for j in ins[i]]
        nxt |= gate(kind[i], v) << i
    return nxt

def attractors(nxt):
    """All cycles of the map, with basin sizes. Exhaustive."""
    N = len(nxt)
    f = nxt.copy()
    for _ in range(11):           # f^(2^11)
        f = f[f]
    cyc_pts = np.unique(f)
    cycles = {}                    # min state -> list of states
    for s in cyc_pts:
        s = int(s)
        # walk the cycle through s
        c = [s]; y = int(nxt[s])
        while y != s:
            c.append(y); y = int(nxt[y])
        k = min(c)
        cycles[k] = c
    # every start lands on a cycle point after 2^11 steps (assert the transient is shorter)
    onc = np.zeros(N, dtype=bool)
    for c in cycles.values():
        onc[np.array(c)] = True
    assert onc[f].all()
    basin = Counter()
    rep = {}
    for k, c in cycles.items():
        for s in c: rep[s] = k
    for y in f.tolist():
        basin[rep[y]] += 1
    return cycles, basin

def sub_period(cycle, idxs):
    seq = [tuple((s >> i) & 1 for i in idxs) for s in cycle]
    P = len(seq)
    for d in range(1, P + 1):
        if P % d == 0 and all(seq[t] == seq[(t + d) % P] for t in range(P)):
            return d

def census(ins, kind, groups):
    n = len(ins)
    nxt = table(ins, kind)
    cycles, basin = attractors(nxt)
    fixed = [c for c in cycles.values() if len(c) == 1]
    periods = Counter(); per_starts = Counter()
    for k, c in cycles.items():
        periods[len(c)] += 1; per_starts[len(c)] += basin[k]
    # dominant attractor
    kdom = max(basin, key=lambda k: basin[k])
    dom = cycles[kdom]
    ringp = {g: sub_period(dom, idx) for g, idx in groups.items()}
    # share of starts on a cycle where the floor ring ticks (period of floor sub-state > 2)
    ticking_floor = sum(basin[k] for k, c in cycles.items() if sub_period(c, groups['floor']) > 2)
    return dict(n=n, n_cycles=len(cycles), fixed_points=len(fixed), starts_on_fixed=sum(basin[k] for k, c in cycles.items() if len(c) == 1),
                periods={p: periods[p] for p in sorted(periods)}, starts_by_period={p: per_starts[p] for p in sorted(per_starts)},
                dominant_period=len(dom), dominant_basin=basin[kdom], dominant_sub_periods=ringp,
                floor_ticking_starts=int(ticking_floor), total=2 ** n,
                max_period=max(len(c) for c in cycles.values()))

def groups_of(F, R, K):
    return {'floor': list(range(F)), 'roof': list(range(F, F + R)), 'latch': list(range(F + R, F + R + K))}

def loops_of(ins, names, kind):
    cyc = simple_cycles(ins)
    out = []
    for c in cyc:
        # every wire of NOT/NOR/NAND has sign 1: loop sign = length mod 2
        out.append(dict(nodes=[names[i] for i in c], length=len(c), parity='odd' if len(c) % 2 else 'even'))
    return sorted(out, key=lambda d: (d['length'], d['nodes']))

# ---------------------------------------------------------------- isolated loops
def ring_alone(N):
    ins = [[(i - 1) % N] for i in range(N)]
    kind = ['NOT'] * N
    nxt = table(ins, kind)
    cycles, basin = attractors(nxt)
    pers = Counter()
    for k, c in cycles.items(): pers[len(c)] += basin[k]
    return dict(N=N, fixed_points=sum(1 for c in cycles.values() if len(c) == 1), starts_by_period={p: pers[p] for p in sorted(pers)})

# ---------------------------------------------------------------- M2
def build_m2(H=5, ret='clock', entry=None):
    def ring(n, off): return [[off + (i - 1) % n] for i in range(n)]
    ins = ring(3, 0) + [[4, 5], [3, 5], [3, 4]] + [[7, 8], [6, 8], [6, 7]]
    ins += [[3 + i] for i in range(3)] + [[6 + j] for j in range(3)]
    ins += [[i, 9 + i] for i in range(3)] + [[15, 16, 17]] + [[18, 12 + j] for j in range(3)]
    h0 = len(ins); ins += ring(H, h0)
    e = entry if entry is not None else [(j * H) // 3 for j in range(3)]
    for j in range(3): ins[h0 + e[j]].append(19 + j)
    if ret == 'clock': ins[0].append(h0 + H - 1)
    elif ret == 'bus': ins[18].append(h0 + H - 1)
    names = [f'c{i}' for i in range(3)] + [f'T{i}' for i in range(3)] + [f'B{i}' for i in range(3)] + [f'nT{i}' for i in range(3)] + \
            [f'nB{i}' for i in range(3)] + [f'tap{i}' for i in range(3)] + ['bus'] + [f'ent{j}' for j in range(3)] + [f'h{i}' for i in range(H)]
    return ins, names, h0

def m2_cycles(H, ret, entry=None):
    ins, names, h0 = build_m2(H, ret, entry)
    cyc = simple_cycles(ins)
    retsrc = h0 + H - 1
    retdst = 0 if ret == 'clock' else 18
    thru = [c for c in cyc if any(c[i] == retsrc and c[(i + 1) % len(c)] == retdst for i in range(len(c)))]
    allp = Counter(len(c) % 2 for c in cyc)
    return dict(H=H, ret=ret, entry=entry, n_simple_cycles=len(cyc), parity_all={('odd' if k else 'even'): v for k, v in allp.items()},
                through_return=sorted(Counter(len(c) for c in thru).items()), through_return_parity=dict(Counter('odd' if len(c) % 2 else 'even' for c in thru)))

# ---------------------------------------------------------------- main
def main():
    res = {}
    # 0. isolated rings
    res['rings_alone'] = [ring_alone(N) for N in range(2, 13)]

    # 1. NandLoop exact
    for valve in ('NAND', 'NOR'):
        for full in (True, False):
            ins, kind, names, (A, B, L) = build_m1(3, 5, 2, valve=valve, full=full)
            c = census(ins, kind, groups_of(3, 5, 2))
            c['loops'] = loops_of(ins, names, kind)
            res[f'nandloop_{valve}_{"full" if full else "oneway"}'] = c
    # fixed points of the full NAND loop listed
    ins, kind, names, _ = build_m1(3, 5, 2, valve='NAND', full=True)
    nxt = table(ins, kind)
    res['nandloop_NAND_full_fixed_states'] = [int(s) for s in np.nonzero(nxt == np.arange(len(nxt)))[0]]
    ins, kind, names, _ = build_m1(3, 5, 2, valve='NOR', full=True)
    nxt = table(ins, kind)
    res['nandloop_NOR_full_fixed_states'] = [int(s) for s in np.nonzero(nxt == np.arange(len(nxt)))[0]]

    # 2. the open choices: ring lengths, tap places, latch length, valve. Exhaustive up to n <= 17.
    rows = []
    for valve in ('NAND', 'NOR'):
        for F in (3, 4):
            for R in (3, 4, 5, 6, 8):
                for K in (2, 3):
                    if F + R + K > 17: continue
                    for pF in range(F):
                        for tR in range(R):
                            if F + R + K > 13 and not (pF == F - 1 and tR == R - 1): continue   # keep the run short at large n
                            ins, kind, names, _ = build_m1(F, R, K, pF=pF, tR=tR, valve=valve)
                            big = (pF + 1) + (tR + 1) + K
                            lp = loops_of(ins, names, kind)
                            lens = sorted(d['length'] for d in lp)
                            assert big in lens and len(lp) == 4, (F, R, K, pF, tR, lens)
                            c = census(ins, kind, groups_of(F, R, K))
                            rows.append(dict(valve=valve, F=F, R=R, K=K, pF=pF, tR=tR, big_len=big, big_parity='odd' if big % 2 else 'even',
                                             loop_lengths=lens, **c))
    res['variants'] = rows

    # 3. the day with an octagon roof, NandLoop-like positions (pF=F-1, tR=R-1)
    # (included in variants: F=3 R=8 K=2)

    # 4. M2
    m2 = []
    for H in (3, 5, 7):
        for ret in ('clock', 'bus'):
            m2.append(m2_cycles(H, ret))
    m2.append(m2_cycles(5, 'clock', [0, 1, 3]))
    m2.append(m2_cycles(5, 'bus', [0, 1, 3]))
    res['m2'] = m2

    json.dump(res, open('<local-path>', 'w'), indent=1, default=str)
    return res

if __name__ == '__main__':
    r = main()
    print('rings alone'); [print(' ', x) for x in r['rings_alone']]
    for k in ('nandloop_NAND_full', 'nandloop_NOR_full', 'nandloop_NAND_oneway', 'nandloop_NOR_oneway'):
        print(k, {kk: vv for kk, vv in r[k].items() if kk != 'loops'})
        print('   loops', [(d['length'], d['parity']) for d in r[k]['loops']])
    print('fixed NAND full', r['nandloop_NAND_full_fixed_states'], 'fixed NOR full', r['nandloop_NOR_full_fixed_states'])
    print('M2'); [print(' ', x) for x in r['m2']]
    print(len(r['variants']), 'variants')
