# run 1294: can the machine supply the free bit itself? Closed nets of NORs only, exact counts.
# A net: gates g, each a list of inputs (src, delay); output(t+1) = NOR of inputs (on iff all inputs 0).
# State = last D outputs of every gate (D = max delay); free start = every state bit, all 2^(n D) starts.
import json, sys, itertools, random, os
from fractions import Fraction
import numpy as np

def exhaustive(inputs):
    n = len(inputs); D = max(d for g in inputs for (_, d) in g); B = n * D
    assert B <= 22, B
    S = np.arange(2 ** B, dtype=np.int64)
    bit = lambda g, s: (S >> (g * D + s)) & 1   # slot 0 = latest
    nxt = np.zeros_like(S)
    for g in range(n):
        out = np.ones_like(S)
        for (src, d) in inputs[g]:
            out &= 1 - bit(src, d - 1)
        nxt |= out << (g * D)
        for s in range(1, D):
            nxt |= bit(g, s - 1) << (g * D + s)
    # land on cycles
    land = S.copy()
    p = nxt.copy()
    for _ in range(B + 1):          # nxt^(2^(B+1)) >= B steps: lands on a cycle
        p = p[p]
    land = p
    reps = {}
    for r in np.unique(land):
        # enumerate cycle from r
        cyc = [int(r)]; x = int(nxt[r])
        while x != r:
            cyc.append(x); x = int(nxt[x])
        reps[int(r)] = cyc
    cycid = {}
    for r, cyc in reps.items():
        for x in cyc: cycid[x] = min(cyc)
    basin = {}
    for r in np.unique(land, return_counts=True)[0]:
        pass
    vals, cnts = np.unique(land, return_counts=True)
    for v, c in zip(vals, cnts):
        k = cycid[int(v)]; basin[k] = basin.get(k, 0) + int(c)
    cycles = {}
    for r, cyc in reps.items():
        cycles[min(cyc)] = cyc
    total = 2 ** B
    per_gate = []
    for g in range(n):
        tab = {}
        for k, cyc in cycles.items():
            sh = Fraction(sum((x >> (g * D)) & 1 for x in cyc), len(cyc))
            tab[sh] = tab.get(sh, 0) + basin[k]
        per_gate.append(tab)
    return dict(n=n, D=D, starts=total, cycles=sorted((len(c), basin[k]) for k, c in cycles.items()),
                per_gate=per_gate, cyc_states=cycles, D_=D)

def mean(tab):
    tot = sum(tab.values()); return sum(k * v for k, v in tab.items()) / tot

def fmt(tab):
    return {str(k): v for k, v in sorted(tab.items())}

def joint(inputs, g, a, b, ex):
    # joint on-shares of (gate g's own previous output a-th input, b-th input) weighted by basin: here for inputs[g][a], [b]
    pass

res = {}
# ---------- (i) two NORs, each hears itself (d1,d2) and the other (delay 1)
res['i'] = {}
for d1 in range(1, 5):
    for d2 in range(1, 5):
        if d1 > d2: continue
        if d1 + d2 > 8: continue
        ex = exhaustive([[(0, d1), (1, 1)], [(1, d2), (0, 1)]])
        res['i'][f'd{d1}_{d2}'] = dict(starts=ex['starts'], cycles=ex['cycles'][:12], n_cycles=len(ex['cycles']),
              gate0=fmt(ex['per_gate'][0]), gate1=fmt(ex['per_gate'][1]),
              mean0=str(mean(ex['per_gate'][0])), mean1=str(mean(ex['per_gate'][1])))
        print('i', d1, d2, res['i'][f'd{d1}_{d2}']['mean0'], res['i'][f'd{d1}_{d2}']['mean1'], 'cycle lens', sorted(set(c for c, _ in ex['cycles'])), flush=True)

# ---------- (ii) NOR X hears itself (d=1) and a ring of n gates (no outside input)
res['ii'] = {}
for kind in ('not', 'nor'):
    for coupled in (False, True):
        for n in range(2, 10):
            # gate 0 = X; ring gates 1..n
            inp = [[(0, 1), (n, 1)]]   # X hears itself and ring node n
            for i in range(1, n + 1):
                prev = i - 1 if i > 1 else n
                g = [(prev, 1)]
                if kind == 'nor': g.append((i, 1))        # ring NOR: previous node and itself
                if coupled and i == 1: g = [(0, 1), (n, 1)] if kind == 'nor' else [(0, 1), (n, 1)]  # ring node 1 hears X and node n
                inp.append(g)
            if n + 1 > 22: continue
            ex = exhaustive(inp)
            key = f'{kind}_{"coupled" if coupled else "oneway"}_n{n}'
            res['ii'][key] = dict(starts=ex['starts'], n_cycles=len(ex['cycles']), cycle_lengths=sorted(set(c for c, _ in ex['cycles'])),
                 X=fmt(ex['per_gate'][0]), meanX=str(mean(ex['per_gate'][0])), ring1=fmt(ex['per_gate'][1]))
            print('ii', key, res['ii'][key]['meanX'], 'cyc', res['ii'][key]['cycle_lengths'], flush=True)

# ---------- (iii) chain: NOR k hears itself (d=1) and NOR k-1; NOR 0 hears only itself (NOT)
res['iii'] = {}
m_rec = [Fraction(1, 2)]
for n in range(1, 12):
    inp = [[(0, 1)]]
    for k in range(1, n):
        inp.append([(k, 1), (k - 1, 1)])
    if n > 12: break
    ex = exhaustive(inp)
    last = n - 1
    res['iii'][f'n{n}'] = dict(starts=ex['starts'], cycle_lengths=sorted(set(c for c, _ in ex['cycles'])),
        means=[str(mean(t)) for t in ex['per_gate']], tabs=[fmt(t) for t in ex['per_gate']])
    print('iii n', n, [str(mean(t)) for t in ex['per_gate']], flush=True)
rec = [Fraction(1, 2)]
for k in range(1, 12):
    rec.append((1 - rec[-1]) / (2 - rec[-1]))
res['iii_recursion_independent'] = [str(x) for x in rec]
res['iii_recursion_float'] = [float(x) for x in rec]

# ---------- (iv) growing graph from one NOR; layer k has 2^k gates
# layer0: 'not' = hears only itself (d=1); 'three' = hears itself one and two ticks back (BOT-183, runs 1,0,0)
# far delay fd: the far gate is heard fd ticks back
def layers_net(L, variant, far_kind, layer0, fd, seed=0):
    rng = random.Random(seed)
    idx = []; start = 0
    for k in range(L):
        idx.append(start); start += 2 ** k
    n = start
    inp = [None] * n
    inp[0] = [(0, 1)] if layer0 == 'not' else [(0, 1), (0, 2)]
    for k in range(1, L):
        Lp = 2 ** (k - 1)
        for j in range(2 ** k):
            g = idx[k] + j
            par = idx[k - 1] + j // 2
            if far_kind == 'antipode': far = idx[k - 1] + ((j // 2) + Lp // 2) % Lp if Lp > 1 else par
            elif far_kind == 'bitrev':
                b = k - 1
                jj = j // 2; fr = int(format(jj, f'0{b}b')[::-1], 2) if b > 0 else 0
                far = idx[k - 1] + fr
            else: far = idx[k - 1] + rng.randrange(Lp)
            if variant == 'A': inp[g] = [(par, 1), (far, fd)]
            elif variant == 'B': inp[g] = [(g, 1), (par, 1)]
            elif variant == 'D': inp[g] = [(g, 1), (par, 1), (far, fd)]
            elif variant == 'E': inp[g] = [(g, 1), (far, fd)]
    return inp, idx

def sim_cycle(inp, state, cap):
    # state: (n, D) array, column 0 latest
    n = len(inp); D = state.shape[1]
    maxk = max(len(g) for g in inp)
    A = np.zeros((n, maxk), dtype=np.int64); Dl = np.zeros((n, maxk), dtype=np.int64); M = np.zeros((n, maxk), dtype=bool)
    for g, gg in enumerate(inp):
        for q, (s, d) in enumerate(gg): A[g, q] = s; Dl[g, q] = d - 1; M[g, q] = True
    x = state.copy(); seen = {x.tobytes(): 0}; hist = [x[:, 0].copy()]; fullh = [x.copy()]
    for t in range(1, cap + 1):
        v = x[A, Dl] & M
        new = (1 - v.max(axis=1)).astype(np.uint8)
        x = np.concatenate([new[:, None], x[:, :-1]], axis=1) if D > 1 else new[:, None]
        key = x.tobytes()
        if key in seen:
            t0 = seen[key]; return np.array(hist[t0:]), t0, True
        seen[key] = t; hist.append(x[:, 0].copy())
    return np.array(hist[-2000:]), None, False

def indep_stat(inp, cyc, gates):
    # |P(a=1,b=1)-P(a)P(b)| of the gate's first two inputs one tick back (delays ignored: same-tick on the cycle)
    out = []
    for g in gates:
        if len(inp[g]) < 2: continue
        (s1, _), (s2, _) = inp[g][0], inp[g][1]
        a = cyc[:, s1]; b = cyc[:, s2]
        out.append(abs((a & b).mean() - a.mean() * b.mean()))
    return float(np.mean(out)) if out else None

res['iv'] = {}
NST = int(sys.argv[1]) if len(sys.argv) > 1 else 60
CAP = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
for layer0 in ('not', 'three'):
  for fd in (1, 2):
    for variant in ('A', 'B', 'D', 'E'):
      if variant == 'B' and fd == 2: continue
      for far_kind in ('antipode', 'random'):
        key = f'{variant}_{far_kind}_l0{layer0}_fd{fd}'
        res['iv'][key] = {}
        for L in (2, 3, 4):
            inp, idx = layers_net(L, variant, far_kind, layer0, fd, seed=1)
            D = max(d for g in inp for (_, d) in g)
            if len(inp) * D > 20: continue
            ex = exhaustive(inp)
            bylayer = []
            for k in range(L):
                tot = {}
                for g in range(idx[k], idx[k] + 2 ** k):
                    for sh, c in ex['per_gate'][g].items(): tot[sh] = tot.get(sh, 0) + c
                bylayer.append(dict(mean=str(mean(tot)), mean_f=float(mean(tot)), shares=fmt(tot)))
            res['iv'][key][f'exhaustive_L{L}'] = dict(starts=ex['starts'], cycle_lengths=sorted(set(c for c, _ in ex['cycles'])), layers=bylayer)
            print('iv exh', key, L, [round(b['mean_f'], 4) for b in bylayer], flush=True)
        L = 8
        inp, idx = layers_net(L, variant, far_kind, layer0, fd, seed=1)
        n = len(inp); D = max(d for g in inp for (_, d) in g); rng = np.random.default_rng(7)
        sums = np.zeros(L); found = 0; lens = []; ind = np.zeros(L); indc = np.zeros(L); lay_minmax = [[1, 0] for _ in range(L)]
        for s in range(NST):
            st = rng.integers(0, 2, size=(n, D)).astype(np.uint8)
            cyc, t0, ok = sim_cycle(inp, st, CAP)
            if not ok: continue
            found += 1; lens.append(len(cyc)); sh = cyc.mean(axis=0)
            for k in range(L):
                gs = list(range(idx[k], idx[k] + 2 ** k)); m_ = sh[gs].mean(); sums[k] += m_
                lay_minmax[k] = [min(lay_minmax[k][0], float(sh[gs].min())), max(lay_minmax[k][1], float(sh[gs].max()))]
                v = indep_stat(inp, cyc, gs)
                if v is not None: ind[k] += v; indc[k] += 1
        res['iv'][key]['sampled_L8'] = dict(starts=NST, cycles_found=found, cycle_lengths=sorted(set(lens))[:20],
            mean_share_by_layer=[float(sums[k] / found) if found else None for k in range(L)],
            gate_share_min_max_by_layer=lay_minmax,
            mean_abs_dependence_first_two_inputs=[float(ind[k] / indc[k]) if indc[k] else None for k in range(L)])
        print('iv samp', key, 'found', found, 'of', NST, [round(float(sums[k]) / max(found, 1), 4) for k in range(L)], flush=True)
json.dump(res, open(__import__('os').path.join(__import__('os').path.dirname(os.path.abspath(__file__)), 'results.json'), 'w'), indent=1, default=str)
