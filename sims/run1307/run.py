"""Run 1307: the tower's start, space grown and the whole (COS-016, 017, 018, 019, 023, 024, 025, BOT-181, BOT-182).
Own code; old code read first (notes/tower-code/runs 186, 197-199, 202, 343-345 read; 960 has no code).
Run:  .venv/bin/python sims/run1307/run.py   (writes results.json next to it)
"""
import json, math, sys, time, itertools, random
import numpy as np
from collections import Counter, defaultdict, deque
from scipy.spatial.distance import cdist
from scipy.stats import unitary_group

OUT = {}
T0 = time.time()

# ------------------------------------------------------------------ A. pair-event growth
def torus(L):
    adj = {}
    for x in range(L):
        for y in range(L):
            v = x * L + y
            adj[v] = {((x + 1) % L) * L + y, ((x - 1) % L) * L + y, x * L + (y + 1) % L, x * L + (y - 1) % L}
    return adj


def grow(L, theta, merge, seed, steps, wpn=1.0, split=True, cap=30000, p_stay=0.5):
    rng = random.Random(seed)
    adj = torus(L)
    nxt = L * L
    nW = int(wpn * L * L)
    pos = [rng.randrange(L * L) for _ in range(nW)]
    heat = [rng.random() < theta for _ in range(nW)]
    hist = []
    for t in range(steps):
        # moves (lazy walk on the current web)
        cross = Counter()
        for i in range(nW):
            if rng.random() > p_stay:
                v = pos[i]
                nb = tuple(adj[v])
                if nb:
                    u = nb[rng.randrange(len(nb))]
                    cross[(v, u) if v < u else (u, v)] += 1
                    pos[i] = u
        at = defaultdict(list)
        for i in range(nW):
            at[pos[i]].append(i)
        # split: two heat walkers on a node -> the node splits, one heat walker goes to the new node
        if split:
            for v, ws in list(at.items()):
                hs = [i for i in ws if heat[i]]
                if len(hs) >= 2 and v in adj:
                    w = nxt
                    nxt += 1
                    adj[w] = set()
                    for x in list(adj[v]):
                        if rng.random() < 0.5:
                            adj[v].discard(x)
                            adj[x].discard(v)
                            adj[w].add(x)
                            adj[x].add(w)
                    adj[v].add(w)
                    adj[w].add(v)
                    pos[hs[0]] = w
        # merge
        rep = {}

        def find(a):
            while a in rep:
                a = rep[a]
            return a

        def contract(v, u):
            # merge v into u (they are linked or not; the link, if any, goes)
            adj[u].discard(v)
            for x in adj[v]:
                if x != u:
                    adj[x].discard(v)
                    adj[x].add(u)
                    adj[u].add(x)
            del adj[v]
            rep[v] = u

        if merge == "node":  # two walkers on a node (any kind): merge the node with a random neighbour
            at2 = defaultdict(int)
            for i in range(nW):
                at2[pos[i]] += 1
            cands = [v for v, c in at2.items() if c >= 2]
            rng.shuffle(cands)
            for v in cands:
                v = find(v)
                if v in adj and adj[v]:
                    nb = tuple(adj[v])
                    contract(v, nb[rng.randrange(len(nb))])
        elif merge == "link":  # two walkers cross one link in the same step
            for (a, b), c in cross.items():
                if c >= 2:
                    a, b = find(a), find(b)
                    if a != b and a in adj and b in adj and b in adj[a]:
                        contract(a, b)
        if rep:
            for i in range(nW):
                pos[i] = find(pos[i])
        N = len(adj)
        if t % 50 == 0 or t == steps - 1:
            hist.append((t, N))
        if N > cap or N < 12:
            hist.append((t, N))
            break
    return adj, hist


def ball_exponent(adj, rng, nstart=30):
    nodes = list(adj)
    if len(nodes) < 40:
        return None, None
    sizes = defaultdict(list)
    R = 12
    for s in rng.sample(nodes, min(nstart, len(nodes))):
        dist = {s: 0}
        dq = deque([s])
        while dq:
            v = dq.popleft()
            if dist[v] >= R:
                continue
            for u in adj[v]:
                if u not in dist:
                    dist[u] = dist[v] + 1
                    dq.append(u)
        cnt = Counter(dist.values())
        c = 0
        for r in range(R + 1):
            c += cnt.get(r, 0)
            sizes[r].append(c)
    mean = [float(np.mean(sizes[r])) for r in range(R + 1)]
    N = len(nodes)
    rs = [r for r in range(1, R + 1) if mean[r] < N / 4 and mean[r] > mean[r - 1]]
    if len(rs) < 3:
        return None, mean
    sl = np.polyfit(np.log(rs), np.log([mean[r] for r in rs]), 1)[0]
    return float(sl), mean


def summarize(adj, hist, seed):
    deg = np.array([len(a) for a in adj.values()])
    rng = random.Random(seed + 999)
    e, mean = ball_exponent(adj, rng)
    # connected components
    seen = set()
    comps = 0
    for s in adj:
        if s in seen:
            continue
        comps += 1
        dq = deque([s])
        seen.add(s)
        while dq:
            v = dq.popleft()
            for u in adj[v]:
                if u not in seen:
                    seen.add(u)
                    dq.append(u)
    return dict(N=len(adj), last_t=hist[-1][0], deg_mean=float(deg.mean()), deg_std=float(deg.std()), deg_max=int(deg.max()),
                frac_deg_ge8=float((deg >= 8).mean()), frac_deg_le1=float((deg <= 1).mean()),
                ball_exp=e, comps=comps, traj=[n for _, n in hist][::4])


print("== A. pair-event growth (own code, rule from the run 960 prompt)")
A = {}
# reference: the start torus
a0 = torus(24)
e0, _ = ball_exponent(a0, random.Random(1))
A["start_torus_24"] = dict(N=576, ball_exp=e0, deg=4)
print(" start torus 24x24: ball exponent", round(e0, 2))
for merge in ["node", "link"]:
    for theta in [0.5, 0.25]:
        rows = []
        for seed in range(1, 6):
            adj, hist = grow(24, theta, merge, seed, 1200)
            s = summarize(adj, hist, seed)
            rows.append(s)
        key = f"merge={merge},theta={theta}"
        A[key] = rows
        Ns = [r["N"] for r in rows]
        es = [None if r["ball_exp"] is None else round(r["ball_exp"], 2) for r in rows]
        print(f" {key}: N end {Ns}  stopped at step {[r['last_t'] for r in rows]}  ball exp {es}  deg max {[r['deg_max'] for r in rows]}  mean deg {[round(r['deg_mean'], 2) for r in rows]}  comps {[r['comps'] for r in rows]}")
print(f" ({time.time()-T0:.0f}s)")
# controls: one rule alone
ctrl = {}
for name, kw in [("split only", dict(merge=None)), ("merge node only", dict(merge="node", split=False)), ("merge link only", dict(merge="link", split=False))]:
    rows = []
    for seed in range(1, 4):
        adj, hist = grow(24, 0.5, kw.get("merge"), seed, 600, split=kw.get("split", True), cap=20000)
        rows.append(summarize(adj, hist, seed))
    ctrl[name] = rows
    print(f" control {name}: N end {[r['N'] for r in rows]} stopped {[r['last_t'] for r in rows]} ball exp {[None if r['ball_exp'] is None else round(r['ball_exp'],2) for r in rows]}")
A["controls"] = ctrl
OUT["A_web"] = A


print("== A3. one more setting each: walker density for the node-merge reading; theta and run length for the link-merge reading")
A3 = {}
for wpn in (0.1, 0.25, 0.5):
    rows = []
    for seed in range(1, 4):
        adj, hist = grow(24, 0.5, "node", seed, 1500, wpn=wpn)
        rows.append(summarize(adj, hist, seed))
    A3[f"node,wpn={wpn}"] = rows
    print(f" merge=node, walkers per node {wpn}: N end {[r['N'] for r in rows]} stopped {[r['last_t'] for r in rows]} ball exp {[None if r['ball_exp'] is None else round(r['ball_exp'],2) for r in rows]} deg max {[r['deg_max'] for r in rows]}")
for theta in (0.25, 0.3, 0.35, 0.5):
    rows = []
    for seed in range(1, 4):
        adj, hist = grow(24, theta, "link", seed, 4000)
        rows.append(summarize(adj, hist, seed))
    A3[f"link,theta={theta},4000"] = rows
    print(f" merge=link, theta {theta}, 4000 steps: N end {[r['N'] for r in rows]} stopped {[r['last_t'] for r in rows]} ball exp {[None if r['ball_exp'] is None else round(r['ball_exp'],2) for r in rows]} deg max {[r['deg_max'] for r in rows]} N every 800 steps (seed 1): {rows[0]['traj'][::4]}")
OUT["A3"] = A3


print("== A4. does the settled node count follow the number of walkers (put in at the start) rather than the region? link merge, theta 0.3, walkers 1 per start node")
A4 = {}
for L in (12, 24, 36):
    rows = []
    for seed in (1, 2, 3):
        adj, hist = grow(L, 0.3, "link", seed, 3000)
        rr = summarize(adj, hist, seed)
        rr["walkers"] = L * L
        rows.append(rr)
    A4[f"L={L}"] = rows
    print(f" L {L} (walkers {L*L}): N end {[r['N'] for r in rows]}  N per walker {[round(r['N']/(L*L),3) for r in rows]}  ball exp {[None if r['ball_exp'] is None else round(r['ball_exp'],2) for r in rows]}")
OUT["A4"] = A4


print("== F. COS-024: a bubble (the past cone of one late gate) in a grown layered gate graph; and how evenly the first NOR's descendants reach a layer")
def grow_layers(T, k, pairing, seed):
    rng = random.Random(seed)
    srcs = [None]; layer_of = [0]
    wires = [(0, 1)] * k
    widths = [1]
    for t in range(1, T + 1):
        pool = wires[:]
        if pairing == "far":
            rng.shuffle(pool)
        new = []
        for i in range(0, len(pool) - 1, 2):
            a, b = pool[i], pool[i + 1]
            g = len(srcs)
            srcs.append((a[0], b[0])); layer_of.append(t)
            new += [(g, a[1] + b[1])] * k
        if len(pool) % 2:
            new.append(pool[-1])
        wires = new
        widths.append(sum(1 for l in layer_of if l == t) if t < 6 else None)
    return srcs, layer_of, wires

def cone(srcs, g):
    seen = {g}; st = [g]
    while st:
        v = st.pop()
        if srcs[v] is not None:
            for u in srcs[v]:
                if u not in seen:
                    seen.add(u); st.append(u)
    return seen

F = {}
for k, T in [(3, 20), (4, 13)]:
    for pairing in ["far", "local"]:
        srcs, layer_of, wires = grow_layers(T, k, pairing, 1)
        lay = np.array(layer_of)
        sizes = np.bincount(lay)
        rng = random.Random(5)
        lastg = [g for g in range(len(srcs)) if layer_of[g] == T]
        fr = defaultdict(list)
        for g in rng.sample(lastg, min(8, len(lastg))):
            cs = cone(srcs, g)
            cl = np.bincount(lay[list(cs)], minlength=T + 1)
            for j in (1, 2, 4, 8, 12, T):
                if T - j >= 0 and j <= T:
                    fr[j].append(cl[T - j] / sizes[T - j])
        pc = np.array([w[1] for w in wires], float)
        row = dict(k=k, T=T, pairing=pairing, gates=len(srcs), layer_sizes_tail=[int(x) for x in sizes[-4:]],
                   cone_fraction_of_layer_T_minus_j={j: float(np.mean(v)) for j, v in fr.items()},
                   path_count_cv_last_wires=float(pc.std() / pc.mean()), path_count_max_over_min=float(pc.max() / pc.min()))
        F[f"k={k},{pairing}"] = row
        print(f" k={k} out, {pairing} pairing, {T} layers, {len(srcs)} gates, last layer sizes {row['layer_sizes_tail']}: share of the layer j back inside one late gate's past cone: {({j: round(v,3) for j, v in row['cone_fraction_of_layer_T_minus_j'].items()})}; paths from the first NOR to the last wires: spread (std/mean) {row['path_count_cv_last_wires']:.2f}, max/min {row['path_count_max_over_min']:.1f}")
OUT["F_bubble"] = F

print("== A2. the older per-cell recursion e' = (1 - beta P) e + H/3, walkers independent Poisson per cell each step (stationary lazy walk, idealised)")
A2 = []
for lam, theta, beta in [(1.5, 0.5, 0.02), (3.0, 0.5, 0.01), (1.5, 0.25, 0.02), (1.5, 0.5, 0.04)]:
    res = []
    viol = 0
    for seed in (1, 2, 3):
        rng = np.random.default_rng(seed)
        cells = 4000
        e = np.zeros(cells)
        tail = []
        for t in range(600):
            n = rng.poisson(lam, cells)
            h = rng.binomial(n, theta)
            P = n * (n - 1) / 2
            H = h * (h - 1) / 2
            viol += int((beta * P > 1).sum())
            e = np.maximum((1 - beta * P) * e + H / 3, 0)
            if t >= 300:
                tail.append(e.mean())
        res.append(float(np.mean(tail)))
    pred = theta ** 2 / (3 * beta)
    A2.append(dict(lam=lam, theta=theta, beta=beta, e_mean_by_seed=res, predicted=pred, clipped_cells=viol))
    print(f" lam {lam} theta {theta} beta {beta}: e* by seed {[round(x,3) for x in res]}  theta^2/(3 beta) = {pred:.3f}  (cells with beta P > 1: {viol})")
OUT["A2_recursion"] = A2

# ------------------------------------------------------------------ B. COS-019
print("== B. COS-019: runs 343 to 345")
import sympy as sp
G, c, H0 = sp.symbols("G c H0", positive=True)
R = c / H0
rho_c = 3 * H0 ** 2 / (8 * sp.pi * G)
M = sp.Rational(4, 3) * sp.pi * R ** 3 * rho_c
rs = 2 * G * M / c ** 2
ratio = sp.simplify(rs / R)
print(" r_s / R at critical density (symbolic, G c H0 free):", ratio)
B = {"rs_over_R_symbolic": str(ratio)}


def ball(N, seed):
    rng = np.random.default_rng(seed)
    u = rng.random(N) ** (1 / 3)
    d = rng.normal(size=(N, 3))
    d /= np.linalg.norm(d, axis=1)[:, None]
    return rng, u[:, None] * d


Bruns = []
for seed in (5, 6, 7):
    rng, X = ball(2500, seed)
    N = 2500
    D = cdist(X, X)
    np.fill_diagonal(D, np.inf)
    phi = -(1 / np.maximum(D, 1e-3)).sum(1) / N  # G=M=R=1, m=1/N
    r = np.linalg.norm(X, axis=1)
    for Om in (0.5, 1.0, 2.0):
        Hh = math.sqrt(2 * Om)  # H^2 R^2 = 2 G M Omega / R
        K = 0.5 * (1 / N) * (Hh * r) ** 2
        W = 0.5 * (1 / N) * phi
        tot = K + W
        row = dict(seed=seed, Omega=Om, K=float(K.sum()), W=float(W.sum()), KW=float(tot.sum()))
        # partitions
        shells = [float(tot[(r >= lo) & (r < hi)].sum()) for lo, hi in [(0, .5), (.5, .8), (.8, 1.01)]]
        oc = (X[:, 0] > 0) * 1 + (X[:, 1] > 0) * 2 + (X[:, 2] > 0) * 4
        octs = [float(tot[oc == k].sum()) for k in range(8)]
        seeds = X[rng.choice(N, 20, replace=False)]
        lab = np.argmin(cdist(X, seeds), axis=1)
        cells = [float(tot[lab == k].sum()) for k in range(20)]
        row.update(shell_sum_minus_whole=sum(shells) - row["KW"], octant_sum_minus_whole=sum(octs) - row["KW"],
                   cell_sum_minus_whole=sum(cells) - row["KW"], cell_min=min(cells), cell_max=max(cells), shell_parts=shells)
        order = np.argsort(r)
        Menc = np.cumsum(np.full(N, 1 / N))
        e_own = 0.5 * (Hh * r[order]) ** 2 - Menc / np.maximum(r[order], 1e-9)
        row["own_energy_mean"] = float(e_own.mean())
        Bruns.append(row)
        print(f" seed {seed} Omega {Om}: K {row['K']:+.4f} W {row['W']:+.4f} K+W {row['KW']:+.4f} | partition sum - whole: shells {row['shell_sum_minus_whole']:+.1e} octants {row['octant_sum_minus_whole']:+.1e} cells {row['cell_sum_minus_whole']:+.1e} | 20 cells range {row['cell_min']:+.3f}..{row['cell_max']:+.3f} | own-energy mean {row['own_energy_mean']:+.3f}")
B["runs_344"] = Bruns
# run 345: mean alpha with the potential at the particle
r345 = []
rng, X = ball(2500, 5)
D = cdist(X, X)
np.fill_diagonal(D, np.inf)
s = (1 / np.maximum(D, 1e-3)).sum(1) / 2500
for Om in [0.5, 1.0, 2.0, 3.33]:
    U = (Om / 2) * s
    a = 1 - U / 2
    r345.append(dict(Omega=Om, meanU=float(U.mean()), mean_alpha=float(a.mean()), alpha_min=float(a.min()), alpha_max=float(a.max())))
    print(f" run 345 redone: Omega {Om}: mean U {U.mean():.3f}  mean alpha {a.mean():.3f}  range {a.min():.2f}..{a.max():.2f}")
B["run_345"] = r345
# exhaustive: all set partitions of 8 labelled places, integer values
def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p

rngi = random.Random(11)
vals = [rngi.randint(-9, 9) for _ in range(8)]
cnt_p = 0
bad = 0
for p in set_partitions(list(range(8))):
    cnt_p += 1
    if sum(sum(vals[i] for i in blk) for blk in p) != sum(vals):
        bad += 1
print(f" exhaustive: {cnt_p} set partitions of 8 places (Bell 8 = 4140), integer deviations {vals}: partitions whose parts do not sum to the whole: {bad}")
B["exhaustive_partitions"] = dict(partitions=cnt_p, failures=bad)
OUT["B_budget"] = B

# ------------------------------------------------------------------ C. COS-016
print("== C. COS-016")
C = {}
rows = []
for a, b in itertools.product([0, 1], repeat=2):
    out = int(not (a or b))
    rows.append(dict(inputs=(a, b), nor=out, ones_minus_zeros_in=(a + b) - (2 - a - b), ones_minus_zeros_out=out - (1 - out),
                     record_ones_minus_zeros=(a + b + out) - (3 - a - b - out)))
for r_ in rows:
    print(" ", r_)
C["table"] = rows
C["nor_of_no_inputs"] = int(not any([]))
print(" NOR of an empty list of inputs:", C["nor_of_no_inputs"])
# layers from the one NOR with plain NORs and copies (BOT-122): every later gate reads two equal wires
layer = [1]
seq = [1]
for _ in range(6):
    layer = [int(not (v or v)) for v in layer]
    seq.append(layer[0])
print(" plain NOR layers from the first NOR's 1, every later gate reads copies of one wire:", seq)
C["layer_values"] = seq
OUT["C_first_nor"] = C

# ------------------------------------------------------------------ D. heat death
print("== D. COS-025")
D_ = {}
n = 12


def apply2(psi, U, i):
    p = np.moveaxis(psi.reshape([2] * n), [i, i + 1], [0, 1]); sh = p.shape
    p = (U @ p.reshape(4, -1)).reshape(sh)
    return np.moveaxis(p, [0, 1], [i, i + 1]).reshape(-1)


def site_rho(psi, i):
    M_ = np.moveaxis(psi.reshape([2] * n), i, 0).reshape(2, -1)
    return M_ @ M_.conj().T


def stats(psi):
    z = [np.real(site_rho(psi, i)[0, 0] - site_rho(psi, i)[1, 1]) for i in range(n)]
    return np.mean(z[:n // 2]) - np.mean(z[n // 2:])


qrows = []
for seed in (21, 22, 23):
    rng = np.random.default_rng(seed)
    psi0 = np.zeros(2 ** n, complex)
    psi0[int('0' * 6 + '1' * 6, 2)] = 1
    psi = psi0.copy(); gates = []; g = {}
    for layer in range(41):
        if layer in (0, 10, 40):
            g[layer] = float(stats(psi))
        for i in range(layer % 2, n - 1, 2):
            U = unitary_group.rvs(4, random_state=rng); gates.append((U, i)); psi = apply2(psi, U, i)
    back = psi.copy()
    for U, i in reversed(gates):
        back = apply2(back, U.conj().T, i)
    fid = float(abs(np.vdot(psi0, back)) ** 2)
    qrows.append(dict(seed=seed, gradient=g, backward_fidelity=fid))
    print(f" quantum (amplitudes put in) seed {seed}: readable L-R difference at layers 0, 10, 40: {g[0]:+.3f} {g[10]:+.3f} {g[40]:+.3f}; backward fidelity {fid:.10f}")
D_["quantum"] = qrows
# whole-bit version
perms = list(itertools.permutations(range(4)))
nets = 400
G_final = {0: [], 2: [], 5: [], 10: [], 20: [], 40: []}
ones_by_site = {t: np.zeros(n) for t in G_final}
rev_ok = 0
for s in range(nets):
    rng = random.Random(1000 + s)
    bits = [0] * 6 + [1] * 6
    gates = []
    for layer in range(41):
        if layer in G_final:
            z = [1 - 2 * b for b in bits]
            G_final[layer].append(np.mean(z[:6]) - np.mean(z[6:]))
            ones_by_site[layer] += np.array(bits)
        for i in range(layer % 2, n - 1, 2):
            p = rng.choice(perms)
            gates.append((p, i))
            idx = bits[i] * 2 + bits[i + 1]
            o = p[idx]
            bits[i], bits[i + 1] = o >> 1, o & 1
    for p, i in reversed(gates):
        inv = [p.index(k) for k in range(4)]
        o = inv[bits[i] * 2 + bits[i + 1]]
        bits[i], bits[i + 1] = o >> 1, o & 1
    rev_ok += int(bits == [0] * 6 + [1] * 6)
wb = {}
for t, v in G_final.items():
    v = np.array(v)
    pbar = ones_by_site[t] / nets
    Hs = float(np.mean([-(p * math.log2(p) + (1 - p) * math.log2(1 - p)) if 0 < p < 1 else 0 for p in pbar]))
    wb[t] = dict(mean_over_nets=float(v.mean()), rms_over_nets=float(np.sqrt((v ** 2).mean())), frac_below_0p1=float((abs(v) < 0.1).mean()),
                 site_entropy_over_wirings=Hs)
    print(f" whole bits, {nets} random reversible wirings, layer {t}: mean gradient {v.mean():+.3f}, rms {np.sqrt((v**2).mean()):.3f}, share of single nets with |gradient|<0.1 {(abs(v)<0.1).mean():.2f}, entropy of one site across wirings {Hs:.3f} bits")
print(f" run backwards: {rev_ok} of {nets} nets return exactly to the start")
D_["whole_bits"] = wb
D_["whole_bits_backward_exact"] = rev_ok
OUT["D_heat_death"] = D_

# ------------------------------------------------------------------ E. BOT-181 and BOT-182
print("== E. BOT-181 numbers (cited from COS-021/022) and BOT-182")
Hq = -(0.25 * math.log2(0.25) + 0.75 * math.log2(0.75))
h = 2 - Hq
r_ = Hq
E = dict(kept_r=r_, heat_h=h, h_closed=0.75 * math.log2(3), e_folds_with_clock=math.log(2 / h), clock=r_ / h, heat_share=h / 2, doubling_ln2=math.log(2))
print(" r =", round(r_, 4), " h =", round(h, 4), " ln(2/h) =", round(E["e_folds_with_clock"], 4), " clock r/h =", round(E["clock"], 4), " heat share h/2 =", round(E["heat_share"], 4))
# the day as a flush: width after d days for a loop whose gates have two in and k out
tab = {}
for k in (2, 3, 4):
    w = [2.0]
    for d in range(8):
        w.append(k * w[-1] / 2)
    tab[k] = w
    print(f" wires entering day d for two in, {k} out, from 2 wires (COS-039 with no fed ticks): {[round(x,2) for x in w]}")
E["width_per_day"] = tab
# unrolled fixed-width loop: gates fired after d days of a box with g gates (run 895's box is 9 wires, one fixed matrix)
E["unrolled_fixed_box_gates_after_d_days"] = {d: 'g*d' for d in (1, 2, 3, 10)}
OUT["E"] = E

OUT["seconds"] = time.time() - T0
json.dump(OUT, open("<local-path>", "w"), indent=1, default=lambda o: None if o is None else str(o))
print(f"done in {time.time()-T0:.0f}s")
