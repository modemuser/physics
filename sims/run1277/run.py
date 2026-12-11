"""Run 1277: an observer's bubble (past cone) and forward cone in gate graphs grown from one NOR.
Exact integer counts. numpy only. Seeded observers (fixed seed) are the experimenter's choice."""
import json, time, random, sys
import numpy as np
T0 = time.time()
random.seed(1277)

# ---------------- interval sets on a ring [0,N) (W-a)
def ring(lo, hi, N):
    """interval [lo,hi] of integers (maybe outside [0,N)) as ring pieces within [0,N-1]"""
    if hi < lo: return []
    if hi - lo + 1 >= N: return [(0, N - 1)]
    a = lo % N; b = a + (hi - lo)
    if b < N: return [(a, b)]
    return [(a, N - 1), (0, b - N)]
def merge(iv):
    iv = sorted(iv); out = []
    for lo, hi in iv:
        if out and lo <= out[-1][1] + 1: out[-1] = (out[-1][0], max(out[-1][1], hi))
        else: out.append((lo, hi))
    return out
def size(iv): return sum(hi - lo + 1 for lo, hi in iv)
def N(t): return 1 << t

def back_first(S, t1, kind):
    """parents in layer t1-1 (first input) of gate set S in layer t1"""
    Nn = N(t1 - 1); out = []
    for lo, hi in S:
        out += ring(lo >> 1, hi >> 1, Nn)
    return merge(out)
def back_second(S, t1, kind):
    """(layer, set) of second-input gates"""
    if kind == "a1":
        Nn = N(t1 - 1); out = []
        for lo, hi in S: out += ring((lo >> 1) + 1, (hi >> 1) + 1, Nn)
        return t1 - 1, merge(out)
    if kind == "a2":
        Nn = N(t1 - 1); out = []
        for lo, hi in S:
            pe0, pe1 = -((-lo) // 2), hi // 2                  # even j = 2p, second = p-1
            if pe0 <= pe1: out += ring(pe0 - 1, pe1 - 1, Nn)
            po0, po1 = -((-(lo - 1)) // 2), (hi - 1) // 2      # odd j = 2p+1, second = p+1
            if po0 <= po1: out += ring(po0 + 1, po1 + 1, Nn)
        return t1 - 1, merge(out)
    if kind == "a3":
        if t1 == 1: return 0, [(0, 0)]
        Nn = N(t1 - 2); out = []
        for lo, hi in S: out += ring((lo >> 2) + 1, (hi >> 2) + 1, Nn)
        return t1 - 2, merge(out)
    if kind == "a4":
        Nn = N(t1 - 1); out = []
        for lo, hi in S: out += ring((lo >> 1) + Nn // 2, (hi >> 1) + Nn // 2, Nn)
        return t1 - 1, merge(out)

def bubble_a(kind, T, j):
    if kind == 'a4': return bubble_a4(T, j)
    C = {T: [(j, j)]}
    for s in range(T, 0, -1):
        S = C.get(s, [])
        if not S: continue
        C[s - 1] = merge(C.get(s - 1, []) + back_first(S, s, kind))
        ls, SS = back_second(S, s, kind)
        C[ls] = merge(C.get(ls, []) + SS)
    return [size(C.get(s, [])) for s in range(T + 1)]

def fwd_a(kind, s0, j, L):
    if kind == 'a4': return fwd_a4(s0, j, L)
    F = {s0: [(j, j)]}
    for t in range(s0, L):
        t1 = t + 1; Nn = N(t1); out = []
        for lo, hi in F.get(t, []):
            out += ring(2 * lo, 2 * hi + 1, Nn)
        # second inputs
        if kind == "a1":
            for lo, hi in F.get(t, []): out += ring(2 * (lo - 1), 2 * (hi - 1) + 1, Nn)
        elif kind == "a2":
            for lo, hi in F.get(t, []): out += ring(2 * lo - 1, 2 * hi + 2, Nn)   # hull; interior covered by first
        elif kind == "a3":
            if t >= 1:
                for lo, hi in F.get(t - 1, []): out += ring(4 * (lo - 1), 4 * (hi - 1) + 3, Nn)
        elif kind == "a4":
            for lo, hi in F.get(t, []): out += ring(2 * (lo - N(t) // 2), 2 * (hi - N(t) // 2) + 1, Nn)
        F[t1] = merge(out)
    return [size(F.get(t, [])) for t in range(L + 1)]

# ---------------- explicit graph (checks, and W-b)
def explicit_a(kind, T):
    """list per layer of (first list, second list) as (layer, idx) arrays"""
    G = []
    for t in range(1, T + 1):
        j = np.arange(N(t)); Nn = N(t - 1)
        if True:
            p = j >> 1; f = p
            if kind == "a4": sl, s = t - 1, (3 * p + 1) % Nn
            elif kind == "a1": sl, s = t - 1, (p + 1) % Nn
            elif kind == "a2": sl, s = t - 1, np.where(j % 2 == 0, p - 1, p + 1) % Nn
            elif kind == "a3":
                if t == 1: sl, s = 0, np.zeros_like(j)
                else: sl, s = t - 2, ((j >> 2) + 1) % N(t - 2)
        G.append((f, sl, s))
    return G
def brute_a(kind, T, j):
    G = explicit_a(kind, T)
    C = {T: {j}}
    for s in range(T, 0, -1):
        f, sl, sec = G[s - 1]
        for g in C.get(s, set()):
            C.setdefault(s - 1, set()).add(int(f[g]))
            C.setdefault(sl, set()).add(int(sec[g]))
    return [len(C.get(s, ())) for s in range(T + 1)]
def brute_fwd(kind, s0, j, L):
    G = explicit_a(kind, L)
    F = {s0: {j}}
    for t in range(s0 + 1, L + 1):
        f, sl, sec = G[t - 1]
        sel = np.isin(f, list(F.get(t - 1, ())))
        if F.get(sl): sel = sel | np.isin(sec, list(F[sl]))
        F[t] = set(np.nonzero(sel)[0].tolist())
    return [len(F.get(t, ())) for t in range(L + 1)]

def bubble_a4(T, j):
    S = np.array([j], dtype=np.int64); out = [0] * (T + 1); out[T] = 1
    for t in range(T, 0, -1):
        p = S >> 1; Nn = N(t - 1)
        S = np.unique(np.concatenate([p, (3 * p + 1) % Nn])); out[t - 1] = int(S.size)
    return out
def fwd_a4(s0, j, L):
    out = [0] * (L + 1); out[s0] = 1
    F = np.zeros(1, bool); F[:] = False; F = np.zeros(N(s0), bool); F[j] = True
    for t in range(s0 + 1, L + 1):
        jj = np.arange(N(t)); p = jj >> 1; Nn = N(t - 1)
        F = F[p] | F[(3 * p + 1) % Nn]; out[t] = int(F.sum())
    return out

# ---------------- W-b
def pair_idx(W, rule, fresh):
    G = (W + 1) // 2 if fresh else W // 2
    a = np.arange(G)
    if rule == "consecutive": a = 2 * np.arange(G); b = a + 1
    elif rule == "halves": b = a + G
    else: b = W - 1 - a
    if fresh:   # a missing partner, or a wire paired with itself, is paired with the fresh tick (index W)
        b = np.where((b >= W) | (b == a), W, b)
        left = np.zeros(0, int)
    elif rule == "fold": left = np.arange(G, W - G)
    else: left = np.arange(2 * G, W)
    return a, b, left
def build_b(rule, fresh, T):
    src = np.array([-1, -1], dtype=np.int64)       # producers of the wires, -1 = start tick
    layers = []; off = 0; gid_off = []
    for n in range(T + 1):
        W = src.size
        a, b, left = pair_idx(W, rule, fresh)
        ext = np.concatenate([src, [-1]])
        ia, ib = ext[a], ext[b]
        G = ia.size
        gid_off.append(off)
        layers.append((ia, ib))
        newg = np.arange(off, off + G, dtype=np.int64)
        src = np.concatenate([np.repeat(newg, 3), src[left]]) if left.size else np.repeat(newg, 3)
        off += G
    return layers, gid_off, off
def layer_of(gid_off, T):
    return np.array(gid_off + [None])
def bubble_b(B, T, j):
    layers, off, tot = B
    mask = np.zeros(tot + 1, bool)
    mask[off[T] + j] = True
    for s in range(T, -1, -1):
        ia, ib = layers[s]
        sel = np.nonzero(mask[off[s]:off[s] + ia.size])[0]
        if sel.size:
            mask[ia[sel]] = True; mask[ib[sel]] = True   # -1 hits the spare last slot
    mask[-1] = False
    return [int(mask[off[s]:off[s] + layers[s][0].size].sum()) for s in range(T + 1)]
def fwd_b(B, s0, j, L):
    layers, off, tot = B
    mask = np.zeros(tot + 1, bool); mask[off[s0] + j] = True
    for t in range(s0 + 1, L + 1):
        ia, ib = layers[t]
        mask[off[t]:off[t] + ia.size] = mask[ia] | mask[ib]
        mask[-1] = False
    return [int(mask[off[s]:off[s] + layers[s][0].size].sum()) for s in range(L + 1)]
def gcounts(B, T):
    return [l[0].size for l in B[0][:T + 1]]

# ======================================================= checks
R = {}
chk = {}
for kind in ("a1", "a2", "a3", "a4"):
    bad = 0; n = 0
    for T in range(1, 11):
        for j in range(N(T)):
            n += 1
            if bubble_a(kind, T, j) != brute_a(kind, T, j): bad += 1
    fb = 0; fn = 0
    for L in (6, 9):
        for s0 in range(0, L):
            for j in range(N(s0)):
                fn += 1
                if fwd_a(kind, s0, j, L) != brute_fwd(kind, s0, j, L): fb += 1
    chk[kind] = dict(back_cases=n, back_mismatch=bad, fwd_cases=fn, fwd_mismatch=fb)
R["check_intervals_vs_bruteforce"] = chk
print("checks", chk, flush=True)

# ======================================================= W-a counts
def summ(cone, whole):
    T = len(cone) - 1
    sh = [cone[s] / whole[s] for s in range(T + 1)]
    mx = max(cone); widest = [s for s in range(T + 1) if cone[s] == mx]
    return dict(per_layer=cone, total=sum(cone), whole_total=sum(whole), max_width=mx, widest_layers=widest,
                whole_layers=[s for s in range(T + 1) if cone[s] == whole[s]],
                shares_first=[f"{cone[s]}/{whole[s]}" for s in range(min(T + 1, 12))])
WA = {}
Tlist_a = [8, 12, 16, 20, 24, 30, 40, 50, 60]
for kind in ("a1", "a2", "a3", "a4"):
    top = 36 if kind == "a4" else 60   # a4's cone is about 2^(T/2) intervals: capped at T=28 by time and memory
    d = {}
    for T in [t for t in Tlist_a if t <= top] + ([top] if kind == "a4" and top not in Tlist_a else []):
        whole = [N(s) for s in range(T + 1)]
        obs = {"first": 0, "middle": N(T) // 2, "last": N(T) - 1, "odd_mid": N(T) // 2 + 1}
        for r in range(4): obs[f"rand{r}"] = random.randrange(N(T))
        d[T] = {k: summ(bubble_a(kind, T, j), whole) for k, j in obs.items()}
    # totals vs T for the observer 'first','middle','last'
    tot = {}
    for k in ("first", "middle", "last"):
        row = []
        for T in range(1, top + 1):
            j = {"first": 0, "middle": N(T) // 2, "last": N(T) - 1}[k]
            row.append(sum(bubble_a(kind, T, j)))
        tot[k] = row
    if kind == "a4":
        rr = random.Random(99)
        tot["random_one_per_T"] = [sum(bubble_a(kind, T, rr.randrange(N(T)))) for T in range(1, top + 1)]
        med = {}
        for T in (16, 24, 30, 36):
            rows = [bubble_a(kind, T, rr.randrange(N(T))) for _ in range(25)]
            tt = sorted(sum(r) for r in rows); mw = sorted(max(r) for r in rows)
            med[T] = dict(total_min=tt[0], total_median=tt[12], total_max=tt[-1], maxwidth_median=mw[12],
                          widest_layers=[r.index(max(r)) for r in rows])
        tot["random25_summary"] = med
    # all observers: min / max total and max width, T <= 12
    allobs = {}
    for T in range(1, 13):
        ts = [sum(bubble_a(kind, T, j)) for j in range(N(T))]
        mw = [max(bubble_a(kind, T, j)) for j in range(N(T))]
        allobs[T] = dict(total_min=min(ts), total_max=max(ts), maxwidth_min=min(mw), maxwidth_max=max(mw))
    # forward cones
    fw = {}
    for L in ((16, 22) if kind == 'a4' else (20, 40, 60)):
        fw[L] = {f"from_layer_{s0}": fwd_a(kind, s0, 0, L) if s0 else fwd_a(kind, 0, 0, L) for s0 in (0, 5, 10)}
        fw[L]["from_layer_10_mid"] = fwd_a(kind, 10, N(10) // 2 + 1, L)
    WA[kind] = dict(by_T=d, totals_by_T=tot, all_observers=allobs, forward=fw)
    print(kind, "done", round(time.time() - T0, 1), flush=True)
R["W_a"] = WA

# ======================================================= W-b
WB = {}
TB = int(sys.argv[1]) if len(sys.argv) > 1 else 30
for fresh in (False, True):
    for rule in ("consecutive", "halves", "fold"):
        B = build_b(rule, fresh, TB)
        gc = gcounts(B, TB)
        e = dict(gate_counts=gc[:14], layer_count_T=TB, whole_to_T=sum(gc))
        by = {}
        for T in sorted(set([6, 10, 14, 18, 22, 26, TB])):
            if T > TB: continue
            G = gc[T]
            obs = {"first": 0, "middle": G // 2, "last": G - 1}
            for r in range(4): obs[f"rand{r}"] = random.randrange(G)
            by[T] = {k: summ(bubble_b(B, T, j), gc[:T + 1]) for k, j in obs.items()}
        # totals vs T (observers first, middle, last)
        tot = {}
        for k in ("first", "middle", "last"):
            row = []
            for T in range(0, TB + 1):
                G = gc[T]; j = {"first": 0, "middle": G // 2, "last": G - 1}[k]
                row.append(sum(bubble_b(B, T, j)))
            tot[k] = row
        # all observers for small T
        allobs = {}
        for T in range(0, 17):
            G = gc[T]
            ts = [sum(bubble_b(B, T, j)) for j in range(G)]
            allobs[T] = dict(total_min=min(ts), total_max=max(ts), n_obs=G)
        fw = {f"from_layer_{s0}": fwd_b(B, s0, 0, TB) for s0 in (0, 4, 8)}
        fw["from_layer_8_last"] = fwd_b(B, 8, gc[8] - 1, TB)
        WB[f"{'b2fresh' if fresh else 'b1carry'}_{rule}"] = dict(info=e, by_T=by, totals_by_T=tot, all_observers=allobs, forward=fw)
        print("b", fresh, rule, "done", round(time.time() - T0, 1), flush=True)
        del B
R["W_b"] = WB
R["seconds"] = round(time.time() - T0, 1)
json.dump(R, open(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "results.json"), "w"))
