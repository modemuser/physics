"""Run 1278: the bubble from the first layers. Exact integer counts, numpy only.
Graph constructions for H,F,C and N2 are run 1277's; D1, D2 are new (stated in lab_notes.md)."""
import json, os, random, sys, time
import numpy as np
T0 = time.time()
rng = random.Random(1278)
HERE = os.path.dirname(os.path.abspath(__file__))
TB = int(sys.argv[1]) if len(sys.argv) > 1 else 32      # H,F,C top layer
TD = int(sys.argv[2]) if len(sys.argv) > 2 else 24      # doubling: paths / forward counts
TDB = 40                                                 # doubling: backward bubble top
def N(t): return 1 << t

# ------------------------------------------------ run 1257 / 1277 layered graph with carry (b1)
def pair_idx(W, rule):
    G = W // 2; a = np.arange(G)
    if rule == "consecutive": a = 2 * np.arange(G); b = a + 1
    elif rule == "halves": b = a + G
    else: b = W - 1 - a
    left = np.arange(G, W - G) if rule == "fold" else np.arange(2 * G, W)
    return a, b, left
def build_b(rule, T):
    src = np.array([-1, -1], dtype=np.int64); layers = []; off = []; o = 0
    for n in range(T + 1):
        a, b, left = pair_idx(src.size, rule)
        ia, ib = src[a], src[b]; G = ia.size
        off.append(o); layers.append((ia.copy(), ib.copy()))
        newg = np.arange(o, o + G, dtype=np.int64)
        src = np.concatenate([np.repeat(newg, 3), src[left]]) if left.size else np.repeat(newg, 3)
        o += G
    return layers, np.array(off), o
def bubble_b(B, T, j):
    layers, off, tot = B
    pend = {T: [np.array([off[T] + j])]}; out = [0] * (T + 1)
    for s in range(T, -1, -1):
        if s not in pend: continue
        ids = np.unique(np.concatenate(pend[s])); out[s] = int(ids.size)
        if s == 0: break
        ia, ib = layers[s]; loc = ids - off[s]
        inp = np.concatenate([ia[loc], ib[loc]]); inp = np.unique(inp[inp >= 0])
        if inp.size:
            ly = np.searchsorted(off, inp, side='right') - 1
            for L in np.unique(ly): pend.setdefault(int(L), []).append(inp[ly == L])
    return out
def bubble_b_sets(B, T, j):
    """as bubble_b but returns the set (global ids) per layer"""
    layers, off, tot = B
    pend = {T: [np.array([off[T] + j])]}; sets = {}
    for s in range(T, -1, -1):
        if s not in pend: continue
        ids = np.unique(np.concatenate(pend[s])); sets[s] = ids
        if s == 0: break
        ia, ib = layers[s]; loc = ids - off[s]
        inp = np.concatenate([ia[loc], ib[loc]]); inp = np.unique(inp[inp >= 0])
        if inp.size:
            ly = np.searchsorted(off, inp, side='right') - 1
            for L in np.unique(ly): pend.setdefault(int(L), []).append(inp[ly == L])
    return sets
def paths_b(B):
    layers, off, tot = B
    cnt = np.zeros(tot + 1, dtype=np.int64)       # last slot = start tick (-1), zero
    cnt[0] = 1
    for t in range(1, len(layers)):
        ia, ib = layers[t]; cnt[off[t]:off[t] + ia.size] = cnt[ia] + cnt[ib]
    return cnt

# ------------------------------------------------ doubling wirings
_PERMS = {}
def PERM(t):
    if t not in _PERMS: _PERMS[t] = np.random.default_rng(1278 * 100 + t).permutation(N(t)).astype(np.int64)
    return _PERMS[t]
def inputs_d(kind, t1, j):
    """(first, second) in layer t1-1 of gates j (array) of layer t1"""
    Nn = N(t1 - 1); p = j >> 1; e = j & 1
    if kind == "D1": s = (3 * p + 1 + e) % Nn
    elif kind == "D2": s = (p + Nn // 2 + e) % Nn
    elif kind == "D3": s = PERM(t1 - 1)[j % Nn]      # fixed seeded random permutation of layer t1-1, read at j mod N_(t1-1)
    else: s = np.where(e == 0, p - 1, p + 1) % Nn      # N2 = run 1277's a2
    return p, s
def bubble_d_sets(kind, T, j):
    S = np.array([j], dtype=np.int64); sets = {T: S}
    for t in range(T, 0, -1):
        f, s = inputs_d(kind, t, S); S = np.unique(np.concatenate([f, s])); sets[t - 1] = S
    return sets
def bubble_d(kind, T, j):
    sets = bubble_d_sets(kind, T, j); return [int(sets[s].size) for s in range(T + 1)]
def paths_d(kind, T):
    P = [np.array([1], dtype=np.int64)]
    for t in range(1, T + 1):
        f, s = inputs_d(kind, t, np.arange(N(t), dtype=np.int64)); P.append(P[-1][f] + P[-1][s])
    return P
def twin_check(kind, T):
    out = {}
    for t in range(1, T + 1):
        f, s = inputs_d(kind, t, np.arange(N(t), dtype=np.int64))
        key = f * N(t) + s; out[t] = int(N(t) - np.unique(key).size)   # gates sharing both inputs with another gate
    return out

def gsum(sizes): 
    c = 0; out = []
    for x in sizes: c += x; out.append(c)
    return out

R = {"params": dict(TB=TB, TD=TD, TDB=TDB, seed=1278)}
WIRINGS = {}
# ---------------- H, F, C
for rule in ("halves", "fold", "consecutive"):
    B = build_b(rule, TB); layers, off, tot = B
    sizes = [l[0].size for l in layers]; Gt = gsum(sizes)
    cnt = paths_b(B)
    W = dict(layer_sizes=sizes, G=Gt, kind="b1carry")
    obs = {}
    mid_tot = []; mid_per = {}; rows = {}
    for T in range(0, TB + 1):
        S = sizes[T]; os_ = {"mid": S // 2, "first": 0, "last": S - 1}
        for r in range(3): os_[f"rand{r}"] = rng.randrange(S)
        row = {}
        for k, j in os_.items():
            pl = bubble_b(B, T, j)
            row[k] = dict(j=int(j), per_layer=pl, total=sum(pl), whole_layers=[s for s in range(T + 1) if pl[s] == sizes[s]],
                          paths=int(cnt[off[T] + j]))
        # first NOR in both input bubbles (all gates of layer T)
        if T >= 1:
            ia, ib = layers[T]; ra = cnt[ia] > 0; rb = cnt[ib] > 0
            row["first_nor_in_k_inputs"] = {"0": int((~ra & ~rb).sum()), "1": int((ra ^ rb).sum()), "2": int((ra & rb).sum())}
        pl_all = cnt[off[T]:off[T] + S]
        row["paths_min"] = int(pl_all.min()); row["paths_max"] = int(pl_all.max()); row["paths_zero_gates"] = int((pl_all == 0).sum())
        rows[T] = row
    W["by_T"] = rows
    # all gates for small T
    allo = {}
    for T in range(0, min(16, TB) + 1):
        ts = []; ww = []
        for j in range(sizes[T]):
            pl = bubble_b(B, T, j); ts.append(sum(pl)); ww.append(max(pl))
        a = int(np.argmin(ts)); b = int(np.argmax(ts))
        allo[T] = dict(total_min=min(ts), argmin=a, total_max=max(ts), argmax=b, maxwidth_min=min(ww), maxwidth_max=max(ww), n=sizes[T])
    W["all_observers"] = allo
    # overlap of two observers, T = 22 (middle gate vs gate at distance d)
    ov = {}
    for T in sorted({14, min(TB, 22)}):
        S = sizes[T]; j0 = S // 2; s0 = bubble_b_sets(B, T, j0); res = {}
        d = 1
        while j0 + d < S:
            s1 = bubble_b_sets(B, T, j0 + d); inter = [int(np.intersect1d(s0.get(s, np.array([], dtype=np.int64)), s1.get(s, np.array([], dtype=np.int64))).size) for s in range(T + 1)]
            agree = -1
            for s in range(T + 1):
                a0 = s0.get(s, np.array([], dtype=np.int64)); a1 = s1.get(s, np.array([], dtype=np.int64))
                if a0.size == a1.size and np.array_equal(a0, a1): agree = s
                else: break
            res[d] = dict(intersection_total=sum(inter), total0=sum(len(v) for v in s0.values()), total1=sum(len(v) for v in s1.values()), agree_up_to_layer=agree)
            d *= 2
        ov[T] = dict(j0=int(j0), layer_size=int(S), by_distance=res)
    W["overlap"] = ov
    WIRINGS[rule] = W
    print(rule, round(time.time() - T0, 1), flush=True)
    del B, cnt
# ---------------- doubling
for kind in ("D1", "D2", "D3", "N2"):
    TDB = 24 if kind == "D3" else 40
    W = dict(layer_sizes=[N(t) for t in range(TDB + 1)], kind="doubling")
    W["twin_gates_by_layer_to_16"] = twin_check(kind, 16)
    P = paths_d(kind, TD)
    rows = {}
    for T in range(0, TDB + 1):
        S = N(T); os_ = {"mid": S // 2, "first": 0, "last": S - 1}
        for r in range(3): os_[f"rand{r}"] = rng.randrange(S)
        row = {}
        for k, j in os_.items():
            pl = bubble_d(kind, T, j)
            row[k] = dict(j=int(j), per_layer=pl, total=sum(pl), whole_layers=[s for s in range(T + 1) if pl[s] == N(s)])
            if T <= TD: row[k]["paths"] = int(P[T][j])
        if 1 <= T <= TD:
            f, s = inputs_d(kind, T, np.arange(N(T), dtype=np.int64)); ra = P[T - 1][f] > 0; rb = P[T - 1][s] > 0
            row["first_nor_in_k_inputs"] = {"0": int((~ra & ~rb).sum()), "1": int((ra ^ rb).sum()), "2": int((ra & rb).sum())}
        if T <= TD: row["paths_min"] = int(P[T].min()); row["paths_max"] = int(P[T].max()); row["paths_zero_gates"] = int((P[T] == 0).sum())
        rows[T] = row
        if T >= 26: 
            for k in list(row):                         # keep results.json small at large T
                if isinstance(row[k], dict) and "per_layer" in row[k]: row[k]["per_layer"] = row[k]["per_layer"][:3] + ["..."] + [max(row[k]["per_layer"])]
    W["by_T"] = rows
    allo = {}
    for T in range(0, 15):
        ts = []; ww = []
        for j in range(N(T)):
            pl = bubble_d(kind, T, j); ts.append(sum(pl)); ww.append(max(pl))
        allo[T] = dict(total_min=min(ts), argmin=int(np.argmin(ts)), total_max=max(ts), argmax=int(np.argmax(ts)), maxwidth_min=min(ww), maxwidth_max=max(ww), n=N(T))
    W["all_observers"] = allo
    ov = {}
    for T in sorted({16, min(TD, 24)}):
        S = N(T); j0 = S // 2; s0 = bubble_d_sets(kind, T, j0); res = {}
        d = 1
        while d < S // 2:
            s1 = bubble_d_sets(kind, T, j0 + d)
            inter = [int(np.intersect1d(s0[s], s1[s]).size) for s in range(T + 1)]
            agree = -1
            for s in range(T + 1):
                if np.array_equal(s0[s], s1[s]): agree = s
                else: break
            res[d] = dict(intersection_total=sum(inter), total0=sum(len(v) for v in s0.values()), total1=sum(len(v) for v in s1.values()), agree_up_to_layer=agree)
            d *= 2
        ov[T] = dict(j0=int(j0), by_distance=res)
    W["overlap"] = ov
    WIRINGS[kind] = W
    print(kind, round(time.time() - T0, 1), flush=True)
R["wirings"] = WIRINGS; R["seconds"] = round(time.time() - T0, 1)
json.dump(R, open(os.path.join(HERE, "results.json"), "w"))
