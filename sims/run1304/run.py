"""Run 1304: a NOR that hears itself, fed one wire of the growing graph (BOT-284 test).
Ones and zeros; tick 0, bit 1. No random numbers; only start: the first NOR on (0,0).
Wirings: run 1257 (floor gate norx: halves, fold, consecutive) and run 1277 (a1, a2, a4)."""
import json, os, sys, time
import numpy as np
from math import sqrt

HERE = os.path.dirname(os.path.abspath(__file__))
K = 262144
MAXW_B = 8_000_000
LA = 22
PHI2 = (3 - sqrt(5)) / 2

def pair_index(W, rule):
    G = W // 2
    if rule == "consecutive":
        a = np.arange(0, 2 * G, 2); b = a + 1; left = np.arange(2 * G, W)
    elif rule == "halves":
        a = np.arange(G); b = a + G; left = np.arange(2 * G, W)
    else:  # fold
        a = np.arange(G); b = W - 1 - a; left = np.arange(G, W - G)
    return a, b, left

def layers_b(rule):
    """yield (layer bits, class array) for layers 0,1,...: class 0 passed x, 1 passed y, 2 NOR answer, 3 carried; start wires class 4."""
    lay = np.array([0, 0], dtype=np.uint8); cls = np.full(2, 4, dtype=np.uint8)
    while lay.size <= MAXW_B:
        yield lay, cls
        W = lay.size
        if W < 2: return
        a, b, left = pair_index(W, rule)
        x = lay[a]; y = lay[b]; nor = 1 - (x | y)
        out = np.stack([x, y, nor], 1).reshape(-1)
        lay = np.concatenate([out, lay[left]]).astype(np.uint8)
        G = a.size
        cls = np.concatenate([np.tile(np.array([0, 1, 2], np.uint8), G), np.full(left.size, 3, np.uint8)])

def layers_a(kind):
    v = np.array([1], dtype=np.uint8)  # one NOR on (0,0)
    for t in range(LA + 1):
        yield v, np.full(v.size, 2, np.uint8)
        N = v.size; j = np.arange(2 * N); p = j >> 1
        if kind == "a1": s = (p + 1) % N
        elif kind == "a2": s = np.where(j % 2 == 0, p - 1, p + 1) % N
        else: s = (3 * p + 1) % N
        v = (1 - (v[p] | v[s])).astype(np.uint8)

def run(gen, label, snap):
    """taps: K fixed fractions; S = self-hearing NOR, three starts (off, on, alternate)."""
    ks = np.arange(K)
    xs = {"off": np.zeros(K, np.uint8), "on": np.ones(K, np.uint8), "mixed": (ks % 2).astype(np.uint8)}
    rows = []; wser = []; single = {"first": [], "last": [], "mid": [], "first_answer": []}
    singlex = {s: {t: [] for t in single} for s in ("off", "on")}
    sx = {s: {t: (0 if s == "off" else 1) for t in single} for s in ("off", "on")}
    classshare = []; deciles = []; wprev = None
    for n, (lay, cls) in enumerate(gen):
        W = lay.size
        idx = ((2 * ks + 1) * W) // (2 * K)
        if snap:
            c = cls[idx]
            idx = np.where(c <= 1, idx + (2 - c.astype(np.int64)), idx)
        w = lay[idx]; wser.append(w.copy())
        row = dict(n=n, W=int(W), bits=int(lay.sum()), r_num=int(w.sum()))
        # class shares of the whole layer
        cs = {}
        for cl in range(5):
            m_ = cls == cl
            if m_.any(): cs[cl] = [int(m_.sum()), int(lay[m_].sum())]
        classshare.append(cs)
        if W >= 10:
            ch = np.array_split(lay, 10); deciles.append([int(c_.sum()) / c_.size for c_ in ch])
        # lag-one of w with its own previous bit
        if wprev is not None:
            row["w_lag"] = [int(((wprev == i) & (w == j)).sum()) for i in (0, 1) for j in (0, 1)]
        for s, x in xs.items():
            cnt = [int(((x == i) & (w == j)).sum()) for i in (0, 1) for j in (0, 1)]  # N00,N01,N10,N11 (x,w)
            row[s] = dict(m_num=int(x.sum()), N=cnt)
            xs[s] = (1 - (x | w)).astype(np.uint8)
        wprev = w
        rows.append(row)
        # single literal taps
        if n < 18:
            ids = {"first": 0, "last": W - 1, "mid": W // 2}
            fa = np.nonzero(cls == 2)[0]; ids["first_answer"] = int(fa[0]) if fa.size else 0
            for t, i in ids.items():
                single[t].append(int(lay[i]))
                for s in ("off", "on"):
                    singlex[s][t].append(sx[s][t])
                    sx[s][t] = 1 - (sx[s][t] | int(lay[i]))
    wser = np.array(wser)
    return rows, wser, single, singlex, classshare, deciles

def summarise(rows, wser):
    out = []
    for rw in rows:
        n = rw["n"]
        r = rw["r_num"] / K
        e = dict(n=n, W=rw["W"], layer_share=rw["bits"] / rw["W"], r=r)
        for s in ("off", "on", "mixed"):
            N00, N01, N10, N11 = rw[s]["N"]
            m = rw[s]["m_num"] / K
            px0 = (N00 + N01) / K; pw0 = (N00 + N10) / K
            D = N00 / K - px0 * pw0           # x=0 is index 0; N[i][j] with i=x,j=w
            mnext = N00 / K                    # on next tick exactly when x=0 and w=0
            e[s] = dict(m=m, m_next=mnext, step=m * (1 - m), indep_pred=(1 - m) * (1 - r), D=D,
                        fixed_pt_of_r=(1 - r) / (2 - r))
        if "w_lag" in rw:
            a, b, c, d = rw["w_lag"]
            tot = a + b + c + d; p1 = (c + d) / tot; q1 = (b + d) / tot
            den = sqrt(max(p1 * (1 - p1) * q1 * (1 - q1), 1e-300))
            e["w_lag_corr"] = (d / tot - p1 * q1) / den
        out.append(e)
    return out

def tap_time_shares(wser, T=20):
    last = wser[-T:]
    sh = last.mean(0)
    alt = np.all(last[1:] != last[:-1], axis=0)
    return dict(layers=int(last.shape[0]), min=float(sh.min()), max=float(sh.max()), mean=float(sh.mean()),
                taps_in_0p45_0p55=int(((sh >= .45) & (sh <= .55)).sum()), taps_alternating=int(alt.sum()),
                taps_constant=int((last.min(0) == last.max(0)).sum()),
                hist10=np.histogram(sh, bins=10, range=(0, 1))[0].tolist())

R = dict(K=K, MAXW_B=MAXW_B, LA=LA, fixed_point=PHI2, hand=dict(
    one_minus_r=1 - PHI2, two_minus_r=2 - PHI2, ratio=(1 - PHI2) / (2 - PHI2), angle_step=PHI2 * (1 - PHI2),
    two_ninths=2 / 9, third_needs_r=0.5))
T0 = time.time()
jobs = [("b_halves", lambda: layers_b("halves"), True), ("b_fold", lambda: layers_b("fold"), True),
        ("b_consecutive", lambda: layers_b("consecutive"), True),
        ("b_halves_anywire", lambda: layers_b("halves"), False),
        ("a1", lambda: layers_a("a1"), False), ("a2", lambda: layers_a("a2"), False), ("a4", lambda: layers_a("a4"), False)]
for name, g, snap in jobs:
    rows, wser, single, singlex, cs, dec = run(g(), name, snap)
    R[name] = dict(layers=summarise(rows, wser), tap_time_shares=tap_time_shares(wser), single_w=single,
                   single_x=singlex, class_share=cs[-1], class_share_by_layer=cs[-6:], deciles_last=dec[-1] if dec else None,
                   rows_raw=rows)
    L = R[name]["layers"][-1]
    print(name, "layers", len(rows), "W", L["W"], "r", round(L["r"], 5), "layer share", round(L["layer_share"], 5),
          "m(mixed)", round(L["mixed"]["m"], 5), "D", round(L["mixed"]["D"], 6), "step", round(L["mixed"]["step"], 5),
          "t", round(time.time() - T0, 1), flush=True)
json.dump(R, open(os.path.join(HERE, "results.json"), "w"))
