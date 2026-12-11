"""Run 1339: places made where chi meet (COS-122). One round. See lab_notes.md and predicted.md."""
import json, math
import numpy as np
PHI = (math.sqrt(5) - 1) / 2

def lightline(bodies, p_of, g=0.0, multiply=False, T=3000, P=20, nc=12, S0=100, N0=3000,
              offsets=(250, 500, 750, 1000, 1250, 1500)):
    """positions only. crest = tag moving one place a tick. bodies: list of start indices."""
    src = np.array([S0]); rd = np.array([S0 + x for x in offsets])
    bpos = np.array(bodies, dtype=np.int64); bp = np.array([p_of(i) for i in range(len(bodies))], dtype=np.int64)
    bph = np.arange(len(bodies)) % bp  # staggered phases
    bside = np.zeros(len(bodies), dtype=np.int64)
    cpos = np.full(nc, -1, dtype=np.int64); gap0 = np.zeros(nc); got = {}
    N = N0; acc = 0.0; kk = 0; made_body = 0; Nser = []; Bser = []
    def ins(j):
        nonlocal src, rd, bpos, cpos, N
        src = src + (src >= j); rd = rd + (rd >= j)
        bpos = bpos + (bpos >= j); cpos = cpos + ((cpos >= j) & (cpos >= 0)); N += 1
    for t in range(T):
        # meetings
        for b in np.nonzero((t + bph) % bp == 0)[0]:
            if bside[b] % 2 == 0: j = bpos[b] + 1
            else: j = bpos[b]
            bside[b] += 1; ins(int(j))
            if multiply:  # the new place brings its own chi pair (put in)
                bpos = np.append(bpos, j); bp = np.append(bp, bp[b]); bph = np.append(bph, (-t) % bp[b]); bside = np.append(bside, 0)
        if g > 0:
            acc += g * N
            while acc >= 1:
                kk += 1; acc -= 1
                ins(1 + int((kk * PHI % 1.0) * (N - 2)))
        # emission of crest k at tick k*P, then all emitted crests step
        if t % P == 0 and t // P < nc:
            k = t // P; cpos[k] = src[0]
            if k > 0: gap0[k - 1] = cpos[k - 1] - src[0]
        else:
            pass
        act = cpos >= 0
        # crests step (the one emitted this tick stays)
        newk = t // P if (t % P == 0 and t // P < nc) else -1
        step = act.copy()
        if newk >= 0: step[newk] = False
        cpos = cpos + step
        for k in range(nc - 1):
            if cpos[k] >= 0 and cpos[k + 1] >= 0:
                for ri, r in enumerate(rd):
                    if cpos[k] == r and (k, ri) not in got:
                        got[(k, ri)] = (t, float(cpos[k] - cpos[k + 1]), float(gap0[k]))
        if t % 50 == 0: Nser.append((t, int(N), int(len(bpos))))
    res = {}
    for ri, x in enumerate(offsets):
        rs = [v[1] / (v[2] + 1) for (k, r), v in got.items() if r == ri and v[2] > 0]
        ta = [v[0] - 0 for (k, r), v in got.items() if r == ri]
        res[x] = dict(n=len(rs), ratio=float(np.mean(rs)) if rs else None,
                      sd=float(np.std(rs)) if rs else None,
                      t_arrival_mean=float(np.mean(ta)) if ta else None)
    return res, Nser, int(N)

# ---------- layout
K = 15; p = 100
S0 = 100
left = list(range(10, 91, K)); right = list(range(S0 + 1700, 2990, K))
path_all = list(range(S0 + 7, S0 + 1501, K))
path_half = [b for b in path_all if b >= S0 + 750]
out = {}
def casebodies(path): return sorted(left + path + right)
for name, bod, g in [("E_empty_path", casebodies([]), 0.0), ("M_matter_whole_path", casebodies(path_all), 0.0),
                     ("H_matter_second_half", casebodies(path_half), 0.0), ("G_graph_only", [], 0.0004),
                     ("GM_graph_and_matter", casebodies(path_all), 0.0004)]:
    if not bod and g == 0: continue
    if not bod: bod_use = [5]; pf = lambda i: 10**9  # a dummy body that never meets in T
    else: bod_use = bod; pf = lambda i: p
    res, ser, N = lightline(bod_use, pf, g=g)
    # predictions
    pred = {}
    for x, v in res.items():
        nb = sum(1 for b in bod if S0 < b < S0 + x) if bod else 0
        pr = {"matter": (1 + 1 / p) ** nb, "exp_matter": math.exp(nb / p), "graph": math.exp(g * v["t_arrival_mean"]) if v["t_arrival_mean"] else None,
              "n_bodies_passed": nb}
        pred[x] = pr
    out[name] = dict(res=res, pred=pred, N_final=N, Nser=ser, nbodies=len(bod))
    print(name, N)
    for x in res: print("  x", x, res[x], {k: (round(v, 3) if isinstance(v, float) else v) for k, v in pred[x].items()})

# ---------- (1) growth law
def grow(bodies, ps, T, multiply=False):
    res, ser, N = lightline(bodies, lambda i: ps[i], g=0.0, multiply=multiply, T=T, nc=1, P=10**6)
    return ser
bod = list(range(10, 2990, 30))  # 99 bodies, even
ser = grow(bod, [100] * len(bod), 1000)
N0 = 3000
growth = dict(even_p100=dict(ser=ser, slope=(ser[-1][1] - ser[0][1]) / (ser[-1][0] - ser[0][0]), expected_slope=len(bod) / 100))
ps = [25 if i % 2 == 0 else 100 for i in range(len(bod))]
ser = grow(bod, ps, 1000)
growth["mix_p25_p100"] = dict(ser=ser, slope=(ser[-1][1] - ser[0][1]) / (ser[-1][0] - ser[0][0]), expected_slope=sum(1 / q for q in ps))
bod2 = list(range(10, 2990, 30)); ps2 = [400] * len(bod2)
ser = grow(bod2, ps2, 800, multiply=True)
tt = np.array([s[0] for s in ser], float); bb = np.array([s[2] for s in ser], float)
sl = np.polyfit(tt, np.log(bb), 1)[0]
growth["multiply_p400"] = dict(ser=ser, rate_dlnB_dt=float(sl), expected=1 / 400)
growth["frac_rate_even"] = [(s[0], (growth["even_p100"]["slope"]) / s[1]) for s in growth["even_p100"]["ser"][::4]]
out["growth"] = growth
print("growth", {k: (v.get("slope"), v.get("expected_slope"), v.get("rate_dlnB_dt"), v.get("expected")) for k, v in growth.items() if isinstance(v, dict)})

# ---------- (3) spread of counts
def spread(rule, q=0.0, T=300, M=1601, make_h=0.0, s0=0.0):
    x0 = M // 2
    R = np.zeros(M); Lf = np.zeros(M); R[x0] = .5; Lf[x0] = .5
    out = []; kk = 0; acc = 0.0
    for t in range(1, T + 1):
        if rule == "shift":
            R, Lf = np.roll(R, 1), np.roll(Lf, -1)
        elif rule == "flip":
            R, Lf = np.roll((1 - q) * R + q * Lf, 1), np.roll((1 - q) * Lf + q * R, -1)
        elif rule == "avg":
            c = R + Lf; c = .5 * (np.roll(c, 1) + np.roll(c, -1)); R = c / 2; Lf = c / 2
        if make_h > 0:
            acc += make_h * len(R)
            while acc >= 1:
                acc -= 1; kk += 1; j = 1 + int((kk * PHI % 1.0) * (len(R) - 2))
                R = np.insert(R, j, .5 * (R[j - 1] + R[j])); Lf = np.insert(Lf, j, .5 * (Lf[j - 1] + Lf[j]))
        c = R + Lf; x = np.arange(len(c)); xm = c @ x / c.sum()
        # centre: the delta's own place index moves by inserts; use rms about the mean in links
        out.append((t, float(math.sqrt(c @ (x - xm) ** 2 / c.sum()))))
    return out
def slope(o, lo, hi):
    t = np.array([a for a, b in o if lo <= a <= hi], float); r = np.array([b for a, b in o if lo <= a <= hi])
    return float(np.polyfit(np.log(t), np.log(r), 1)[0])
sp = {}
for nm, kw in [("shift", dict(rule="shift")), ("avg", dict(rule="avg")), ("flip_q0.5", dict(rule="flip", q=0.5)), ("flip_q0.05", dict(rule="flip", q=0.05)),
               ("shift_with_places_made_h0.002", dict(rule="shift", make_h=0.002)), ("avg_with_places_made_h0.002", dict(rule="avg", make_h=0.002))]:
    o = spread(**kw, M=1601 if "made" not in nm else 1601)
    sp[nm] = dict(slope_t10_300=slope(o, 10, 300), slope_t10_40=slope(o, 10, 40), slope_t100_300=slope(o, 100, 300), rms_at=[o[k - 1] for k in (10, 100, 300)])
    print(nm, {k: v for k, v in sp[nm].items()})
# fills alone: bump sigma 10 on 1000 places, places made evenly with mean fill, no relaxation
M = 1000; xs = np.arange(M); c = np.exp(-(xs - 500) ** 2 / (2 * 10.0 ** 2)); kk = 0; acc = 0.0; fa = []
for t in range(1, 301):
    acc += 0.002 * len(c)
    while acc >= 1:
        acc -= 1; kk += 1; j = 1 + int((kk * PHI % 1.0) * (len(c) - 2)); c = np.insert(c, j, .5 * (c[j - 1] + c[j]))
    if t in (100, 200, 300):
        x = np.arange(len(c)); xm = c @ x / c.sum(); fa.append((t, len(c), float(math.sqrt(c @ (x - xm) ** 2 / c.sum()))))
sp["fills_alone_sigma10"] = fa; print("fills", fa)
out["spread"] = sp
json.dump(out, open("results.json", "w"), indent=1, default=lambda o: float(o) if hasattr(o, "__float__") else str(o))
