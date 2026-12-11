"""Run 1342: made places bring their own pair; a void between matter (COS-122/123). One round. See predicted.md, lab_notes.md.
Reuses run 1339's line-of-places bookkeeping (insertion shifts every tag), generalised: tags, photons, offsets."""
import json, math, sys
import numpy as np

def sim(bodies, vtags, readers, src, N0, p=400, rule="adj", d=1, multiply=True, T=1500, P=20, nc=8, sample=50):
    tags = np.array([src, vtags[0], vtags[1]] + list(readers), dtype=np.int64)  # indices 0 src, 1,2 void tags, 3.. readers
    nr = len(readers)
    bpos = np.array(bodies, dtype=np.int64); bp = np.full(len(bodies), p, dtype=np.int64)
    bph = (np.arange(len(bodies)) * 37) % p   # staggered phases (put in)
    bcnt = np.zeros(len(bodies), dtype=np.int64)
    cpos = np.full(nc, -1, dtype=np.int64); gapE = np.zeros(nc)
    ppos = np.zeros(0, dtype=np.int64); pdir = np.zeros(0, dtype=np.int64)  # photons (rule C)
    N = N0; got = {}; series = []; lost = 0; made_in_void = 0
    def ins(j, newbody_at=None, t=0):
        nonlocal tags, bpos, cpos, ppos, N
        tags = tags + (tags >= j); bpos = bpos + (bpos >= j); cpos = cpos + ((cpos >= j) & (cpos >= 0))
        ppos = ppos + (ppos >= j); N += 1
    def addbody(j, t):
        nonlocal bpos, bp, bph, bcnt
        bpos = np.append(bpos, j); bp = np.append(bp, p); bph = np.append(bph, (-t) % p); bcnt = np.append(bcnt, 0)
    for t in range(T):
        ids = np.nonzero((t + bph) % bp == 0)[0]
        for b in ids:
            s = bcnt[b] % 2; bcnt[b] += 1
            if rule in ("adj", "off"):
                dd = 1 if rule == "adj" else d
                if s == 0: j = bpos[b] + dd
                else: j = bpos[b] - dd + 1
                j = int(min(max(j, 1), N - 1))
                ins(j)
                if multiply: addbody(j, t)
            elif rule == "light":
                ppos = np.append(ppos, bpos[b]); pdir = np.append(pdir, 1 if s == 0 else -1)
        if rule == "light" and len(ppos):
            ppos = ppos + pdir
            keep = (ppos >= 0) & (ppos <= N - 1); lost += int((~keep).sum()); ppos = ppos[keep]; pdir = pdir[keep]
            while True:
                hit = None
                if len(ppos):
                    for i in range(len(ppos)):
                        w = np.nonzero(bpos == ppos[i])[0]
                        if len(w): hit = (i, int(w[0])); break
                if hit is None: break
                i, b = hit; dr = pdir[i]
                j = int(bpos[b]) if dr == 1 else int(bpos[b]) + 1
                ppos = np.delete(ppos, i); pdir = np.delete(pdir, i)
                ins(j)
                if multiply: addbody(j, t)
        # crests
        if t % P == 0 and t // P < nc:
            k = t // P; cpos[k] = tags[0]
            step = cpos >= 0; step[k] = False; cpos = cpos + step
            if k > 0: gapE[k - 1] = cpos[k - 1] - cpos[k]
        else:
            cpos = cpos + (cpos >= 0)
        for k in range(nc - 1):
            if cpos[k] >= 0 and cpos[k + 1] >= 0:
                for ri in range(nr):
                    if cpos[k] == tags[3 + ri] and (k, ri) not in got:
                        got[(k, ri)] = (t, float(cpos[k] - cpos[k + 1]), float(gapE[k]))
        if t % sample == 0:
            series.append(dict(t=t, N=int(N), B=int(len(bpos)), void=int(tags[2] - tags[1]), photons=int(len(ppos))))
    res = []
    for ri in range(nr):
        rs = [v[1] / v[2] for (k, r), v in got.items() if r == ri and v[2] > 0]
        ta = [v[0] for (k, r), v in got.items() if r == ri]
        res.append(dict(reader0=readers[ri], n=len(rs), ratio=float(np.mean(rs)) if rs else None,
                        sd=float(np.std(rs)) if rs else None, t_arr=float(np.mean(ta)) if ta else None))
    return dict(readers=res, series=series, N=int(N), B=int(len(bpos)), void=int(tags[2] - tags[1]), lost=lost)

# ---------- layout A: matter | void | matter
SRC = 100; N0 = 1200
left = list(range(105, 246, 10)); right = list(range(355, 506, 10))
V = (246, 354)
rd = list(range(125, 526, 25))
rd = sorted(set(rd + list(V)))
def seg_table(r):
    """per-segment stretch between consecutive readers (both reached)"""
    out = []
    for a, b in zip(r["readers"][:-1], r["readers"][1:]):
        if a["ratio"] and b["ratio"]:
            out.append((a["reader0"], b["reader0"], round(b["ratio"] / a["ratio"], 4)))
    return out
def vtype(x):
    return "L" if x <= 245 else ("V" if x < 355 else "R")
out = {}
cases = [("A_own_pair", dict(rule="adj", multiply=True)), ("A0_no_own_pair", dict(rule="adj", multiply=False)),
         ("B_d1", dict(rule="off", d=1)), ("B_d10", dict(rule="off", d=10)), ("B_d100", dict(rule="off", d=100)),
         ("C_light_own_pair", dict(rule="light", multiply=True)), ("C0_light_no_own_pair", dict(rule="light", multiply=False))]
for nm, kw in cases:
    r = sim(left + right, V, rd, SRC, N0, **kw)
    r["segments"] = seg_table(r)
    out[nm] = r
    print(nm, "N", r["N"], "B", r["B"], "void", r["void"], "lost", r["lost"])
    print("  readers reached:", [(x["reader0"], x["ratio"] and round(x["ratio"], 3), x["t_arr"]) for x in r["readers"]])
    print("  segments:", [(a, b, s, vtype((a + b) // 2)) for a, b, s in r["segments"]])
    print("  void / B series:", [(s["t"], s["void"], s["B"], s["N"]) for s in r["series"][::6]])

# ---------- layout B2: blocks of b matter / b void along a path of 600 places; uniform control
def blocks(b, L=600, s0=100, gap=10):
    bod = []; v = []
    x = s0 + 5; i = 0
    while x < s0 + L:
        if (x - s0 - 5) // b % 2 == 0 and (x - s0 - 5) % gap == 0: bod.append(x)
        x += 1
    return bod
B2 = {}
rd2 = list(range(125, 701, 25))
for b in (10, 30, 100):
    bod = blocks(b); 
    # void tags: dummy, a mid-line place pair outside the path
    r = sim(bod, (800, 850), rd2, SRC, 1500, rule="adj", multiply=True, T=1800)
    nb = len(bod)
    uni = list(np.linspace(105, 695, nb).astype(int))
    ru = sim(uni, (800, 850), rd2, SRC, 1500, rule="adj", multiply=True, T=1800)
    B2["b%d" % b] = dict(bodies=nb, blocks=r, uniform=ru)
    print("B2 b", b, "bodies", nb, "B_end", r["B"], "uniform B_end", ru["B"])
    xs = np.array([x["reader0"] for x in r["readers"] if x["ratio"]], float); ys = np.array([math.log(x["ratio"]) for x in r["readers"] if x["ratio"]])
    xu = np.array([x["reader0"] for x in ru["readers"] if x["ratio"]], float); yu = np.array([math.log(x["ratio"]) for x in ru["readers"] if x["ratio"]])
    print("  blocks ln ratio:", [(int(a), round(float(c), 3)) for a, c in zip(xs, ys)])
    print("  uniform ln ratio:", [(int(a), round(float(c), 3)) for a, c in zip(xu, yu)])
    for lab, X, Y in (("blocks", xs, ys), ("uniform", xu, yu)):
        if len(X) > 3:
            c = np.polyfit(X, Y, 1); res = Y - np.polyval(c, X)
            B2["b%d" % b][lab + "_fit"] = dict(slope=float(c[0]), rms_resid=float(np.sqrt((res ** 2).mean())), final=float(Y[-1]), n=int(len(X)))
            print("  ", lab, "linear fit of ln ratio: slope", round(float(c[0]), 5), "rms resid", round(float(np.sqrt((res ** 2).mean())), 4), "final", round(float(Y[-1]), 3), "n", len(X))
out["B2"] = B2
json.dump(out, open("results.json", "w"), indent=1, default=lambda o: float(o) if hasattr(o, "__float__") else str(o))
