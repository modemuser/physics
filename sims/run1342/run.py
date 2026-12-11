"""Run 1342: made places bring their own pair; a void between matter (COS-122/123). One round. See predicted.md, lab_notes.md.
Reuses run 1339's line-of-places bookkeeping (insertion shifts every tag), generalised: tags, photons, offsets."""
import json, math, sys
import numpy as np

def sim(bodies, vtags, readers, src, N0, p=100, rule="adj", d=1, multiply=True, T=1500, P=10, nc=12, sample=50, phmul=37):
    tags = np.array([src, vtags[0], vtags[1]] + list(readers), dtype=np.int64)  # indices 0 src, 1,2 void tags, 3.. readers
    nr = len(readers)
    bpos = np.array(bodies, dtype=np.int64); bp = np.full(len(bodies), p, dtype=np.int64)
    bph = (np.arange(len(bodies)) * phmul) % p   # staggered phases (put in)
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

# ---------- layout A (second round: shorter, denser, p = 100, gap 10, 12 crests, 4 phase sets averaged)
PH = (37, 53, 71, 89)  # staggering multipliers (put in); results are the mean over these four
SRC = 20; N0 = 300
STEP = 6
left = list(range(25, 80, STEP)); right = list(range(140, 200, STEP))   # matter 25..79 | void 80..139 | matter 140..199
V = (80, 139)   # no body between 79 and 140? left max body
left = [x for x in left if x <= 79]; right = [x for x in right if x >= 140]
V = (left[-1] + 1, right[0] - 1)
rd = sorted(set(list(range(30, 200, 10)) + list(V)))
def avg(runs):
    n = len(runs[0]["readers"]); rr = []
    for i in range(n):
        v = [r["readers"][i]["ratio"] for r in runs if r["readers"][i]["ratio"]]
        ta = [r["readers"][i]["t_arr"] for r in runs if r["readers"][i]["t_arr"]]
        rr.append(dict(reader0=runs[0]["readers"][i]["reader0"], ratio=float(np.mean(v)) if len(v) == len(runs) else None, t_arr=float(np.mean(ta)) if ta else None, nsets=len(v)))
    return dict(readers=rr, series=runs[0]["series"], voids=[r["void"] for r in runs], B=[r["B"] for r in runs], N=[r["N"] for r in runs],
                voidseries=[[s["void"] for s in r["series"]] for r in runs], lost=[r["lost"] for r in runs])
def segs(a):
    o = []
    for x, y in zip(a["readers"][:-1], a["readers"][1:]):
        if x["ratio"] and y["ratio"]: o.append((x["reader0"], y["reader0"], round(y["ratio"] / x["ratio"], 4)))
    return o
def where(x):
    return "L" if x <= left[-1] else ("V" if x <= V[1] else "R")
out = dict(layout=dict(left=left, right=right, V=V, rd=rd, N0=N0, SRC=SRC, p=100, P=10, nc=12, T=1500, PH=PH))
cases = [("A_own_pair", dict(rule="adj", multiply=True)), ("A0_no_own_pair", dict(rule="adj", multiply=False)),
         ("B_d1", dict(rule="off", d=1)), ("B_d10", dict(rule="off", d=10)), ("B_d30", dict(rule="off", d=30)), ("B_d100", dict(rule="off", d=100)),
         ("C_light_own_pair", dict(rule="light", multiply=True)), ("C0_light_no_own_pair", dict(rule="light", multiply=False))]
for nm, kw in cases:
    runs = [sim(left + right, V, rd, SRC, N0, T=900, phmul=ph, **kw) for ph in PH]
    a = avg(runs); a["segments"] = segs(a); out[nm] = a
    print(nm, "N", a["N"], "B", a["B"], "void at end", a["voids"], "lost", a["lost"])
    print("  ratio by reader:", [(x["reader0"], x["ratio"] and round(x["ratio"], 3), x["t_arr"] and round(x["t_arr"])) for x in a["readers"]])
    print("  segments:", [(x, y, s, where((x + y) // 2)) for x, y, s in a["segments"]])
    print("  void length series (set 0):", a["voidseries"][0][::3])

# ---------- B2 large scale: blocks of b matter / b void along a path of 240 places vs a uniform layout with the same number of bodies
def blocks(b, L=240, s0=20, gap=STEP):
    return [x for x in range(s0 + 5, s0 + L, 1) if ((x - s0 - 5) // b) % 2 == 0 and (x - s0 - 5) % gap == 0]
rd2 = list(range(30, 280, 10)); B2 = {}
for b in (6, 18, 60):
    bod = blocks(b); nb = len(bod)
    uni = sorted(set(int(v) for v in np.linspace(25, 255, nb)))
    ra = avg([sim(bod, (400, 450), rd2, SRC, 500, T=900, phmul=ph) for ph in PH])
    ru = avg([sim(uni, (400, 450), rd2, SRC, 500, T=900, phmul=ph) for ph in PH])
    B2["b%d" % b] = dict(bodies=nb, blocks=ra, uniform=ru)
    def lnr(a): return [(x["reader0"], round(math.log(x["ratio"]), 3)) for x in a["readers"] if x["ratio"]]
    print("B2 b", b, "bodies", nb, "uniform bodies", len(uni), "B_end", ra["B"], ru["B"])
    print("  blocks  ln ratio:", lnr(ra)); print("  uniform ln ratio:", lnr(ru))
    for lab, a in (("blocks", ra), ("uniform", ru)):
        pts = [(x["reader0"], math.log(x["ratio"])) for x in a["readers"] if x["ratio"]]
        if len(pts) > 4:
            X = np.array([q[0] for q in pts], float); Y = np.array([q[1] for q in pts])
            c = np.polyfit(X, Y, 1); res = Y - np.polyval(c, X)
            B2["b%d" % b][lab + "_fit"] = dict(slope=float(c[0]), rms_resid=float(np.sqrt((res ** 2).mean())), final=float(Y[-1]), n=len(pts))
            print("  ", lab, "fit slope", round(float(c[0]), 5), "rms resid", round(float(np.sqrt((res ** 2).mean())), 4), "final", round(float(Y[-1]), 3), "n", len(pts))
out["B2"] = B2
json.dump(out, open("results.json", "w"), indent=1, default=lambda o: float(o) if hasattr(o, "__float__") else str(o))
