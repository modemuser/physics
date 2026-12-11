"""run2191: from res_*.json: the p and d spin-orbit splits, the shell spacings, and the gaps in the filling order.

Labels (run.py label()): parity, central-difference L^2 and J^2. Per kind counts: B's multiplicity; A4's halved (the
second spin 1/2 of the walk, CRY-1979). Groups (B counts; A4 doubled):
  1s: lowest 2 even with L^2 < 3;  2s: next 2;  3s: next 2
  p3/2 (n=2): first 4 odd with L^2 < 6, J^2 >= 2.3;  p1/2 (n=2): first 2 odd, L^2 < 6, J^2 < 2.3
  d5/2: first 6 even with L^2 >= 3, J^2 >= 6;  d3/2: first 4 even, L^2 >= 3, J^2 < 6
  3p3/2, 3p1/2: the next p groups
Splits: dp = E(p1/2) - E(p3/2), dd = E(d3/2) - E(d5/2) (positive: j = l + 1/2 lower, the nuclear order).
Shells: n=2 centroid of 2s, 2p (2j+1 weights); n=3 centroid of 3s, 3p, 3d; spacings S12 = E2 - E1s, S23 = E3 - E2.
"""
import json, glob, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True


def states(o):
    per = 1 if o["model"] == "B" else 2
    st = []
    for l in o["levels"]:
        even = l["P"] > 0
        for _ in range(l["mult"]):
            st.append(dict(E=l["E"], even=even, L2=l["L2"], J2=l["J2"], lev=l))
    return st, per


def take(st, cond, n, skip=0):
    sel = [x for x in st if cond(x)]
    sel = sel[skip:skip + n]
    if len(sel) < n: return None
    return sum(x["E"] for x in sel) / n, min(x["E"] for x in sel), max(x["E"] for x in sel)


def analyse(o):
    st, per = states(o)
    s = lambda x: x["even"] and x["L2"] < 3
    p32 = lambda x: (not x["even"]) and x["L2"] < 6 and x["J2"] >= 2.3
    p12 = lambda x: (not x["even"]) and x["L2"] < 6 and x["J2"] < 2.3
    d52 = lambda x: x["even"] and x["L2"] >= 3 and x["J2"] >= 6
    d32 = lambda x: x["even"] and x["L2"] >= 3 and x["J2"] < 6
    g = {}
    g["1s"] = take(st, s, 2 * per); g["2s"] = take(st, s, 2 * per, 2 * per); g["3s"] = take(st, s, 2 * per, 4 * per)
    g["2p3/2"] = take(st, p32, 4 * per); g["2p1/2"] = take(st, p12, 2 * per)
    g["3p3/2"] = take(st, p32, 4 * per, 4 * per); g["3p1/2"] = take(st, p12, 2 * per, 2 * per)
    g["3d5/2"] = take(st, d52, 6 * per); g["3d3/2"] = take(st, d32, 4 * per)
    E = {k: (v[0] if v else None) for k, v in g.items()}
    r = dict(model=o["model"], L=o["L"], qc=o["qc"], rv=o["rv"], lam=o["lam"], E=E,
             clean_p=(g["2p3/2"][2] < g["2p1/2"][1]) if g["2p3/2"] and g["2p1/2"] else None)
    r["dp"] = E["2p1/2"] - E["2p3/2"] if E["2p1/2"] is not None and E["2p3/2"] is not None else None
    r["dd"] = E["3d3/2"] - E["3d5/2"] if E["3d3/2"] is not None and E["3d5/2"] is not None else None
    if all(E[k] is not None for k in ("2s", "2p3/2", "2p1/2")):
        r["E2"] = (2 * E["2s"] + 4 * E["2p3/2"] + 2 * E["2p1/2"]) / 8
        r["S12"] = r["E2"] - E["1s"]
        r["pc"] = (4 * E["2p3/2"] + 2 * E["2p1/2"]) / 6
        r["ratio2187"] = -r["dp"] / (r["pc"] - E["1s"])      # 2187's ratio: split / (p centroid - E 1s), its sign convention
    if all(E[k] is not None for k in ("3s", "3p3/2", "3p1/2", "3d5/2", "3d3/2")) and "E2" in r:
        r["E3"] = (2 * E["3s"] + 4 * E["3p3/2"] + 2 * E["3p1/2"] + 6 * E["3d5/2"] + 4 * E["3d3/2"]) / 18
        r["S23"] = r["E3"] - r["E2"]
    # shell spacing read from the cleanly labelled levels: 3d centroid minus 2p centroid (robust where 3p1/2 mixes with 1f7/2)
    if E["3d5/2"] is not None and E["3d3/2"] is not None and "pc" in r:
        r["Sdp"] = (6 * E["3d5/2"] + 4 * E["3d3/2"]) / 10 - r["pc"]
    # filling order: levels, cumulative count per kind, gap above
    levs = o["levels"]; fill = []
    cum = 0
    for i, l in enumerate(levs):
        cum += l["mult"] // per
        gap = levs[i + 1]["E"] - l["E"] if i + 1 < len(levs) else None
        fill.append((l["E"], l["mult"] // per, cum, gap))
    r["fill"] = fill
    return r


def label(l):
    """as run.py label()"""
    even = l["P"] > 0
    if even: lab = "s" if l["L2"] < 3.0 else ("d" if l["L2"] < 13 else "g")
    else: lab = "p" if l["L2"] < 6.0 else "f"
    J2 = l["J2"]
    return lab + ("1/2" if J2 < 2.3 else ("3/2" if J2 < 6.0 else ("5/2" if J2 < 12.0 else "7/2")))


if __name__ == "__main__":
    rows = []
    files = sorted(glob.glob(os.path.join(HERE, "res_*.json")))
    for f in files:
        o = json.load(open(f)); r = analyse(o); r["file"] = os.path.basename(f); rows.append(r)
    rows.sort(key=lambda r: (r["model"], r["qc"], r["L"], r["rv"]))
    print("model qc   L   rv    gs/g0   | E1s        E2s        E2p3/2     E2p1/2     E3d5/2     E3d3/2    | dp=E(p1/2)-E(p3/2) dd=E(d3/2)-E(d5/2) | S12      S23      | dp/S23  dd/S23  dp/S12  ratio2187 clean")
    f6 = lambda x: f"{x:+.6f}" if x is not None else "   --    "
    for r in rows:
        E = r["E"]
        dp, dd, S23 = r.get("dp"), r.get("dd"), r.get("S23")
        print(f"{r['model']:3s} {r['qc']:4.2g} {r['L']:4d} {r['rv']:4.2f} {r['lam']:8.4f} | {f6(E['1s'])} {f6(E['2s'])} {f6(E['2p3/2'])} {f6(E['2p1/2'])} {f6(E['3d5/2'])} {f6(E['3d3/2'])} | "
              f"{f6(dp)} {f6(dd)} | {f6(r.get('S12'))} {f6(S23)} | "
              + (f"{dp / S23:+.3f}  " if dp is not None and S23 else "  --    ")
              + (f"{dd / S23:+.3f}  " if dd is not None and S23 else "  --    ")
              + (f"{dp / r['S12']:+.4f}  " if dp is not None and r.get('S12') else "  --    ")
              + (f"{r['ratio2187']:+.4f}  " if r.get('ratio2187') is not None else "  --    ") + str(r["clean_p"]))
    print()
    print("Q1: splits against the shell spacing Sdp = E(3d centroid) - E(2p centroid)")
    print("model qc   L   rv   | dp        dd        Sdp       | dp/Sdp  dd/Sdp | dp/dp(rv=0)  (1+rv)/(1-rv)  (g_s+g_v)/g_0")
    base = {}
    for r in rows:
        if r["rv"] == 0 and r.get("dp"): base[(r["model"], r["qc"], r["L"])] = r["dp"]
    for r in rows:
        if r.get("dp") is None: continue
        b = base.get((r["model"], r["qc"], r["L"]))
        S = r.get("Sdp")
        print(f"{r['model']:3s} {r['qc']:4.2g} {r['L']:4d} {r['rv']:4.2f} | {r['dp']:+.6f} " + (f"{r['dd']:+.6f} " if r.get('dd') is not None else "   --     ")
              + (f"{S:+.6f} | {r['dp']/S:6.3f}  " if S else "   --     |   --    ") + (f"{r['dd']/S:6.3f} | " if S and r.get('dd') is not None else "  --   | ")
              + (f"{r['dp']/b:8.3f}" if b else "   --   ") + f"     {(1+r['rv'])/(1-r['rv']):8.2f}      {r['lam']*(1+r['rv']):8.2f}")
    print()
    print("Filling order (per kind; the last level of each run may be incomplete). Gap = E(next) - E(this).")
    for r in rows:
        if r["model"] != "B" or r["qc"] != 1.1: continue
        o = json.load(open(os.path.join(HERE, r["file"])))
        ls = o["levels"]
        print(f"-- {r['model']} L={r['L']} qc={r['qc']} rv={r['rv']}")
        fill = r["fill"]
        top = [x for x in fill[:-1] if x[2] <= 46]
        gaps = sorted(top, key=lambda x: -(x[3] or 0))[:5]
        for (E, n, cum, gap), l in zip(fill, ls):
            if cum > 50: break
            mark = " <== gap rank %d" % (1 + [g[2] for g in gaps].index(cum)) if cum in [g[2] for g in gaps] else ""
            print(f"   {E:+.6f} {label(l):6s} x{n}  cum {cum:3d}  gap above {gap if gap is None else f'{gap:.5f}'}{mark}")
    json.dump(rows, open(os.path.join(HERE, "table.json"), "w"), indent=0, default=str)
