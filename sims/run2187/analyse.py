"""run2187: group the levels by parity, L^2 and J^2 into 1s, 2s, p1/2, p3/2 (4, 4, 4, 8 states for the walk's Gamma
valley A4; 2, 2, 2, 4 for the control B), centroids, spreads, the spin-orbit split and its sign."""
import json, glob, sys, os, math
HERE = os.path.dirname(os.path.abspath(__file__))
def groups(o):
    per = 2 if o["model"] == "B" else (4 if o["model"] == "A4" else 2)
    st = []
    for l in o["levels"]:
        par = l["tr"]["P"][0] / l["mult"]
        # even parity and L^2 below 3: s (central-difference L^2 of a tight 1s reads up to ~1; d reads 4.5 to 7); odd parity: p
        kind = "s" if (par > 0 and l["L2"] < 3.0) else ("p" if par < 0 and l["L2"] < 4.0 else ("d" if par > 0 else "?"))
        j = "1/2" if l["J2"] < 2.3 else ("3/2" if l["J2"] < 5.5 else "5/2")
        for _ in range(l["mult"]): st.append((l["E"], kind, j, l))
    out = {}
    s = [x for x in st if x[1] == "s"]; p12 = [x for x in st if x[1] == "p" and x[2] == "1/2"]; p32 = [x for x in st if x[1] == "p" and x[2] == "3/2"]
    for name, lst, n in (("1s", s[:per], per), ("2s", s[per:2 * per], per), ("p1/2", p12[:per], per), ("p3/2", p32[:2 * per], 2 * per)):
        if len(lst) < n: out[name] = None; continue
        E = [x[0] for x in lst]
        out[name] = dict(E=sum(E) / n, lo=min(E), hi=max(E), spread=max(E) - min(E), J2=sum(x[3]["J2"] for x in lst) / n, w=sum(x[3]["wshare"] for x in lst) / n)
    return out, st
def row(o):
    g, st = groups(o)
    if any(g[k] is None for k in g): return None
    p12, p32, s1, s2 = g["p1/2"], g["p3/2"], g["1s"], g["2s"]
    pc = (2 * p32["E"] + p12["E"]) / 3
    split = p32["E"] - p12["E"]
    clean = (p12["hi"] < p32["lo"]) if split > 0 else (p32["hi"] < p12["lo"])
    return dict(model=o["model"], way=o["way"], L=o["L"], a=o["aB"], m=o["m"], qc=o["qc"], E1s=s1["E"], sp1s=s1["spread"], E2s=s2["E"], sp2s=s2["spread"],
                Ep12=p12["E"], sp12=p12["spread"], Ep32=p32["E"], sp32=p32["spread"], split=split, rel=split / abs(pc), ratio=split / (pc - s1["E"]),
                clean=clean, d2s=s2["E"] - pc, J2p12=p12["J2"], J2p32=p32["J2"])
if __name__ == "__main__":
    rows = []
    for f in sorted(glob.glob(os.path.join(HERE, "res_*.json"))):
        o = json.load(open(f))
        if o["qc"] <= 0: continue          # the whole zone: analyse_full.py
        r = row(o)
        if r is None: print("unreadable/incomplete:", os.path.basename(f)); continue
        rows.append(r)
    rows.sort(key=lambda r: (r["m"], r["a"], r["way"], r["model"], r["qc"], r["L"]))
    print("model way  a    m     qc   L   | E1s (spread)        E2s (spread)        Ep1/2 (spread)      Ep3/2 (spread)      | split      rel     ratio   clean  2s-pc     J2(p1/2,p3/2)")
    for r in rows:
        print(f"{r['model']:3s} {r['way']}  {r['a']:g}  {r['m']:.3f} {r['qc']:4.2g} {r['L']:4d} | {r['E1s']:+.6f} ({r['sp1s']:.1e})  {r['E2s']:+.6f} ({r['sp2s']:.1e})  "
              f"{r['Ep12']:+.6f} ({r['sp12']:.1e})  {r['Ep32']:+.6f} ({r['sp32']:.1e})  | {r['split']:+.6f} {r['rel']:+.4f} {r['ratio']:+.4f}  {str(r['clean']):5s} {r['d2s']:+.5f}  {r['J2p12']:.2f},{r['J2p32']:.2f}")
    json.dump(rows, open(os.path.join(HERE, "table.json"), "w"), indent=0)
