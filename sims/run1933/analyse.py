import json, glob, math, os
D = os.path.dirname(os.path.abspath(__file__))
rows = []
out = []
P = lambda s="": out.append(s)
res = {}
for f in sorted(glob.glob(os.path.join(D, "res_*.json"))):
    r = json.load(open(f)); res[(r["aB"], r["L"])] = r
for (a, L), r in sorted(res.items()):
    g = r["g"]; E1c = -math.tan(r["m"]) * (g / math.pi) ** 2 / 2
    P(f"## a_B={a:g} g={g:.4f} L={L} (M={r['M']}, hermiticity {r['herm']:.1e}); continuum E_1 = {E1c:.6f}")
    P("| E | x | irrep | E/E1(lat) | E/E1c | <r> | -<T>/<V>*... |")
    P("|---|---|---|---|---|---|---|")
    e1 = r["levels"][0]["E"]
    for l in r["levels"]:
        P(f"| {l['E']:.6f} | {l['mult']} | {l['label']} | {l['E']/e1:.4f} | {l['E']/E1c:.4f} | {l['r']:.2f} | |")
    l0 = r["levels"][0]
    P(f"virial 1s: <T>={l0['T']:.6f} <V>={l0['Vexp']:.6f}  T/(-V/2) = {l0['T']/(-l0['Vexp']/2):.4f}; <r>={l0['r']:.3f}, 1.5*a_B={1.5*a:.2f}")
    P()
open(os.path.join(D, "tables.md"), "w").write("\n".join(out))
print("\n".join(out))

# ---- named-state table -------------------------------------------------------------------------
def name_states(r):
    ls = [l for l in r["levels"] if l["E"] < 0]
    d = {}
    cnt = {"A1g": 0, "T1u": 0}
    for l in ls:
        lab = l["label"]
        if lab == "1A1g":
            cnt["A1g"] += 1; d[f"{cnt['A1g']}s"] = l["E"]
        elif lab == "1T1u":
            cnt["T1u"] += 1; d[f"{cnt['T1u']+1}p"] = l["E"]
        elif lab == "1Eg" and "3dE" not in d and "2s" in d:
            d["3dE"] = l["E"]
        elif lab == "1T2g" and "3dT" not in d and "2s" in d:
            d["3dT"] = l["E"]
    return d
T = []
T.append("# Named states: E and E/E1c (E1c = continuum -m_eff alpha^2/2); '*' = outside the box's reach (box-limited)\n")
for a in (4, 6, 8):
    T.append(f"## a_B = {a}")
    T.append("| L | E(1s) | 1s/E1c | 2s/E1c | 2p/E1c | 3s/E1c | 3p/E1c | 3d(Eg)/E1c | 3d(T2g)/E1c | virial T/(-V/2) | <r>_1s/aB |")
    T.append("|---|---|---|---|---|---|---|---|---|---|---|")
    for (aa, L), r in sorted(res.items()):
        if aa != a: continue
        g = r["g"]; E1c = -math.tan(r["m"]) * (g / math.pi) ** 2 / 2
        d = name_states(r); f = lambda k: f"{d[k]/E1c:.4f}" if k in d else "-"
        l0 = r["levels"][0]
        T.append(f"| {L} | {l0['E']:.6f} | {f('1s')} | {f('2s')} | {f('2p')} | {f('3s')} | {f('3p')} | {f('3dE')} | {f('3dT')} | {l0['T']/(-l0['Vexp']/2):.4f} | {l0['r']/a:.3f} |")
    T.append("")
open(os.path.join(D, "named.md"), "w").write("\n".join(T))
print("\n".join(T))
