"""run2185: tables from res_B_*.json (the control step with the cube's symmetry). Labels by multiplicity, parity, <L^2>, <J^2>."""
import sys, os, json, glob, math
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))

def label(l):
    par, n, L2, J2 = l["parity"], l["mult"], l["L2"], l["J2"]
    if par > 0.5:
        if L2 < 1.2 and n == 2: return "s1/2 (G6+)"
        if n == 4 and J2 < 5.5: return "d3/2 (G8+)"
        if n == 4: return "d5/2 (G8+ part)"
        if n == 2: return "d5/2 (G7+ part)"
    if par < -0.5:
        if n == 2 and L2 < 3: return "p1/2 (G6-)"
        if n in (3, 4) and L2 < 3: return "p3/2 (G8-)" + ("" if n == 4 else " [3 of 4 found]")
    return "?"

def table(res, edge):
    out = []; count = {}
    for i, l in enumerate(res["levels"]):
        lab = label(l); count[lab] = count.get(lab, 0) + 1
        ok = l["E"] < edge
        out.append((i, lab, count[lab], l, ok))
    return out

rows = []
for fn in sorted(f for f in glob.glob(os.path.join(HERE, "res_B_*.json")) if "_chk" not in f):
    res = json.load(open(fn)); L, g = res["L"], res["g"]
    edge = -g / (math.pi * L / 2)          # the well's value at the box face: levels above it are box states
    T = table(res, edge)
    print(f"\n== control step, way {res['way']}, box {L}, a_B = {res['aB']:g}, g = {g:.4f}, m = {res['m']:.4f}  (levels above {edge:.4f} = -g/(pi L/2) are box states, marked ~)")
    for i, lab, n, l, ok in T:
        print(f"   {'' if ok else '~'}{i:2d} {lab:16s} #{n}  E = {l['E']:+.6f}  x{l['mult']}  parity {l['parity']:+.2f}  <L^2> = {l['L2']:.2f}  <J^2> = {l['J2']:.2f}  <r> = {l['r']:.1f}")
    get = lambda lab, n=1: next((x for x in T if x[1].startswith(lab) and x[2] == n), None)
    s1, p1, p3, s2 = get("s1/2"), get("p1/2"), get("p3/2"), get("s1/2", 2)
    if s1 and p1 and p3:
        Es, E1, E3 = s1[3]["E"], p1[3]["E"], p3[3]["E"]
        cen = (4 * E3 + 2 * E1) / 6; split = E3 - E1
        print(f"   p: E(3/2-) - E(1/2-) = {split:+.6f}  ({'1/2- lower' if split > 0 else '3/2- lower'});  p centroid - 1s = {cen - Es:.6f};  ratio = {split / (cen - Es):+.4f};  splitting / |E_p centroid| = {split / abs(cen):+.4f}")
        if s2: print(f"   second s at {s2[3]['E']:+.6f}: {'below' if s2[3]['E'] < min(E1, E3) else ('between' if s2[3]['E'] < max(E1, E3) else 'above')} the p states")
        # dipole
        D = {(d["up"], d["down"]): d for d in res["dipole"]}
        d3 = D.get((p3[0], s1[0])) or D.get((s1[0], p3[0])); d1 = D.get((p1[0], s1[0])) or D.get((s1[0], p1[0]))
        B3 = d3["S"] / p3[3]["mult"]; B1 = d1["S"] / 2
        print(f"   E1 (sum over directions and final states, mean over the decaying level, links^2): B(p3/2 -> s1/2) = {B3:.4f}, B(p1/2 -> s1/2) = {B1:.4f}, ratio {B3 / B1:.4f}; "
              f"line energies {abs(d3['dE']):.5f}, {abs(d1['dE']):.5f}; rates ~ dE^3 B: ratio {(abs(d3['dE']) / abs(d1['dE'])) ** 3 * B3 / B1:.3f}")
        if s2:
            ds = D.get((s2[0], s1[0])) or D.get((s1[0], s2[0]))
            dpp = D.get((max(p3[0], p1[0]), min(p3[0], p1[0])))
            print(f"   forbidden: sum |<2s|r|1s>|^2 = {ds['S']:.2e}; sum |<p3/2|r|p1/2>|^2 = {dpp['S']:.2e}")
        rows.append((res["way"], L, res["aB"], res["m"], g, Es, E1, E3, split, split / (cen - Es), s2[3]["E"] if s2 else float("nan"), B3 / B1))
    d3, d5a, d5b = get("d3/2"), get("d5/2 (G8"), get("d5/2 (G7")
    if d3 and d5a and d5b:
        E5 = (4 * d5a[3]["E"] + 2 * d5b[3]["E"]) / 6
        print(f"   d: E(3/2+) = {d3[3]['E']:+.6f}; E(5/2+) = {E5:+.6f} (G8 part {d5a[3]['E']:+.6f}, G7 part {d5b[3]['E']:+.6f}, cubic split {d5a[3]['E'] - d5b[3]['E']:+.2e}); "
              f"E(5/2+) - E(3/2+) = {E5 - d3[3]['E']:+.6f} ({'3/2+ lower' if E5 > d3[3]['E'] else '5/2+ lower'}){'' if (d3[4] and d5a[4] and d5b[4]) else '  [~ box states]'}")
print("\n== summary (energies per step; split = E(p3/2) - E(p1/2); ratio = split / (p centroid - 1s))")
print("   way  box  a_B   m      g       E(1s)      E(p1/2)    E(p3/2)    split      ratio    E(2s)      B(E1) ratio")
for r in sorted(rows, key=lambda r: (r[0], r[3], r[2], r[1])):
    print(f"   {r[0]}   {r[1]:4d}  {r[2]:g}   {r[3]:.3f}  {r[4]:.4f}  {r[5]:+.6f}  {r[6]:+.6f}  {r[7]:+.6f}  {r[8]:+.6f}  {r[9]:+.4f}  {r[10]:+.6f}  {r[11]:.4f}")
