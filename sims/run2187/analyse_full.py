"""run2187: the whole zone (all valleys). Levels with most of their weight in the Gamma valley (|q| < 1.1) are the walk's
own particle's levels; group them as in analyse.py and compare with the Gamma-valley runs."""
import json, glob, os
HERE = os.path.dirname(os.path.abspath(__file__))
for f in sorted(glob.glob(os.path.join(HERE, "res_A4_*_q0.json")) + glob.glob(os.path.join(HERE, "res_A4_*_q0_*.json"))):
    o = json.load(open(f))
    print(f"== {os.path.basename(f)}: way {o['way']} L={o['L']} a={o['aB']:g} k={o['k']} levels={len(o['levels'])}")
    st = []
    for l in o["levels"]:
        par = l["tr"]["P"][0] / l["mult"]
        for _ in range(l["mult"]): st.append((l["E"], par, l["J2"], l["L2"], l["gshare"]))
    hi = [x for x in st if x[4] > 0.8]
    print(f"   states: {len(st)}, with Gamma share > 0.8: {len(hi)}, 0.5..0.8: {sum(1 for x in st if 0.5 < x[4] <= 0.8)}, highest E found {max(x[0] for x in st):+.5f}")
    for name, sel in (("s (even, G>0.8)", lambda x: x[1] > 0 and x[3] < 3), ("p1/2 (odd, J2<2.3, G>0.8)", lambda x: x[1] < 0 and x[2] < 2.3), ("p3/2 (odd, J2>=2.3, G>0.8)", lambda x: x[1] < 0 and x[2] >= 2.3)):
        g = [x for x in hi if sel(x)]
        if g:
            E = [x[0] for x in g]
            print(f"   {name:28s} n={len(g):2d}  centroid {sum(E)/len(E):+.6f}  range {min(E):+.6f} .. {max(E):+.6f}  G {min(x[4] for x in g):.3f}..{max(x[4] for x in g):.3f}  J2 {sum(x[2] for x in g)/len(g):.2f}")
        else:
            print(f"   {name:28s} none")
    odd = [x for x in st if x[1] < 0 and x[4] > 0.3]
    print("   odd-parity states with G > 0.3 (E, J2, G):", " ".join(f"({x[0]:+.5f},{x[2]:.2f},{x[4]:.2f})" for x in odd))
