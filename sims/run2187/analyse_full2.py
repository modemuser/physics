"""run2187: whole zone: the Gamma valley's p weight, split by j, as weighted centroids (sum G E / sum G) over odd states,
so a level fragmented over several mixed states still has a place."""
import json, glob, os
HERE = os.path.dirname(os.path.abspath(__file__))
for f in sorted(glob.glob(os.path.join(HERE, "res_A4_*_q0_k*.json"))):
    o = json.load(open(f)); W = {"1/2": [0, 0, []], "3/2": [0, 0, []]}
    for l in o["levels"]:
        if l["tr"]["P"][0] / l["mult"] > 0 or l["gshare"] < 0.05: continue
        j = "1/2" if l["J2"] < 2.3 else "3/2"
        W[j][0] += l["mult"] * l["gshare"]; W[j][1] += l["mult"] * l["gshare"] * l["E"]; W[j][2].append(l["E"])
    s = f"{os.path.basename(f)}: way {o['way']} L={o['L']} a={o['aB']:g}"
    for j in ("1/2", "3/2"):
        w, we, Es = W[j]
        s += f" | p{j}: Gamma weight {w:.2f} (of {4 if j=='1/2' else 8}) centroid {we / w:+.6f} range {min(Es):+.5f}..{max(Es):+.5f}" if w else f" | p{j}: none"
    print(s)
