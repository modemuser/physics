"""Run 1112: a wave in two ingredients at once (see lab_notes.md)."""
import os, json, math, numpy as np
S12 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "spin1112.py"); exec(open(S12).read().split('m = 0.3; print("momentum (2,3,3)')[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % S12)); HERE = os.path.dirname(os.path.abspath(S12))
def cells(kind, c):
    w = dict(tilt=0.0, size=0.0, pointing=0.0, tilt2=0.0)
    for part in kind.split("+"):
        name, _, f = part.partition("*"); w[name] = float(f) if f else 1.0
    return ([a0[0] + w["tilt"] * eps * c + Z, a0[1] + w["tilt2"] * eps * c + Z, a0[2] + Z], [b0[i] * np.cos(w["pointing"] * eps * c) + perp[i] * np.sin(w["pointing"] * eps * c) + Z for i in range(3)], be0 + w["size"] * eps * c + Z), U0
m = 0.3; res = block((2, 3, 3), ("tilt", "tilt+size*0.5", "tilt+size*-0.5", "tilt+tilt2", "tilt+pointing*3", "size+pointing*7"), nqs=(1, 2))
for kind, rows in res.items():
    ap = [(r[1] - r[2]) / (0.5 * (r[1] + r[2])) for r in rows]; print("   %-18s apart at 1, 2 waves: %s; per unit of q: %s" % (kind, np.array2string(np.array(ap), precision=4), np.array2string(np.array(ap) / np.array([r[0] for r in rows]), precision=3)), flush=True)
json.dump(res, open(os.path.join(HERE, "res_pairs.json"), "w"), indent=1)
