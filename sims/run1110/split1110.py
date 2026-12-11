"""Run 1110 part 3: a wave in one ingredient at a time (see lab_notes.md)."""
import os, json, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "turn1110.py")).read().split("E0 = float(law(p")[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % os.path.join(HERE, "turn1110.py")))
base = recipe([[T0[a][b] for b in range(3)] for a in range(3)]); a0 = np.array([float(x) for x in base[0]]); b0 = np.array([float(x) for x in base[1]]); be0 = float(base[2])
ax = np.cross(b0, [0.3, 0.2, 0.9]); ax /= np.linalg.norm(ax); perp = np.cross(ax, b0)             # turning b0 about ax moves it towards perp
def cellof(da, dbe, dth):
    """da: change of tilt 0; dbe: change of the direction's size; dth: turn of its pointing about ax (numbers or arrays)"""
    bh = [b0[i] * np.cos(dth) + perp[i] * np.sin(dth) + Z for i in range(3)]; return ([a0[0] + da + Z, a0[1] + Z, a0[2] + Z], bh, be0 + dbe + Z)
kinds = {"(a) one tilt": lambda e: cellof(e, 0, 0), "(b) the direction's size": lambda e: cellof(0, e, 0), "(c) the direction's pointing": lambda e: cellof(0, 0, e)}
E0 = float(law(p, base)); Uk = U8(cellof(0, 0, 0), n0); lam, Qk = eigpair(Uk, E0); eps = 1e-4; h = 1e-3; OUT = {}
print("uniform cell: tilts %s, direction's size %.3f" % (np.round(a0, 3), be0), flush=True)
for name, mk in kinds.items():
    lp, _ = eigpair(U8(mk(h), n0), lam[0]); lm, _ = eigpair(U8(mk(-h), n0), lam[0]); dlam = float((lp.mean() - lm.mean()) / (2 * h)); row = []
    for nq in (1, 2, 4):
        c = np.cos(2 * math.pi * nq * J.GY / N); cell = mk(eps * c); n1 = (n0[0], n0[1] + nq, n0[2]); p1 = 2 * math.pi * np.array(n1) / N; E1 = float(law(p1, base))
        U1 = U8(cellof(0, 0, 0), n1); l1, Q1 = eigpair(U1, lam[0] + (E1 - E0)); tot = []
        for s in range(2):
            Pn, Mn = step(*build(Qk[:, s], n0), cell, sgf); tot.append(float((np.abs(Q1.conj().T @ coefs(Pn, Mn, n1)) ** 2).sum()))
        row.append(tot)
    print("%-30s slope of the phase %.6f; turning strength per (eps/2)^2 at 1, 2, 4 waves in 64 cells: %s; over the limit: %s" % (name, dlam, np.array2string(np.array(row).mean(1) / (eps / 2) ** 2, precision=5), np.array2string(np.array(row).mean(1) / (eps / 2 * dlam) ** 2, precision=3)), flush=True)
    OUT[name] = [dlam, row]
json.dump(OUT, open(os.path.join(HERE, "res3.json"), "w"), indent=1)
