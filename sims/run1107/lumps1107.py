"""Run 1107 B again: the packet cleaned (under the table at its centre) before it is let go among the two lumps."""
import os, json, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); src = open(os.path.join(HERE, "body1107.py")).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % os.path.join(HERE, "body1107.py"))
exec(src.split("# ---------- A: uniform table")[0]); exec("g = 0.3" + src.split("# ---------- B: two lumps\ng = 0.3")[1].split("centre = (32, 26, 36)")[0])
exec(open(os.path.join(HERE, "diag2_1107.py")).read().split("def phase2")[0].split("def cleaned")[1].join(["def cleaned", ""]) if False else "def cleaned" + open(os.path.join(HERE, "diag2_1107.py")).read().split("def cleaned")[1].split("def phase2")[0])
OUT = {}
for centre in ((32, 26, 36), (30, 38, 26), (34, 32, 40)):
    cell_c = ([Z + float(x[centre]) for x in cf[0]], [Z + float(x[centre]) for x in cf[1]], Z + float(cf[2][centre]))
    Eg = float(np.mean([law(p, tuple(np.array(float(x[centre])) for x in cf[0]) and ([float(x[centre]) for x in cf[0]], [float(x[centre]) for x in cf[1]], float(cf[2][centre]), cf[3][centre])) for p in ps]))
    P, M = start(p0, wd, centre, cell_c); P, M, kept = cleaned(P, M, cell_c, Eg); rec = [J.mean_momentum(P, M)]; pred = [np.zeros(3)]; predt = [np.zeros(3)]
    for t in range(24):
        dens = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); pred.append(pred[-1] + np.array([float((dens * F).sum()) for F in F_full])); predt.append(predt[-1] + np.array([float((dens * F).sum()) for F in F_tilt]))
        P, M = step(P, M, cell, sgf); rec.append(J.mean_momentum(P, M))
    rec = np.array(rec) - rec[0]; pred = np.array(pred); predt = np.array(predt)
    print("packet let go at %s (kept %.3f)" % (centre, kept))
    for t in (8, 16, 24): print("   after %2d steps: gained (x, y, z) %s; rays, whole table %s; rays, tilts only %s" % (t, np.array2string(rec[t], precision=5), np.array2string(pred[t], precision=5), np.array2string(predt[t], precision=5)))
    print("   y and z after 24 steps: measured over rays (whole) %s; rays tilts-only over rays whole %s" % (np.round(rec[24, 1:] / pred[24, 1:], 3), np.round(predt[24, 1:] / pred[24, 1:], 3)), flush=True)
    OUT[str(centre)] = [rec.tolist(), pred.tolist(), predt.tolist()]
json.dump(OUT, open(os.path.join(HERE, "res_lumps.json"), "w"), indent=1)
