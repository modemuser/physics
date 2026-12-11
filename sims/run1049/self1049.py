"""Run 1049, check: does a lone body push itself? With the packet as built (a reference vector with a part along x)
and with reference vectors that have no direction in them (see lab_notes.md)."""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src0 = open(os.path.join(HERE, "joined1049.py")).read().split("U0 = 0.02; g = 1.0; T = 50; t0 = time.time()")[0]
OUT = {}
for label, ref in (("as built: 1 + 0.3 chi + 0.2 e_x", "np.ones(8) + 0.3 * chi + 0.2 * E8[:, 0]"), ("1 + 0.3 chi", "np.ones(8) + 0.3 * chi"), ("1", "np.ones(8) + 0.0 * chi"), ("1 - 0.2 e_x + 0.3 chi", "np.ones(8) + 0.3 * chi - 0.2 * E8[:, 0]")):
    exec(src0.replace("base = open(", "base = open(").replace('exec(base.replace("N = 32; m = 0.3", "N = %d; m = 0.3" % NN)', 'exec(base.replace("ref = np.ones(8) + 0.3 * chi + 0.2 * E8[:, 0]", "ref = ' + ref + '").replace("N = 32; m = 0.3", "N = %d; m = 0.3" % NN)'))
    U0 = 0.02; c = (N // 2,) * 3; phi0, wts = make(0.3, c, U0); Uext = U0 + 1e-4 * (GX - N // 2); Vext = avg8(Uext); row = {}
    for name, ext, gg in (("lone, own field", None, 1.0), ("fall, own field", Vext, 1.0), ("fall, no own field", Vext, 0.0)):
        set_mass(0.3); phi = phi0.copy(); p0 = momentum(phi)
        if ext is None:
            Uold = np.full((N,) * 3, U0); Ucur = Uold.copy()
        else:
            Uold = np.zeros((N,) * 3); Ucur = np.zeros((N,) * 3)
        for t in range(10):
            own = avg8(Ucur); V = own if ext is None else ext + own
            phi, am = step(phi, V, True); Unew = 2 * own - Uold + 2 * gg * am; Uold, Ucur = Ucur, Unew
        row[name] = momentum(phi) - p0
    row["start"] = p0; OUT[label] = {k: float(v) for k, v in row.items()}
    print("%-34s momentum at the start %+.2e; gained in 10 steps: lone with own field %+.3e; fall with own field %.5e, without %.5e; (with - lone) / without = %.4f" %
          (label, p0, row["lone, own field"], row["fall, own field"], row["fall, no own field"], (row["fall, own field"] - row["lone, own field"]) / row["fall, no own field"]), flush=True)
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "res_self.json"), "w"), indent=1)
