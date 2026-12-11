"""Run 1049, the fall again: 20 steps, so that the spreading packet stays away from the edge of the ramp (see lab_notes.md)."""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "joined1049.py")).read().split("U0 = 0.02; g = 1.0; T = 50; t0 = time.time()")[0]
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
U0 = 0.02; g = 1.0; c = (N // 2,) * 3; phi0, wts = make(0.3, c, U0); Uext = U0 + 1e-4 * (GX - N // 2); Vext = avg8(Uext); DVext = ddx(Vext)
for T in (10, 20, 30):
    gains = {}
    for gg in (g, 0.0):
        set_mass(0.3); phi = phi0.copy(); Uold = np.zeros((N,) * 3); Ucur = np.zeros((N,) * 3); p0 = momentum(phi); ident = 0.0; pprev = p0; ams = []; f = 0.0; edge = 0.0
        for t in range(T):
            own = avg8(Ucur); V = Vext + own; rho = (np.abs(phi) ** 2).sum(axis=0); edge = max(edge, float(rho[:3].sum() + rho[-3:].sum()))
            phi, am = step(phi, V, True); pn = momentum(phi); ams.append(float(am.sum())); f += float((am * 1e-4).sum())
            ident = max(ident, abs((pn - pprev) - float((am * ddx(V)).sum()))); pprev = pn
            Unew = 2 * own - Uold + 2 * gg * am; Uold, Ucur = Ucur, Unew
        gains[gg] = (pn - p0, np.mean(ams), ident, f, edge)
    OUT[T] = {str(k): [float(x) for x in v] for k, v in gains.items()}
    print("%d steps: momentum gained with own field %.5e, without %.5e, ratio %.4f; amounts ratio %.4f; sum(amount x 1e-4): %.5e / %.5e" %
          (T, gains[g][0], gains[0.0][0], gains[g][0] / gains[0.0][0], gains[g][1] / gains[0.0][1], gains[g][3], gains[0.0][3]))
    print("    per step, gain - sum(amount x slope of the field read, spectral): with %.1e, without %.1e; weight within 3 sites of the edge of the ramp: %.1e" % (gains[g][2], gains[0.0][2], gains[0.0][4]))
json.dump(OUT, open(os.path.join(HERE, "res_fall.json"), "w"), indent=1)
