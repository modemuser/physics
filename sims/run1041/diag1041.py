"""Run 1041, diagnostic: where the negative amounts sit (see lab_notes.md)."""
import sys, os, json
import numpy as np
sys.argv = [sys.argv[0]]
import importlib.util
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "lattice1041.py")).read().split("rng = np.random.default_rng(41)")[0]
exec(src)


def parts(phi, U):
    """amounts at the sites, split by the part of Q whose slope is taken: q0, qA (hop), qK (hop with the sign of the four)"""
    res = [np.zeros(U.shape) for _ in range(3)]; q0, qA, qK = angles(U[0, 0, 0]); d = dangles(U[0, 0, 0])
    for i, e in enumerate(STEPS):
        partner = other_end(phi[REV[i]], e); out = q0 * phi[i] + (-1j * qA + qK * chi[i]) * partner
        for n, dq in enumerate((d[0] * phi[i], -1j * d[1] * partner, d[2] * chi[i] * partner)):
            s = -(1j * np.conj(out) * dq).real; res[n] += s / 2; res[n] += np.roll(s, shift=(e[0], e[1], e[2]), axis=(0, 1, 2)) / 2
    return res


OUT = {}
for U0 in (0.02, 1e-3, 1e-5):
    U = np.full((N, N, N), U0); phi, _, _ = packet(U0); d = dangles(U0); series = []
    for t in range(8):
        p = parts(phi, U); tot = sum(p); rho = (np.abs(phi) ** 2).sum(axis=0)
        series.append([float(x[2, 2, 2] / rho[2, 2, 2]) for x in p])
        if t == 0:
            print("field %g: slopes of q0, qA, qK in the field: %.3f %.3f %.3f" % (U0, *d))
            print("   totals of the three parts: %.5f %.5f %.5f; sum of |amount| at the sites, each part: %.4f %.4f %.4f" % (*[x.sum() for x in p], *[np.abs(x).sum() for x in p]))
        phi = step(phi, U)
    s = np.array(series); OUT[str(U0)] = series
    print("   at the site (2,2,2), amount over weight, part along qK, steps 0 to 7: " + " ".join("%+.3f" % x for x in s[:, 2]))
    print("   the other two parts together:                                         " + " ".join("%+.3f" % x for x in (s[:, 0] + s[:, 1])))
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "res_diag.json"), "w"), indent=1)
