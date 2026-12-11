"""Run 1060, second part: the amount a link writes, split by hand into the part with the slope of the mass angle
(clock part) and the part with the slope of the dwell angle (ruler part). Checks the split against run 1041's code."""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); R41 = os.path.join(HERE, "..", "run1041")
base = open(os.path.join(R41, "lattice1041.py")).read().split("rng = np.random.default_rng(41)")[0]
diag = open(os.path.join(R41, "diag1041.py")).read().split("OUT = {}")[0].split("exec(src)")[1]
exec(base); exec(diag)
RES = {}
for U0 in (2e-2, 1e-3, 1e-5):
    for w in (4.0,):
        phi, _, _ = packet(U0, w); U = np.full((N, N, N), U0); tot = sum(parts(phi, U))
        L = (1 + U0 / 2) ** 2; Nc = (1 - U0 / 2) / (1 + U0 / 2); mu = m * L; th = np.arccos(Nc / L)
        h = 1e-7; dmu = m * (1 + U0 / 2)
        dth = (np.arccos(((1 - (U0 + h) / 2) / (1 + (U0 + h) / 2)) / (1 + (U0 + h) / 2) ** 2) - np.arccos(((1 - (U0 - h) / 2) / (1 + (U0 - h) / 2)) / (1 + (U0 - h) / 2) ** 2)) / (2 * h)
        ct, st, cm, sm = np.cos(th), np.sin(th), np.cos(mu), np.sin(mu)
        clock = np.zeros(U.shape); ruler = np.zeros(U.shape)
        for i, e in enumerate(STEPS):
            p = other_end(phi[REV[i]], e); c = np.conj(phi[i]) * p; w2 = np.abs(p) ** 2
            a = dmu * (-ct ** 2 * c.real + chi[i] * st * ct * (sm * c.imag - cm * w2))
            b = dth * chi[i] * (cm * c.imag + sm * w2)
            for arr, s in ((clock, a), (ruler, b)):
                arr += s / 2; arr += np.roll(s, shift=(e[0], e[1], e[2]), axis=(0, 1, 2)) / 2
        err = np.abs(clock + ruler - tot).max() / np.abs(tot).max(); T = tot.sum()
        neg = lambda x: float(-x[x < 0].sum() / T)
        RES[str(U0)] = dict(err=float(err), dth=float(dth), dmu=float(dmu), clock_total=float(clock.sum() / T), ruler_total=float(ruler.sum() / T), neg_clock=neg(clock), neg_ruler=neg(ruler), neg_all=neg(tot), abs_ruler=float(np.abs(ruler).sum() / T))
        print("field %g: split agrees with the code to %.1e; slope of the dwell angle %.1f, of the mass angle %.3f" % (U0, err, dth, dmu))
        print("   share of the total: clock part %.4f, ruler part %.4f" % (clock.sum() / T, ruler.sum() / T))
        print("   negative share: clock part alone %.2e, ruler part alone %.2e, both %.2e; sum of |ruler part| over total %.3f" % (neg(clock), neg(ruler), neg(tot), np.abs(ruler).sum() / T))
json.dump(RES, open(os.path.join(HERE, "res_split.json"), "w"), indent=1)
