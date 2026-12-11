"""Run 1084: the forced sources of an orbiting pair, added up (see lab_notes.md)."""
import json, math, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
m1, m2, a = 1e-3, 2e-3, 100.0; M = m1 + m2; mu = m1 * m2 / M
for ecc in (0.0, 0.3, 0.7):
    T = 2 * math.pi * math.sqrt(a ** 3 / M); n = 200000; dt = T / n
    r = np.array([a * (1 - ecc), 0.0]); v = np.array([0.0, math.sqrt(M / a * (1 + ecc) / (1 - ecc))])      # relative orbit, at its nearest point
    acc = lambda r: -M * r / np.linalg.norm(r) ** 3
    S = []; Etot = []
    for i in range(n):
        d = np.linalg.norm(r); K = 0.5 * mu * (v @ v); W = m1 * m2 / d; pv = 2 * K      # sum of p.v = mu v^2 in the frame of the centre of mass
        S.append(K + pv - 2 * W); Etot.append(K - W)
        k1r, k1v = v, acc(r); k2r, k2v = v + dt / 2 * k1v, acc(r + dt / 2 * k1r); k3r, k3v = v + dt / 2 * k2v, acc(r + dt / 2 * k2r); k4r, k4v = v + dt * k3v, acc(r + dt * k3r)
        r = r + dt / 6 * (k1r + 2 * k2r + 2 * k3r + k4r); v = v + dt / 6 * (k1v + 2 * k2v + 2 * k3v + k4v)
    S = np.array(S); Etot = np.array(Etot); Wm = m1 * m2 / a
    print("eccentricity %.1f: mean of (sum of what is written) - M = %+.9e; total energy - M = %+.9e; difference %.1e of W; swing of the sum %.3e to %.3e (W = %.3e); energy constant to %.0e"
          % (ecc, S.mean(), Etot.mean(), (S.mean() - Etot.mean()) / Wm, S.min() - S.mean(), S.max() - S.mean(), Wm, np.ptp(Etot) / Wm))
    OUT["e%g" % ecc] = dict(mean_sum=float(S.mean()), energy=float(Etot.mean()), swing=[float(S.min() - S.mean()), float(S.max() - S.mean())], W=Wm)
json.dump(OUT, open(os.path.join(HERE, "res_virial.json"), "w"), indent=1)
