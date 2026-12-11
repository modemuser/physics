"""Run 1100: the smooth formula with the dwell on: sin(beta_eff) = cos(dwell) sin(beta)?"""
import math, numpy as np
exec(open("limit1100.py").read().split("OUT = {}")[0])
w = 0.0
for th in (0.0, 0.25, 0.6, 1.0):
    for beta in (0.1, 0.3, 0.7, 1.2, 1.5):
        N = 800; E = spectrum(np.zeros(3), N, beta, th)[3]; f = 2 * math.pi / N * (1 - math.sqrt(1 - (math.cos(th) * math.sin(beta)) ** 2)) / 2; w = max(w, abs(E / f - 1))
        print("dwell %.2f size %.1f: energy over w (1 - cos beta_eff)/2, less one: %+.1e" % (th, beta, E / f - 1))
print("largest: %.1e" % w)
