"""Run 1100: the helper's exact formula (from WindingRate.lean) against the product of steps, any even N."""
import math, numpy as np
exec(open("limit1100.py").read().split("OUT = {}")[0])
w_ = 0.0
for N in (4, 6, 10, 40, 400):
    for th in (0.0, 0.25, 0.6, 1.0):
        for beta in (0.1, 0.7, 1.5):
            E = spectrum(np.zeros(3), N, beta, th)[3]; w = 2 * math.pi / N; ce = math.sqrt(1 - (math.cos(th) * math.sin(beta)) ** 2); f = w / 2 - math.asin(math.sin(w / 2) * ce); w_ = max(w_, abs(E - f))
print("energy per step against w/2 - arcsin(sin(w/2) cos beta_eff), 60 cases, N = 4 to 400: largest difference %.1e" % w_)
