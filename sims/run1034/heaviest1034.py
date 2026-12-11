"""Run 1034, added: is "the heaviest body cannot move" literal? The adopted step in one dimension (run 1023),
flip angle pi/2 against 0.2: pushed in a flat field, pushed in a uniform field, at rest in a field with a slope.
usage: heaviest1034.py"""
import json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = [sys.argv[0]]
sys.path.insert(0, os.path.join(HERE, "..", "run1023")); sys.path.insert(0, os.path.join(HERE, "..", "run1014"))
import adopted1023 as A
n, width, T = 8192, 80.0, 400
X = np.arange(n); PK = 2 * np.pi * np.fft.fftfreq(n); h = 1e-6; OUT = {}
pos = lambda R, L: float((X * (abs(R) ** 2 + abs(L) ** 2)).sum())
mom = lambda R, L: float((PK * (np.abs(np.fft.fft(R)) ** 2 + np.abs(np.fft.fft(L)) ** 2)).sum()) / n
for name, m in (("flip angle pi/2 (the heaviest)", math.pi / 2), ("flip angle 0.2", 0.2)):
    for label, U0, slope, p0 in (("flat field, momentum 0.3", 0.0, 0.0, 0.3), ("uniform field 0.05, momentum 0.3", 0.05, 0.0, 0.3), ("field 0.05 with a slope of 1e-4, at rest", 0.05, 1e-4, 0.0)):
        V = U0 + slope * np.clip(X - n // 2, -200, 200)
        R, L = A.packet1(m, U0, p0, n // 2, n, width); x0 = pos(R, L); pa = mom(R, L)
        for t in range(T):
            R, L = A.step1(R, L, V, m, 1 if t % 2 == 0 else -1)
        vlaw = (A.E1(p0 + h, m, U0) - A.E1(p0 - h, m, U0)) / (2 * h)
        OUT[f"{name}; {label}"] = dict(moved=pos(R, L) - x0, law=float(vlaw * T), momentum=[pa, mom(R, L)])
        print(f"{name}; {label}: moved {pos(R, L) - x0:+.4f} sites in {T} steps (the law's speed times the steps: {vlaw * T:+.4f}); momentum {pa:+.4f} -> {mom(R, L):+.4f}")
json.dump(OUT, open(os.path.join(HERE, "res_heaviest.json"), "w"), indent=1)
