"""Run 1326: the walk's fall to first order in the field at every wavelength (D14). One round."""
import json
import numpy as np
from scipy.optimize import brentq

def E(m, a, g, k, U):
    th = m - a * U
    c2 = 1 - g * U
    return np.arcsin(np.sqrt(np.sin(th) ** 2 * np.cos(k) ** 2 + c2 * np.sin(k) ** 2))

def F_fd(m, a, g, k, h=1e-4):
    dE = lambda kk: (E(m, a, g, kk, h) - E(m, a, g, kk, -h)) / (2 * h)
    E0 = lambda kk: E(m, a, g, kk, 0.0)
    v = (E0(k + h) - E0(k - h)) / (2 * h)
    Ekk = (E0(k + h) - 2 * E0(k) + E0(k - h)) / h ** 2
    dEk = (dE(k + h) - dE(k - h)) / (2 * h)
    return -Ekk * dE(k) + v * dEk

def speed(m, k):
    return np.cos(m) * np.sin(k) / np.sqrt(1 - (np.cos(m) * np.cos(k)) ** 2)

def F_closed(m, a, g, k):
    v = speed(m, k)
    return (1 - v ** 2) * (a / np.tan(m) - (g / 2) * v ** 2 / (np.cos(m) ** 2 - v ** 2))

out = {"check": [], "equal_speed": []}
worst = 0.0
for m in [0.05, 0.2, 0.5, 0.8, 1.2]:
    for k in [0.05, 0.3, 0.7, 1.1, 1.45]:
        for a, g in [(np.tan(m), 0.0), (np.tan(m), 4.0), (m, 4.0), (0.3, 2.0)]:
            fd, cl = F_fd(m, a, g, k), F_closed(m, a, g, k)
            worst = max(worst, abs(fd - cl))
            out["check"].append(dict(m=m, k=k, a=float(a), g=g, fd=float(fd), closed=float(cl)))
out["worst_abs_diff"] = worst
for g in [0.0, 4.0]:
    for v in [0.0, 0.1, 0.3, 0.5]:
        row = {}
        for m in [0.05, 0.2, 0.5, 0.8]:
            if v >= np.cos(m):
                continue
            k = 0.0 if v == 0 else brentq(lambda kk: speed(m, kk) - v, 1e-12, np.pi / 2)
            kk = max(k, 1e-3)
            row[str(m)] = float(F_closed(m, np.tan(m), g, kk) if v > 0 else 1.0)
            if v > 0:
                row["fd_" + str(m)] = float(F_fd(m, np.tan(m), g, k))
        out["equal_speed"].append(dict(g=g, v=v, F=row))
out["rest_clock_rule"] = {str(m): float(F_fd(m, m, 4.0, 1e-3)) for m in [0.05, 0.2, 0.5, 0.8, 1.2]}
json.dump(out, open(__file__.replace("run.py", "results.json"), "w"), indent=1)
print("worst |fd - closed| =", worst)
for r in out["equal_speed"]:
    print(r["g"], r["v"], {kk: round(vv, 5) for kk, vv in r["F"].items()})
print("a = m, v ~ 0:", {kk: round(vv, 5) for kk, vv in out["rest_clock_rule"].items()})
