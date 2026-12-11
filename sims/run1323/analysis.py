"""Run 1323, the law averaged over the packet's own momenta (the house rule), done once after run.py.

a(t) = g * <cos(2 pi z/L)>_t * < dE/dmu * d2E/dkz2 >_k  (mu = m N, dmu/dz = -g m cos(...)), with the k
distribution |psi(k)|^2 ~ exp(-2 s^2 k^2), s = 6 (the band projection's own k weights ignored), and
<cos>_t interpolated linearly between its start and end values from run.py. Both laws at theta = 0:
map:  cos E = cos mu * r,  r = ccc + sss;  palindrome: sin^2 E = sin^2 mu + cos^2 mu D1 - sin^2 mu D2.
"""
import json, math
import numpy as np

res = json.load(open(__file__.replace("analysis.py", "results.json")))
s, g, ticks = 6.0, 0.002, 40


def qax(ax, k):
    out = [np.cos(k[ax]), 0 * k[ax], 0 * k[ax], 0 * k[ax]]
    out[1 + ax] = -np.sin(k[ax])
    return out


def qm(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return [a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0]


def E_map(mu, k):
    r = qm(qm(qax(0, k), qax(1, k)), qax(2, k))[0]
    return np.arccos(np.cos(mu) * r)


def E_pal(mu, k):
    w1 = qm(qm(qax(0, k), qax(1, k)), qax(2, k))
    w2 = qm(qm(qax(2, k), qax(1, k)), qax(0, k))
    R1 = qm(w2, w1)[0]
    R2 = qm([w2[0], -w2[1], -w2[2], -w2[3]], w1)[0]
    S = np.sin(mu) ** 2 + np.cos(mu) ** 2 * (1 - R1) / 2 - np.sin(mu) ** 2 * (1 - R2) / 2
    return np.arcsin(np.sqrt(S))


n = 41
sk = 1 / (2 * s)  # std of each k component
kk = np.linspace(-5 * sk, 5 * sk, n)
K = np.array(np.meshgrid(kk, kk, kk, indexing="ij"))
wgt = np.exp(-(K ** 2).sum(0) / (2 * sk * sk)); wgt /= wgt.sum()
h, hm = 1e-4, 1e-5
out = {}
for m in (0.4, 0.8):
    for name, E in (("map xyz", E_map), ("palindrome xyz,zyx", E_pal)):
        dEdmu = (E(m + hm, K) - E(m - hm, K)) / (2 * hm)
        Kp = K.copy(); Kp[2] += h
        Kq = K.copy(); Kq[2] -= h
        d2 = (E(m, Kp) - 2 * E(m, K) + E(m, Kq)) / h**2
        C = float((wgt * dEdmu * d2).sum())
        c0, c1 = res["fall"][f"{name} m={m}"]["cos_avg_start_end"]
        z = 0.0; v = 0.0
        for t in range(ticks):
            cos_t = c0 + (c1 - c0) * t / ticks
            a = g * m * C * cos_t
            z += v + a / 2; v += a
        meas = res["fall"][f"{name} m={m}"]["fall_measured"]
        out[f"{name} m={m}"] = {"C_avg": C, "C_one_momentum_m_cot_m_over_m": 1 / math.tan(m),
                                "fall_law_avg_over_momenta": z, "fall_measured": meas,
                                "relative_gap": (meas - z) / z}
        print(name, m, out[f"{name} m={m}"])
for name in ("map xyz", "palindrome xyz,zyx"):
    out[f"ratio {name}"] = {"law_avg_over_momenta": out[f"{name} m=0.8"]["fall_law_avg_over_momenta"] / out[f"{name} m=0.4"]["fall_law_avg_over_momenta"],
                            "measured": out[f"{name} m=0.8"]["fall_measured"] / out[f"{name} m=0.4"]["fall_measured"]}
    print(name, out[f"ratio {name}"])
json.dump(out, open(__file__.replace("analysis.py", "analysis.json"), "w"), indent=1)
