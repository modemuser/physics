"""Run 1077, second round: a pair of quaternion flips and the ruler by direction K (see lab_notes.md)."""
import json, math, os
import numpy as np
from scipy.linalg import expm
import reading1077 as R
HERE = os.path.dirname(os.path.abspath(__file__)); TS = R.TS; rng = np.random.default_rng(11); mu = 0.3; OUT = {}
def Gpair(cp, cm):
    """generator: sigma.cp on mass-flip sign +, sigma.cm on sign -"""
    u, b = (np.array(cp) + np.array(cm)) / 2, (np.array(cp) - np.array(cm)) / 2
    return R.Gu(u) + R.Gb(b)
def K_of(cp, cm):
    A, B = np.linalg.norm(cp), np.linalg.norm(cm)
    ap, am = math.cos(A), math.cos(B)
    np_, nm = (np.sin(A) * np.array(cp) / A if A else np.zeros(3)), (np.sin(B) * np.array(cm) / B if B else np.zeros(3))
    return 0.5 * (1 + ap * am - np_ @ nm) * np.eye(3) + 0.5 * (np.outer(np_, nm) + np.outer(nm, np_))
worst = [0.0, 0.0]
for _ in range(200):
    cp, cm = rng.normal(size=3) * rng.uniform(0, 1.2), rng.normal(size=3) * rng.uniform(0, 1.2)
    G = Gpair(cp, cm); fl = lambda sg: expm(-1j * sg * G); K = K_of(cp, cm)
    for _ in range(5):
        p = rng.uniform(-math.pi, math.pi, 3); E = R.energies(p, mu, fl); r, q = R.qr(p)
        worst[0] = max(worst[0], abs(math.sin(E.mean()) ** 2 - (math.sin(mu) ** 2 * r * r + q @ K @ q))); worst[1] = max(worst[1], abs(E[1] - E[0]))
print("V1. 200 random pairs (angles up to 1.2), 5 random momenta each: law off by at most %.1e; spin states differ by at most %.1e" % tuple(worst)); OUT["V1"] = worst
w2 = 0.0
for _ in range(200):
    cp, cm = rng.normal(size=3) * rng.uniform(0, 1.2), rng.normal(size=3) * rng.uniform(0, 1.2); A, B = np.linalg.norm(cp), np.linalg.norm(cm)
    g = cp @ cm / (A * B); ev = np.sort(np.linalg.eigvalsh(K_of(cp, cm)))
    want = np.sort([math.cos((A - B) / 2) ** 2, math.cos((A + B) / 2) ** 2, (1 + math.cos(A) * math.cos(B) - math.sin(A) * math.sin(B) * g) / 2])
    w2 = max(w2, np.abs(ev - want).max())
print("V2. principal values against cos^2((A-B)/2), cos^2((A+B)/2) and the one between: off by at most %.1e" % w2)
def pair_for(Kt):
    """a pair (cp, cm) whose ruler is the symmetric matrix Kt with principal values in (0, 1]"""
    ev, V = np.linalg.eigh(Kt); k2, k3, k1 = ev            # smallest, middle, largest
    d, s = math.acos(math.sqrt(k1)), math.acos(math.sqrt(k2)); A, B = s + d, s - d   # (A-B)/2 = d, (A+B)/2 = s
    if abs(math.sin(A) * math.sin(B)) < 1e-14:
        g = 1.0
    else:
        g = (1 + math.cos(A) * math.cos(B) - 2 * k3) / (math.sin(A) * math.sin(B))
    g = max(-1.0, min(1.0, g)); half = math.acos(g) / 2
    e1, e2 = V[:, 2], V[:, 0]                               # the axes of the largest and the smallest value span the plane of the two turns
    return A * (math.cos(half) * e1 + math.sin(half) * e2), B * (math.cos(half) * e1 - math.sin(half) * e2)
w3 = 0.0; w4 = 0.0
for _ in range(200):
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3))); ev = rng.uniform(0.05, 1.0, 3); Kt = Q @ np.diag(ev) @ Q.T
    cp, cm = pair_for(Kt); w3 = max(w3, np.abs(K_of(cp, cm) - Kt).max())
    fl = lambda sg: expm(-1j * sg * Gpair(cp, cm)); p = rng.uniform(-math.pi, math.pi, 3); E = R.energies(p, mu, fl); r, q = R.qr(p)
    w4 = max(w4, abs(math.sin(E.mean()) ** 2 - (math.sin(mu) ** 2 * r * r + q @ Kt @ q)))
print("    200 random rulers by direction (principal values 0.05 to 1, any axes): the pair built for each gives it back to %.1e; the walk's law with it off by at most %.1e" % (w3, w4))
OUT["V2"] = [w2, w3, w4]
print("V3. with the dwell (angle a = 0.25)")
a = 0.25; Dw = lambda sg: expm(-1j * sg * a * TS("x", "o")); OUT["V3"] = {}
cases = {"one direction": (np.array([0.3, 0.2, -0.25]), -np.array([0.3, 0.2, -0.25])), "across one direction": (np.array([0.2, -0.1, 0.3]), np.array([0.2, -0.1, 0.3])),
         "a general pair": (np.array([0.4, 0.1, -0.2]), np.array([-0.1, 0.3, 0.25]))}
for cname, (cp, cm) in cases.items():
    G = Gpair(cp, cm); K = K_of(cp, cm); Ksw = K_of(cm, cp)
    orders = {"half pair, dwell, half pair": lambda sg: expm(-1j * sg * G / 2) @ Dw(sg) @ expm(-1j * sg * G / 2),
              "pair then dwell": lambda sg: Dw(sg) @ expm(-1j * sg * G),
              "half dwell, pair, half dwell": lambda sg: expm(-1j * sg * a / 2 * TS("x", "o")) @ expm(-1j * sg * G) @ expm(-1j * sg * a / 2 * TS("x", "o"))}
    for oname, fl in orders.items():
        w = [0.0, 0.0]
        for _ in range(300):
            p = rng.uniform(-math.pi, math.pi, 3); E = R.energies(p, mu, fl); r, q = R.qr(p)
            w[0] = max(w[0], abs(math.sin(E.mean()) ** 2 - math.cos(a) ** 2 * (math.sin(mu) ** 2 * r * r + q @ K @ q))); w[1] = max(w[1], abs(E[1] - E[0]))
        E0 = R.energies((0, 0, 0), mu, fl).mean()
        OUT["V3"][cname + "; " + oname] = w + [math.sin(E0) - math.cos(a) * math.sin(mu)]
        print("  %s; %s: law cos^2 a (sin^2 mu r^2 + q.K.q) off by at most %.1e; spin states differ by at most %.1e; rest: sin E - cos a sin mu = %+.1e" % (cname, oname, w[0], w[1], math.sin(E0) - math.cos(a) * math.sin(mu)))
json.dump(OUT, open(os.path.join(HERE, "res_pair.json"), "w"), indent=1)
