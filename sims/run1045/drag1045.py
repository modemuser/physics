"""Run 1045: which hop's phase drags (see lab_notes.md)."""
import itertools, json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3)); E8 = np.array(STEPS, float); chi = E8[:, 0] * E8[:, 1] * E8[:, 2]
R8 = np.zeros((8, 8))
for i, e in enumerate(STEPS):
    R8[i, STEPS.index(tuple(-c for c in e))] = 1
X = np.diag(chi).astype(complex); I8 = np.eye(8); G = np.zeros((8, 8))
for i in range(8):
    for j in range(8):
        if chi[i] == chi[j]:
            G[i, j] = 0.5
G -= I8
hop = lambda p: np.diag(np.exp(1j * E8 @ p)) @ R8


def step(p, mu, th, eps, which):
    """move hop, mass hop, dwell hop, each at p or at p shifted by eps along x"""
    sh = p - np.array([eps, 0, 0]); Am, Ama, Ad = (hop(sh if c in which else p) for c in "MmD")
    return Am @ G @ (np.cos(th) * np.cos(mu) * I8 - 1j * np.cos(th) * np.sin(mu) * Ama + np.sin(th) * X @ Ad)


def law(p, mu, th):
    c = np.cos(p).prod(); s = np.sin(p).prod(); return np.arcsin(np.sqrt(np.cos(th) ** 2 * np.cos(mu) ** 2 * (1 - c * c - s * s) + np.cos(th) ** 2 * np.sin(mu) ** 2))


def phase(p, mu, th, eps, which):
    ev = np.linalg.eigvals(step(p, mu, th, eps, which)); ph = np.angle(ev); E0 = law(p, mu, th)
    return ph[np.argmin(np.abs(ph - E0))], np.abs(np.abs(ev) - 1).max()


cands = {"C1 all three": "MmD", "C6 mass and dwell": "mD", "C7 dwell only": "D", "C8 mass only": "m", "C9 move only": "M"}
th = 0.45; eps = 1e-3; rng = np.random.default_rng(46)
# G1
w = 0.0
for _ in range(100):
    p = rng.uniform(-1, 1, 3); mu = rng.uniform(0, 1); e = rng.uniform(-0.3, 0.3)
    w = max(w, abs(phase(p, mu, th, e, "MmD")[0] - law(p - np.array([e, 0, 0]), mu, th)))
OUT["G1"] = float(w); print("G1: the phase on all three hops against the law at the shifted momentum: %.1e" % w)
for mu in (0.0, 0.3):
    print("mass %.1f, dwell angle %.2f (light's speed %.3f): change of the phase per unit eps, momentum p along +x / along -x" % (mu, th, np.cos(th)))
    for name, which in cands.items():
        row = []; unit = 0.0
        for pn in (0.02, 0.05, 0.1, 0.2, 0.4):
            d = []
            for sg in (1, -1):
                p = np.array([sg * pn, 0.0, 0.0]); a, u1 = phase(p, mu, th, eps, which); b, u2 = phase(p, mu, th, -eps, which); d.append((a - b) / (2 * eps)); unit = max(unit, u1, u2)
            row.append(d)
        OUT[f"{name} mu{mu}"] = row
        print("   %-18s " % name + "  ".join("%+.4f/%+.4f" % tuple(r) for r in row) + "   (sizes kept %.0e)" % unit)
print("   (momenta 0.02, 0.05, 0.1, 0.2, 0.4.  A drag by the flow V per unit eps would read +V p / -V p; a shift reads -speed / +speed.)")
# across the flow
print("light, momentum 0.1 along y (across the flow): change per unit eps")
for name, which in cands.items():
    p = np.array([0.0, 0.1, 0.0]); print("   %-18s %+.5f" % (name, (phase(p, 0.0, th, eps, which)[0] - phase(p, 0.0, th, -eps, which)[0]) / (2 * eps)))
json.dump(OUT, open(os.path.join(HERE, "res_drag.json"), "w"), indent=1)
