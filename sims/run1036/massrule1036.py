"""Run 1036: an angle on everything that bounces (see lab_notes.md). usage: massrule1036.py"""
import itertools, json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3)); E = np.array(STEPS, float); chi = E[:, 0] * E[:, 1] * E[:, 2]
P0 = np.full((8, 8), 1 / 8); P3 = np.outer(chi, chi) / 8
R = np.zeros((8, 8))
for i, e in enumerate(STEPS):
    R[i, STEPS.index(tuple(-c for c in e))] = 1


def step(q, passes, D, links=E, rev=R):
    """go one link and be counted from the other end; what passes passes, the rest bounces with the phase e^{iD}"""
    n = len(links); A = np.diag(np.exp(1j * links @ q)) @ rev
    return A @ (passes - np.exp(1j * D) * (np.eye(n) - passes)), A


rng = np.random.default_rng(13); QS = rng.uniform(-np.pi, np.pi, (300, 3))
for name, passes, law in (("the field", P0, lambda c, s: c), ("two fours apart", P0 + P3, lambda c, s: np.sqrt(c * c + s * s))):
    for D in (0.2, 0.7, 2.0, np.pi):
        worst = 0.0
        for q in QS:
            W, _ = step(q, passes, D); ph = np.angle(np.linalg.eigvals(W) * np.exp(-1j * D / 2))
            c = np.cos(q).prod(); s = np.sin(q).prod(); Ew = np.arccos(np.clip(np.cos(D / 2) * law(c, s), -1, 1))
            for target in ((Ew, -Ew) if name == "the field" else (Ew, -Ew, np.pi - Ew, -np.pi + Ew)):
                worst = max(worst, np.abs(np.angle(np.exp(1j * (ph - target)))).min())
        OUT[f"{name}_D{D:.2f}"] = worst
        print(f"{name}, angle {D:.4f} on all that bounces: the travelling phases against D/2 +- arccos(cos(D/2) x the massless law): largest miss {worst:.1e}")
# the identity between the steps
def identity(q, passes, D, links=E, rev=R):
    W, A = step(q, passes, D, links, rev); W0, _ = step(q, passes, 0.0, links, rev); z = np.exp(1j * D / 2)
    V = W / z
    return np.abs(V + np.linalg.inv(V) - np.cos(D / 2) * (W0 + np.linalg.inv(W0))).max()
w8 = max(identity(q, pz, D) for q in QS[:40] for pz in (P0, P0 + P3) for D in (0.3, 1.1, 2.9))
D27 = np.array(list(itertools.product((-2, 0, 2), repeat=3)), float); R27 = np.zeros((27, 27))
for i, d in enumerate(D27):
    R27[i, int(np.argmin(np.abs(D27 + d).sum(axis=1)))] = 1
w27 = 0.0
for _ in range(20):
    k = rng.integers(1, 20); Qm, _ = np.linalg.qr(rng.standard_normal((27, k))); passes = Qm @ Qm.T       # a random choice of what passes
    w27 = max(w27, max(identity(q, passes, D, D27, R27) for q in QS[:10] for D in (0.4, 1.7)))
OUT["identity_8"] = float(w8); OUT["identity_27"] = float(w27)
print(f"the identity between the steps, e^(-iD/2) W + inverse = cos(D/2) (W0 + inverse): eight links {w8:.1e}; 27 links, random choices of what passes {w27:.1e}")
# against paper II's body and its mirror image
SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex); I2 = np.eye(2)
def body(p, mu, mirror):
    e = lambda sg, a: np.cos(a) * I2 - 1j * np.sin(a) * sg
    w = e(SX, p[0]) @ e(SY, p[1]) @ e(SZ, p[2]) if not mirror else e(SZ, p[2]) @ e(SY, p[1]) @ e(SX, p[0]); Z = np.zeros((2, 2))
    st = np.block([[np.cos(mu) * I2, -np.sin(mu) * I2], [np.sin(mu) * I2, np.cos(mu) * I2]]) @ np.block([[w, Z], [Z, w.conj().T]])
    return float(np.abs(np.angle(np.linalg.eigvals(st))).min())
worst = 0.0
for q in QS[:100]:
    for m in (0.1, 0.5, 1.2):
        W, _ = step(q, P0, 2 * m); ph = np.angle(np.linalg.eigvals(W) * np.exp(-1j * m)); c = np.cos(q).prod()
        Ef = np.arccos(np.cos(m) * c)
        worst = max(worst, abs(np.cos(Ef) - (np.cos(body(q, m, False)) + np.cos(body(q, m, True))) / 2), np.abs(np.abs(ph) - Ef).min())
OUT["mean_of_body_and_mirror"] = float(worst)
print(f"the field with a mass: cos of its phase against the mean of the cosines of the body's and its mirror image's: largest difference {worst:.1e}")
q = np.array([0.5, 0.5, 0.0]) / np.sqrt(2) * 0.5
print("on a face diagonal, |p| = 0.5, mass 0.3: the field with a mass %.4f; paper II's body %.4f" % (np.arccos(np.cos(0.3) * np.cos(q).prod()), body(q, 0.3, False)))
json.dump(OUT, open(os.path.join(HERE, "res_massrule.json"), "w"), indent=1)
