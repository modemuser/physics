"""Run 1037, second part: the angle between the two fours (see lab_notes.md)."""
import itertools, json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3)); E = np.array(STEPS, float); chi = E[:, 0] * E[:, 1] * E[:, 2]
SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex); I2 = np.eye(2)
P = lambda s, a: (I2 + a * s) / 2
vec = lambda s, a: np.linalg.eigh(a * s)[1][:, 1]
R = np.zeros((8, 8))
for i, e in enumerate(STEPS):
    R[i, STEPS.index(tuple(-c for c in e))] = 1
Ae = [P(SX, e[0]) @ P(SY, e[1]) @ P(SZ, e[2]) for e in STEPS]
a = np.array([vec(SX, e[0]) for e in STEPS]).T; bz = np.array([vec(SZ, e[2]) for e in STEPS])
g = np.array([vec(SX, e[0]).conj() @ Ae[i] @ vec(SZ, e[2]) for i, e in enumerate(STEPS)]); C = bz.conj() @ (a * g)
rng = np.random.default_rng(38); QS = rng.uniform(-np.pi, np.pi, (300, 3)); worst = 0.0
for p in QS:
    W = sum(np.exp(-1j * (p @ E[i])) * Ae[i] for i in range(8)); ev = np.linalg.eigvals(C @ np.diag(np.exp(-1j * E @ p)))
    ev = ev[np.argsort(-np.abs(ev))]; w = np.linalg.eigvals(W)
    worst = max(worst, min(abs(ev[0] - w[0]) + abs(ev[1] - w[1]), abs(ev[0] - w[1]) + abs(ev[1] - w[0])), np.abs(ev[2:]).max())
OUT["T1"] = float(worst); print("T1: the body's move as a walk of one number per link: its eigenvalues against W(p)'s and six zeros: %.1e" % worst)

worst = 0.0; unit = 0.0
for beta in (0.0, 0.3, np.pi / 4, -np.pi / 4, 1.0, np.pi / 2):
    v = np.exp(-1j * beta * chi / 2) / np.sqrt(8); Pv = np.outer(v, v.conj())
    for D in (0.0, 0.5, 1.7):
        for p in QS[:100]:
            W = np.diag(np.exp(1j * E @ p)) @ R @ (Pv - np.exp(1j * D) * (np.eye(8) - Pv)); ev = np.linalg.eigvals(W) * np.exp(-1j * D / 2)
            unit = max(unit, np.abs(np.abs(ev) - 1).max()); ph = np.angle(ev)
            c = np.cos(p).prod(); s = np.sin(p).prod(); Ew = np.arccos(np.clip(np.cos(D / 2) * (np.cos(beta) * c + np.sin(beta) * s), -1, 1))
            for t in (Ew, -Ew):
                worst = max(worst, np.abs(np.angle(np.exp(1j * (ph - t)))).min())
            # the other six: stuck at the two bounce phases
            rest = np.sort(np.abs(np.angle(np.exp(1j * (ph[:, None] - np.array([Ew, -Ew, D / 2 - np.pi / 2 + np.pi / 2, 0]))))).min(axis=1))
OUT["T2"] = float(worst); OUT["T2_unit"] = float(unit)
print("T2: pattern with the fours turned by beta passes, the rest bounce with D: phases against cos E = cos(D/2)(cos b ccc + sin b sss): %.1e; |eigenvalue| - 1: %.1e" % (worst, unit))
for beta in (0.0, 0.3, np.pi / 4):
    v = np.exp(-1j * beta * chi / 2) / np.sqrt(8); Pv = np.outer(v, v.conj())
    ev = np.linalg.eigvals(R @ (2 * Pv - np.eye(8))); print("   beta = %.4f, at rest, D = 0: phases" % beta, np.round(np.sort(np.angle(ev)), 4))
q = 0.5 * np.ones(3) / np.sqrt(3); c = np.cos(q).prod(); s = np.sin(q).prod()
for m in (np.pi / 4,):
    print("   |p| = 0.5 on a body diagonal: twisted rule at beta = pi/4: %.6f; body of mass pi/4: %.6f; mirror image %.6f" %
          (np.arccos(np.cos(np.pi / 4) * c + np.sin(np.pi / 4) * s), np.arccos(np.cos(m) * (c + s)), np.arccos(np.cos(m) * (c - s))))

# T3: the bound
best = {}
for nper, k in ((1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 4), (2, 8)):
    n = 8 * nper; top = 0.0
    for _ in range(4000):
        Q, _ = np.linalg.qr(rng.standard_normal((n, k)) + 1j * rng.standard_normal((n, k)))        # columns span what passes
        r = [Q[i * nper:(i + 1) * nper, :].conj().T for i in range(8)]                              # k x nper: part of link e
        coef = sum(np.trace(r[i] @ r[STEPS.index(tuple(-c for c in STEPS[i]))].conj().T) * np.conj((1 + 1j * chi[i]) / 8) for i in range(8)) / (k * 2 / 64 * 8)
        top = max(top, abs(coef))
    best[f"{nper} per link, rank {k}"] = float(top)
    print("T3: %d number(s) per link, %d pattern(s) passing: largest share of the body's law in P T P over 4000 random choices: %.4f (bound 1/sqrt2 = 0.7071)" % (nper, k, top))
v = np.exp(-1j * np.pi / 4 * chi / 2) / np.sqrt(8); r = [v[i].conj() for i in range(8)]
print("   the twisted pattern at beta = pi/4 reaches %.4f" % abs(sum(r[i] * np.conj(r[STEPS.index(tuple(-c for c in STEPS[i]))]) * np.conj((1 + 1j * chi[i]) / 8) for i in range(8)) / (2 / 64 * 8)))
OUT["T3"] = best
json.dump(OUT, open(os.path.join(HERE, "res_twist.json"), "w"), indent=1)
