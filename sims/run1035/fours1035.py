"""Run 1035: the turning rule that carries two fields, and the eight links as two fours (see lab_notes.md).
usage: fours1035.py"""
import itertools, json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
STEPS = list(itertools.product((1, -1), repeat=3)); E = np.array(STEPS, float); chi = E[:, 0] * E[:, 1] * E[:, 2]
pats = {"all equal": [np.ones(8)], "direction": [E[:, i] for i in range(3)], "two directions": [E[:, 0] * E[:, 1], E[:, 0] * E[:, 2], E[:, 1] * E[:, 2]], "three": [chi]}
P = {k: sum(np.outer(v, v) / 8 for v in vs) for k, vs in pats.items()}
R = np.zeros((8, 8))
for i, e in enumerate(STEPS):
    R[i, STEPS.index(tuple(-c for c in e))] = 1
X = np.diag(chi)


def rule(lam):
    return sum(l * P[k] for l, k in zip(lam, P))


def W(q, lam):
    return np.diag(np.exp(1j * E @ q)) @ R @ rule(lam)


rng = np.random.default_rng(11); OUT = {}
# 2: the two-field rule is "twice the mean of your own four minus yourself"
fours = np.zeros((8, 8))
for i in range(8):
    for j in range(8):
        if chi[i] == chi[j]:
            fours[i, j] = 2 / 4
fours -= np.eye(8)
OUT["rule_is_two_fours"] = float(np.abs(fours - rule((1, -1, -1, 1))).max())
print(f"the rule (+, -, -, +) against 'twice the mean of your own four minus yourself': largest difference {OUT['rule_is_two_fours']:.1e}")
print("the two fours:", [STEPS[i] for i in range(8) if chi[i] > 0], "and", [STEPS[i] for i in range(8) if chi[i] < 0])
# 3: the twist
QS = rng.uniform(-np.pi, np.pi, (200, 3))
OUT["twist_two"] = float(max(np.abs(X @ W(q, (1, -1, -1, 1)) @ X + W(q, (1, -1, -1, 1))).max() for q in QS))
OUT["twist_field"] = float(max(np.abs(X @ W(q, (1, -1, -1, -1)) @ X - W(q, (1, 1, 1, -1))).max() for q in QS))
print(f"the twist turns the two-field rule's step into minus itself: {OUT['twist_two']:.1e}; the field's step into the step of (+, +, +, -): {OUT['twist_field']:.1e}")
# 4: the law
worst = 0.0; worst_t = 0.0
for q in QS:
    ph = np.angle(np.linalg.eigvals(W(q, (1, -1, -1, 1))))
    c = np.cos(q).prod(); s = np.sin(q).prod(); nu = np.arccos(np.sqrt(c * c + s * s))
    for target in (nu, -nu, np.pi - nu, -np.pi + nu):
        worst = max(worst, np.abs(np.angle(np.exp(1j * (ph - target)))).min())
    t4 = np.mean([np.exp(1j * (q @ E[i])) for i in range(8) if chi[i] > 0])
    worst_t = max(worst_t, abs(abs(t4) - np.sqrt(c * c + s * s)))
OUT["law"] = float(worst); OUT["tetra"] = float(worst_t)
print(f"the four travelling phases are +-nu and pi +- nu with cos^2 nu = (ccc)^2 + (sss)^2: largest miss {worst:.1e} over 200 momenta")
print(f"cos nu is the size of the mean of e^(i p.e) over one four: {worst_t:.1e}")
q = np.array([0.5, 0.5, 0.5]) / np.sqrt(3) * 1.0; c = np.cos(q).prod(); s = np.sin(q).prod()
print(f"|p| = 0.5 along a body diagonal: field {np.arccos(c):.4f}; two-field rule {np.arccos(np.sqrt(c * c + s * s)):.4f}; body {np.arccos(c + s):.4f}; mirror image {np.arccos(c - s):.4f}")
json.dump(OUT, open(os.path.join(HERE, "res_fours.json"), "w"), indent=1)
