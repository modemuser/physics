"""Run 1039: the ruler as a rule (see lab_notes.md)."""
import itertools, json, os
import numpy as np
from scipy.linalg import expm
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3)); E8 = np.array(STEPS, float); chi = E8[:, 0] * E8[:, 1] * E8[:, 2]
P0 = np.full((8, 8), 1 / 8); P3 = np.outer(chi, chi) / 8
R8 = np.zeros((8, 8))
for i, e in enumerate(STEPS):
    R8[i, STEPS.index(tuple(-c for c in e))] = 1
D27 = np.array(list(itertools.product((-2, 0, 2), repeat=3)), float); R27 = np.zeros((27, 27))
for i, d in enumerate(D27):
    R27[i, int(np.argmin(np.abs(D27 + d).sum(axis=1)))] = 1
rng = np.random.default_rng(39)


def setup(kind, p):
    if isinstance(kind, str) and kind == "field":
        return np.diag(np.exp(1j * E8 @ p)) @ R8, 2 * P0 - np.eye(8)
    if isinstance(kind, str) and kind == "two fours":
        return np.diag(np.exp(1j * E8 @ p)) @ R8, 2 * (P0 + P3) - np.eye(8)
    return np.diag(np.exp(1j * D27 @ p)) @ R27, 2 * kind - np.eye(27)


flip = lambda J, a: np.cos(a) * np.eye(len(J)) - 1j * np.sin(a) * J


def match(phases, targets):
    """every target phase is among the phases"""
    return max(np.abs(np.angle(np.exp(1j * (phases - t)))).min() for t in targets)


def nus(A, G):
    """the travelling phases nu0 of W0 (not 0 or pi)"""
    ph = np.angle(np.linalg.eigvals(A @ G)); return [x for x in ph if 1e-6 < abs(x) < np.pi - 1e-6 and x > 0]


kinds = ["field", "two fours"] + [(lambda Q: Q @ Q.T)(np.linalg.qr(rng.standard_normal((27, k)))[0]) for k in (1, 3, 7)]
w1 = w2 = 0.0
for kind in kinds:
    for _ in range(40):
        p = rng.uniform(-np.pi, np.pi, 3); A, G = setup(kind, p); th = rng.uniform(0.05, 1.4)
        T = A @ G @ flip(G, th) @ A @ G @ flip(G, -th); ph = np.angle(np.linalg.eigvals(T))
        for nu in nus(A, G):
            E = np.arcsin(np.cos(th) * np.sin(nu)); w1 = max(w1, match(ph, (2 * E, -2 * E)))
            V = A @ G @ flip(A, th); w2 = max(w2, match(np.angle(np.linalg.eigvals(V)), (np.arccos(np.cos(th) * np.cos(nu)),)))
OUT["U1"] = float(w1); OUT["U2"] = float(w2)
print("U1: the flip about Gamma, +theta and -theta in turn: sin E = cos(theta) sin(nu0): largest miss %.1e (8 links: field, two fours; 27 links, random)" % w1)
print("U2: the flip about A the same at every step: cos E = cos(a) cos(nu0): largest miss %.1e" % w2)


def variants(A, G, mu, th):
    W0 = A @ G; out = {}
    for name, mk in (("V1 both about Gamma", lambda s: W0 @ flip(G, mu + s * th)),
                     ("V2 half mass G, dwell A, half mass G", lambda s: W0 @ flip(G, mu / 2) @ flip(A, s * th) @ flip(G, mu / 2)),
                     ("V3 half mass A, dwell G, half mass A", lambda s: W0 @ flip(A, mu / 2) @ flip(G, s * th) @ flip(A, mu / 2)),
                     ("V4 mass G, dwell A", lambda s: W0 @ flip(G, mu) @ flip(A, s * th))):
        ph = np.angle(np.linalg.eigvals(mk(1) @ mk(-1))) / 2; out[name] = ph
    return out


print("U3: with a mass. The field's rule; phase per step E (the branch nearest the adopted law), and the adopted law")
rows = []
for mu, th, pn in ((0.02, 0.02, 0.02), (0.1, 0.1, 0.1), (0.3, 0.2, 0.5), (0.3, 0.2, 0.0), (1.0, 0.5, 0.5)):
    for dname, d in (("axis", (1, 0, 0)), ("body", (1, 1, 1))):
        p = pn * np.array(d, float) / np.linalg.norm(d); A, G = setup("field", p); nu = np.arccos(np.cos(p).prod())
        Ead = np.arcsin(np.cos(th) * np.sin(np.arccos(np.cos(mu) * np.cos(nu)))); r = dict(mu=mu, theta=th, p=pn, dir=dname, adopted=float(Ead))
        for name, ph in variants(A, G, mu, th).items():
            cand = np.concatenate([ph, ph + np.pi, ph - np.pi]); r[name[:2]] = float(cand[np.argmin(np.abs(cand - Ead))])
        rows.append(r)
        print("   mu %.2f theta %.2f |p| %.2f %-4s: adopted %.6f   V1 %.6f   V2 %.6f   V3 %.6f   V4 %.6f" % (mu, th, pn, dname, Ead, r["V1"], r["V2"], r["V3"], r["V4"]))
OUT["U3"] = rows
# exact laws tried
wV1 = wV2 = wV3 = 0.0
for _ in range(300):
    p = rng.uniform(-1.5, 1.5, 3); A, G = setup("field", p); nu = np.arccos(np.cos(p).prod()); mu = rng.uniform(0.05, 1.4); th = rng.uniform(0.05, 1.4)
    v = variants(A, G, mu, th)
    # V1: two flips about one axis: cos 2E = cos(2mu) cos^2(nu) - sin^2(nu) cos(2 theta) ... tried forms
    c2 = np.cos(2 * mu) * np.cos(nu) ** 2 - np.sin(nu) ** 2 * np.cos(2 * th) ; c2 = np.cos(nu) ** 2 * np.cos(2 * mu) - np.sin(nu) ** 2 * np.cos(2 * th)
    wV1 = max(wV1, match(v["V1 both about Gamma"] * 2, (np.arccos(np.clip(c2, -1, 1)),)))
    Ead = np.arcsin(np.cos(th) * np.sin(np.arccos(np.cos(mu) * np.cos(nu))))
    wV2 = max(wV2, match(v["V2 half mass G, dwell A, half mass G"] * 2, (2 * Ead,))); wV3 = max(wV3, match(v["V3 half mass A, dwell G, half mass A"] * 2, (2 * Ead,)))
OUT["V1_form"] = float(wV1); OUT["V2_adopted"] = float(wV2); OUT["V3_adopted"] = float(wV3)
print("   V1 against cos 2E = cos^2(nu0) cos(2 mu) - sin^2(nu0) cos(2 theta): %.1e;  V2 against the adopted law: %.1e;  V3 against it: %.1e" % (wV1, wV2, wV3))
json.dump(OUT, open(os.path.join(HERE, "res_ruler.json"), "w"), indent=1)
