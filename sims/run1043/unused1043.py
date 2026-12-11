"""Run 1043: the flips along jl and kl join the waves at p and -p (see lab_notes.md)."""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1042", "octo1042.py")).read().split("# O1")[0]
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
rng = np.random.default_rng(44)
Lq = lambda q: np.array([qm(q, np.eye(4)[i]) for i in range(4)]).T
Rq = lambda q: np.array([qm(np.eye(4)[i], q) for i in range(4)]).T
Z4 = np.zeros((4, 4)); I8 = np.eye(8)
weyl = lambda p: qm(qm(np.array([np.cos(p[0]), -np.sin(p[0]), 0, 0]), np.array([np.cos(p[1]), 0, -np.sin(p[1]), 0])), np.array([np.cos(p[2]), 0, 0, -np.sin(p[2])]))
emb = lambda q: np.concatenate([q, np.zeros(4)])
U = {name: Lm(np.eye(8)[n]) for name, n in (("l", 4), ("il", 5), ("jl", 6), ("kl", 7))}
J = np.block([[Rq(np.array([0, 1., 0, 0])), Z4], [Z4, Rq(np.array([0, 1., 0, 0]))]])          # times i from the right
w = 0.0
for a in U:
    w = max(w, np.abs(U[a] @ U[a] + I8).max())
    for b in U:
        if a != b:
            w = max(w, np.abs(U[a] @ U[b] + U[b] @ U[a]).max())
cj = {a: (float(np.abs(U[a] @ J - J @ U[a]).max()), float(np.abs(U[a] @ J + J @ U[a]).max())) for a in U}
OUT["N1"] = dict(anticommute=float(w), with_phase=cj)
print("N1: the four flips square to -1 and anticommute: %.1e; with 'times i from the right': commute / anticommute (0 = yes):" % w)
for a in U:
    print("      %-2s  %.1e / %.1e" % (a, *cj[a]))


def step16(p, q):
    """the step on the waves at p and -p; q = (q0, ql, qi, qj, qk), Q = q0 + ql l + qi il + qj jl + qk kl"""
    Dg = q[0] * I8 + q[1] * U["l"] + q[2] * U["il"]; Of = q[3] * U["jl"] + q[4] * U["kl"]
    mv = np.block([[Lm(emb(weyl(p))), np.zeros((8, 8))], [np.zeros((8, 8)), Lm(emb(weyl(-p)))]])
    return np.block([[Dg, Of], [Of, Dg]]) @ mv


# a check of the 16 x 16 form against the walk on a small lattice would be the real test; here: sizes kept
p = rng.uniform(-1, 1, 3); S = step16(p, np.array([0.6, 0.3, 0.2, 0.5, 0.52]) / np.linalg.norm([0.6, 0.3, 0.2, 0.5, 0.52]))
print("    the step on the pair keeps sizes: %.1e" % np.abs(S.T @ S - np.eye(16)).max())
cands = {"cos(a)(ccc+sss)": lambda c, s: c + s, "cos(a)(ccc-sss)": lambda c, s: c - s, "cos(a) ccc": lambda c, s: c, "cos(a) sqrt(ccc^2+sss^2)": lambda c, s: np.sqrt(c * c + s * s)}
for label, qfun in (("N2: flip along jl alone", lambda a, mu: (np.cos(a), 0, 0, np.sin(a), 0)),
                    ("    flip along kl alone", lambda a, mu: (np.cos(a), 0, 0, 0, np.sin(a))),
                    ("N3: mass along l and flip along jl", lambda a, mu: (np.cos(a) * np.cos(mu), np.cos(a) * np.sin(mu), 0, np.sin(a), 0)),
                    ("    flips along il and jl", lambda a, mu: (np.cos(a) * np.cos(mu), 0, np.cos(a) * np.sin(mu), np.sin(a), 0)),
                    ("    all four", lambda a, mu: (np.cos(a) * np.cos(mu), np.cos(a) * np.sin(mu) * 0.6, np.cos(a) * np.sin(mu) * 0.8, np.sin(a) * 0.6, np.sin(a) * 0.8))):
    miss = {k: 0.0 for k in cands}; deg = set(); example = None
    for _ in range(200):
        p = rng.uniform(-1.5, 1.5, 3); a = rng.uniform(0.1, 1.4); mu = rng.uniform(0.1, 1.4); q = np.array(qfun(a, mu))
        ph = np.sort(np.abs(np.angle(np.linalg.eigvals(step16(p, q))))); c = np.cos(p).prod(); s = np.sin(p).prod()
        deg.add(len(np.unique(np.round(ph, 9))))
        for k, f in cands.items():
            E = np.arccos(np.clip(q[0] * f(c, s), -1, 1)); miss[k] = max(miss[k], np.abs(ph - E).min())   # is this phase present at all
        # the exact law found: two phases, from the part of Q that keeps p and the part that turns it
        Ek = np.arccos(np.clip(q[0] * c + np.array([1, -1]) * np.sqrt((q[0] ** 2 + q[1] ** 2 + q[2] ** 2) * 0 + (1 - q[3] ** 2 - q[4] ** 2)) * 0, -1, 1))
        if example is None:
            example = (p, q, np.unique(np.round(ph, 6)), c, s)
    OUT[label.strip()] = dict(miss=miss, distinct=sorted(deg))
    print("%s: distinct phases per momentum %s; is the phase of each law among them (largest miss): %s" % (label, sorted(deg), ", ".join("%s %.1e" % kv for kv in miss.items())))
    p, q, phs, c, s = example
    print("      example: q0 = %.4f, ccc = %.4f, sss = %.4f, phases %s; cos of them %s" % (q[0], c, s, phs, np.round(np.cos(phs), 6)))
json.dump(OUT, open(os.path.join(HERE, "res_unused.json"), "w"), indent=1)
