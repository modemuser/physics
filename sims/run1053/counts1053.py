"""Run 1053: the body's three counts on its links (see lab_notes.md)."""
import os, json, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1042", "octo1042.py")).read().split("# O1")[0]
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
I8 = np.eye(8); L = [Lm(I8[n]) for n in range(8)]; J = -L[6] @ L[7]; Z = -L[1] @ L[2] @ L[3]; Mir = [L[a + 1] @ L[6] @ L[7] for a in range(3)]
STEPS = list(itertools.product((1, -1), repeat=3)); Ev = np.array(STEPS, float); A_e = []
for e in STEPS:
    Px, Py, Pz = ((I8 + e[a] * Mir[a]) / 2 for a in range(3)); A_e.append((I8 + Z) / 2 @ Px @ Py @ Pz + (I8 - Z) / 2 @ Pz @ Py @ Px)
weyl = lambda p: qm(qm(np.array([np.cos(p[0]), -np.sin(p[0]), 0, 0]), np.array([np.cos(p[1]), 0, -np.sin(p[1]), 0])), np.array([np.cos(p[2]), 0, 0, -np.sin(p[2])]))
emb = lambda q: np.concatenate([q, np.zeros(4)])
Elaw = lambda p, mu: np.arccos(np.clip(np.cos(mu) * weyl(p)[0], -1, 1))


def speed(p, mu, h=1e-6):
    return np.array([(Elaw(p + h * np.eye(3)[a], mu) - Elaw(p - h * np.eye(3)[a], mu)) / (2 * h) for a in range(3)])


def waves(p, mu):
    Q = np.cos(mu) * I8 + np.sin(mu) * L[4]; S = Q @ Lm(emb(weyl(p))); ev, vec = np.linalg.eig(S); E = Elaw(p, mu)
    V = vec[:, np.abs(ev - np.exp(-1j * E)) < 1e-8]; W = (I8 - 1j * J) / 2 @ V; u, sv, _ = np.linalg.svd(W); return u[:, :len(sv)][:, sv > 1e-8], Q, S


def counts(p, mu, psi):
    """one step: shares along the eight links; two steps: shares along the 64 pairs of links"""
    B, Q, S = waves(p, mu); parts = [Q @ A_e[n] * np.exp(-1j * (p @ Ev[n])) for n in range(8)]
    new = S @ psi; sh = np.array([np.real(np.vdot(new, parts[n] @ psi)) for n in range(8)])
    c0 = sh.sum(); c1 = Ev.T @ sh; c2 = np.einsum("n,ni,nj->ij", sh, Ev, Ev)
    new2 = S @ new; sh2 = np.array([[np.real(np.vdot(new2, parts[b] @ parts[a] @ psi)) for b in range(8)] for a in range(8)])
    d = Ev[:, None, :] + Ev[None, :, :]; t0 = sh2.sum(); t1 = np.einsum("ab,abi->i", sh2, d) / 2; t2 = np.einsum("ab,abi,abj->ij", sh2, d, d) / 4
    return c0, c1, c2, t0, t1, t2, float(np.abs(sum(parts) - S).max())


rng = np.random.default_rng(53); w = dict(b0=0.0, b1=0.0, b2s=0.0, b2m=0.0, b3s=0.0, b3m=0.0, t1=0.0, parts=0.0)
for _ in range(300):
    p = rng.uniform(-1.2, 1.2, 3); mu = rng.uniform(0.0, 1.2); B, Q, S = waves(p, mu); v = speed(p, mu); vv = np.outer(v, v); off = ~np.eye(3, dtype=bool)
    res = []
    for k in range(2):
        r = counts(p, mu, B[:, k]); res.append(r); w["parts"] = max(w["parts"], r[6])
        w["b0"] = max(w["b0"], abs(r[0] - 1), abs(r[3] - 1)); w["b1"] = max(w["b1"], np.abs(r[1] - v).max()); w["t1"] = max(w["t1"], np.abs(r[4] - v).max())
        w["b2s"] = max(w["b2s"], np.abs((r[2] - vv)[off]).max()); w["b3s"] = max(w["b3s"], np.abs(r[5] - vv).max())
    m2 = (res[0][2] + res[1][2]) / 2; m3 = (res[0][5] + res[1][5]) / 2
    w["b2m"] = max(w["b2m"], np.abs((m2 - vv)[off]).max()); w["b3m"] = max(w["b3m"], np.abs(m3 - vv).max())
OUT["worst"] = {k: float(x) for k, x in w.items()}
print("the eight parts add up to the step: %.1e" % w["parts"])
print("B0: count 0 - 1, one and two steps: %.1e" % w["b0"])
print("B1: count 1 - speed, every state: one step %.1e, two steps (per step) %.1e" % (w["b1"], w["t1"]))
print("B2: one step, i not j: count 2 - v_i v_j: single states %.2e, mean over the two spin states %.2e" % (w["b2s"], w["b2m"]))
print("B3: two steps, sum of d_i d_j x share / 4 - v_i v_j, all six: single states %.2e, mean over spin %.2e" % (w["b3s"], w["b3m"]))
np.set_printoptions(precision=4, suppress=True)
for mu, p in ((0.0, np.array([0.3, 0.2, 0.1])), (0.3, np.array([0.3, 0.2, 0.1])), (0.3, np.array([0.05, 0.03, 0.02])), (0.3, np.zeros(3))):
    B, Q, S = waves(p, mu); v = speed(p, mu); r = [counts(p, mu, B[:, k]) for k in range(2)]; E = Elaw(p, mu)
    print("mass %.1f, p = %s: phase per step %.4f, speed %s" % (mu, p, E, v))
    print("   one step, count 2 (mean over spin):\n%s\n   two steps, count 2 / 4 (mean over spin):\n%s\n   v v:\n%s" % ((r[0][2] + r[1][2]) / 2, (r[0][5] + r[1][5]) / 2, np.outer(v, v)))
    tr = np.trace((r[0][5] + r[1][5]) / 2)
    print("   B4: E x (1 + trace of the two-step count) = %.5f;  E (1 + v^2) = %.5f;  E + p.v = %.5f;  E x count 1 = %s, p = %s" % (E * (1 + tr), E * (1 + v @ v), E + p @ v, E * r[0][1], p))
json.dump(OUT, open(os.path.join(HERE, "res_counts.json"), "w"), indent=1)
