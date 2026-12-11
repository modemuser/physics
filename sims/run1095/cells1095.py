"""Run 1095: tilts from turns of each part of the move (see lab_notes.md)."""
import math, json, sys, os
import numpy as np
sys.argv = [sys.argv[0]]
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1086", "frame1086.py")).read().split("rng = np.random.default_rng(7)")[0]; exec(src)
E3 = np.eye(3); rng = np.random.default_rng(11)
def frame_of(tau): Nf = np.array([E3[a] + np.cross(tau[a], E3[a]) for a in range(3)]); return Nf / np.linalg.norm(Nf, axis=1)[:, None]
def formula(tau):
    K = np.eye(3)
    for a in range(3):
        for b in range(3):
            if a != b: K[a, b] = (tau[a] - tau[b]) @ np.cross(E3[a], E3[b])
    return K
w = ws = 0.0
for _ in range(200):
    tau = 0.05 * rng.normal(size=(3, 3)); Nf = frame_of(tau); M, g = metric(0.0, 0.0, np.zeros(3), Nf); off = ~np.eye(3, dtype=bool); w = max(w, np.abs((g - formula(tau))[off]).max())
    mu, th, b = rng.uniform(0.1, 0.8), rng.uniform(0, 0.5), rng.normal(size=3) * 0.3; E, r, q = energies(rng.uniform(-1, 1, 3), mu, th, b, Nf); ws = max(ws, E[1] - E[0])
print("W1. 200 triples of turns of size 0.05: tilts against (tau_a - tau_b).(e_a x e_b): at most %.1e; spin states apart by at most %.1e (dwell, direction, mass on)" % (w, ws))
# the two rules, with a uniform slope G[a] = d_a b (rule A) or uniform second slope H[a] = d_a^2 b (rule B)
Rz = np.array([[0, -1, 0], [1, 0, 0], [0, 0, 1.0]])          # a quarter turn about z: x -> y, y -> -x
def turned(K): return Rz @ K @ Rz.T
def ruleA(G): return formula(G)                              # tau_a = slope along a
def ruleB(H): return formula(H)                              # tau_a = second slope along a
fa = fb = 0.0
for _ in range(100):
    G = 0.05 * rng.normal(size=(3, 3)); K = ruleA(G)
    G2 = np.array([Rz @ G[1], Rz @ (-G[0]), Rz @ G[2]])       # the same field seen after the quarter turn: slope along new x is old slope along y, along new y minus old x; b itself turns
    G2 = np.array([Rz @ G[1] * 0 + (Rz @ G[1]), -(Rz @ G[0]), Rz @ G[2]]); fa = max(fa, np.abs(ruleA(G2) - turned(K))[0, 1])
    H = 0.05 * rng.normal(size=(3, 3)); K = ruleB(H); H2 = np.array([Rz @ H[1], Rz @ H[0], Rz @ H[2]]); fb = max(fb, np.abs(ruleB(H2) - turned(K))[0, 1])
print("W2. rule A (difference of neighbours): x-y tilt after a quarter turn against the turned table: off by up to %.1e (tilts are about 5e-02)" % fa)
print("W3. rule B (second difference): the same: off by up to %.1e" % fb)
json.dump({"W1": [w, ws], "W2": fa, "W3": fb}, open("res.json", "w"))
