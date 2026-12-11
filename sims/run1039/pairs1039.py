"""Run 1039, second part: two pairs, the twist as the second axis (see lab_notes.md)."""
import itertools, json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3)); E8 = np.array(STEPS, float); chi = E8[:, 0] * E8[:, 1] * E8[:, 2]
P0 = np.full((8, 8), 1 / 8); P3 = np.outer(chi, chi) / 8; X = np.diag(chi).astype(complex); I8 = np.eye(8)
R8 = np.zeros((8, 8))
for i, e in enumerate(STEPS):
    R8[i, STEPS.index(tuple(-c for c in e))] = 1
G = 2 * (P0 + P3) - I8
flip = lambda J, a: np.cos(a) * I8 - 1j * np.sin(a) * J
rng = np.random.default_rng(40)
for name, J in (("X", X), ("X Gamma", X @ G)):
    print("%-8s squares to one: %.1e; commutes with Gamma: %.1e" % (name, np.abs(J @ J - I8).max(), np.abs(J @ G - G @ J).max()))


def trav(W, n=4):
    """phases of the eigenvalues that are not stuck (drop those within 1e-7 of each other in big groups): return all"""
    return np.angle(np.linalg.eigvals(W))


def has(ph, E, quarter):
    """is +-E (or with a quarter turn: pi/2 +- E, -pi/2 +- E) among the phases"""
    ts = (E, -E) if not quarter else (np.pi / 2 - E, -np.pi / 2 + E, np.pi / 2 + E, -np.pi / 2 - E)
    return min(np.abs(np.angle(np.exp(1j * (ph - t)))).min() for t in ts)


def steps(A, mu, th):
    W0 = A @ G; J1 = X @ G; J2 = 1j * X @ A
    return {"a  mass G, dwell XG": W0 @ flip(G, mu) @ flip(J1, th),
            "b  half mass G, dwell XG, half": W0 @ flip(G, mu / 2) @ flip(J1, th) @ flip(G, mu / 2),
            "c  mass G, dwell iXA": W0 @ flip(G, mu) @ flip(J2, th),
            "d  half mass G, dwell iXA, half": W0 @ flip(G, mu / 2) @ flip(J2, th) @ flip(G, mu / 2),
            "e  mass G, dwell X": W0 @ flip(G, mu) @ flip(X, th),
            "f  half mass A, dwell XG, half": W0 @ flip(A, mu / 2) @ flip(J1, th) @ flip(A, mu / 2),
            "g  half mass A, dwell iXA, half": W0 @ flip(A, mu / 2) @ flip(J2, th) @ flip(A, mu / 2)}


# U4
w = 0.0
for _ in range(200):
    p = rng.uniform(-1.5, 1.5, 3); A = np.diag(np.exp(1j * E8 @ p)) @ R8; th = rng.uniform(0.05, 1.4)
    c = np.cos(p).prod(); s = np.sin(p).prod(); nu = np.arccos(np.sqrt(c * c + s * s)); E = np.arcsin(np.cos(th) * np.sin(nu))
    w = max(w, has(trav(A @ G @ flip(X @ G, th)), E, True))
OUT["U4"] = float(w); print("U4: no mass, flip about X Gamma the same at every step: sin E = cos(theta) sin(nu0) with a quarter turn: %.1e" % w)
# U5
print("U5: with a mass: is the adopted law among the phases (plain / with a quarter turn)? largest miss over 200 momenta and angles; and at rest")
res = {}
for key in steps(I8, 0.1, 0.1):
    wp = wq = 0.0; unit = 0.0
    for _ in range(200):
        p = rng.uniform(-1.5, 1.5, 3); A = np.diag(np.exp(1j * E8 @ p)) @ R8; th = rng.uniform(0.05, 1.4); mu = rng.uniform(0.05, 1.4)
        c = np.cos(p).prod(); s = np.sin(p).prod(); nu = np.arccos(np.sqrt(c * c + s * s)); E = np.arcsin(np.cos(th) * np.sin(np.arccos(np.cos(mu) * np.cos(nu))))
        ev = np.linalg.eigvals(steps(A, mu, th)[key]); unit = max(unit, np.abs(np.abs(ev) - 1).max()); ph = np.angle(ev)
        wp = max(wp, has(ph, E, False)); wq = max(wq, has(ph, E, True))
    ph0 = np.sort(np.angle(np.linalg.eigvals(steps(R8.astype(complex), 0.3, 0.2)[key])))
    res[key] = (float(wp), float(wq))
    print("   %-34s plain %.1e   quarter turn %.1e   sizes kept %.0e   at rest (mu 0.3, theta 0.2): %s" % (key, wp, wq, unit, np.round(ph0, 4)))
print("   adopted at rest: arcsin(cos(0.2) sin(0.3)) = %.4f; pi/2 minus it = %.4f" % (np.arcsin(np.cos(0.2) * np.sin(0.3)), np.pi / 2 - np.arcsin(np.cos(0.2) * np.sin(0.3))))
OUT["U5"] = res
json.dump(OUT, open(os.path.join(HERE, "res_pairs.json"), "w"), indent=1)
