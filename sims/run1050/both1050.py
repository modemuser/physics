"""Run 1050: the octonion product and the phase of a wave together (see lab_notes.md)."""
import os, json, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1042", "octo1042.py")).read().split("# O1")[0]
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
I8 = np.eye(8); names = ["1", "i", "j", "k", "(0,1)", "(0,i)", "(0,j)", "(0,k)"]
Rq = lambda q: np.array([qm(np.eye(4)[i], q) for i in range(4)]).T
Z4 = np.zeros((4, 4)); J = np.block([[Rq(np.array([0, 1., 0, 0])), Z4], [Z4, Rq(np.array([0, 1., 0, 0]))]])
L = [Lm(I8[n]) for n in range(8)]; R = [Rm(I8[n]) for n in range(8)]
# P1: J in terms of products of two flips
B = []; lab = []
for a in range(1, 8):
    for b in range(a + 1, 8):
        B.append((L[a] @ L[b]).reshape(-1)); lab.append("%s x %s" % (names[a], names[b]))
B = np.array(B).T; coef, res, rk, sv = np.linalg.lstsq(B, J.reshape(-1), rcond=None)
print("P1: J as a sum of products of two flips: misfit %.1e; the terms:" % np.abs(B @ coef - J.reshape(-1)).max())
for c, l in zip(coef, lab):
    if abs(c) > 1e-9:
        print("      %+.3f  %s" % (c, l))
OUT["P1"] = {l: float(c) for c, l in zip(coef, lab) if abs(c) > 1e-9}
single = [(n, s) for n in range(1, 8) for s, M in (("left", L[n]), ("right", R[n])) if np.abs(M - J).max() < 1e-12 or np.abs(M + J).max() < 1e-12]
print("    is J one multiplication by a unit, from the left or the right? %s" % (single if single else "no"))
# P2: generators of turns that respect the product: D(xy) = (Dx) y + x (Dy), D antisymmetric
pairs = [(a, b) for a in range(8) for b in range(a)]
def gen(a, b):
    G = np.zeros((8, 8)); G[a, b] = 1; G[b, a] = -1; return G
Gs = [gen(a, b) for a, b in pairs]
rows = []
for x in range(8):
    for y in range(8):
        xy = om(I8[x], I8[y])
        rows.append(np.array([G @ xy - om(G @ I8[x], I8[y]) - om(I8[x], G @ I8[y]) for G in Gs]).T)
Mat = np.vstack(rows); u, sv, vt = np.linalg.svd(Mat); null = vt[np.sum(sv > 1e-9):]
ders = [sum(c * G for c, G in zip(v, Gs)) for v in null]; OUT["P2"] = len(ders)
print("P2: turns that respect the product (generators): %d" % len(ders))


def commuting(ders, ops):
    rows = [np.concatenate([(D @ O - O @ D).reshape(-1) for O in ops]) for D in ders]; M = np.array(rows).T
    sv = np.linalg.svd(M, compute_uv=False); return len(ders) - int(np.sum(sv > 1e-9))


OUT["P3"] = commuting(ders, [J]); print("P3: of these, commuting with the phase J: %d" % OUT["P3"])
for label, ops in (("with multiplying by i from the left", [L[1]]), ("with the mass flip (0,1)", [L[4]]), ("with the dwell flip (0,i)", [L[5]]), ("with mass and dwell flips", [L[4], L[5]]),
                   ("with the move's i, j, k", [L[1], L[2], L[3]]), ("with J and the mass flip", [J, L[4]]), ("with J, mass and dwell", [J, L[4], L[5]])):
    OUT[label] = commuting(ders, ops); print("    commuting %-38s %d" % (label + ":", OUT[label]))
json.dump(OUT, open(os.path.join(HERE, "res_both.json"), "w"), indent=1)
