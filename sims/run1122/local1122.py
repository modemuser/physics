"""Run 1122: offsets from the field's own pattern, for point masses (see lab_notes.md)."""
import numpy as np
rng = np.random.default_rng(4)
def field(x, bodies):
    """U, slope g, second slopes H, and their rates of change in time, for bodies (mass, place, velocity)"""
    U = 0.0; g = np.zeros(3); H = np.zeros((3, 3)); dU = 0.0; dg = np.zeros(3)
    for m_, c, V in bodies:
        d = x - c; r = np.linalg.norm(d); Ui = m_ / r; gi = -m_ * d / r ** 3; Hi = m_ * (3 * np.outer(d, d) / r ** 5 - np.eye(3) / r ** 3)
        U += Ui; g += gi; H += Hi; dU += -V @ gi; dg += -Hi @ V
    return U, g, H, dU, dg
h = lambda U: 4 * U                       # first order; the point here is the direction and weighting
print("N1. one body moving along z; rule (1): drag along V over the wanted drag, at angles between V and the line to the body")
V = np.array([0.0, 0.0, 1.0]); body = [(1.0, np.zeros(3), V)]
for deg in (0, 30, 45, 60, 90):
    a = np.radians(deg); x = 10 * np.array([np.sin(a), 0, np.cos(a)]); U, g, H, dU, dg = field(x, body); n = g / np.linalg.norm(g); Vpar = -dU / np.linalg.norm(g); F1 = -h(U) * Vpar * n; Fw = -h(U) * V
    print("   %2d degrees: %.4f (cos^2 = %.4f)" % (deg, (F1 @ V) / (Fw @ V), np.cos(a) ** 2))
w = []
for _ in range(2000):
    x = rng.normal(size=3); x *= 10 / np.linalg.norm(x); U, g, H, dU, dg = field(x, body); n = g / np.linalg.norm(g); w.append((-h(U) * (-dU / np.linalg.norm(g)) * n) @ V / (-h(U)))
print("   mean over directions: %.3f" % np.mean(w))
print("N2. one body; rule (2): V_est against V at 200 random places: largest difference %.1e" % max(np.abs(-np.linalg.solve(field(x, body)[2], field(x, body)[4]) - V).max() for x in rng.normal(size=(200, 3)) * 8))
print("N3. two bodies, different velocities; rule (2) against the wanted offsets")
two = [(1.0, np.array([-6.0, 0, 0]), np.array([0.0, 0.0, 1.0])), (0.7, np.array([6.0, 1.0, 0.5]), np.array([0.0, 1.0, 0.0]))]; rel = []; near = []
for _ in range(4000):
    x = rng.uniform(-14, 14, 3)
    if min(np.linalg.norm(x - b[1]) for b in two) < 1.5: continue
    U, g, H, dU, dg = field(x, two); Vest = -np.linalg.solve(H, dg); F2 = -4 * U * Vest; Fw = -4 * sum(b[0] / np.linalg.norm(x - b[1]) * b[2] for b in two)
    d = np.linalg.norm(F2 - Fw) / np.linalg.norm(Fw); rel.append(d)
    if min(np.linalg.norm(x - b[1]) for b in two) < 3: near.append(d)
rel = np.array(rel); print("   relative difference: median %.2f, a quarter of the places above %.2f, a tenth above %.2f; within 3 of either body: median %.2f" % (np.median(rel), np.quantile(rel, 0.75), np.quantile(rel, 0.9), np.median(near)))
same = [(1.0, np.array([-6.0, 0, 0]), np.array([0.0, 0.3, 1.0])), (0.7, np.array([6.0, 1.0, 0.5]), np.array([0.0, 0.3, 1.0]))]; w2 = []
for _ in range(500):
    x = rng.uniform(-14, 14, 3); U, g, H, dU, dg = field(x, same); w2.append(np.abs(-np.linalg.solve(H, dg) - same[0][2]).max())
print("   (two bodies with the SAME velocity: V_est against it, largest difference %.1e)" % max(w2))
