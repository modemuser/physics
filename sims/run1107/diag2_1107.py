"""Run 1107: the same check with the starting packet cleaned of the wrong branch of energies."""
import os, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "body1107.py")).read().split("# ---------- A: uniform table")[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % os.path.join(HERE, "body1107.py")))
def cleaned(P, M, cell, Eg, T=12):
    """keep the part of the packet whose phase per step is near Eg: sum of exp(2 i Eg t) x (pair of steps)^t"""
    aP, aM = P.copy(), M.copy(); cP, cM = P, M
    for t in range(1, T):
        cP, cM = step(*step(cP, cM, cell, sgf), cell, sgf); aP = aP + np.exp(2j * Eg * t) * cP; aM = aM + np.exp(2j * Eg * t) * cM
    nrm = math.sqrt(float((np.abs(aP) ** 2).sum() + (np.abs(aM) ** 2).sum())); return aP / nrm, aM / nrm, nrm / T
def phase2(cell, Eg, steps=12):
    P, M = start(p0, wd, (N // 2,) * 3, cell); P, M, kept = cleaned(P, M, cell, Eg); out = []
    for t in range(steps):
        P2, M2 = step(*step(P, M, cell, sgf), cell, sgf); out.append(-np.angle(np.vdot(P, P2) + np.vdot(M, M2)) / 2); P, M = P2, M2
    return float(np.mean(out)), kept
L_0 = float(np.mean([bare_law(p) for p in ps])); E_0, k0 = phase2(([Z, Z, Z], [Z + 1.0, Z, Z], Z), L_0); print("no table: %.6f against %.6f; share of the packet kept %.4f" % (E_0, L_0, k0), flush=True)
def case(name, a, bh, beta):
    Nf = np.array([[math.cos(a[0]), math.sin(a[0]), 0], [0, math.cos(a[1]), math.sin(a[1])], [math.sin(a[2]), 0, math.cos(a[2])]])
    L = float(np.mean([law(p, (a, bh, beta, Nf)) for p in ps])); E, kept = phase2(([Z + a[i] for i in range(3)], [Z + bh[i] for i in range(3)], Z + beta), L)
    print("%-34s lattice adds %+.6f, law adds %+.6f (ratio %.3f); kept %.4f" % (name, E - E_0, L - L_0, (E - E_0) / (L - L_0), kept), flush=True)
case("tilts only (0.05, -0.04, 0.03)", (0.05, -0.04, 0.03), (1.0, 0.0, 0.0), 0.0)
case("direction along x, size 0.3", (0, 0, 0), (1.0, 0.0, 0.0), 0.3)
case("direction along z, size 0.3", (0, 0, 0), (0.0, 0.0, 1.0), 0.3)
bh = np.array([0.5, -0.3, 0.6]); bh /= np.linalg.norm(bh); case("both, direction askew", (0.05, -0.04, 0.03), tuple(bh), 0.35)
