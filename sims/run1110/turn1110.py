"""Run 1110 part 2: one plane wave of the body in a table with one long wave (see lab_notes.md)."""
import os, json, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "plane1110.py")).read().split('n0 = (2, 3, 3)')[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % os.path.join(HERE, "plane1110.py")))
n0 = (2, 3, 3); p = 2 * math.pi * np.array(n0) / N; rT = np.random.default_rng(5); T0 = sum(np.outer(t, t) for t in rT.normal(size=(3, 3)) * 0.12) + 0.02 * np.eye(3)
A = np.array([[0.5, 0.3, -0.2], [0.3, 1.0, 0.4], [-0.2, 0.4, -0.7]]); eps = 1e-4; h = 1e-3
def cell_uniform(T): return uni(recipe([[T[a][b] for b in range(3)] for a in range(3)]))
def eigpair(U, lam_ref):
    ev, V = np.linalg.eig(U); lam = -np.angle(ev); d = np.abs(np.angle(np.exp(1j * (lam - lam_ref)))); idx = np.argsort(d)[:2]; Q, _ = np.linalg.qr(V[:, idx]); return lam[idx], Q
E0 = float(law(p, recipe([[T0[a][b] for b in range(3)] for a in range(3)]))); Uk = U8(cell_uniform(T0), n0); lam, Qk = eigpair(Uk, E0)
lp, _ = eigpair(U8(cell_uniform(T0 + h * A), n0), lam[0]); lm, _ = eigpair(U8(cell_uniform(T0 - h * A), n0), lam[0]); dlam = float((lp.mean() - lm.mean()) / (2 * h))
recf = lambda e_: recipe([[T0[a][b] + e_ * A[a][b] for b in range(3)] for a in range(3)]); dlaw = float((law(p, recf(h)) - law(p, recf(-h))) / (2 * h))
print("one-step phases of the pair at k: %s (formula's energy %.8f); slope in the table along A: lattice %.8f, formula %.8f" % (np.round(lam, 8), E0, dlam, dlaw), flush=True)
OUT = {"dlam": dlam, "dlaw": dlaw}
for axis, lab in ((1, "y"), (2, "z")):
    for nq in (1, 2, 4, 8, 16):
        qv = 2 * math.pi * nq / N; coord = J.GY if axis == 1 else J.GZ; c = np.cos(qv * coord)
        Tf = [[T0[a][b] + eps * A[a][b] * c for b in range(3)] for a in range(3)]; cf = recipe(Tf); cell = (cf[0], cf[1], cf[2])
        n1 = list(n0); n1[axis] += nq; p1 = 2 * math.pi * np.array(n1) / N; E1 = float(law(p1, recipe([[T0[a][b] for b in range(3)] for a in range(3)])))
        U1 = U8(cell_uniform(T0), tuple(n1)); l1, Q1 = eigpair(U1, lam[0] + (E1 - E0)); tot = []
        for s in range(2):
            Pn, Mn = step(*build(Qk[:, s], n0), cell, sgf); cfs = coefs(Pn, Mn, tuple(n1)); tot.append(float((np.abs(Q1.conj().T @ cfs) ** 2).sum()))
        want = (eps / 2 * dlam) ** 2
        print("   table's wave along %s, %2d waves in 64 cells (q = %.3f): turning strength over the limit: %.4f and %.4f for the two spin states" % (lab, nq, qv, tot[0] / want, tot[1] / want), flush=True)
        OUT["%s_%d" % (lab, nq)] = [tot[0] / want, tot[1] / want]
json.dump(OUT, open(os.path.join(HERE, "res2.json"), "w"), indent=1)
