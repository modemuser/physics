"""Run 1081: current times winding on the adopted step's own waves (see lab_notes.md)."""
import io, contextlib, itertools, json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1077"))
with contextlib.redirect_stdout(io.StringIO()):
    import reading1077 as R
from scipy.linalg import expm
TS = R.TS; mu, th = 0.3, 0.25; LINKS = [np.array(e, float) for e in itertools.product((-1, 1), repeat=3)]
mh = expm(-1j * mu / 2 * TS("y", "o")); AL = [TS("z", s) for s in "xyz"]
W = lambda p, sg: mh @ expm(-1j * sg * th * TS("x", "o")) @ mh @ R.move(p)
def wave(k):
    """the wave of momentum k on both sublattices: value at site r"""
    k = np.array(k, float); w, v = np.linalg.eig(W(k, -1) @ W(k, +1)); E = -np.angle(w) / 2
    e0 = np.array([1, 0.3, 0.2j, 0], complex); c = np.linalg.solve(v, e0); u = v[:, E > 0] @ c[E > 0]; u /= np.linalg.norm(u); En = float(E[E > 0].mean())
    u1 = np.exp(1j * En) * (W(k, +1) @ u)
    return (lambda r: np.exp(1j * (k @ r)) * (u if int(round(r[0])) % 2 == 0 else u1)), En
def law(k):
    r, q = R.qr(k); return math.asin(math.cos(th) * math.sqrt(1 - (math.cos(mu) * r) ** 2))
def fields(psi, Lp):
    rho = 0.0; J = np.zeros(3); T = np.zeros((3, 3))
    for j in range(Lp):
        r = np.array([j, 0, 0.]); p = psi(r); d = [sum(e[a] * psi(r + e) for e in LINKS) / 8 for a in range(3)]
        rho += np.vdot(p, p).real
        for i in range(3):
            J[i] += np.vdot(p, AL[i] @ p).real
            for a in range(3): T[i, a] += np.vdot(p, AL[i] @ d[a]).imag
    return rho / Lp, J / Lp, T / Lp
OUT = {}
print("X1, X2. one stream")
for k in ((0.05, 0, 0), (0.03, 0.04, -0.02), (0.2, -0.1, 0.15)):
    k = np.array(k); psi, E = wave(k); rho, J, T = fields(psi, 2); h = 1e-5; v = np.array([(law(k + h * np.eye(3)[i]) - law(k - h * np.eye(3)[i])) / (2 * h) for i in range(3)])
    print("  k %s: phase per step %.6f (law %.6f); current over density %s, speed of the law %s; T over density x speed x k: largest difference %.1e of %.1e; uneven part %.1e"
          % (k, E, law(k), np.round(J / rho, 5), np.round(v, 5), np.abs(T / rho - np.outer(v, k)).max(), np.abs(np.outer(v, k)).max(), np.abs(T - T.T).max() / rho))
    OUT["one_%s" % (k.tolist(),)] = dict(J=(J / rho).tolist(), v=v.tolist(), T=(T / rho).tolist())
print("X3. two streams laid over each other, differing along x")
six = lambda A: np.round([A[i, j] for i, j in ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))], 7)
for Lp in (16, 64):
    for a2 in (0.3, 0.9, 1.0):
        kx = math.pi / Lp; k1 = np.array([kx, 0.6 * kx, 0.5 * kx]); k2 = np.array([-kx, 0.6 * kx, 0.5 * kx]); p1, _ = wave(k1); p2, _ = wave(k2)
        _, _, T1 = fields(p1, Lp); _, _, T2 = fields(p2, Lp); rho, J, T = fields(lambda r: p1(r) + a2 * p2(r), Lp); S = T1 + a2 ** 2 * T2; sym = lambda A: (A + A.T) / 2
        print("  period %2d, a2 %.1f: mean of current x winding (xx yy zz xy xz yz) %s\n                      the two streams' own, added             %s   largest difference %.1e"
              % (Lp, a2, six(sym(T)), six(sym(S)), np.abs(T - S).max()))
        OUT["two_%d_%g" % (Lp, a2)] = dict(T=T.tolist(), S=S.tolist())
json.dump(OUT, open(os.path.join(HERE, "res_chi.json"), "w"), indent=1)
