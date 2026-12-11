"""Run 1085: the step in a field against the identity of FieldStep.lean (see lab_notes.md)."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1079"))
import pair1079 as Q
A = Q.A; OUT = {}
def mats(V, m, n):
    S_ = Q.Step("adopted", (0, 0, 1), Q.moved1); sgf = np.where(np.arange(n) % 2 == 0, 1.0, -1.0); I = np.eye(4 * n, dtype=complex).reshape(4, n, 4 * n)
    def op(f):
        P, M = f(I[:2], I[2:]); return np.concatenate([P, M]).reshape(4 * n, 4 * n)
    W = op(lambda P, M: S_.step(P, M, V[:, None], m, sgf[:, None], False)[:2])
    S = op(lambda P, M: Q.moved1(P, M)); Y = op(lambda P, M: (-M, P)); X = op(lambda P, M: (-1j * M, -1j * P))
    u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(A.cl(V), 1.0); sn = np.sqrt(1 - c * c)
    dg = lambda f: np.diag(np.tile(f, 4).astype(complex))
    return W, S, Y, X, dg(c * np.cos(mu)), dg(c * np.sin(mu)), dg(sgf * sn), dg(sn), dg(sgf)
nrm = lambda M: np.abs(M).max()
# F1: a random field
rng = np.random.default_rng(4); n = 64; V = rng.uniform(0.01, 0.4, n); m = 0.7
W, S, Y, X, c0, cm, cd, d, s = mats(V, m, n); Si = S.conj().T; Wi = W.conj().T
F = c0 + cm @ Y + cd @ X
rhs = (c0 @ S - Si @ c0) + (cm @ Si + Si @ cm) @ Y + s @ (d @ Si - Si @ d) @ X
print("F1. random field on 64 sites: W - F S %.1e; Y S - S^-1 Y %.1e; X S - S^-1 X %.1e; (W - W^-1) - right side %.1e; s S^-1 + S^-1 s %.1e"
      % (nrm(W - F @ S), nrm(Y @ S - Si @ Y), nrm(X @ S - Si @ X), nrm(W - Wi - rhs), nrm(s @ Si + Si @ s)))
OUT["F1"] = [float(nrm(W - F @ S)), float(nrm(W - Wi - rhs))]
# F2, F3: the wells of run 1071
for name, m, Aw, sw, n, U0 in (("gentle", 0.2, 0.02, 30.0, 512, 0.002), ("gentle, background 1e-5", 0.2, 0.02, 30.0, 512, 1e-5), ("medium", 0.5, 0.3, 8.0, 256, 0.002), ("steep", 0.5, 0.3, 3.0, 256, 0.002)):
    x = np.arange(n) - n // 2; V = U0 + Aw * np.exp(-x ** 2 / (2 * sw ** 2))
    W, S, Y, X, c0, cm, cd, d, s = mats(V, m, n); Si = S.conj().T; Wi = W.conj().T
    T1 = 0.5 * (c0 @ (S - Si) + (S - Si) @ c0); T1c = 0.5 * (c0 @ (S + Si) - (S + Si) @ c0); T2 = (cm @ Si + Si @ cm) @ Y; T3 = s @ (d @ Si - Si @ d) @ X
    full = 0.5j * (W - Wi); dirac = 0.5j * (T1 + T2)
    w, v = np.linalg.eig(W); E = -np.angle(w); wt = (np.abs(v.reshape(4, n, 4 * n)) ** 2).sum(axis=0); wt /= wt.sum(axis=0); inside = wt[np.abs(x) < max(4 * sw, 40)].sum(axis=0)
    rest = A.E_law(np.zeros((1, 3)), m, np.array([U0]))[0]; sel = np.nonzero((E > 0) & (E < rest) & (inside > 0.9))[0]; k = sel[np.argmin(E[sel])]; psi = v[:, k] / np.linalg.norm(v[:, k]); E0 = E[k]
    ex = lambda Op: float(np.real(np.vdot(psi, Op @ psi)))
    res = np.linalg.norm(full @ psi - np.sin(E0) * psi)
    wd = np.linalg.eigvalsh((dirac + dirac.conj().T) / 2); cand = wd[(wd > 0)]; near = cand[np.argmin(np.abs(cand - np.sin(E0)))]
    b_lat = np.sin(rest) - np.sin(E0); b_dir = np.sin(rest) - near
    print("%s: lowest state, E %.6f; (i/2)(W - W^-1) psi - sin E psi: %.1e\n   in that state: speed term %.3e, mass term %.3e, the commutator of c0 %.1e, the ruler's term %.1e\n   largest entries: speed %.2e, mass %.2e, commutator of c0 %.2e, ruler's term %.2e\n   binding in sin E: lattice %.6e; the two Dirac terms alone %.6e (off by %+.1e)"
          % (name, E0, res, ex(0.5j * T1), ex(0.5j * T2), abs(ex(0.5j * T1c)), abs(ex(0.5j * T3)), nrm(T1) / 2, nrm(T2) / 2, nrm(T1c) / 2, nrm(T3) / 2, b_lat, b_dir, b_lat / b_dir - 1), flush=True)
    OUT[name] = dict(E=float(E0), residual=float(res), speed=ex(0.5j * T1), mass=ex(0.5j * T2), comm=abs(ex(0.5j * T1c)), ruler=abs(ex(0.5j * T3)), size_comm=float(nrm(T1c) / 2), size_ruler=float(nrm(T3) / 2), binding=float(b_lat), binding_two_terms=float(b_dir))
json.dump(OUT, open(os.path.join(HERE, "res_field.json"), "w"), indent=1)
