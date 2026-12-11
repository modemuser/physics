import sys, math; sys.dont_write_bytecode = True
import numpy as np, bands as Bd
lib03 = Bd.lib03; m = math.pi/4; I = np.eye(16)
rng = np.random.default_rng(0); qs = rng.uniform(-1.0, 1.0, (10, 3))
U = lib03.U_b(qs, m)
# commutant of the step: F U(q) = U(q) F for all q
A = np.concatenate([np.kron(I, u) - np.kron(u.T, I) for u in U]); s = np.linalg.svd(A, compute_uv=False)
print("commutant dimension (F U(q) = U(q) F, 10 random q):", int((s < 1e-9).sum()))
# commutant of the 4-band projector of the Gamma valley: F P4(q) = P4(q) F, and does F commute with X?
Bw, Bt, ww, wt, bad = Bd.octet(qs, m); P4 = [np.concatenate([a, b], 1) @ np.concatenate([a, b], 1).conj().T for a, b in zip(Bw, Bt)]
# 3-fold turn: constant D with D P4(q) = P4(Rq) D ?
R3 = np.array([[0, 1, 0], [0, 0, 1], [1, 0, 0]], float)
Bw2, Bt2, *_ = Bd.octet(qs @ R3.T, m); P4R = [np.concatenate([a, b], 1) @ np.concatenate([a, b], 1).conj().T for a, b in zip(Bw2, Bt2)]
A = np.concatenate([np.kron(I, b) - np.kron(a.T, I) for a, b in zip(P4, P4R)]); s = np.linalg.svd(A, compute_uv=False)
print("3-fold turn on the 4-band projector: null dim", int((s < 1e-9).sum()), "(any D, incl. non-unitary / rank-deficient)")
# restricted test: D acting within the bands: want W(q') = P4(Rq) D P4(q) unitary from band(q) to band(Rq) with the SAME D for all q
# use the gauge-invariant overlaps: |<u(q1)|u(q2)>| spectrum vs |<u(Rq1)|u(Rq2)>| spectrum
def B4(q): a, b, *_ = Bd.octet(q, m); return np.concatenate([a, b], 2)
q1 = rng.uniform(-0.6, 0.6, (20, 3)); q2 = rng.uniform(-0.6, 0.6, (20, 3))
for name, R in (("3-fold", R3), ("C4y", np.array([[0,0,1],[0,1,0],[-1,0,0]],float)), ("C4z", np.array([[0,-1,0],[1,0,0],[0,0,1]],float))):
    d = 0
    for X in (np.eye(16), np.array(Bd.X16)):
        a1, a2, b1, b2 = B4(q1), B4(q2), B4(q1 @ R.T), B4(q2 @ R.T)
        for i in range(20):
            s1 = np.linalg.svd(a1[i].conj().T @ X @ a2[i], compute_uv=False); s2 = np.linalg.svd(b1[i].conj().T @ X @ b2[i], compute_uv=False)
            d = max(d, abs(s1 - s2).max())
    print(name, "max difference of overlap singular values <u(q1)|1 or X|u(q2)> vs rotated:", d)
