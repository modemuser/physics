"""Run 1070: the body with spin on both sublattices, bound in the field of a point mass, 48^3 (see lab_notes.md)."""
import os, sys, json, types, time
import numpy as np
import scipy.sparse.linalg as sla
HERE = os.path.dirname(os.path.abspath(__file__)); NN = 48
srcJ = open(os.path.join(HERE, "..", "run1014", "joined1014.py")).read().replace("N = 128", "N = %d" % NN)
J = types.ModuleType("joined1014"); J.__dict__["__file__"] = os.path.join(HERE, "..", "run1014", "joined1014.py"); J.__dict__["__name__"] = "joined1014"
exec(compile(srcJ, "joined1014.py", "exec"), J.__dict__); sys.modules["joined1014"] = J
sys.path.insert(0, os.path.join(HERE, "..", "run1023")); sys.argv = [sys.argv[0]]
import adopted1023 as A
N = A.N; assert N == NN
m, M, bg, rc, R0 = 1.0, 0.6, 0.002, 6.0, 22.0      # the gentle well (the steep one was 0.5, 0.63, 0.002, 2.0, 20.0)
d = lambda G: (G - N // 2 + N // 2) % N - N // 2
X, Y, Z = d(J.GX), d(J.GY), d(J.GZ); X = J.GX - N // 2; Y = J.GY - N // 2; Z = J.GZ - N // 2
r = np.sqrt(X ** 2 + Y ** 2 + Z ** 2)
U = bg + M * np.maximum(0.0, 1 / np.sqrt(r ** 2 + rc ** 2) - 1 / np.sqrt(R0 ** 2 + rc ** 2))
even = (J.GX % 2 == 0); sgf = np.where(even, -1.0, 1.0)
C = lambda f: 0.5 * (f + J.avg8(f))
zero = np.zeros(3)
rest = lambda u: A.E_law(zero, m, u)
far = float(rest(np.array(bg)))
h = 1e-3; ex = np.array([h, 0.0, 0.0])
Minv = (A.E_law(ex, m, U) - 2 * A.E_law(zero, m, U) + A.E_law(-ex, m, U)) / h ** 2; Vp = rest(U)
print("largest field %.4f; rest energy far away %.6f, at the centre %.6f; 1/M far %.4f, at the centre %.4f" % (U.max(), far, Vp.min(), Minv[0, 0, 0], Minv[N // 2, N // 2, N // 2]), flush=True)

def Hs(v):
    f = v.reshape(N, N, N); out = Vp * f
    for ax in range(3):
        a = 0.5 * (Minv + np.roll(Minv, -1, axis=ax)); b = 0.5 * (Minv + np.roll(Minv, 1, axis=ax))
        out = out - 0.5 * (a * (np.roll(f, -1, axis=ax) - f) - b * (f - np.roll(f, 1, axis=ax)))
    return out.ravel()
t0 = time.time()
ws, vs = sla.eigsh(sla.LinearOperator((N ** 3, N ** 3), matvec=Hs, dtype=float), k=2, which="SA", tol=1e-9)
order = np.argsort(ws); ws = ws[order]; vs = vs[:, order]; rhoS = vs[:, 0].reshape(N, N, N) ** 2
wS = float(np.sqrt((rhoS * r ** 2).sum()))
print("Schrodinger: lowest two levels bind by %.6e and %.6e; size of the lowest state (rms radius) %.2f  (%.0f s)" % (far - ws[0], far - ws[1], wS, time.time() - t0), flush=True)

def Tstep(P, Mm, amount=False):
    return A.step3(P, Mm, U, m, sgf, amount)

def filt(P, Mm, E, T):
    aP = np.zeros_like(P); aM = np.zeros_like(Mm)
    for t in range(T):
        w = np.sin(np.pi * (t + 0.5) / T) ** 2 * np.exp(1j * E * t)
        aP += w * P; aM += w * Mm
        P, Mm, _ = Tstep(P, Mm)
    nrm = np.sqrt(float((np.abs(aP) ** 2).sum() + (np.abs(aM) ** 2).sum()))
    return aP / nrm, aM / nrm

def phase_and_residual(P, Mm):
    P1, M1, _ = Tstep(P, Mm); ov = np.vdot(P, P1) + np.vdot(Mm, M1); E = -float(np.angle(ov)); lam = np.exp(-1j * E)
    res = np.sqrt(float((np.abs(P1 - lam * P) ** 2).sum() + (np.abs(M1 - lam * Mm) ** 2).sum()))
    return E, res

u, _ = A.spinor((0.0, 0.0, 0.0), m, float(U.max()))
P, Mm = A.packet((0.0, 0.0, 0.0), (N // 2,) * 3, 3.0, u); nrm = np.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(Mm) ** 2).sum())); P, Mm = P / nrm, Mm / nrm
E = float(ws[0])
for T in (2000, 3000, 3000):
    t0 = time.time(); P, Mm = filt(P, Mm, E, T); E, res = phase_and_residual(P, Mm)
    print("filter over %d steps: phase per step %.6f (binding %.6e), residual %.2e  (%.0f s)" % (T, E, far - E, res, time.time() - t0), flush=True)
rho = A.density(P, Mm); we = float(rho[even].sum()); size = float(np.sqrt((rho * r ** 2).sum()))
P1, M1, s1 = Tstep(P, Mm, True); P2, M2, s2 = Tstep(P1, M1, True)
neg = lambda q: float(-q[q < 0].sum() / abs(q.sum()))
out = dict(binding=far - E, binding_S=float(far - ws[0]), residual=res, even=we, size=size, size_S=wS, profile_diff=float(np.abs(C(rho) - C(rhoS)).sum()),
           total=float(s1.sum()), total_next=float(s2.sum()), steady=float(np.abs(C(s1) - C(s2)).sum() / abs(s1.sum())), neg_bare=neg(s1), neg_box=neg(C(s1)), least_box=float(C(s1).min()), largest_box=float(C(s1).max()))
print("binding %.6e against Schrodinger %.6e: off by %+.2e; size %.2f against %.2f; weight differs by %.2e; weight on even sites %.6f" % (out["binding"], out["binding_S"], out["binding"] / out["binding_S"] - 1, size, wS, out["profile_diff"], we))
print("writes %.5f per step (next step %.5f); through the box the pattern changes by %.1e of it" % (out["total"], out["total_next"], out["steady"]))
print("negative share: bare %.3e; through the box %.3e; amounts through the box between %+.3e and %+.3e" % (out["neg_bare"], out["neg_box"], out["least_box"], out["largest_box"]))
json.dump(out, open(os.path.join(HERE, "res_atom_gentle.json"), "w"), indent=1)
