"""Run 1132: steady states about the x axis; going-round and spin read off the state (see lab_notes.md)."""
import os, json, math, numpy as np
B7 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); R2 = math.sqrt(0.5)
exec("def tshift" + open(os.path.join(HERE, "..", "run1115", "rule1115.py")).read().split("def tshift")[1].split("def stepF")[0])
m = 0.3; cen = (32, 32, 32); X = [J.GX - cen[0], J.GY - cen[1], J.GZ - cen[2]]; rr2 = X[0] ** 2 + X[1] ** 2 + X[2] ** 2
Dc = [lambda f, sh=sh: np.fft.ifftn(1j * KF.reshape(sh) * np.fft.fftn(f)) for sh in SHP]; res = {}
def setup(U0, w):
    global MUa, CDa, SDa, c2
    U = 0.02 + U0 * np.exp(-rr2 / (2 * w * w)); MUa = m * (1 + U / 2) ** 2; CDa = A.cl(U); SDa = np.sqrt(1 - CDa ** 2); c2 = CDa ** 2
def step_plain(P, M):
    P, M = J.moved(P, M); P, M = J.flip(P, M, MUa / 2); P, M = CDa * P - 1j * sgf * SDa * M, CDa * M - 1j * sgf * SDa * P; return J.flip(P, M, MUa / 2)
def step_count(P, M):
    fl = [0.0, 0.0, 0.0]
    for ax in (2, 1, 0): P, f = tshift(P, ax, 1, 0.0); fl[ax] = fl[ax] + f
    for ax in (0, 1, 2): M, f = tshift(M, ax, -1, 0.0); fl[ax] = fl[ax] + f
    P, M = J.flip(P, M, MUa / 2); P, M = CDa * P - 1j * sgf * SDa * M, CDa * M - 1j * sgf * SDa * P; P, M = J.flip(P, M, MUa / 2); return P, M, fl
def norm(P, M): n = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); return P / n, M / n
def energy(P, M): P2, M2 = step_plain(*step_plain(P, M)); z = np.vdot(P, P2) + np.vdot(M, M2); return -float(np.angle(z)) / 2, float(abs(z))
def prepare(spin, turn, wid, rounds=4, T=40):
    env = (np.exp(-rr2 / (4 * wid * wid)) * ((X[1] + 1j * turn * X[2]) if turn else 1.0)).astype(complex)
    P = np.stack([env * R2, spin * env * R2]); M = np.zeros_like(P); P1, M1 = step_plain(P, M); P, M = norm(np.where(even, P, P1), np.where(even, M, M1)); Eg = 0.5
    for r_ in range(rounds):
        aP, aM = P.copy(), M.copy(); cP, cM = P, M
        for t in range(1, T): cP, cM = step_plain(*step_plain(cP, cM)); aP = aP + np.exp(2j * Eg * t) * cP; aM = aM + np.exp(2j * Eg * t) * cM
        P, M = norm(aP, aM); Eg, _ = energy(P, M)
    return P, M
def read(P, M):
    L = sum(float(np.real(np.vdot(f, X[1] * (-1j) * Dc[2](f) - X[2] * (-1j) * Dc[1](f)))) for f in (P[0], P[1], M[0], M[1]))
    sP = float(np.real(np.conj(P[0]) * P[1]).sum()); sM = float(np.real(np.conj(M[0]) * M[1]).sum()); return L, sP, sM          # half of <sigma_x> on each half
for well, (U0, w, wid) in (("A", (0.3, 7.0, 4.0)), ("B", (0.2, 9.0, 5.0))):
    setup(U0, w)
    states = (("(+1, up)", 1, 1), ("(-1, down)", -1, -1), ("(0, up)", 1, 0), ("(0, down)", -1, 0), ("(+1, down)", -1, 1), ("(-1, up)", 1, -1)) if well == "A" else (("(+1, up)", 1, 1), ("(0, up)", 1, 0), ("(+1, down)", -1, 1))
    for name, spin, turn in states:
        P, M = prepare(spin, turn, wid); E, ov = energy(P, M); L, sP, sM = read(P, M); d0 = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); acc = [Z.copy() for _ in range(3)]
        for t in range(20): P, M, fl = step_count(P, M); acc = [acc[a] + fl[a] / 20 for a in range(3)]
        d1 = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); mom = E * (X[1] * acc[2] - X[2] * acc[1]); Jw = float(mom.sum()); Jc = float((mom / c2).sum()); wP = float((np.abs(P) ** 2).sum())
        print("well %s %-11s E %+.5f overlap %.5f weight moves %4.1f%% | L %+.4f  S_P %+.4f  S_M %+.4f (weight on P %.3f) | writes: J_w %+.4f, with 1/c^2 %+.4f" % (well, name, E, ov, 100 * np.abs(d1 - d0).max() / d0.max(), L, sP, sM, wP, Jw, Jc), flush=True)
        res["%s %s" % (well, name)] = dict(E=E, ov=ov, L=L, sP=sP, sM=sM, Jw=Jw, Jc=Jc, wP=wP)
json.dump(res, open(os.path.join(HERE, "res.json"), "w"), indent=1)
for well in ("A", "B"):
    ks = [k for k in res if k.startswith(well) and k.split(" ", 1)[1] in ("(+1, up)", "(0, up)", "(+1, down)")]
    for lab, sgn in (("S_P + S_M", 1), ("S_P - S_M", -1)):
        Amat = np.array([[res[k]["L"], res[k]["sP"] + sgn * res[k]["sM"]] for k in ks])
        for nm in ("Jw", "Jc"):
            y = np.array([res[k][nm] for k in ks]); c, *_ = np.linalg.lstsq(Amat, y, rcond=None); fitres = np.abs(Amat @ c - y).max() / np.abs(y).max()
            print("well %s, spin as %s, %s: a = %.4f, b = %.4f, spin counted b/a = %.3f; worst misfit %.1f%%" % (well, lab, "J_w" if nm == "Jw" else "J_w with 1/c^2", c[0], c[1], c[1] / c[0], 100 * fitres))
