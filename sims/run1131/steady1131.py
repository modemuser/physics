"""Run 1131: steady states of a body in a well; what they write; their angular momentum (see lab_notes.md)."""
import os, json, math, numpy as np
B7 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}; R2 = math.sqrt(0.5)
exec("def tshift" + open(os.path.join(HERE, "..", "run1115", "rule1115.py")).read().split("def tshift")[1].split("def stepF")[0])
m = 0.6; cen = (32, 32, 32); X = [J.GX - cen[0], J.GY - cen[1], J.GZ - cen[2]]; rr2 = X[0] ** 2 + X[1] ** 2 + X[2] ** 2
U = 0.02 + 0.3 * np.exp(-rr2 / (2 * 49.0)); MUa = m * (1 + U / 2) ** 2; CDa = A.cl(U); SDa = np.sqrt(1 - CDa ** 2); c2 = CDa ** 2
def step_plain(P, M):
    P, M = J.moved(P, M); P, M = J.flip(P, M, MUa / 2); P, M = CDa * P - 1j * sgf * SDa * M, CDa * M - 1j * sgf * SDa * P; return J.flip(P, M, MUa / 2)
def step_count(P, M):
    fl = [0.0, 0.0, 0.0]
    for ax in (2, 1, 0): P, f = tshift(P, ax, 1, 0.0); fl[ax] = fl[ax] + f
    for ax in (0, 1, 2): M, f = tshift(M, ax, -1, 0.0); fl[ax] = fl[ax] + f
    P, M = J.flip(P, M, MUa / 2); P, M = CDa * P - 1j * sgf * SDa * M, CDa * M - 1j * sgf * SDa * P; P, M = J.flip(P, M, MUa / 2); return P, M, fl
def norm(P, M): n = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); return P / n, M / n
def energy(P, M): P2, M2 = step_plain(*step_plain(P, M)); z = np.vdot(P, P2) + np.vdot(M, M2); return -float(np.angle(z)) / 2, float(abs(z))
def prepare(spin_up, turn, rounds=3, T=30):
    env = (np.exp(-rr2 / (4 * 9.0)) * ((X[0] + 1j * turn * X[1]) if turn else 1.0)).astype(complex); zero = np.zeros_like(env)
    P = np.stack([env, zero]) if spin_up else np.stack([zero, env]); M = np.stack([zero, zero]).astype(complex); P1, M1 = step_plain(P, M); P, M = norm(np.where(even, P, P1), np.where(even, M, M1))
    for r_ in range(rounds):
        Eg, ov = energy(P, M); aP, aM = P.copy(), M.copy(); cP, cM = P, M
        for t in range(1, T): cP, cM = step_plain(*step_plain(cP, cM)); aP = aP + np.exp(2j * Eg * t) * cP; aM = aM + np.exp(2j * Eg * t) * cM
        P, M = norm(aP, aM)
    return P, M
res = {}
for name, up, turn in (("(+1, up)", True, 1), ("(-1, up)", True, -1), ("(0, up)", True, 0), ("(0, down)", False, 0)):
    P, M = prepare(up, turn); E, ov = energy(P, M); d0 = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); acc = [Z.copy() for _ in range(3)]
    for t in range(20): P, M, fl = step_count(P, M); acc = [acc[a] + fl[a] / 20 for a in range(3)]
    d1 = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); s = [E * a for a in acc]; div = sum(s[a] - np.roll(s[a], 1, axis=a) for a in range(3)); big = max(np.abs(x).max() for x in s)
    Mom = np.array([[float((X[b] * s[a]).sum()) for a in range(3)] for b in range(3)]); anti = (Mom[0, 1] - Mom[1, 0]) / 2; sym = np.abs(Mom + Mom.T).max() / 2
    Jsrc = float((X[0] * s[1] - X[1] * s[0]).sum()); Jmom = float(((X[0] * s[1] - X[1] * s[0]) / c2).sum()); rad = math.sqrt(float((d0 * rr2).sum()))
    print("%-10s energy %.5f (overlap over a pair of steps %.5f); size (rms radius) %.2f; weight per cell changed by %.2f%% of its largest in 20 steps" % (name, E, ov, rad, 100 * np.abs(d1 - d0).max() / d0.max()), flush=True)
    print("           writes: divergence %.1f%% of its largest; first moment: antisymmetric %.4f, largest symmetric entry %.4f; moment round z %.4f; with 1/c^2: %.4f" % (100 * np.abs(div).max() / big if big > 0 else 0, anti, sym, Jsrc, Jmom), flush=True)
    res[name] = dict(E=E, ov=ov, rad=rad, Jsrc=Jsrc, Jmom=Jmom, anti=anti, sym=sym)
a = (res["(+1, up)"]["Jmom"] - res["(-1, up)"]["Jmom"]); b = res["(0, up)"]["Jmom"] - res["(0, down)"]["Jmom"]; a0 = res["(+1, up)"]["Jsrc"] - res["(-1, up)"]["Jsrc"]; b0 = res["(0, up)"]["Jsrc"] - res["(0, down)"]["Jsrc"]
print("H3. reversing the turning changes the momentum's moment by %.4f (wanted 2); without the 1/c^2: %.4f" % (a, a0))
print("H4. flipping the spin changes it by %.4f; over half the orbital figure: spin counted %.3f times (without the 1/c^2: %.3f)" % (b, b / (a / 2), b0 / (a0 / 2)))
json.dump(res, open(os.path.join(HERE, "res.json"), "w"), indent=1)
