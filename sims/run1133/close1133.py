"""Run 1133: dragging round a steady turning body (see lab_notes.md)."""
import os, json, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); B32 = os.path.join(HERE, "..", "run1132", "bound1132.py")
exec(open(B32).read().split("for well, (U0, w, wid, EG0)")[0].replace("os.path.dirname(os.path.abspath(__file__))", "os.path.dirname(os.path.abspath(%r))" % B32))
HERE = os.path.dirname(os.path.abspath(__file__)); U0, wv, wid, EG0 = 0.3, 9.0, 4.0, 0.24; setup(U0, wv); Uf = 0.02 + U0 * np.exp(-rr2 / (2 * wv * wv)); r = np.sqrt(rr2)
kx, ky, kz = KF.reshape(N, 1, 1), KF.reshape(1, N, 1), KF.reshape(1, 1, N); c8 = np.cos(kx) * np.cos(ky) * np.cos(kz); gc = 2 * math.pi
def inv_lap(s_):
    den = 2 * (c8 - 1); ok = np.abs(den) > 1e-9; h = np.zeros((N,) * 3, complex); h[ok] = np.fft.fftn(s_)[ok] / den[ok]; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
Dd = lambda f, a: (np.roll(f, -2, axis=a) - np.roll(f, 2, axis=a)) / 4
wgt = (1 - Uf / 2) ** 3 / (1 + Uf / 2) ** 5; wm = wgt / wgt.min() * 0 + (wgt - wgt[0, 0, 0])            # weight less its value far away (the floor 0.02 is everywhere)
def laid(s_, exact):
    Fa = [inv_lap(-2 * (-4 * gc) * x) for x in s_]
    if not exact: return Fa
    F = [f.copy() for f in Fa]
    for it in range(80):
        Fjk = [[Dd(F[k], j) - Dd(F[j], k) for k in range(3)] for j in range(3)]; divs = [sum(Dd((wgt / wgt[0, 0, 0] - 1) * Fjk[j][i], j) for j in range(3)) for i in range(3)]
        Fn = [Fa[i] + inv_lap(-divs[i]) for i in range(3)]; ch = max(np.abs(Fn[i] - F[i]).max() for i in range(3)) / max(np.abs(f).max() for f in Fn); F = Fn
        if ch < 1e-11: break
    return F
shells = ((17, 21), (20, 24), (22, 26))
def circ(F): return [float(((X[0] * F[1] - X[1] * F[0])[(r > lo) & (r < hi)]).sum()) for lo, hi in shells]
loop = [np.zeros((N,) * 3) for _ in range(3)]; c = 31
for i in range(2): loop[0][c + i, c, 32] += 1; loop[1][c + 2, c + i, 32] += 1; loop[0][c + i, c + 2, 32] -= 1; loop[1][c, c + i, 32] -= 1
Cl = circ(laid(loop, False)); OUT = {}
print("calibration: square loop of moment 4, plain rule: part round z in the three shells %s" % np.array2string(np.array(Cl), precision=4), flush=True)
for name, spin, turn in (("(+1, up)", 1, 1), ("(0, up)", 1, 0)):
    P, M = prepare(spin, turn, wid); E, ov = energy(P, M); L, sP, sM = read(P, M); acc = [Z.copy() for _ in range(3)]
    for t in range(20): P, M, fl = step_count(P, M); acc = [acc[a] + fl[a] / 20 for a in range(3)]
    s = [E * a for a in acc]; mom = X[0] * s[1] - X[1] * s[0]; Jw = float(mom.sum()); Jc = float((mom / c2).sum())
    Jp = [4 * a / b for a, b in zip(circ(laid(s, False)), Cl)]; Je = [4 * a / b for a, b in zip(circ(laid(s, True)), Cl)]
    print("%-9s energy %.4f; going-round L %.4f, spin read %.4f; moment of what is written %.4f, with 1/c^2 %.4f" % (name, E, L, sP + sM, Jw, Jc), flush=True)
    print("          J_d from the dragging far outside, three shells: plain rule %s (over the written moment: %s); exact form %s (over the moment with 1/c^2: %s)" % (np.round(Jp, 4), np.round(np.array(Jp) / Jw, 3), np.round(Je, 4), np.round(np.array(Je) / Jc, 3)), flush=True)
    print("          against the body's angular momentum L + 1/2 = %.4f: plain %.3f, exact form %.3f" % (L + 0.5, np.mean(Jp) / (L + 0.5), np.mean(Je) / (L + 0.5)), flush=True)
    OUT[name] = dict(E=E, L=L, S=sP + sM, Jw=Jw, Jc=Jc, Jp=Jp, Je=Je)
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
