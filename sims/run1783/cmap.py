"""Run 1783 B1: the linear class h = 1 + c F with (A, delta) free per quark sector: chi^2 (8 targets, 4 fitted numbers) as a
map over the complex slope c (upper half plane; c and conj c are equivalent with |J| as target). Then the local minima refined
over c (6 fitted numbers, run 1782's lead) and the electron on each. Output cmap.npz, cmap_output.txt."""
import sys, numpy as np, multiprocessing as mp
from scipy.optimize import minimize
from lib83 import *
RE = np.round(np.arange(-0.8, 0.8001, 0.01), 4); IM = np.round(np.arange(0.0, 0.8001, 0.01), 4)
def one(c):
    b, _ = eval_shapes(1 + c*F_U, 1 + c*F_D, polish=6, want=1); b = b[0]
    return b['chi2'], b['chi2_exactmass'], b['bu'] + b['bd']
if __name__ == '__main__':
    cs = [complex(a, b) for b in IM for a in RE]
    with mp.Pool(10) as P: R = P.map(one, cs, chunksize=40)
    C2 = np.array([r[0] for r in R]).reshape(len(IM), len(RE)); C2e = np.array([r[1] for r in R]).reshape(len(IM), len(RE))
    BRS = np.array([r[2] for r in R]).reshape(len(IM), len(RE))
    np.savez('cmap.npz', RE=RE, IM=IM, C2=C2, C2e=C2e, BRS=BRS)
    out = []
    def say(*a):
        s = " ".join(str(x) for x in a); print(s); out.append(s)
    say(f"grid {len(RE)} x {len(IM)} = {len(cs)} slopes; cells with chi^2 < 4: {(C2<4).sum()}, < 9: {(C2<9).sum()}, < 16: {(C2<16).sum()}, < 50: {(C2<50).sum()}")
    # local minima on the grid
    mins = []
    for i in range(1, len(IM)-1):
        for j in range(1, len(RE)-1):
            v = C2[i, j]
            if v < 60 and v <= C2[i-1:i+2, j-1:j+2].min(): mins.append((v, RE[j], IM[i], BRS[i, j]))
    mins.sort()
    say("grid local minima (chi^2, Re c, Im c, branches):")
    for m in mins[:15]: say("  ", np.round(m[0], 3), m[1], m[2], m[3])
    # refine
    say("refined over c (6 fitted numbers):")
    seen = []
    for v, a, b, br in mins[:10]:
        r = minimize(lambda x: one(complex(x[0], x[1]))[0], [a, b], method='Nelder-Mead', options=dict(xatol=1e-5, fatol=1e-6, maxiter=400))
        c = complex(*r.x)
        if any(abs(c - s) < 2e-3 for s in seen): continue
        seen.append(c)
        best, _ = eval_shapes(1 + c*F_U, 1 + c*F_D, polish=6, want=1); bb = best[0]
        su, du, sd, dd = bb['x']; zu = zs(su, du, 1 + c*F_U); zd = zs(sd, dd, 1 + c*F_D)
        r8 = mix(Mz(zu), Mz(zd))
        e1 = electron(1 + c*F_D); e0 = electron(1 + c*F_D, p=1.0)
        say(f"   c = {c.real:+.5f}{c.imag:+.5f}i (|c| {abs(c):.5f}, arg {np.angle(c):.5f}): chi^2 {bb['chi2']:.4f}, branches {bb['bu']},{bb['bd']};"
            f" residuals {np.round(bb['res'], 2)}; |V| {r8['Vus']:.4f} {r8['Vcb']:.4f} {r8['Vub']:.5f} J {r8['J']:+.3e}; A_u^2 {(2*su)**2:.4f} A_d^2 {(2*sd)**2:.4f}")
        say(f"      electron with p = 1: log errors (e/tau, mu/tau) {np.round(e0['err'], 4)}, Q {e0['Q']:.5f};"
            f" with p from Koide's Q (p = {e1['p']:.4f}): log errors {np.round(e1['err'], 5)}, lowest eigenvalue {e1['evmin']:.4f}")
    open('cmap_output.txt', 'w').write("\n".join(out) + "\n")
