"""Run 1783 part C: the needed amount phi(F) at F = -1, 0, 1, 2, 3, pinned by two extra conditions that a smooth rule satisfies:
 C0: phi is a cubic in F with phi(0) = 1 (its fourth difference vanishes: 2 real conditions), the electron on its Koide branch on
     its own form (sqrt2, 2/9) with phi(F_d), each quark sector's (s, delta) free: 10 unknowns for 10 targets (square);
 Q1: phi = p (1 + c1 F + c2 F^2) (p free: the electron's S then fixes the size): 9 for 10.
All solutions from many starts; each table with uncertainties from the tolerances (linear propagation, covariance (J^T J)^-1 in
tolerance units; the electron's (S, R) to 1e-5). Output needed_output.txt, needed.json."""
import json, numpy as np, multiprocessing as mp
from scipy.optimize import least_squares
from lib83 import *
import polyfits_koide as PF
FF = np.array([-1, 0, 1, 2, 3.])
def table(cls, x):
    ph, _ = PF.phi_of(cls, x[:PF.NP[cls]]); return ph(FF)
def run(args):
    cls, seed = args; rng = np.random.default_rng(1000 + seed); n = PF.NP[cls]; sols = []
    for k in range(60):
        p0 = rng.normal(size=n)*np.where(np.arange(n) < 2, 0.25, 0.06)
        if cls == 'Q1': p0[-1] = rng.uniform(0.75, 1.3)
        x0 = np.r_[p0, rng.uniform(0.6, 1.3), rng.uniform(-np.pi, np.pi), rng.uniform(0.6, 1.3), rng.uniform(-np.pi, np.pi)]
        try:
            r = least_squares(lambda x: PF.res(cls, x), x0, method='lm', max_nfev=4000, xtol=1e-14, ftol=1e-14)
        except Exception:
            continue
        c2 = float(np.sum(r.fun**2))
        if c2 < (1e-8 if cls == 'C0' else 4.0): sols.append((c2, r.x.tolist()))
    return sols
if __name__ == '__main__':
    out = []
    def say(*a):
        s = " ".join(str(v) for v in a); print(s); out.append(s)
    store = {}
    for cls in ('C0', 'Q1'):
        with mp.Pool(10) as P: R = P.map(run, [(cls, s) for s in range(30)])
        allS = [s for r in R for s in r]
        uniq = []
        for c2, x in sorted(allS):
            t = table(cls, np.array(x))
            if np.max(np.abs(t/t[1])) > 3: continue
            if not any(np.max(np.abs(t/t[1] - u[2]/u[2][1])) < 1e-4 for u in uniq): uniq.append((c2, np.array(x), t))
        say(f"\n== {cls}: {len(allS)} converged of 1800 starts; distinct tables (|phi/phi(0)| < 3): {len(uniq)}")
        store[cls] = []
        uniq.sort(key=lambda u: np.max(np.abs(np.log(np.abs(u[2]/u[2][1])))) + np.max(np.abs(np.angle(u[2]/u[2][1]))))
        for c2, x, t in uniq:
            n = PF.NP[cls]
            # Jacobian in tolerance units
            f0 = PF.res(cls, x); Jm = np.zeros((len(f0), len(x))); h = 1e-7
            for k in range(len(x)):
                e = np.zeros(len(x)); e[k] = h; Jm[:, k] = (PF.res(cls, x + e) - PF.res(cls, x - e))/(2*h)
            cov = np.linalg.pinv(Jm.T @ Jm)
            # table derivative
            Tj = np.zeros((10, len(x)))
            for k in range(len(x)):
                e = np.zeros(len(x)); e[k] = 1e-7
                d = (table(cls, x + e)/table(cls, x + e)[1] - table(cls, x - e)/table(cls, x - e)[1])/(2e-7)
                Tj[:5, k] = np.abs(t/t[1]) * 0 + np.real(d*np.conj(t/t[1]))/np.abs(t/t[1])   # d|phi|
                Tj[5:, k] = np.imag(d/(t/t[1]))                                            # d arg phi
            st = np.sqrt(np.maximum(np.diag(Tj @ cov @ Tj.T), 0))
            sp = np.sqrt(np.maximum(np.diag(cov), 0))[:n]
            tt = t/t[1]
            zu, zd, ze = PF.model(cls, x); r = mix(Mz(zu), Mz(zd))
            ab = np.abs(tt); ar = np.angle(tt)
            say(f"  chi^2 {c2:.2e}; params {np.round(x[:n], 4)} +- {np.round(sp, 4)}; A_u^2 {(2*x[n])**2:.3f}, A_d^2 {(2*x[n+2])**2:.3f}; J {r['J']:+.2e};"
                f" up branch {''.join('+' if v > 0 else '-' for v in np.linalg.eigvalsh(Mz(zu))[np.argsort(np.abs(np.linalg.eigvalsh(Mz(zu))))])},"
                f" down {''.join('+' if v > 0 else '-' for v in np.linalg.eigvalsh(Mz(zd))[np.argsort(np.abs(np.linalg.eigvalsh(Mz(zd))))])}")
            say("      phi(F)/phi(0), F = -1..3:  |phi| " + ", ".join(f"{a:.4f}({s*1e4:.0f})" for a, s in zip(ab, st[:5]))
                + ";  arg " + ", ".join(f"{a:+.4f}({s*1e4:.0f})" for a, s in zip(ar, st[5:])) + (f";  size p = {abs(t[1]):.4f}" if cls == 'Q1' else ""))
            store[cls].append(dict(chi2=c2, x=x.tolist(), table=[[v.real, v.imag] for v in tt], mod=ab.tolist(), arg=ar.tolist(), sig=st.tolist(), J=r['J']))
    json.dump(store, open('needed.json', 'w'), indent=1)
    open('needed_output.txt', 'w').write("\n".join(out) + "\n")
