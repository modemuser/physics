"""Run 1783 part A: points of the family pinned by two more conditions:
 (E) the electron on its Koide branch with the amounts' size fixed by the root at rest (phi(0) = 1) on its own form (sqrt2, 2/9):
     S_e = (1/2)(m_1^2 + m_2^2 + m_3^2) = S_E (Koide's Q as the hop share, exact masses);
 (V) an even modulus about the root at rest: m_-1 = m_1.
 10 equations, 10 unknowns: isolated points. For each: the needed table phi(F), the electron's other condition as a requirement on
 the rule's absolute phase sum A_1 + A_2 + A_3 (the gauge is free for the quarks, not for the electron), and uncertainties from
 the tolerances (each target moved by one tolerance, the shifts added in quadrature). Also the same with (E) only, tabulated
 along the curve on the main sheets. Output pinned_output.txt, pinned.json."""
import json, numpy as np, multiprocessing as mp
from scipy.optimize import least_squares
import lib83
from lib83 import *
from famsample import tabs, branch
def resid(x, shift=None):
    if shift is not None:
        old = (dict(lib83.MQ), dict(lib83.CKM))
    zu, zd = tabs(x); r = quark_res(mix(Mz(zu), Mz(zd)))
    if shift is not None: r = r - shift
    mm, m1, m2, m3 = x[:4]
    return np.r_[r, (m1**2 + m2**2 + m3**2 - 2*SR_E[0])/1e-3, (mm - m1)/1e-3]
def norm(x):
    x = np.array(x, float)
    for si, di in ((6, 7), (8, 9)):
        if x[si] < 0: x[si] = -x[si]; x[di] += np.pi
    for k in (4, 5, 7, 9): x[k] = (x[k] + np.pi) % (2*np.pi) - np.pi
    return x
def solve_from(x0, shift=None):
    r = least_squares(lambda x: resid(x, shift), x0, method='lm', xtol=1e-15, ftol=1e-15, max_nfev=3000)
    return np.max(np.abs(r.fun)) < 1e-7 and np.all(r.x[:4] > 0), r.x
def work(x0):
    ok, x = solve_from(np.array(x0)); return (ok, norm(x).tolist())
if __name__ == '__main__':
    S = json.load(open('famsample.json'))
    seeds = [s['x'] for s in S if max(abs(np.log(np.array(s['x'][:4])))) < 0.35]
    with mp.Pool(10) as P: R = P.map(work, seeds)
    sols = []
    for ok, x in R:
        if not ok: continue
        x = np.array(x)
        key = np.r_[x[:4], abs(x[4]), abs(x[5])]
        if not any(np.max(np.abs(key - k)) < 1e-6 for k, _ in sols): sols.append((key, x))
    out = []
    def say(*a):
        s = " ".join(str(v) for v in a); print(s); out.append(s)
    say(f"seeds {len(seeds)}; distinct pinned points (up to conjugation, Psi -> -Psi): {len(sols)}")
    tol_shift = np.eye(8)
    rows = []
    for key, x in sorted(sols, key=lambda t: t[0][1]):
        zu, zd = tabs(x); r = mix(Mz(zu), Mz(zd))
        mm, m1, m2, m3, P1, P2, su, du, sd, dd = x
        # uncertainties: move each target by one tolerance (residual shift of 1), re-solve
        dev = []
        for k in range(8):
            for sg in (1, -1):
                ok, y = solve_from(x, shift=sg*tol_shift[k])
                if ok:
                    y = norm(y); d = y[:6] - x[:6]; d[4:6] = np.angle(np.exp(1j*d[4:6])); dev.append((k, sg, d))
        D = np.zeros(6)
        for k in range(8):
            ds = [d for kk, sg, d in dev if kk == k]
            if ds: D += np.max(np.abs(np.array(ds)), axis=0)**2
        D = np.sqrt(D)
        # electron's phase condition on the rule's absolute phases: |Pi| cos(A1 + A2 + A3 - 2/3)/(2 sqrt2) = R_E
        Pi = m1*m2*m3; cosv = 2*np.sqrt(2)*SR_E[1]/Pi
        need = (2/3 + np.arccos(np.clip(cosv, -1, 1)), 2/3 - np.arccos(np.clip(cosv, -1, 1))) if abs(cosv) <= 1 else None
        # what a linear phi = 1 + cF would need: fit c to the table in the gauge (least squares over gauge b, gamma)
        tab = np.array([mm, 1.0, m1, m2*np.exp(1j*P1), m3*np.exp(1j*P2)]); FF = np.array([-1, 0, 1, 2, 3.])
        def lin(p):
            c = p[0] + 1j*p[1]; g = np.exp(1j*(p[2]*FF + p[3]*(FF % 2 == 1)))*(1 + c*FF)/p[4]
            return np.r_[(g - tab).real, (g - tab).imag]
        best = None
        for c0 in (0.25j, -0.25j, 0.1, -0.1, 0.3j + 0.05):
            q = least_squares(lin, [c0.real if isinstance(c0, complex) else c0, c0.imag if isinstance(c0, complex) else 0, 0.2, 0, 1.0])
            if best is None or q.cost < best.cost: best = q
        say(f"\npoint: branches {branch(zu)},{branch(zd)}; J {r['J']:+.3e}")
        say(f"   phi(-1..3) = {mm:.4f}({D[0]*1e4:.0f}), 1, {m1:.4f}({D[1]*1e4:.0f}), {m2:.4f}({D[2]*1e4:.0f}) e^(i {P1:+.4f}({D[4]*1e4:.0f})), {m3:.4f}({D[3]*1e4:.0f}) e^(i {P2:+.4f}({D[5]*1e4:.0f}))"
            f"   [gauge: phi real at F = -1, 0, 1; uncertainties in units of 1e-4 from one tolerance on each target]")
        say(f"   s_u = {su:.4f} (A_u^2 {(2*su)**2:.4f}), delta_u {du:+.4f}; s_d = {sd:.4f} (A_d^2 {(2*sd)**2:.4f}), delta_d {dd:+.4f}")
        say(f"   electron's second condition: the rule's own phases must give A_1 + A_2 + A_3 = {None if need is None else np.round(need, 4)} (mod 2 pi);"
            f" |phi(1) phi(2) phi(3)| = {Pi:.4f}, cos needed {cosv:.4f}")
        cc = best.x[0] + 1j*best.x[1]
        say(f"   nearest linear table (gauge and size free): c = {cc:.4f}, rms misfit {np.sqrt(2*best.cost/10):.4f}")
        rows.append(dict(x=x.tolist(), D=D.tolist(), bu=branch(zu), bd=branch(zd), J=r['J'], need=None if need is None else list(need), c_lin=[cc.real, cc.imag], lin_rms=float(np.sqrt(2*best.cost/10))))
    json.dump(rows, open('pinned.json', 'w'), indent=1)
    open('pinned_output.txt', 'w').write("\n".join(out) + "\n")
