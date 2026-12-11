"""Run 1783 part A: sample the two-parameter family of complex solutions near equal amounts, written directly in the
gauge of the needed amount phi(F): phi(-1) = m_m, phi(0) = 1, phi(1) = m_1 (real: the phase gauge a + bF + gamma[F odd] used up),
phi(2) = m_2 e^{i Psi1}, phi(3) = m_3 e^{i Psi2}; up sides (12),(13),(23) carry phi(1), phi(0), phi(-1), down sides phi(3), phi(2),
phi(1); z = s e^{-i delta} phi per sector. Unknowns (m_m, m_1, m_2, m_3, Psi1, Psi2, s_u, d_u, s_d, d_d): 10 for 8 targets.
Random starts near equal amounts; least squares; solutions kept (all |res| < 1e-7). Output famsample.json, famsample_output.txt."""
import sys, json, numpy as np, multiprocessing as mp
from scipy.optimize import least_squares
from lib83 import *
def tabs(x):
    mm, m1, m2, m3, P1, P2, su, du, sd, dd = x
    pu = np.array(sides_to_edges([m1, 1.0, mm]), complex)
    pd = np.array(sides_to_edges([m3*np.exp(1j*P2), m2*np.exp(1j*P1), m1]), complex)
    return zs(su, du, pu), zs(sd, dd, pd)
def res(x):
    zu, zd = tabs(x); return quark_res(mix(Mz(zu), Mz(zd)))
def branch(z):
    ev = np.linalg.eigvalsh(Mz(z)); o = np.argsort(np.abs(ev)); return ''.join('+' if ev[i] > 0 else '-' for i in o)
def one(seed):
    rng = np.random.default_rng(seed); out = []
    for k in range(20):
        x0 = np.r_[rng.uniform(0.75, 1.3, 4), rng.uniform(-0.7, 0.7, 2), rng.uniform(0.6, 1.2), rng.uniform(-np.pi, np.pi),
                   rng.uniform(0.6, 1.2), rng.uniform(-np.pi, np.pi)]
        r = least_squares(res, x0, method='trf', max_nfev=3000, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if np.max(np.abs(r.fun)) < 1e-7 and np.all(r.x[:4] > 0):
            x = r.x.copy(); zu, zd = tabs(x)
            Jm = r.jac
            out.append(dict(x=x.tolist(), bu=branch(zu), bd=branch(zd), sv=np.linalg.svd(Jm, compute_uv=False).tolist(), J=float(mix(Mz(zu), Mz(zd))['J'])))
    return out
if __name__ == '__main__':
    with mp.Pool(10) as P: R = P.map(one, range(250))
    S = [s for r in R for s in r]
    json.dump(S, open('famsample.json', 'w'))
    out = []
    def say(*a):
        s = " ".join(str(x) for x in a); print(s); out.append(s)
    say(f"starts 5000; solutions {len(S)}")
    X = np.array([s['x'] for s in S])
    from collections import Counter
    say("branch pairs (up, down; signs ordered by |eigenvalue| ascending):", Counter((s['bu'], s['bd']) for s in S).most_common())
    names = ['m_-1', 'm_1', 'm_2', 'm_3', 'Psi1', 'Psi2', 's_u', 'delta_u', 's_d', 'delta_d']
    for i, n in enumerate(names[:6] + ['s_u', 's_d']):
        j = names.index(n); v = X[:, j]
        say(f"  {n}: min {v.min():.4f} 5% {np.percentile(v, 5):.4f} median {np.median(v):.4f} 95% {np.percentile(v, 95):.4f} max {v.max():.4f}")
    open('famsample_output.txt', 'w').write("\n".join(out) + "\n")
