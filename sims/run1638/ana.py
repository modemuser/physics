"""run1638 analysis of green_g*.npz: radial 3D point-sink field (isotropic average from k along x), arrival, half times, static profile."""
import sys, json, numpy as np
D = '<local-path>'
import os
def load(gam, Lq, T=None):
    f = D + (f'green_g{gam}_L{Lq}_T{T}.npz' if T else f'green_g{gam}_L{Lq}.npz')
    z = np.load(f); return z['k'], z['n'].real, int(z['T'])
def radial(ks, Nk, r):
    """n_site(r) = (1/2) (1/(2 pi^2 r)) int k sin(kr) N(k) dk, trapezoid on ks (with k=0 point value 0)."""
    kk = np.concatenate([[0.0], ks]); f = np.concatenate([[0.0], ks * np.sin(ks * r) * Nk]) if Nk.ndim == 1 else None
    return 0.5 / (2 * np.pi ** 2 * r) * np.trapezoid(f, kk)
def analyse(gam, Lq, rs=(2, 3, 4, 6, 8, 12, 16), tgrid=None, TT=None):
    ks, n, T = load(gam, Lq, TT)
    lam = np.where(abs(n[:, T]) > 1e-13, n[:, T] / np.where(abs(n[:, T - 1]) > 0, n[:, T - 1], 1), 0.0)
    lam = np.clip(lam, 0, 1 - 1e-12)
    ibad = ks > 2.2
    lam[ibad] = lam[np.argmin(abs(ks - 2.2))]
    cum = np.cumsum(n, 1)                           # (nk, T+1) cumulative to t
    tail_inf = n[:, T] * lam / (1 - lam)
    Cinf = cum[:, T] + tail_inf
    if tgrid is None: tgrid = np.unique(np.concatenate([np.arange(0, T + 1), np.round(np.geomspace(T, 60000, 60)).astype(int)]))
    out = {}
    for r in rs:
        s = np.sin(ks * r) * ks
        kk = np.concatenate([[0.0], ks])
        win = np.exp(-(ks / 2.6) ** 6)
        def rad(Nk, f0=0.0): return 0.5 / (2 * np.pi ** 2 * r) * np.trapezoid(np.concatenate([[f0], s * Nk * win]), kk)
        Finf = rad(Cinf, r * ks[0] ** 2 * Cinf[0])
        F = []
        for t in tgrid:
            if t <= T: Ck = cum[:, t]
            else: Ck = cum[:, T] + n[:, T] * lam * (1 - lam ** (t - T)) / (1 - lam)
            F.append(rad(Ck))
        F = np.array(F)
        G = np.array([rad(n[:, t]) for t in range(T + 1)]); G[:max(2, int(r))] = 0
        def first(frac): 
            i = np.argmax(F > frac * Finf); return int(tgrid[i])
        out[r] = dict(Finf=Finf, rFinf=r * Finf, r2Finf=r * r * Finf, t1e3=first(1e-3), t10=first(0.1), thalf=first(0.5), t90=first(0.9),
                      tpeakG=int(np.argmax(G[:T + 1])), Gpeak=float(G.max()), Gat2r=float(G[min(T, 2 * r)]), Gprof={int(t): float(G[t]) for t in range(0, T + 1, max(1, T // 40))}, t_half_over_r2=first(0.5) / r ** 2, t_half_over_2r=first(0.5) / (2 * r))
    return out, lam, ks
if __name__ == '__main__':
    res = {}
    for gam, Lq, TT in [(1.0, 6, None), (0.5, 12, None), (0.3, 16, None), (0.1, 24, 500), (0.03, 32, 900)]:
        try: o, lam, ks = analyse(gam, Lq, TT=TT)
        except Exception as e: print('skip', gam, e); continue
        res[str(gam)] = o
        Dd = (1 - lam[:5]) / ks[:5] ** 2
        print('gamma', gam, 'Lq', Lq, ' D from tail ratio at k=.02..:', np.round(Dd, 5))
        for r, d in o.items():
            print('  r=%2d  r*Finf=%.4f  r^2*Finf=%.4f  t(1e-3)=%5d t(10%%)=%5d t_half=%6d t90=%6d  peakG t=%3d  t_half/r^2=%.2f t_half/2r=%.2f' % (r, d['rFinf'], d['r2Finf'], d['t1e3'], d['t10'], d['thalf'], d['t90'], d['tpeakG'], d['t_half_over_r2'], d['t_half_over_2r']))
    json.dump(res, open(D + 'ana.json', 'w'), indent=1)
