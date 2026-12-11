"""Part A, acceleration level: integer link reading against K = inf (same ell) and against the smooth point field."""
import numpy as np, json
from rules import accA
rng = np.random.default_rng(2131); M = 1.0; out = {}
Ks = [64, 256, 1024, 4096, 2**14, 2**16, 2**18, 2**20, 2**22, 2**24]
for eps in (0.01, 0.005):
    a = M / eps; n = 2000
    r = a * (0.7 + 0.6 * rng.random(n)); th = 2 * np.pi * rng.random(n)
    x = np.stack([r * np.cos(th), r * np.sin(th), 0 * r], 1)
    vs = np.sqrt(M / r) * (0.7 + 0.6 * rng.random(n)); ph = 2 * np.pi * rng.random(n)
    v = np.stack([vs * np.cos(ph), vs * np.sin(ph), 0 * r], 1)
    newton = (M / r ** 2)[:, None]
    for ell_f in (0.02, 0.005):
        ell = np.full(n, ell_f * a)
        ainf = accA(x, v, M, np.full(n, np.inf), ell); aex = accA(x, v, M, None, None, exact=True)
        e_link = np.linalg.norm(ainf - aex, axis=1) / newton[:, 0]
        out[f'eps={eps} ell={ell_f}a link bias'] = dict(max=e_link.max(), rms=np.sqrt((e_link ** 2).mean()))
        print(f'eps={eps} ell={ell_f}a: |a(ell, K=inf) - a(point)|/Newton max {e_link.max():.3e} rms {np.sqrt((e_link**2).mean()):.3e}'
              f'   [(2/3)(ell/r)^2 at r=a: {(2/3)*ell_f**2:.2e}; 1PN size eps = {eps}]')
        if ell_f == 0.005: continue
        a1pn = np.linalg.norm(aex - (-(M / r ** 2)[:, None] * x / r[:, None]), axis=1) / newton[:, 0]
        print(f'   1PN part of the smooth acceleration |a - a_Newton|/Newton: median {np.median(a1pn):.3e}')
        for K in Ks:
            aK = accA(x, v, M, np.full(n, float(K)), ell)
            err = np.linalg.norm(aK - ainf, axis=1) / newton[:, 0]
            # signed mean radial error (a bias would act like a change of G)
            rad = ((aK - ainf) * x).sum(1) / r / newton[:, 0]
            out[f'eps={eps} K={K}'] = dict(max=err.max(), rms=np.sqrt((err ** 2).mean()), mean_radial=rad.mean(), Kphi=K * eps / 2)
            print(f'   K={K:>9}: K*phi(a)={K*eps/2:9.1f}  max {err.max():.3e} rms {np.sqrt((err**2).mean()):.3e} mean radial {rad.mean():+.2e}'
                  f'   pred bound sqrt3 (r/ell)/(K eps) = {np.sqrt(3)/(ell_f*K*eps):.2e}')
json.dump(out, open('partA_acc.json', 'w'), indent=1)
