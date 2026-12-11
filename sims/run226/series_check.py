"""Run 226a: loop circulations from per-step series. The conditional mean of every step's circulation
(given positions) is exactly 0 off matter, so steps are martingale differences: batch means are honest errors."""
import sys, json
import numpy as np
for name in sys.argv[1:]:
    z = np.load(f'results/{name}.npz'); a = json.load(open(f'results/{name}.json'))['a']
    print(f'== {name}')
    for key in ('series_tot', 'series_tick'):
        S = z[key].astype(float); T = S.shape[0]
        nb = 100; bm = S[: T // nb * nb].reshape(nb, -1, S.shape[1]).mean(axis=1)
        mean = S.mean(axis=0); se = bm.std(axis=0, ddof=1) / np.sqrt(nb)
        x = S - mean; lag1 = (x[1:] * x[:-1]).mean(0) / (x ** 2).mean(0)
        out = z['loop_s'] >= a + 1
        pull = mean / se
        print(f'  {key}: outside loops s={z["loop_s"][out].min()}..{z["loop_s"][out].max()}: pull max |{np.abs(pull[out]).max():.2f}| rms {np.sqrt((pull[out]**2).mean()):.2f}; '
              f'chi2/dof {((pull[out])**2).mean():.2f}; per-step sd {S.std(0)[out].mean():.2f}, lag-1 autocorr {lag1[out].mean():+.3f}')
        print('    inside:', ', '.join(f's={s}: {m:+.3f}±{e:.3f}' for s, m, e in zip(z['loop_s'][~out], mean[~out], se[~out])))
