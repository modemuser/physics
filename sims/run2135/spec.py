"""jitter at the tick rate: PSD of the force error (carry minus smooth at the same state, in units of Newton's pull) along the orbit."""
import numpy as np, json
from scipy.signal import welch
from cwrap import runA
NS = 2 ** 18; out = []
for eps in (0.01, 0.005):
    for T in (10000, 100000):
        for tag, kw in (('levin r0=0', dict(K=64, lev=1)), ('carry r0=0 (counted level)', dict(K=64)), ('XA carry', dict(K=64, exch=1))):
            norb = (T + NS) / T + 0.1
            S, w, sp, dg = runA(eps, T=T, norb=norb, nspec=NS, spec_skip=T, **kw)
            row = dict(eps=eps, T=T, tag=tag, rms_r=float(sp[:, 0].std()), rms_t=float(sp[:, 1].std()), mean_r=float(sp[:, 0].mean()))
            for c, nm in ((0, 'r'), (1, 't')):
                f, Pxx = welch(sp[:, c], fs=1.0, nperseg=2 ** 14)       # f in cycles a tick
                white = Pxx[f > 0.25].mean()
                lo = (f > 0) & (f < 0.02); sl = np.polyfit(np.log(f[lo]), np.log(Pxx[lo]), 1)[0]
                k1 = np.argmin(abs(f - 1 / T)) if 1 / T > f[1] else 1
                row[f'slope_low_{nm}'] = float(sl); row[f'P_orb_over_white_{nm}'] = float(Pxx[k1] / white); row[f'f_bin1'] = float(f[1])
                row[f'P_at_f_over_white_{nm}'] = {f'{ff:.0e}': float(np.interp(ff, f, Pxx) / white) for ff in (1e-3, 3e-3, 1e-2, 3e-2, 0.1, 0.5)}
            out.append(row); print(json.dumps(row), flush=True)
json.dump(out, open('spec.json', 'w'), indent=1)
