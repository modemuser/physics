"""probe: K = 64, eps = 0.01 and 0.005, a few T, carry r0=0 vs smooth vs level-from-input; timing."""
import numpy as np, time, json
from cwrap import *
out = []
for eps in (0.01, 0.005):
    pred = 6 * np.pi * eps / (1 - 0.09)
    for T in (1000, 10000, 100000):
        row = {}
        for tag, kw in (('smooth', dict(K=0)), ('carry', dict(K=64)), ('carry_levin', dict(K=64, lev=1)), ('exch', dict(K=64, exch=1))):
            t0 = time.time(); S, w, sp, dg = runA(eps, T=T, norb=10, **kw); el = time.time() - t0
            ad = advance(S[:, 0], S[:, 1:3], min(T, 4000))
            row[tag] = ad.get('adv')
            print(f'eps={eps} T={T:>6} {tag:12} adv/6pi={ad["adv"]/pred if ad.get("adv") else None!s:.8} sd/6pi={ad.get("sd",0)/pred:.2e} n={ad["n"]} '
                  f'a_o/a={ad.get("a_o",0)*eps:.5f} e_o={ad.get("e_o",0):.5f} maxJ/v={dg[0]:.3e} bias_r={dg[4]:+.2e} fire/link={dg[9]:.4f} Kphi={dg[10]:.4f} ug/ug_s={dg[11]:.4f} '
                  f'rmsW1={w["rms"][0]:.2e} W512={w["rms"][3]:.2e} intfail={dg[7]:.0f} {el:.2f}s')
