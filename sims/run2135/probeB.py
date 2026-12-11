"""probe Part B (B-phi-N on eight links: rule 0 counted level, 2 level from input) and XB (rule 1 exchange, delay 0/1); timing"""
import numpy as np, time
from cwrap import *
EIH = {(0.01, 0.25): 0.206441, (0.01, 1): 0.205773, (0.005, 0.25): 0.103511, (0.005, 1): 0.103352}   # run2131 B2 (RK4, point field)
for eps in (0.01,):
    for q in (0.25, 1.0):
        m1 = 1 / (1 + q); m2 = 1 - m1
        for T in (10000, 100000):
            for tag, kw in (('smooth', dict(K=0, rule=0)), ('carry', dict(K=64, rule=0)), ('carry_levin', dict(K=64, rule=2)),
                            ('X0 smooth', dict(K=0, rule=1, delay=0)), ('X0 carry', dict(K=64, rule=1, delay=0)),
                            ('XR smooth', dict(K=0, rule=1, delay=1)), ('XR carry', dict(K=64, rule=1, delay=1))):
                t0 = time.time(); S, dg = runB(m1, m2, eps, T=T, norb=8, **kw); el = time.time() - t0
                rel = S[:, 4:6] - S[:, 1:3]; ad = advance(S[:, 0], rel, min(T, 4000))
                print(f'eps={eps} q={q} T={T:>6} {tag:12} adv/EIH={ad["adv"]/EIH[(eps,q)] if ad.get("adv") else None!s:.8} sd={ad.get("sd",0)/EIH[(eps,q)]:.1e} '
                      f'n={ad["n"]} a_o*eps={ad.get("a_o",0)*eps:.4f} e_o={ad.get("e_o",0):.4f} intfail={dg[0]:.0f} maxfl={dg[1]:.0f} {el:.2f}s', flush=True)
