"""Onsager levels with gamma = 0 (Berry phase pi) and gamma = 1/2 (Berry phase 0 or 2 pi) for the w and theta bands, against the computed levels."""
import json, numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad
def area(Efun, E):
    def r_of(ph):
        f = lambda r: Efun(r*np.cos(ph), r*np.sin(ph)) - E
        return brentq(f, 1e-12, 1.2)
    return quad(lambda ph: 0.5*r_of(ph)**2, 0, 2*np.pi, limit=200)[0]
wfun = lambda a, b: np.arccos(np.clip(np.cos(a)*np.cos(b), -1, 1))
tfun = lambda a, b: 0.5*np.arccos(np.clip(np.cos(2*a)*np.cos(2*b), -1, 1))
res = json.load(open('c2_landau_120_240.json'))
out = {}
for Qp, r in res.items():
    beta = r['beta']; lv = r['near0']
    rows = []
    for gam in (0.0, 0.5):
        for name, f in (('w', wfun), ('theta', tfun)):
            Amax = area(f, 0.6); L = []
            for n in range(0, 6):
                tg = 2*np.pi*beta*(n+gam)
                if tg <= 0 or tg > Amax: continue
                L.append(round(brentq(lambda E: area(f, E) - tg, 1e-8, 0.6), 7))
            rows.append((gam, name, L))
    print('Qp', Qp, 'beta', round(beta, 6)); print('  computed:', [(round(a, 7), m) for a, m in lv])
    for g, nme, L in rows: print('  Onsager gamma', g, nme, L)
    print('  lowest nonzero / beta:', lv[1][0]/beta)
    out[Qp] = dict(computed=lv, onsager=rows, E0_over_beta=lv[1][0]/beta)
json.dump(out, open('c2_onsager_half.json', 'w'), indent=1)
