"""run2146, an independent slow check: one pair at a time, plain Python on root vectors (no index tables of run.py).
Returns (period or 0, turning meetings in the period, largest L1 separation, centre equal to the free pair's at every tick)."""
import sys, os, json, random
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8, tick

C = np.array(e8.CARTAN); W = np.array(tick.tick_matrix()); TH = np.array(e8.THETA)
LAY = {'i': [(1, 0), (0, 1), (-1, 0), (0, -1)], 'ii': [(1, 0), (-1, 0), (0, 1), (0, -1)]}
ip = lambda u, v: int(u @ C @ v)


def pair(a, b, off, ph, lay, rule, nticks=6000):
    a, b = np.array(a), np.array(b)
    a0, b0 = a.copy(), b.copy(); af, bf = a.copy(), b.copy()
    xa, xb = np.array([0, 0]), np.array(off); rel0 = xa - xb; xaf, xbf = xa.copy(), xb.copy()
    meets = 0; maxd = int(abs(rel0).sum()); centre = True
    for k in range(nticks):
        d = np.array(LAY[lay][(ph + k) % 4])
        a = W @ a; b = W @ b; xa = xa + ip(a, TH) * d; xb = xb + ip(b, TH) * d
        af = W @ af; bf = W @ bf; xaf = xaf + ip(af, TH) * d; xbf = xbf + ip(bf, TH) * d
        if (xa == xb).all():
            if rule == 'R1':
                g = ip(a, TH)
                if g == -ip(b, TH) and abs(g) == 1:
                    a, b = a - g * TH, b + g * TH; meets += 1
            elif rule == 'R3' and ip(a, b) == -1:
                a, b = -b, -a; meets += 1
        maxd = max(maxd, int(abs(xa - xb).sum()))
        centre &= bool((xa + xb == xaf + xbf).all())
        if (k + 1) % 4 == 0 and (a == a0).all() and (b == b0).all() and (xa - xb == rel0).all():
            return k + 1, meets, maxd, centre
    return 0, meets, maxd, centre


if __name__ == '__main__':
    res = json.load(open(os.path.join(HERE, 'results.json')))
    bad = 0; n = 0
    for key in ('smallest_bound_by_meetings', 'smallest_freed_by_meetings', 'smallest_periodic_with_meetings'):
        for k, lst in res['pairs'][key].items():
            rule, lay = eval(k)
            for e in lst:
                p, m, mx, c = pair(e['a'], e['b'], e['offset of b'], e['phase'], lay, rule, 1500 if 'freed' in key else 6000)
                want = 0 if 'freed' in key else e['period']
                ok = p == want and (p == 0 or (m == e['meetings per period'] and mx == e['largest separation L1']))
                n += 1; bad += not ok
                print(key, k, e['index'], 'run.py:', e['period'], e['meetings per period'], e['largest separation L1'],
                      '| slow:', p, m, mx, 'centre free:', c, '' if ok else '  <-- DIFFERS')
    print(f'{n} cases, {bad} differ')
