"""run2146: slow, independent check of the three [75, 229, 167] under R3, layout (ii), one pixel, phase 1 (and of the same
three without meetings): plain Python on root vectors; 'exactly two on a pixel meet'."""
import sys, os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import check
from physics import e8
ip, W, TH = check.ip, check.W, check.TH


def three(idx, ph, lay, n, meet=True):
    r = [np.array(e8.ROOTS[i]) for i in idx]; x = [np.zeros(2, int) for _ in idx]
    r0 = [v.copy() for v in r]; log = []; meets = 0; maxd = 0; ret = None
    for k in range(n):
        d = np.array(check.LAY[lay][(ph + k) % 4])
        r = [W @ v for v in r]; x = [x[i] + ip(r[i], TH) * d for i in range(len(r))]
        if meet:
            for i in range(len(r)):
                for j in range(i + 1, len(r)):
                    alone = all(not (x[q] == x[i]).all() for q in range(len(r)) if q not in (i, j))
                    if (x[i] == x[j]).all() and alone and ip(r[i], r[j]) == -1:
                        r[i], r[j] = -r[j], -r[i]; meets += 1; log.append((k + 1, i, j))
        maxd = max(maxd, max(int(abs(x[i] - x[j]).sum()) for i in range(len(r)) for j in range(i)))
        if ret is None and (k + 1) % 4 == 0 and all((r[i] == r0[i]).all() for i in range(len(r))) and \
                all((x[i] - x[0] == 0).all() for i in range(len(r))):
            ret = (k + 1, meets, maxd, [v.tolist() for v in x])
    return ret, maxd, log[:14]


print('with R3   :', three([75, 229, 167], 1, 'ii', 1200))
print('no meeting:', three([75, 229, 167], 1, 'ii', 1200, meet=False))
