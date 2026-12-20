import math, numpy as np, itertools
from physics import observer as OB
from physics.spacetime import observer_time
for n in (10, 11, 12, 13, 16, 20):
    lam, vp, vm, G = OB.boost_plane(n)
    _, T = OB._coxeter(n)
    w = np.array(observer_time(n)[0], float)
    Q, E = OB.counts_of(w, n)
    res = max(np.abs(T @ vp - lam * vp).max(), np.abs(T @ vm - vm / lam).max())
    perp2 = float(w @ G @ w) + 2 * Q * E
    Q1, E1 = OB.counts_of(T @ w, n)
    print(f'E{n}: lam={lam:.8f} null {vp@G@vp:.1e},{vm@G@vm:.1e} <v+,v->={vp@G@vm:.6f} resid {res:.1e} | Q={Q:.6f} E={E:.6f} '
          f'Q/E={Q/E:.6f} y0={0.5*math.log(Q/E):+.6f} u0={math.tanh(0.5*math.log(Q/E)):+.6f} <w,w>={w@G@w:.0f} |w_perp|^2={perp2:.6f} '
          f'one turn: Q ratio {Q1/Q:.6f} E ratio {E1/E:.6f}')
print('order dependence at E12:')
for order in (tuple(range(12)), tuple(reversed(range(12))), tuple(i for i in range(12) if i % 2 == 0) + tuple(i for i in range(12) if i % 2)):
    o = OB.structural_observer(12, 0, order); print('  ', order[:4], '...', f'y0={o.y:+.6f} u0={o.u:+.6f} Q/E={o.count_ratio:.6f}')
