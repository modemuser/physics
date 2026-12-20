import math, numpy as np
from physics import observer as OB
from physics.spacetime import observer_time
for n in (10, 12, 13):
    lam, vp, vm, G = OB.boost_plane(n); w = np.array(observer_time(n)[0], float)
    print(f'E{n}: lambda {lam:.6f}, the observer (four frames when n = 12): y0 = {OB.depth_of(w, n):+.6f}, <w,w> = {w@G@w:.0f}')
    for i, f in enumerate(OB.frames(n), 1):
        Q, E = OB.counts_of(f, n)
        print(f'   frame n_{i}: <n,n> = {f@G@f:.0f}  Q = {Q:+.6f}  E = {E:+.6f}  QE = {Q*E:+.6f}  ' + (f'depth {0.5*math.log(Q/E):+.6f}' if Q * E > 0 else 'counts of opposite sign: no depth'))
    for win, tag in (({-1: 1, 0: 1, 1: 1}, 'now (-1,0,+1)'), ({0: 1, 1: 1, 2: 1}, 'ahead (0,1,2)'), ({-2: 1, -1: 1, 0: 1}, 'behind (-2,-1,0)'),
                     ({k: 1 for k in range(30)}, 'the next day'), ({k: 1 for k in range(-29, 1)}, 'the past day'), ({k: 1 for k in range(-15, 15)}, 'a day around now')):
        x = OB.now(w, n, win)
        print(f'   window {tag:18s}: depth {OB.depth_of(x, n):+.6f}  shift {OB.depth_of(x, n) - OB.depth_of(w, n):+.6f}  formula {OB.window_shift(win, n):+.6f}  <x,x>/|counts| = {x@G@x:.4g}')
