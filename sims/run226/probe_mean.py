"""Probe of the exact mean solve: timing at small R, and first look at A0 (drift/sink) and A1 (labels)."""
import sys, time, json
import numpy as np
from lattice import Geometry, mean_steady
from analysis import *
R = int(sys.argv[1]); a = 4.0; lam = 2.0; Om = 0.15
for name, kw, gk in [('drift', dict(), dict(drift=0.08)), ('sink', dict(sink_s=0.5), {}), ('labels', dict(), {})]:
    t0 = time.perf_counter()
    geo = Geometry(R, a, Omega=Om, **gk)
    t1 = time.perf_counter()
    o = mean_steady(geo, lam=lam, k=0.3, **kw)
    U = (o['eta'] - o['tau']) / lam
    tot = o['tau'] + o['eta']
    print(f'--- {name}: geo {t1-t0:.2f}s solve {o["seconds"]:.2f}s  N={geo.N}')
    print('  total density: min %.12f max %.12f' % (tot.min(), tot.max()))
    print('  U max outside matter %.4f' % U[~geo.matter[geo.idx]].max(), ' fit', fit_mass(geo, U, a + 2, R - 2))
    for s in [2, 3, 6, 9]:
        if s < R - 1:
            print(f'  loop s={s}: circ tot {loop_circulation(geo, o["jtot_x"], o["jtot_y"], s):+.3e}  tick {loop_circulation(geo, o["jtick_x"], o["jtick_y"], s):+.3e}')
    print('  max plaquette curl outside r>=a+1: tot %.2e tick %.2e' % (max_plaquette_curl(geo, o['jtot_x'], o['jtot_y'], a + 1), max_plaquette_curl(geo, o['jtick_x'], o['jtick_y'], a + 1)))
    # chirality of the scalar fields outside: tau(x,y,z) vs tau(y,x,z)
    n = geo.n
    T = to_full(geo, o['tau'], lam).reshape(n, n, n)
    out = (~geo.matter).reshape(n, n, n) & geo.inside.reshape(n, n, n)
    print('  chiral part of tau outside: max |tau - mirror| = %.2e' % np.abs(T - T.transpose(1, 0, 2))[out].max())
    if name == 'labels':
        Wx, Wy = 2 * o['Wx'] / lam, 2 * o['Wy'] / lam
        fm = fit_mass(geo, U, a + 2, R - 2); fs = fit_spin(geo, Wx, Wy, a + 2, R - 2)
        sm = source_moments(geo, o['conv'], Om)
        print('  spin fit', fs, ' J/M fit %.4f  source J/M %.4f' % (fs['J'] / fm['M'], sm['J_over_M']))
        rr, om, c = equatorial_drag(geo, Wx, Wy)
        for x, y in zip(rr, om):
            if x > a: print('   rho=%5.2f  omega=%.4e  omega*r^3/(2J)=%.4f' % (x, y, y * x ** 3 / (2 * fs['J'])))
