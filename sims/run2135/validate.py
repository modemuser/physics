"""validation: (1) smooth eight-link B-phi-N in C against run2131 rules.B_acc (point field, fmode 1, smode 2) at tiny ell;
(2) Part A smooth (K = inf) at T = 20000 against run2131's RK4 advance (1.0289 x 6pi at eps 0.01, ell 0.02a)."""
import sys, numpy as np, time
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
from cwrap import *
import rules
rng = np.random.default_rng(1)
for eps in (0.01, 0.005):
    mx = 0
    for _ in range(50):
        m = np.array([rng.uniform(0.3, 0.8)]); m = np.array([m[0], 1 - m[0]]); r = 1 / eps
        x = np.zeros((2, 2)); ang = rng.uniform(0, 6.28); x[1] = r * np.array([np.cos(ang), np.sin(ang)])
        v = rng.normal(size=(2, 2)) * np.sqrt(eps) * 0.6
        aC = accB_smooth(x, v, m, 1e-4 * r)
        aP = rules.B_acc(x[None], v[None], m[None], np.array([1]), np.array([2]), True)[0]
        mx = max(mx, np.abs(aC - aP).max() / (1 / r ** 2))
    print(f'eps={eps}: max |a_C(ell=1e-4 r) - B_acc(point)| / (M/r^2) = {mx:.2e}')
for eps in (0.01,):
    t0 = time.time(); S, w, sp, dg = runA(eps, K=0, T=20000, norb=8, spo=4000); el = time.time() - t0
    ad = advance(S[:, 0], S[:, 1:3], 4000); pred = 6 * np.pi * eps / (1 - 0.09)
    print(f'Part A smooth K=inf, T=20000, 8 orbits: adv/6pi = {ad["adv"]/pred:.5f} (run2131 RK4: 1.0289), sd/6pi {ad["sd"]/pred:.1e}; {el:.2f} s, {el/160000*1e6:.2f} us/tick')
    for T in (1000, 4000):
        S, w, sp, dg = runA(eps, K=0, T=T, norb=8, spo=4000); ad = advance(S[:, 0], S[:, 1:3], min(T, 4000))
        print(f'   T={T}: adv/6pi = {ad["adv"]/pred:.5f}')
