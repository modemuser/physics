"""226b sweep: two ball sinks in a ball box. Shielding x_a, binding, induced multipoles vs (k, d, sizes).
Usage: b_sweep.py R [quick]"""
import sys, json, time
import numpy as np
from lattice import mean_steady
from lattice2 import make_geo, kfield
R = int(sys.argv[1]); quick = len(sys.argv) > 2
lam = 2.0
configs = []
for k in ([0.3] if quick else [0.01, 0.05, 0.3, 1.0]):
    for d in ([10] if quick else [8, 12, 16]):
        for (a1, a2) in ([(3, 3)] if quick else [(3, 3), (3, 2)]):
            configs.append((k, d, a1, a2))
rows = []
T0 = time.time()
for (k, d, a1, a2) in configs:
    t0 = time.time()
    c1, c2 = (-d // 2, 0, 0), (d - d // 2, 0, 0)
    B1, B2 = (c1, 'ball', a1), (c2, 'ball', a2)
    F = {}
    for name, bodies in (('pair', [B1, B2]), ('one', [B1]), ('two', [B2])):
        geo, masks = make_geo(R, 'ball', bodies)
        o = mean_steady(geo, lam=lam, k=kfield(geo, masks, [k] * len(bodies)), labels=False)
        F[name] = dict(U=(o['eta'] - o['tau']) / lam, conv=o['conv'], masks=masks, geo=geo)
    g = F['pair']['geo']; m1, m2 = F['pair']['masks']
    U1, U2, U = F['one']['U'], F['two']['U'], F['pair']['U']
    s1 = F['one']['conv'] * F['one']['masks'][0]; s2 = F['two']['conv'] * F['two']['masks'][0]
    x1 = F['pair']['conv'][m1].sum() / s1.sum(); x2 = F['pair']['conv'][m2].sum() / s2.sum()
    u21 = (U2 * s1).sum() / s1.sum(); u12 = (U1 * s2).sum() / s2.sum()   # other's isolated U, averaged over a's conversions
    xs = np.linalg.solve(np.array([[1, u21 / 2], [u12 / 2, 1]]), [1, 1])
    # masses in U units: M_a0 from the isolated far field ~ proportional to conversions; use conversion sums (same G)
    S0 = s1.sum() + s2.sum(); S = F['pair']['conv'].sum()
    binding = 1 - S / S0
    # GR 1PN static binding: M1 M2 / d relative to M1 + M2; in measured terms: (M1 u21 + M2 u12) / 2 / (M1 + M2)
    gr = (s1.sum() * u21 + s2.sum() * u12) / 2 / S0
    resid = U - (x1 * U1 + x2 * U2)
    outm = ~g.matter[g.idx]
    rows.append(dict(k=k, d=d, a1=a1, a2=a2, x1=x1, x2=x2, x_2x2=xs.tolist(), x_first=[1 - u21 / 2, 1 - u12 / 2],
                     u21=u21, u12=u12, binding=binding, gr_binding_first_order=gr,
                     binding_over_gr=binding / gr, resid_max=float(np.abs(resid[outm]).max()),
                     resid_rms=float(np.sqrt((resid[outm] ** 2).mean())), U_rms=float(np.sqrt((U[outm] ** 2).mean())),
                     U_surface_max=float(U[outm].max()), seconds=time.time() - t0))
    r = rows[-1]
    print(f'k={k} d={d} a=({a1},{a2}): x=({x1:.6f},{x2:.6f}) 2x2=({xs[0]:.6f},{xs[1]:.6f}) first=({1-u21/2:.6f},{1-u12/2:.6f}) '
          f'binding {binding:.5f} vs GR-1PN {gr:.5f} ratio {binding/gr:.4f}; induced resid rms {r["resid_rms"]:.1e} (U rms {r["U_rms"]:.3f}); '
          f'U_surf {r["U_surface_max"]:.2f}; {time.time()-t0:.1f}s', flush=True)
json.dump(dict(R=R, rows=rows, minutes=(time.time() - T0) / 60), open(f'results/b_sweep_R{R}{"_quick" if quick else ""}.json', 'w'), indent=1)
