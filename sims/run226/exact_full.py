"""Run 226a full exact-mean runs: falloff of the dragging, J/M, label-decay sweep, drift/sink exterior circulation.
Usage: exact_full.py R a   -> results/exact_R{R}.json
"""
from __future__ import annotations

import json
import os
import sys
import time

import numpy as np
from scipy.optimize import curve_fit

from analysis import (equatorial_drag, fit_mass, fit_spin, loop_circulation, max_plaquette_curl,
                      source_moments, to_full)
from lattice import Geometry, mean_steady
from mc import RES, live_update

R = int(sys.argv[1]); a = float(sys.argv[2]); lam = 2.0; k = 0.3
Om = 0.7 / (a * np.sqrt(2))
out = dict(R=R, a=a, lam=lam, k=k, Omega=Om)
T0 = time.perf_counter()

# --- labels, gamma = 0 ---
geo = Geometry(R, a, Omega=Om)
o = mean_steady(geo, lam=lam, k=k)
U = (o['eta'] - o['tau']) / lam
Wx, Wy = 2 * o['Wx'] / lam, 2 * o['Wy'] / lam
fm = fit_mass(geo, U, a + 3, R - 3); fs = fit_spin(geo, Wx, Wy, a + 3, R - 3)
sm = source_moments(geo, o['conv'], Om)
out['labels'] = dict(seconds=o['seconds'], fit_mass=fm, fit_spin=fs, J_over_M_fit=fs['J'] / fm['M'],
                     J_over_M_source=sm['J_over_M'], rho2_source=sm['rho2'],
                     total_min=float((o['tau'] + o['eta']).min()), total_max=float((o['tau'] + o['eta']).max()),
                     U_surface_max=float(U[~geo.matter[geo.idx]].max()))
rr, om, cnt = equatorial_drag(geo, Wx, Wy)
Rb = fs['Rb']
corr = om / (1 - (rr / Rb) ** 3)
sel = (rr >= a + 3) & (rr <= R / 2)
slope, icpt = np.polyfit(np.log(rr[sel]), np.log(corr[sel]), 1)
out['labels'].update(drag_r=rr.tolist(), drag_omega=om.tolist(), drag_pred=(2 * fs['J'] * (1 / rr ** 3 - 1 / Rb ** 3)).tolist(),
                     falloff_exponent=float(slope), falloff_range=[a + 3, R / 2],
                     omega_r3_over_2J=(corr * rr ** 3 / (2 * fs['J'])).tolist())
# raw (uncorrected) local exponent too
sl_raw = np.polyfit(np.log(rr[sel]), np.log(om[sel]), 1)[0]
out['labels']['falloff_exponent_raw'] = float(sl_raw)
sel2 = (rr >= a + 3) & (rr <= R - 4)
out['labels']['falloff_exponent_wide'] = float(np.polyfit(np.log(rr[sel2]), np.log(corr[sel2]), 1)[0])
out['labels']['n_rings_prereg'] = int(sel.sum())
# gravitomagnetic field B = curl W: check dipole on the z axis and the equator. B_z on the axis = J/r^3 (for W = J x x/(2r^3)),
# B_z on the equator = -J/(2 r^3).  Lattice curl on xy plaquettes around (x+1/2, y+1/2, z).
n = geo.n
WX = to_full(geo, Wx).reshape(n, n, n); WY = to_full(geo, Wy).reshape(n, n, n)
c = geo.c
def Bz(x, y, z):  # plaquette centred at (x+1/2, y+1/2): circulation of site-centred W averaged onto bonds
    wx_b = 0.5 * (WX[c + x, c + y, c + z] + WX[c + x + 1, c + y, c + z]); wx_t = 0.5 * (WX[c + x, c + y + 1, c + z] + WX[c + x + 1, c + y + 1, c + z])
    wy_l = 0.5 * (WY[c + x, c + y, c + z] + WY[c + x, c + y + 1, c + z]); wy_r = 0.5 * (WY[c + x + 1, c + y, c + z] + WY[c + x + 1, c + y + 1, c + z])
    return wx_b + wy_r - wx_t - wy_l
axis = []
for z in range(int(a) + 3, R // 2 + 1):
    rz = np.sqrt(0.5 + z * z)
    axis.append([rz, Bz(-1, -1, z), fs['J'] * (1 / rz ** 3 - 1 / Rb ** 3)])  # on axis B = curl W = J f(r), f = 1/r^3 - 1/Rb^3
# (plaquette around the axis: centre (-1/2,-1/2) -> use x=y=-1 corner so the plaquette straddles the axis)
out['labels']['Bz_axis'] = axis
print(f'labels: {o["seconds"]:.0f}s  M={fm["M"]:.4f} J={fs["J"]:.4f} J/M fit {fs["J"]/fm["M"]:.5f} source {sm["J_over_M"]:.5f} '
      f'exponent {slope:.4f} (raw {sl_raw:.3f})', flush=True)
live_update('exact:R%d' % R, dict(stage='labels done', **{k2: v for k2, v in out['labels'].items() if not isinstance(v, list)}))

# --- label decay sweep (screening) ---
sweep = []
ok = (~geo.matter[geo.idx])
for gamma in [0.001, 0.003, 0.01, 0.03, 0.1]:
    og = mean_steady(geo, lam=lam, k=k, gamma=gamma)
    rr_g, om_g, _ = equatorial_drag(geo, 2 * og['Wx'] / lam, 2 * og['Wy'] / lam)
    Wphi = om_g * rr_g / 4
    s2 = (rr_g >= a + 3) & (rr_g <= R - 4) & (Wphi > 0)
    f = lambda r, A, l: np.log(A) + np.log1p(r / l) - r / l - 2 * np.log(r)
    try:
        (Af, lf), _ = curve_fit(f, rr_g[s2], np.log(Wphi[s2]), p0=[1.0, 1 / np.sqrt(6 * gamma)], maxfev=20000)
    except Exception as e:
        Af, lf = float('nan'), float('nan')
    kap = np.arccosh(3 / (1 - gamma) - 2)
    sweep.append(dict(gamma=gamma, ell_fit=float(lf), ell_continuum=float(1 / np.sqrt(6 * gamma)), ell_lattice_1d=float(1 / kap),
                      Wphi_r10=float(np.interp(10, rr_g, Wphi)), seconds=og['seconds']))
    print('gamma', sweep[-1], flush=True)
out['decay_sweep'] = sweep

# --- drift and sink: exterior circulation and plaquette curls ---
for name, gk, kw in [('drift', dict(drift=0.03), {}), ('sink', {}, dict(sink_s=0.5))]:
    g2 = Geometry(R, a, Omega=Om, **gk)
    o2 = mean_steady(g2, lam=lam, k=k, labels=False, **kw)
    smax = int((R - 1) / np.sqrt(2))
    circ = [[s, loop_circulation(g2, o2['jtot_x'], o2['jtot_y'], s), loop_circulation(g2, o2['jtick_x'], o2['jtick_y'], s)]
            for s in range(2, smax + 1)]
    T = to_full(g2, o2['tau'], lam).reshape(g2.n, g2.n, g2.n)
    outm = (~g2.matter).reshape(g2.n, g2.n, g2.n) & g2.inside.reshape(g2.n, g2.n, g2.n)
    out[name] = dict(seconds=o2['seconds'], circ=circ,
                     max_plaq_curl_tot=max_plaquette_curl(g2, o2['jtot_x'], o2['jtot_y'], a + 1),
                     max_plaq_curl_tick=max_plaquette_curl(g2, o2['jtick_x'], o2['jtick_y'], a + 1),
                     chiral_tau_max=float(np.abs(T - T.transpose(1, 0, 2))[outm].max()),
                     M=fit_mass(g2, (o2['eta'] - o2['tau']) / lam, a + 3, R - 3)['M'])
    print(name, {k2: v for k2, v in out[name].items() if k2 != 'circ'}, 'circ s<=a:', circ[:int(a)], flush=True)
out['minutes'] = (time.perf_counter() - T0) / 60
with open(os.path.join(RES, f'exact_R{R}.json'), 'w') as fh:
    json.dump(out, fh, indent=1)
live_update('exact:R%d' % R, dict(stage='all done', minutes=out['minutes'], J_over_M_fit=out['labels']['J_over_M_fit'],
                                  J_over_M_source=out['labels']['J_over_M_source'], falloff_exponent=out['labels']['falloff_exponent']))
print('done in %.1f min' % out['minutes'])
