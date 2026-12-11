"""Run 249: read-outs of a rot.py world, with jackknife errors over blocks.

U = (heat - ticks)/lam -> M (fit M (1/r - 1/Rb));  labels W~ = 2 W / lam -> J_lab;  momentum W~_mom = 2 g / lam -> J_mom.
Source moments: J/M_source = Omega <rho^2>_conv (label prediction); net injected torque per conversion from the
injection maps (ix, iy) vs the v-only torque.
Usage: rot_compare.py NAME [--exact]   (--exact: also solve run 226's exact mean for the walk rule)
"""
from __future__ import annotations

import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'run226'))
from analysis import equatorial_drag, fit_mass, fit_spin, shells, source_moments  # noqa: E402
from lattice import Geometry, mean_steady  # noqa: E402

RES = os.path.join(HERE, 'results')


def readouts(geo, f, lam, Om, a, R, gas):
    out = {}
    U = (f['eta'] - f['tau']) / lam
    fm = fit_mass(geo, U, a + 2, R - 3)
    out['M'] = fm['M']; out['Rb_U'] = fm['Rb']
    Wx, Wy = 2 * f['Wx'] / lam, 2 * f['Wy'] / lam
    fs = fit_spin(geo, Wx, Wy, a + 2, R - 3)
    out['J_lab'] = fs['J']; out['J_lab_over_M'] = fs['J'] / fm['M']; out['Rb_lab'] = fs['Rb']
    sm = source_moments(geo, f['conv'], Om)
    out['J_over_M_source'] = sm['J_over_M']
    tot = (f['tau'] + f['eta']) / (2 * lam)
    rr, dens, _ = shells(geo, tot)
    out['density_shell_min'] = float(dens.min()); out['density_shell_max'] = float(dens.max())
    out['density_matter'] = float(tot[geo.matter[geo.idx]].mean())
    out['density_shell_r'] = rr.tolist(); out['density_shells'] = dens.tolist()
    out['U_fit_rms'] = fm['rms']
    if gas:
        gx, gy = 2 * f['gx'] / lam, 2 * f['gy'] / lam
        fg = fit_spin(geo, gx, gy, a + 2, R - 3)
        out['J_mom'] = fg['J']; out['J_mom_over_M'] = fg['J'] / fm['M']; out['Rb_mom'] = fg['Rb']
        out['J_mom_over_J_lab'] = fg['J'] / fs['J']
        X, Y = geo.X[geo.idx], geo.Y[geo.idx]
        tnet = float((X * f['iy'] - Y * f['ix']).sum())
        tv = float(Om * (f['conv'] * (X ** 2 + Y ** 2)).sum())
        out['torque_net_over_v'] = tnet / tv
        rr, om, _ = equatorial_drag(geo, gx, gy)
        out['drag_mom_r'] = rr.tolist(); out['drag_mom_omega'] = om.tolist()
    rr, om, _ = equatorial_drag(geo, Wx, Wy)
    out['drag_lab_r'] = rr.tolist(); out['drag_lab_omega'] = om.tolist()
    return out


def jackknife(fn, z):
    nB = z['nB']
    B = len(nB)
    keys = [k for k in z.files if k != 'nB']
    blocks = {k: z[k] for k in keys}
    full = fn({k: v.sum(axis=0) / nB.sum() for k, v in blocks.items()})
    leaves = []
    for b in range(B):
        m = np.ones(B, bool); m[b] = False
        leaves.append(fn({k: v[m].sum(axis=0) / nB[m].sum() for k, v in blocks.items()}))
    err = {}
    for key in full:
        arr = np.array([l[key] for l in leaves], dtype=float)
        err[key] = np.sqrt((B - 1) / B * ((arr - arr.mean(axis=0)) ** 2).sum(axis=0)).tolist()
    return full, err


def slope_exponent(r, om, Rb, lo, hi):
    r, om = np.asarray(r), np.asarray(om)
    ok = (r >= lo) & (r <= hi) & (om > 0)
    corr = om / (1 - (r / Rb) ** 3)
    if ok.sum() < 3:
        return float('nan')
    return float(np.polyfit(np.log(r[ok]), np.log(corr[ok]), 1)[0])


def main(name, exact=False):
    meta = json.load(open(os.path.join(RES, f'{name}.json')))
    z = np.load(os.path.join(RES, f'{name}.npz'))
    R, a, lam, Om = meta['R'], meta['a'], meta['lam'], meta['Omega']
    geo = Geometry(R, a, Omega=Om)
    gas = meta['motion'] != 'walk'
    full, err = jackknife(lambda f: readouts(geo, f, lam, Om, a, R, gas), z)
    rep = dict(name=name, motion=meta['motion'], R=R, a=a, Omega=Om, steps=meta['steps'], ms_per_step=meta['ms_per_step'])
    for k, v in full.items():
        if isinstance(v, list):
            rep[k] = v; rep[k + '_err'] = err[k]
        else:
            rep[k] = [v, err[k]]
    # falloff of the equatorial dragging (wall-corrected), lab and momentum
    rep['exponent_lab'] = slope_exponent(full['drag_lab_r'], full['drag_lab_omega'], full['Rb_lab'], a + 3, R / 2 + 2)
    if gas:
        rep['exponent_mom'] = slope_exponent(full['drag_mom_r'], full['drag_mom_omega'], full['Rb_mom'], a + 3, R / 2 + 2)
        # the q6 slab prediction: momentum confined to |x| <= a (g_y) and |y| <= a (g_x)
        f = {k: z[k].sum(axis=0) / z['nB'].sum() for k in z.files if k != 'nB'}
        X, Y, Zc = geo.X[geo.idx], geo.Y[geo.idx], geo.Z[geo.idx]
        gy = 2 * f['gy'] / lam
        outside = (np.abs(X) > a + 1)
        inside_slab = (np.abs(X) <= a) & ~geo.matter[geo.idx] & (np.abs(Y) <= a)
        out_both = (np.abs(X) > a + 1) & (np.abs(Y) > a + 1) & (np.abs(Zc) <= a)
        rc = np.hypot(X, Y)
        def wphi(fx, fy):
            return (-Y * fx + X * fy) / np.where(rc > 0, rc, 1)
        nb = z['nB']
        mb = np.array([wphi(z['gx'][b], z['gy'][b])[out_both].mean() / nb[b] * 2 / lam for b in range(len(nb))])
        lb_ = np.array([wphi(z['Wx'][b], z['Wy'][b])[out_both].mean() / nb[b] * 2 / lam for b in range(len(nb))])
        rep['offslab_Wphi_mom'] = [float(mb.mean()), float(mb.std(ddof=1) / np.sqrt(len(nb)))]
        rep['offslab_Wphi_lab'] = [float(lb_.mean()), float(lb_.std(ddof=1) / np.sqrt(len(nb)))]
        rep['offslab_cells'] = int(out_both.sum())
        rep['gy_outside_slab_mean_abs'] = float(np.abs(gy[outside]).mean())
        rep['gy_inside_slab_mean_abs'] = float(np.abs(gy[inside_slab]).mean())
        # per-cell noise scale of gy (block sd / sqrt(B))
        gb = 2 * z['gy'] / z['nB'][:, None] / lam
        rep['gy_cell_err_median'] = float(np.median(gb.std(axis=0) / np.sqrt(len(z['nB']))))
    if exact:
        ex = mean_steady(geo, lam=lam, k=meta['k'], labels=True)
        U = (ex['eta'] - ex['tau']) / lam
        fm = fit_mass(geo, U, a + 2, R - 3)
        fs = fit_spin(geo, 2 * ex['Wx'] / lam, 2 * ex['Wy'] / lam, a + 2, R - 3)
        rep['exact_M'] = fm['M']; rep['exact_J_lab'] = fs['J']; rep['exact_J_over_M'] = fs['J'] / fm['M']
        rep['exact_J_over_M_source'] = source_moments(geo, ex['conv'], Om)['J_over_M']
    with open(os.path.join(RES, f'{name}_report.json'), 'w') as f:
        json.dump(rep, f, indent=1)
    short = {k: v for k, v in rep.items() if not (isinstance(v, list) and len(v) > 2)}
    print(json.dumps(short, indent=0))


if __name__ == '__main__':
    main(sys.argv[1], '--exact' in sys.argv)
