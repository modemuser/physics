"""Run 226a: read a walker MC result, jackknife its read-outs, compare with the exact mean solve.

Usage: compare.py NAME   (reads results/NAME.npz + NAME.json; writes results/NAME_report.json)
"""
from __future__ import annotations

import json
import os
import sys

import numpy as np

from analysis import (equatorial_drag, fit_mass, fit_spin, loop_circulation, source_moments)
from lattice import Geometry, mean_steady
from mc import RES, live_update


def readouts(geo, f, lam, Om, labels, a, R):
    U = (f['eta'] - f['tau']) / lam
    out = {}
    fm = fit_mass(geo, U, a + 2, R - 3)
    out['M'] = fm['M']
    smax = int((R - 1) / np.sqrt(2))
    s_list = list(range(2, smax + 1))
    out['s_list'] = s_list
    out['circ_tot'] = [loop_circulation(geo, f['jtot_x'], f['jtot_y'], s) for s in s_list]
    out['circ_tick'] = [loop_circulation(geo, f['jtick_x'], f['jtick_y'], s) for s in s_list]
    if labels:
        Wx, Wy = 2 * f['Wx'] / lam, 2 * f['Wy'] / lam
        fs = fit_spin(geo, Wx, Wy, a + 2, R - 3)
        out['J'] = fs['J']
        out['J_over_M'] = fs['J'] / fm['M']
        out['J_over_M_source'] = source_moments(geo, f['conv'], Om)['J_over_M']
        rr, om, _ = equatorial_drag(geo, Wx, Wy)
        out['drag_r'] = rr.tolist(); out['drag_omega'] = om.tolist()
    return out


def jackknife(fn, blocks, nB):
    """blocks: dict of (B, N) sums. Returns (estimate on all, jackknife sd) for every numeric leaf of fn's output."""
    B = len(nB)
    tot = {k: v.sum(axis=0) / nB.sum() for k, v in blocks.items()}
    full = fn(tot)
    leaves = []
    for b in range(B):
        m = np.ones(B, bool); m[b] = False
        fb = {k: v[m].sum(axis=0) / nB[m].sum() for k, v in blocks.items()}
        leaves.append(fn(fb))
    err = {}
    for key, val in full.items():
        if key == 's_list':
            continue
        arr = np.array([l[key] for l in leaves], dtype=float)
        err[key] = (np.sqrt((B - 1) / B * ((arr - arr.mean(axis=0)) ** 2).sum(axis=0))).tolist()
    return full, err


def main(name):
    meta = json.load(open(os.path.join(RES, f'{name}.json')))
    z = np.load(os.path.join(RES, f'{name}.npz'))
    nB = z['nB']
    blocks = {k: z[k] for k in z.files if k not in ('nB', 'loop_s', 'series_tot', 'series_tick')}
    R, a, lam, Om = meta['R'], meta['a'], meta['lam'], meta['Omega']
    geo = Geometry(R, a, Omega=Om, drift=meta['drift'])
    fn = lambda f: readouts(geo, f, lam, Om, meta['labels'], a, R)
    est, err = jackknife(fn, blocks, nB)
    ms = mean_steady(geo, lam=lam, k=meta['k'], sink_s=meta['sink'], gamma=meta['gamma'], labels=meta['labels'])
    exact = readouts(geo, ms, lam, Om, meta['labels'], a, R)
    # per-cell pulls of U and W_phi against the exact mean (cell variance from blocks)
    rep = dict(name=name, meta=meta, mc=est, mc_err=err, exact=exact)
    tot = {k: v.sum(axis=0) / nB.sum() for k, v in blocks.items()}
    Bn = len(nB)
    def cellfield(f):
        return (f['eta'] - f['tau']) / lam
    Ub = np.array([cellfield({k: v[b] / nB[b] for k, v in blocks.items()}) for b in range(Bn)])
    Ue = (ms['eta'] - ms['tau']) / lam
    se = Ub.std(axis=0, ddof=1) / np.sqrt(Bn)
    ok = (~geo.matter[geo.idx]) & (se > 0)
    pull = (Ub.mean(axis=0) - Ue)[ok] / se[ok]
    rep['U_pull'] = dict(mean=float(pull.mean()), rms=float(np.sqrt((pull ** 2).mean())), n=int(ok.sum()))
    if meta['labels']:
        X, Y = geo.X[geo.idx], geo.Y[geo.idx]
        rc = np.hypot(X, Y); okc = ok & (rc > 0)
        def wphi(f):
            return 2 / lam * (-Y * f['Wx'] + X * f['Wy']) / np.where(rc > 0, rc, 1)
        Wb = np.array([wphi({k: v[b] / nB[b] for k, v in blocks.items()}) for b in range(Bn)])
        We = wphi(ms)
        se = Wb.std(axis=0, ddof=1) / np.sqrt(Bn)
        okc &= se > 0
        pull = (Wb.mean(axis=0) - We)[okc] / se[okc]
        rep['W_pull'] = dict(mean=float(pull.mean()), rms=float(np.sqrt((pull ** 2).mean())), n=int(okc.sum()))
    with open(os.path.join(RES, f'{name}_report.json'), 'w') as f:
        json.dump(rep, f, indent=1)
    live_update('report:' + name, dict(mc=est, mc_err=err, exact=exact, U_pull=rep['U_pull'],
                                       W_pull=rep.get('W_pull'), meta=meta))
    # console summary
    print(f'== {name}  R={R} a={a} steps={meta["steps_measured"]}')
    print(f'  M  mc {est["M"]:.4f} ± {err["M"]:.4f}   exact {exact["M"]:.4f}')
    print(f'  U per-cell pull: {rep["U_pull"]}')
    for i, s in enumerate(est['s_list']):
        print(f'  loop s={s:2d}: tot mc {est["circ_tot"][i]:+.4f} ± {err["circ_tot"][i]:.4f} exact {exact["circ_tot"][i]:+.2e} | '
              f'tick mc {est["circ_tick"][i]:+.4f} ± {err["circ_tick"][i]:.4f} exact {exact["circ_tick"][i]:+.2e}')
    if meta['labels']:
        print(f'  J  mc {est["J"]:.4f} ± {err["J"]:.4f}   exact {exact["J"]:.4f}')
        print(f'  J/M mc {est["J_over_M"]:.4f} ± {err["J_over_M"]:.4f}  source(mc conv) {est["J_over_M_source"]:.4f}  exact {exact["J_over_M"]:.4f} / {exact["J_over_M_source"]:.4f}')
        print(f'  W_phi per-cell pull: {rep["W_pull"]}')


if __name__ == '__main__':
    main(sys.argv[1])
