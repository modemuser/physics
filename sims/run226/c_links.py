"""Run 226c Step 1: link waves (Grover / TLM scattering) with the matter sink; time-averaged fields vs the walkers' exact mean.

Every node has 6 incoming link amplitudes inc[d] (arrived travelling in direction d). One tick:
  V = (1/3) sum_d inc[d]                      node amplitude
  out[d] = alpha V - inc[opp d]               lossy Grover coin; alpha = 1 - k in matter, 1 elsewhere
  heat links: out_h[d] = V_h - inc_h[opp d] + (1 - alpha) V_tick     (the amplitude lost by ticks becomes heat)
  inc[d](x + e_d) <- out[d](x)                one link per tick
Reservoir nodes (|x| > R) are clamped: V = lam. Real amplitudes; with alpha = 1 the coin is orthogonal (unitary).
Read-outs (match the walkers' mean-field roles): ticks tau = alpha V_tick (density after conversion),
heat eta = V_h + (1 - alpha) V_tick. Static fixed points of this recurrence are the walkers' MeanSteady.
Usage: c_links.py NAME R a k steps [--avg_from T0] [--nodes]
"""
from __future__ import annotations

import argparse, json, os, time
import numpy as np
from lattice import Geometry, mean_steady
from mc import RES, live_update

OPP = [1, 0, 3, 2, 5, 4]
SHIFT = [(0, 1), (0, -1), (1, 1), (1, -1), (2, 1), (2, -1)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('name'); ap.add_argument('R', type=int); ap.add_argument('a', type=float)
    ap.add_argument('k', type=float); ap.add_argument('steps', type=int)
    ap.add_argument('--avg_from', type=int, default=None); ap.add_argument('--lam', type=float, default=2.0)
    ap.add_argument('--live_every', type=int, default=500)
    ap.add_argument('--coin', default='damped'); ap.add_argument('--k_walk', type=float, default=None)
    A = ap.parse_args()
    global COIN
    COIN = A.coin
    lam = A.lam
    geo = Geometry(A.R, A.a)
    n = geo.n
    shape = (n, n, n)
    inside = geo.inside.reshape(shape); matter = geo.matter.reshape(shape)
    if A.coin == 'damped':
        kk = A.k
        a_ = (2 - np.sqrt(4 - 4 * (1 - kk) * (1 - kk))) / (2 * (1 - kk)) if kk < 1 else 0.0   # (1-a)^2/(1+a^2) = k
        alpha = np.where(matter, a_, 1.0)
        print('damped coin alpha = %.5f for k = %.3f' % (a_, kk))
    else:
        alpha = np.where(matter, 1 - A.k, 1.0)
    res = ~inside
    inc_t = np.full((6,) + shape, lam / 2); inc_h = np.full((6,) + shape, lam / 2)
    T0 = A.avg_from if A.avg_from is not None else A.steps // 2
    acc_tau = np.zeros(shape); acc_eta = np.zeros(shape); acc_tau2 = np.zeros(shape); acc_eta2 = np.zeros(shape)
    acc_tot = np.zeros(shape)
    nacc = 0
    # node counts per cell from pair rates with the wave amplitudes (mean-field run-205 rule, n0 = 20, q = 1/4)
    n0, q = 20.0, 0.25
    nodes = np.full(shape, n0); acc_nodes = np.zeros(shape)
    hist = []
    t_start = time.perf_counter(); times = []
    ex = mean_steady(geo, lam=lam, k=A.k, labels=False)
    tau_ex = np.full(n ** 3, lam); tau_ex[geo.idx] = ex['tau']; tau_ex = tau_ex.reshape(shape)
    eta_ex = np.full(n ** 3, lam); eta_ex[geo.idx] = ex['eta']; eta_ex = eta_ex.reshape(shape)
    probe_r = [A.a + 2, (A.a + A.R) / 2]
    rr = geo.r.reshape(shape)
    pmask = [inside & (~matter) & (np.abs(rr - p) < 0.5) for p in probe_r]
    for step in range(A.steps):
        ts = time.perf_counter()
        Vt = inc_t.sum(0) / 3; Vh = inc_h.sum(0) / 3
        Vt[res] = lam; Vh[res] = lam
        free_t = Vt - inc_t[OPP]
        out_t = alpha * free_t                       # damped node: the whole scattering is attenuated
        out_h = Vh - inc_h[OPP] + (1 - alpha) * free_t   # what the ticks lose goes to heat
        if COIN == 'v1':
            out_t = alpha * Vt - inc_t[OPP]; out_h = Vh + (1 - alpha) * Vt - inc_h[OPP]
        for d, (ax, s) in enumerate(SHIFT):
            inc_t[d] = np.roll(out_t[d], s, axis=ax)
            inc_h[d] = np.roll(out_h[d], s, axis=ax)
        if COIN == 'v1':
            tau = alpha * Vt; eta = Vh + (1 - alpha) * Vt
        else:
            tau = Vt; eta = Vh
        # node counts: dn = (1/3) h^2/2 - q n/(3 n0) S^2/2 (per step, mean-field pair rates with amplitudes)
        S = tau + eta
        nodes = nodes + (eta ** 2 / 2) / 3 - q * nodes / (3 * n0) * (S ** 2 / 2)
        if step >= T0:
            acc_tau += tau; acc_eta += eta; acc_tau2 += tau ** 2; acc_eta2 += eta ** 2; acc_tot += S
            acc_nodes += nodes; nacc += 1
        times.append(time.perf_counter() - ts)
        if step % 50 == 0:
            dev = [float(np.abs(tau - tau_ex)[m].mean()) for m in pmask]
            hist.append(dict(t=step, dev_near=dev[0], dev_mid=dev[1],
                             link_rms=float(np.sqrt((inc_t[:, inside] ** 2).mean())),
                             S_dev=float(np.abs(S - 2 * lam)[inside].max())))
        if (step + 1) % A.live_every == 0 or step + 1 == A.steps:
            live_update('226c:' + A.name, dict(step=step + 1, total=A.steps, ms_per_step=1e3 * np.mean(times[-50:]),
                                               eta_min=(A.steps - step - 1) * np.mean(times[-50:]) / 60,
                                               R=A.R, a=A.a, k=A.k, hist=hist[-200:]))
    # read-outs vs exact mean
    tm, em = acc_tau / nacc, acc_eta / nacc
    var_t = acc_tau2 / nacc - tm ** 2; var_e = acc_eta2 / nacc - em ** 2
    U_w = (em - tm) / lam; U_ex = (eta_ex - tau_ex) / lam
    ok = inside & (~matter)
    Rr = np.rint(rr).astype(int)
    prof = []
    for r in range(int(A.a) + 1, A.R + 1):
        m = ok & (Rr == r)
        if not m.any():
            continue
        Uw, Ue = U_w[m].mean(), U_ex[m].mean()
        clock_w, clock_e = (tm[m] / em[m]).mean(), (tau_ex[m] / eta_ex[m]).mean()
        ruler_w = (acc_nodes[m] / nacc).mean() / n0
        Hh = 1 + U_ex[m] / 2
        prof.append(dict(r=r, U_wave=float(Uw), U_walk=float(Ue), clock_wave=float(clock_w), clock_walk=float(clock_e),
                         ruler_wave=float(ruler_w), ruler_H2=float((Hh ** 2).mean()),
                         tau_rms_osc=float(np.sqrt(np.maximum(var_t[m], 0)).mean())))
    summ = dict(name=A.name, R=A.R, a=A.a, k=A.k, steps=A.steps, avg_from=T0, nacc=nacc,
                ms_per_step=1e3 * float(np.mean(times)), ms_first10=[1e3 * x for x in times[:10]],
                minutes=(time.perf_counter() - t_start) / 60,
                max_abs_dU=float(np.abs(U_w - U_ex)[ok].max()), rms_dU=float(np.sqrt(((U_w - U_ex)[ok] ** 2).mean())),
                total_uniform_max_dev=float(np.abs(acc_tot / nacc - 2 * lam)[inside].max()),
                profile=prof, hist=hist)
    json.dump(summ, open(os.path.join(RES, f'c_{A.name}.json'), 'w'), indent=1)
    print(json.dumps({k: summ[k] for k in ('name', 'ms_per_step', 'minutes', 'max_abs_dU', 'rms_dU', 'total_uniform_max_dev')}))
    for p in prof[::max(1, len(prof) // 8)]:
        print('  r=%2d  U wave %.5f walk %.5f | clock %.5f / %.5f | ruler(nodes) %.5f vs H^2 %.5f | osc rms %.2e' %
              (p['r'], p['U_wave'], p['U_walk'], p['clock_wave'], p['clock_walk'], p['ruler_wave'], p['ruler_H2'], p['tau_rms_osc']))
    h = hist
    print('  link rms over time:', [round(x['link_rms'], 3) for x in h[::max(1, len(h) // 8)]])
    print('  |tau - walker| near/mid over time:', [(x['t'], round(x['dev_near'], 4), round(x['dev_mid'], 4)) for x in h[::max(1, len(h) // 8)]])


if __name__ == '__main__':
    main()
