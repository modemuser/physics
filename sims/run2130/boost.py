"""(b) Clean boost test. For each rule (EIH, D2) and q in {1, 0.25} (eps = 0.01, e = 0.3):
 1. comoving solution from the standard data (apastron, t' = 0), integrated forward 10.5 orbits and back 1000 steps;
 2. lab data on the lab slice t = 0: body a at comoving time t'_a solving t'_a = -V x'_a(t'_a) (Hermite-interpolated
    comoving solution), positions and velocities Lorentz-transformed (lab moves at -V relative to the binary, i.e. the
    binary moves at +V along x in the lab);
 3. evolve in the lab with the same rule; transform both worldlines back, Hermite-interpolate each to the comoving run's
    time grid; measure the periastron advance there with batch.run's estimator, and the worldline deviation from the
    comoving solution itself."""
import json, sys, time, numpy as np
from rules import *
from dash import Dash

E = 0.3; QS = (1., 0.25); VS = (0.02, 0.05, 0.1, 0.3); SPO = 12000; NREF = 10.5
RUN = sys.argv[1].split(',') if len(sys.argv) > 1 else ['EIH', 'D2', 'static_nodt']
TAG = sys.argv[2] if len(sys.argv) > 2 else ''
JOBS = [(r, ep) for ep in (0.01, 0.005) for r in RUN]  # eps = 0.005 and the static rule (a positive control) added to the brief
D = Dash('run2130 (b): clean boost test' + TAG, [f'{r} {ep} {s}' for r, ep in JOBS for s in ('comoving', 'lab')],
         'Prediction: at V = 0.02 to 0.1, D2\'s change of precession equals EIH\'s within the noise; EIH\'s own change shrinks with V.', fn=f'progress{TAG}.json', page=f'dashboard{TAG}.html')

def herm(ts, xs, vs, tq):
    """cubic Hermite: ts (N,) increasing, xs, vs (N,d), tq (Q,) -> (Q,d)"""
    i = np.clip(np.searchsorted(ts, tq) - 1, 0, len(ts) - 2); t0 = ts[i]; h = ts[i + 1] - t0; s = ((tq - t0) / h)[:, None]; h_ = h[:, None]
    return ((2 * s ** 3 - 3 * s ** 2 + 1) * xs[i] + (s ** 3 - 2 * s ** 2 + s) * h_ * vs[i]
            + (-2 * s ** 3 + 3 * s ** 2) * xs[i + 1] + (s ** 3 - s ** 2) * h_ * vs[i + 1])

def lorentz_pt(t, x, y, vx, vy, V):
    """event and velocity from the frame S to the frame moving at +V along x relative to S"""
    g = 1 / np.sqrt(1 - V * V); den = 1 - V * vx
    return g * (t - V * x), g * (x - V * t), y, (vx - V) / den, vy / (g * den)

def adv_on(tg, rel):
    tp, wp = periastra(tg, rel); return tp, np.diff(wp) - 2 * np.pi

out = []
for rule, EPS in JOBS:
    acc = RULES[rule]; A = 1 / EPS; T = 2 * np.pi * A ** 1.5; dt = T / SPO; NBACK = int(1.2 * 0.3 / 0.97 * A * (1 + E) / dt) + 50
    m1 = np.array([1 / (1 + q) for q in QS]); x0, v0, m = initial(m1, 1 - m1, np.full(2, A), np.full(2, E))
    t0 = time.time()
    Xf, Vf, tf = integrate(acc, x0, v0, m, np.full(2, dt), int(NREF * SPO), progress=D.prog(f'{rule} {EPS} comoving'))
    Xb, Vb, tb = integrate(acc, x0, v0, m, np.full(2, -dt), NBACK)
    D.timing(f'{rule} {EPS} comoving', time.time() - t0)
    # comoving worldlines on [-NBACK dt, NREF T], increasing time
    Xc = np.concatenate([Xb[:0:-1], Xf]); Vc = np.concatenate([Vb[:0:-1], Vf]); tc = np.concatenate([tb[:0:-1, 0], tf[:, 0]])
    tgrid = tf[:, 0]  # the comoving run's own grid, t' >= 0
    near = np.abs(tc) < 0.5 * A * (1 + E)  # accelerations of the stored comoving states, for Hermite interpolation of velocities
    Ac = {}
    for iq in range(len(QS)):
        Ac[iq] = np.zeros((len(tc), 2, 2)); Ac[iq][near] = acc(Xc[near, iq], Vc[near, iq], np.repeat(m[iq:iq + 1], near.sum(), 0))
    # lab initial data for every (q, V)
    cases = [(iq, q, V) for iq, q in enumerate(QS) for V in VS]; K = len(cases)
    xl = np.zeros((K, 2, 2)); vl = np.zeros((K, 2, 2)); ml = np.zeros((K, 2)); dtl = np.zeros(K)
    for k, (iq, q, V) in enumerate(cases):
        g = 1 / np.sqrt(1 - V * V); ml[k] = m[iq]; dtl[k] = g * dt
        for b in (0, 1):
            ts = 0.
            for _ in range(50):
                p = herm(tc, Xc[:, iq, b], Vc[:, iq, b], np.array([ts]))[0]; ts = -V * p[0]
            p = herm(tc, Xc[:, iq, b], Vc[:, iq, b], np.array([ts]))[0]
            w = herm(tc, Vc[:, iq, b], Ac[iq][:, b], np.array([ts]))[0]
            # to the lab (the lab moves at -V relative to the comoving frame)
            tl, xL, yL, vxL, vyL = lorentz_pt(ts, p[0], p[1], w[0], w[1], -V)
            assert abs(tl) < 1e-9, tl
            xl[k, b] = (xL, yL); vl[k, b] = (vxL, vyL)
    t0 = time.time()
    nl = int(NREF * SPO)
    XL, VL, tl = integrate(acc, xl, vl, ml, dtl, nl, progress=D.prog(f'{rule} {EPS} lab'))
    D.timing(f'{rule} {EPS} lab', time.time() - t0)
    tp_ref = {}
    for iq, q in enumerate(QS):
        rel = Xf[:, iq, 1] - Xf[:, iq, 0]; tp_ref[iq] = adv_on(tgrid, rel)
    rows = []
    for k, (iq, q, V) in enumerate(cases):
        # both worldlines back to the comoving frame
        W = []
        for b in (0, 1):
            tq_, xq, yq, vxq, vyq = lorentz_pt(tl[:, k], XL[:, k, b, 0], XL[:, k, b, 1], VL[:, k, b, 0], VL[:, k, b, 1], V)
            W.append((tq_, np.stack([xq, yq], 1), np.stack([vxq, vyq], 1)))
        lo = max(W[0][0][0], W[1][0][0], 0.); hi = min(W[0][0][-1], W[1][0][-1], tgrid[-1])
        sel = (tgrid >= lo) & (tgrid <= hi) if np.isfinite(lo) and np.isfinite(hi) else np.zeros(len(tgrid), bool)
        if not np.isfinite(XL[:, k]).all():  # the lab binary blew up (bodies merged); keep only the finite stretch
            bad = np.where(~np.isfinite(XL[:, k]).all(axis=(1, 2)))[0][0]; hi = min(hi, min(W[b][0][bad - 1] for b in (0, 1)))
            sel = (tgrid >= lo) & (tgrid <= hi)
        tg = tgrid[sel]
        if sel.sum() < SPO:
            rows.append(dict(rule=rule, eps=EPS, q=q, V=V, n_orbits=0, blew_up=True)); print(f"{rule:6} eps={EPS} q={q:<5} V={V:<5} blew up before one orbit", flush=True); continue
        Pb = [herm(W[b][0], W[b][1], W[b][2], tg) for b in (0, 1)]
        relb = Pb[1] - Pb[0]; relr = (Xf[:, iq, 1] - Xf[:, iq, 0])[sel]
        dev = np.linalg.norm(relb - relr, axis=1) / A
        # same periastra in both (same window, same grid, same estimator)
        tpb, advb = adv_on(tg, relb); tpr, advr = adv_on(tg, relr)
        n = min(len(advb), len(advr)); advb, advr = advb[:n], advr[:n]
        if n < 2: rows.append(dict(rule=rule, eps=EPS, q=q, V=V, n_orbits=int(n), blew_up=True)); print(f"{rule:6} eps={EPS} q={q:<5} V={V:<5} fewer than 2 periastra", flush=True); continue
        pr = advr.mean(); d = (advb - advr)
        # worldline deviation of each body (not only the relative vector)
        devb = max(np.linalg.norm(Pb[b] - Xf[sel, iq, b], axis=1).max() for b in (0, 1)) / A
        rows.append(dict(rule=rule, eps=EPS, q=q, V=V, n_orbits=n, prec_rest=float(pr), prec_boost=float(advb.mean()),
                         Delta_rel=float(d.mean() / pr), Delta_noise=float(d.std(ddof=1) / np.sqrt(n) / pr) if n > 1 else float('nan'),
                         per_orbit_spread_rest=float(np.ptp(advr)), dev_rel_max=float(dev.max()), dev_rel_end=float(dev[-1]),
                         dev_body_max=float(devb), window=[float(lo), float(hi)]))
        r = rows[-1]
        print(f"{rule:6} eps={EPS} q={q:<5} V={V:<5} prec_rest={pr:.6f} boosted={r['prec_boost']:.6f}  Delta/prec={r['Delta_rel']:+.3e} +- {r['Delta_noise']:.1e}"
              f"  max|rel_b - rel|/a={r['dev_rel_max']:.2e}  max body dev/a={devb:.2e}  orbits={n}", flush=True)
    D.rows(f'{rule} eps={EPS}', rows); out += rows
json.dump(out, open(f'boost{TAG}.json', 'w'), indent=1)
D.done()
