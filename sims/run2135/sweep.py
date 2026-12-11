"""run2135 sweep: Part A (test body), Part B (B-phi-N on eight links), Part X (exchange: XA test body, XB two bodies).
Cases run in a process pool; results to res_<part>.json; live progress in progress.json / dashboard.html."""
import numpy as np, json, time, sys, os
from multiprocessing import Pool
from cwrap import runA, runB, advance
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
TS = [1000, 2000, 5000, 10000, 20000, 50000, 100000, 200000, 500000, 1000000, 2000000, 5000000]
EIH = {(0.01, 0.25): 0.206441, (0.01, 1.0): 0.205773, (0.005, 0.25): 0.103511, (0.005, 1.0): 0.103352}   # run2131 B2 (RK4, point field)

def casesA():
    C = []
    for eps in (0.01, 0.005):
        for T in TS:
            C.append(('A', dict(eps=eps, T=T, K=0, tag='smooth')))
            C.append(('A', dict(eps=eps, T=T, K=64, tag='carry r0=0')))
            for r0, sd in ((0, 0), (1, 0), (2, 1), (2, 2), (2, 3), (2, 4)):
                C.append(('A', dict(eps=eps, T=T, K=64, lev=1, r0=r0, seed=sd, tag=f'levin r0={["0","1/2","rand"][r0]}' + (f' s{sd}' if sd else ''))))
            C.append(('A', dict(eps=eps, T=T, K=64, exch=1, tag='XA carry r0=0')))
            C.append(('A', dict(eps=eps, T=T, K=0, exch=1, tag='XA smooth')))
            C.append(('A', dict(eps=eps, T=T, K=64, exch=1, r0=2, seed=1, tag='XA carry rand s1')))
        for K in (256, 1024, 4096, 16384):
            for T in (1000, 10000, 100000):
                C.append(('A', dict(eps=eps, T=T, K=K, tag=f'carry r0=0 K={K}')))
                C.append(('A', dict(eps=eps, T=T, K=K, lev=1, tag=f'levin r0=0 K={K}')))
    return C

def casesB():
    C = []
    for eps in (0.01, 0.005):
        for q in (0.25, 1.0):
            for T in (1000, 10000, 100000, 1000000):
                C.append(('B', dict(eps=eps, q=q, T=T, K=0, rule=0, tag='BphiN smooth 8-link')))
                C.append(('B', dict(eps=eps, q=q, T=T, K=64, rule=0, tag='BphiN carry')))
                C.append(('B', dict(eps=eps, q=q, T=T, K=64, rule=2, tag='BphiN carry levin')))
            for T in (10000, 100000, 1000000):
                for d in (0, 1, 2):
                    C.append(('X', dict(eps=eps, q=q, T=T, K=0, rule=1, delay=d, tag=f'XB smooth delay{d}')))
                    C.append(('X', dict(eps=eps, q=q, T=T, K=64, rule=1, delay=d, tag=f'XB carry delay{d}')))
    return C

def P1pn(x1, x2, v1, v2, m1, m2):
    d = x1 - x2; r = np.linalg.norm(d, axis=1); n = d / r[:, None]
    f1 = 1 + (v1 * v1).sum(1) / 2 - m2 / (2 * r); f2 = 1 + (v2 * v2).sum(1) / 2 - m1 / (2 * r)
    nv = (n * v1).sum(1) + (n * v2).sum(1)
    P = m1 * f1[:, None] * v1 + m2 * f2[:, None] * v2 - (m1 * m2 / (2 * r) * nv)[:, None] * n
    Pf = -(m1 * m2 / (2 * r))[:, None] * (v1 + v2) - (m1 * m2 / (2 * r) * nv)[:, None] * n      # the field terms of P
    return P, Pf

def orbit_drift(t, Y, pe):
    """run2130's measure: orbit averages over periastron windows, increments rotated by -varpi, |mean|"""
    tp, wp = pe[:, 0], pe[:, 1]
    C = np.zeros_like(Y); C[1:] = np.cumsum((Y[1:] + Y[:-1]) / 2 * np.diff(t)[:, None], 0)
    Ci = np.stack([np.interp(tp, t, C[:, j]) for j in (0, 1)], 1)
    avg = np.diff(Ci, axis=0) / np.diff(tp)[:, None]; inc = np.diff(avg, axis=0); w = wp[1:-1]
    c, s = np.cos(-w), np.sin(-w); rot = np.stack([c * inc[:, 0] - s * inc[:, 1], s * inc[:, 0] + c * inc[:, 1]], 1)
    return float(np.linalg.norm(rot.mean(0)))

def work(job):
    part, kw = job; kw = dict(kw); tag = kw.pop('tag'); t0 = time.time()
    if part == 'A':
        eps, T = kw['eps'], kw['T']; norb = 20
        S, w, sp, dg = runA(norb=norb, **kw)
        ad = advance(S[:, 0], S[:, 1:3], min(T, 4000)); ad.pop('peri', None)
        out = dict(part=part, tag=tag, **{k: v for k, v in kw.items()}, adv=ad, win=w, diag=dg[:13].tolist())
    else:
        eps, q, T = kw.pop('eps'), kw.pop('q'), kw['T']; m1 = 1 / (1 + q); m2 = 1 - m1; norb = 20 if part == 'X' else 10
        S, dg = runB(m1, m2, eps, norb=norb, **kw)
        t = S[:, 0]; x1, x2, v1, v2 = S[:, 1:3], S[:, 4:6], S[:, 7:9], S[:, 10:12]; rel = x2 - x1
        ad = advance(t, rel, min(T, 4000)); pe = np.array(ad.pop('peri', [])).reshape(-1, 3)
        P, Pf = P1pn(x1, x2, v1, v2, m1, m2); a = (m1 + m2) / eps; mu = m1 * m2; vN = np.sqrt((m1 + m2) / a)
        DP = orbit_drift(t, P, pe) / (mu * vN) if len(pe) > 3 else None
        # orbit drift: r_p, r_a trend per orbit (relative)
        out = dict(part=part, tag=tag, eps=eps, q=q, **kw, adv=ad, adv_EIH=(ad['adv'] / EIH[(eps, q)] if ad.get('adv') else None), DP=DP,
                   diag=dg[:12].tolist(), rp=pe[:, 2].tolist() if len(pe) else [])
        if part == 'X':
            p1, p2, fl = S[:, 13:15], S[:, 16:18], S[:, 19:21]
            need = P - (p1 + p2)                  # what the field would have to carry if EIH's P were kept
            r = np.linalg.norm(rel, axis=1); E = (m1 * (v1 * v1).sum(1) + m2 * (v2 * v2).sum(1)) / 2 - m1 * m2 / r
            nper = max(1, len(t) // norb)
            out['EN_per_orbit'] = (E[::nper] / abs(E[0])).tolist()
            sc = (m1 * m2 / r).mean()
            f0 = fl - fl.mean(0); n0 = need - need.mean(0); pf0 = Pf - Pf.mean(0)
            def fit(y, xx):
                c = (y * xx).sum() / max((xx * xx).sum(), 1e-300); res = y - c * xx
                return dict(slope=float(c), r2=float(1 - (res * res).sum() / max((y * y).sum(), 1e-300)))
            out['inflight'] = dict(rms_over_m1m2_r=float(np.sqrt((f0 ** 2).sum(1).mean()) / sc), mean_over=(fl.mean(0) / sc).tolist(),
                                   need_rms=float(np.sqrt((n0 ** 2).sum(1).mean()) / sc), Pfield_rms=float(np.sqrt((pf0 ** 2).sum(1).mean()) / sc),
                                   fit_need=fit(f0, n0), fit_Pfield=fit(f0, pf0))
            out['P_total_drift'] = float(np.linalg.norm((p1 + p2 + fl)[-1] - (p1 + p2 + fl)[0]) / (mu * vN))
    out['secs'] = time.time() - t0
    return out

def dash(done, total, t0, last):
    pj = os.path.join(H, 'progress.json'); d = dict(done=done, total=total, elapsed_s=round(time.time() - t0, 1), last=last)
    json.dump(d, open(pj + '.tmp', 'w')); os.replace(pj + '.tmp', pj)
    html = ("<!doctype html><meta http-equiv=refresh content=15><title>run2135</title><style>body{font:14px system-ui;margin:2em}</style>"
            "<h2>run2135: gravity as a carry (eight links as sigma-delta streams)</h2>"
            f"<p><progress value='{done}' max='{total}'></progress> {done}/{total} cases, {d['elapsed_s']} s</p><p>last: {last}</p>"
            "<p>Prediction (brief): Newton and the 1PN perihelion reached at K = 64, error ~ 1/T. Mine: the counted level rectifies (perihelion biased);"
            " the level from the input converges.</p>")
    open(os.path.join(H, 'dashboard.html.tmp'), 'w').write(html); os.replace(os.path.join(H, 'dashboard.html.tmp'), os.path.join(H, 'dashboard.html'))

if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    jobs = (casesA() if which in ('A', 'all') else []) + (casesB() if which in ('B', 'all') else [])
    jobs.sort(key=lambda j: -j[1]['T'])          # long ones first
    print(len(jobs), 'cases', flush=True); t0 = time.time(); res = []
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 6) as pool:
        for k, o in enumerate(pool.imap_unordered(work, jobs)):
            res.append(o); dash(k + 1, len(jobs), t0, f"{o['part']} {o['tag']} T={o['T']} ({o['secs']:.1f} s)")
            if (k + 1) % 20 == 0: print(k + 1, 'done', round(time.time() - t0), 's', flush=True)
    for part in ('A', 'B', 'X'):
        sub = [o for o in res if o['part'] == part]
        if sub: json.dump(sub, open(os.path.join(H, f'res_{part}.json'), 'w'), indent=0)
    print('all done', round(time.time() - t0), 's')
