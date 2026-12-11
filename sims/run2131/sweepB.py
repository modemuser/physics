"""Part B orbits: B-u, B-phi, B-phi-N, D2 (boosted modem field + source-acceleration term), EIH. Precession and 1PN momentum."""
import numpy as np, json, sys, time
from rules import B_acc, eih_acc, P1pn
import dash
RULES = dict(Bu=(0, 0), Bphi=(1, 0), BphiN=(1, 2), D2=(0, 1))
grid = [(eps, q) for eps in (0.01, 0.005) for q in (0.25, 1.0)]; e = 0.3; norb, spo = 8, 20000
def run(which):
    rows = [(name, eps, q) for name in which for (eps, q) in grid]
    K = len(rows); q = np.array([r[2] for r in rows]); a = 1 / np.array([r[1] for r in rows])
    m1 = 1 / (1 + q); m2 = q / (1 + q); m = np.stack([m1, m2], 1); M = 1.0
    fm = np.array([RULES.get(r[0], (0, 0))[0] for r in rows]); sm = np.array([RULES.get(r[0], (0, 0))[1] for r in rows])
    acc = (lambda x, v: eih_acc(x, v, m)) if which == ['EIH'] else (lambda x, v: B_acc(x, v, m, fm, sm))
    ra = a * (1 + e); vrel = np.sqrt(M * (1 - e) / (a * (1 + e)))
    x = np.zeros((K, 2, 2)); v = np.zeros((K, 2, 2))
    x[:, 0, 0] = -m2 / M * ra; x[:, 1, 0] = m1 / M * ra; v[:, 0, 1] = -m2 / M * vrel; v[:, 1, 1] = m1 / M * vrel
    dt = 2 * np.pi * np.sqrt(a ** 3 / M) / spo; D = dt[:, None, None]
    n = norb * spo; Rr = np.empty((n, K)); A = np.empty((n, K)); Ps = []; every = 20
    tag = 'B ' + '+'.join(which)
    for s in range(n):
        k1x, k1v = v, acc(x, v)
        k2x, k2v = v + D / 2 * k1v, acc(x + D / 2 * k1x, v + D / 2 * k1v)
        k3x, k3v = v + D / 2 * k2v, acc(x + D / 2 * k2x, v + D / 2 * k2v)
        k4x, k4v = v + D * k3v, acc(x + D * k3x, v + D * k3v)
        x = x + D / 6 * (k1x + 2 * k2x + 2 * k3x + k4x); v = v + D / 6 * (k1v + 2 * k2v + 2 * k3v + k4v)
        rel = x[:, 1] - x[:, 0]; Rr[s] = np.hypot(rel[:, 0], rel[:, 1]); A[s] = np.arctan2(rel[:, 1], rel[:, 0])
        if s % every == 0: Ps.append(P1pn(x, v, m))
        if s % 4000 == 0: dash.update(tag, s / n)
    dash.update(tag, 1.0)
    A = np.unwrap(A, axis=0); Ps = np.array(Ps); out = []
    for k, row in enumerate(rows):
        r = Rr[:, k]; ang = A[:, k]; i = np.where((r[1:-1] < r[:-2]) & (r[1:-1] <= r[2:]))[0] + 1
        y0, y1, y2 = r[i - 1], r[i], r[i + 1]; o = 0.5 * (y0 - y2) / (y0 - 2 * y1 + y2); p = ang[i] + o * (ang[i + 1] - ang[i - 1]) / 2
        adv = np.diff(p) - 2 * np.pi
        # 1PN momentum: window means between successive periastra, increments rotated to the periastron frame
        idx = (i // every).astype(int); W = [Ps[idx[w]:idx[w + 1], k].mean(0) for w in range(len(idx) - 1)]
        inc = []
        for w in range(len(W) - 1):
            c, s_ = np.cos(-p[w + 1]), np.sin(-p[w + 1]); d = W[w + 1] - W[w]; inc.append([c * d[0] - s_ * d[1], s_ * d[0] + c * d[1]])
        mu = m1[k] * m2[k]; vN = np.sqrt(M / a[k])
        DP = float(np.linalg.norm(np.mean(inc, 0)) / (mu * vN)) if inc else None
        out.append(dict(rule=row[0], eps=row[1], q=row[2], adv=float(adv.mean()), adv_sd=float(adv.std()), n=len(adv), D_P=DP,
                        pred_testbody=6 * np.pi * M / (a[k] * (1 - e * e))))
    return out
if __name__ == '__main__':
    which = sys.argv[1].split(','); t = time.time(); res = run(which)
    json.dump(res, open('resB_%s.json' % '_'.join(which), 'w'), indent=1); print('%.1f s' % (time.time() - t)); print(res)
