"""Part B, acceleration level: random two-body states; and three bodies (composition of two sources' fields)."""
import numpy as np, json
from rules import B_acc, eih_acc, composite_acc
from geo8 import geo_acc
rng = np.random.default_rng(7); out = {}
R = dict(Bu=(0, 0), Bphi=(1, 0), BphiN=(1, 2), D2=(0, 1))
pairs = [('Bu', 'Bphi'), ('Bu', 'D2'), ('Bphi', 'D2'), ('BphiN', 'D2'), ('BphiN', 'EIH'), ('D2', 'EIH'), ('Bu', 'EIH'), ('Bphi', 'EIH'),
         ('BphiN8', 'D2'), ('BphiN8', 'EIH'), ('Bphi8', 'Bu8')]
tab = {p: [] for p in pairs}
for eps in (0.01, 0.005, 0.0025):
    n = 400; q = 0.2 + 0.8 * rng.random(n); m = np.stack([1 / (1 + q), q / (1 + q)], 1); r = 1 / eps
    th = 2 * np.pi * rng.random(n); x = np.zeros((n, 2, 2)); x[:, 1, 0] = r * np.cos(th); x[:, 1, 1] = r * np.sin(th)
    v = np.sqrt(eps) * (0.3 + rng.random((n, 2, 1))) * np.stack([np.cos(p := 2 * np.pi * rng.random((n, 2))), np.sin(p)], 2)
    A = {k: B_acc(x, v, m, np.full(n, f), np.full(n, s)) for k, (f, s) in R.items()}
    A['EIH'] = eih_acc(x, v, m)
    A['BphiN8'] = geo_acc(x, v, m, np.ones(n, int), np.full(n, 2), np.full(n, 2))
    A['Bphi8'] = geo_acc(x, v, m, np.ones(n, int), np.zeros(n, int), np.full(n, 2))
    A['Bu8'] = geo_acc(x, v, m, np.zeros(n, int), np.zeros(n, int), np.full(n, 2))
    newt = np.stack([m[:, 1], m[:, 0]], 1) / r ** 2     # m_j/r^2 for body i
    for p in pairs:
        d = np.linalg.norm(A[p[0]] - A[p[1]], axis=2) / newt; tab[p].append(d.max())
for p in pairs:
    v3 = tab[p]; sl = [np.log2(v3[0] / v3[1]), np.log2(v3[1] / v3[2])]
    out['|%s - %s|' % p] = dict(vals=v3, slopes=sl)
    print('%-18s %.3e %.3e %.3e   slopes %.2f %.2f' % ('|%s - %s|' % p, *v3, *sl))
# three bodies: test body in the field of a heavy (1) and a light (mL) source, both at rest
print('three bodies, sources at rest: max |a(u adds) - a(phi adds)| / Newton, and the light source\'s share of the force')
for mL in (0.1, 0.5):
    row = []
    for eps in (0.01, 0.005, 0.0025):
        n = 400; s = 1 / eps
        yH = np.zeros((n, 3)); yL = np.zeros((n, 3)); th = 2 * np.pi * rng.random(n); yL[:, 0] = s * np.cos(th); yL[:, 1] = s * np.sin(th)
        xt = np.zeros((n, 3)); ok = np.zeros(n, bool)
        while not ok.all():
            c = rng.uniform(-1.5 * s, 1.5 * s, (n, 2)); xt[~ok, :2] = c[~ok]
            ok = (np.linalg.norm(xt - yH, axis=1) > 0.7 * s) & (np.linalg.norm(xt - yL, axis=1) > 0.7 * s)
        vt = np.zeros((n, 3)); ph = 2 * np.pi * rng.random(n); vt[:, 0] = np.sqrt(eps) * np.cos(ph); vt[:, 1] = np.sqrt(eps) * np.sin(ph)
        src = [(yH, np.ones(n)), (yL, np.full(n, mL))]
        au = composite_acc(xt, vt, src, 0); ap = composite_acc(xt, vt, src, 1)
        newt = 1 / np.linalg.norm(xt - yH, axis=1) ** 2 + mL / np.linalg.norm(xt - yL, axis=1) ** 2
        row.append((np.linalg.norm(au - ap, axis=1) / newt).max())
    sl = [np.log2(row[0] / row[1]), np.log2(row[1] / row[2])]
    out[f'3-body mL={mL} |u-add - phi-add|'] = dict(vals=row, slopes=sl)
    print('  mL=%.1f  %.3e %.3e %.3e   slopes %.2f %.2f' % (mL, *row, *sl))
json.dump(out, open('partB_acc.json', 'w'), indent=1)
