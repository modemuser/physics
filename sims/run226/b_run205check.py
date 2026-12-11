"""226b: run 205's two-lump walker world (49^3 cube, 3x3x3 lumps 10 apart, k = 0.035, with nodes) against the exact mean.
Tests: (1) U superposition and mutual shielding; (2) the ruler is H(U_total)^2 (sum rule), not H(U1)^2 H(U2)^2."""
import json, time
import numpy as np
from lattice import mean_steady
from lattice2 import make_geo, kfield
t0 = time.time()
lam, k = 2.0, 0.035
B1, B2 = ((0, 0, 0), 'cube', 1), ((10, 0, 0), 'cube', 1)
out = {}
fields = {}
for name, bodies in (('pair', [B1, B2]), ('one', [B1]), ('two', [B2])):
    geo, masks = make_geo(24, 'cube', bodies)
    o = mean_steady(geo, lam=lam, k=kfield(geo, masks, [k] * len(bodies)), labels=False)
    fields[name] = dict(U=(o['eta'] - o['tau']) / lam, conv=o['conv'], masks=masks, geo=geo)
    print(name, 'solve %.1fs' % o['seconds'], flush=True)
g = fields['pair']['geo']; m1, m2 = fields['pair']['masks']
U1, U2, U = fields['one']['U'], fields['two']['U'], fields['pair']['U']
x1 = fields['pair']['conv'][m1].sum() / fields['one']['conv'][fields['one']['masks'][0]].sum()
x2 = fields['pair']['conv'][m2].sum() / fields['two']['conv'][fields['two']['masks'][0]].sum()
# predicted first order: x_a = 1 - <U_b>_a/2, average over a's cells weighted by its isolated conversions
w1 = fields['one']['conv'] * m1; w2 = fields['two']['conv'] * m2
pred1 = 1 - (U2 * w1).sum() / w1.sum() / 2; pred2 = 1 - (U1 * w2).sum() / w2.sum() / 2
# exact 2x2 (uniform-shielding approximation): x1 = 1 - x2 u21/2, x2 = 1 - x1 u12/2
u21 = (U2 * w1).sum() / w1.sum(); u12 = (U1 * w2).sum() / w2.sum()
A = np.array([[1, u21 / 2], [u12 / 2, 1]]); xs = np.linalg.solve(A, [1, 1])
out['shielding'] = dict(x1=x1, x2=x2, first_order=[pred1, pred2], two_by_two=xs.tolist(), U_other_at=[u21, u12])
# total mass ratio: sum of conversions
Mt = fields['pair']['conv'].sum(); M0 = fields['one']['conv'].sum() + fields['two']['conv'].sum()
out['total_ratio'] = Mt / M0
resid = U - (x1 * U1 + x2 * U2)
outm = ~g.matter[g.idx]
out['superposition_resid'] = dict(max=float(np.abs(resid[outm]).max()), rms=float(np.sqrt((resid[outm] ** 2).mean())),
                                  U_rms=float(np.sqrt((U[outm] ** 2).mean())))
# walker data
z = np.load('<local-path>')
t, h, n = z['t'].ravel(), z['h'].ravel(), z['n'].reshape(3, -1).mean(0)
# map: run 205 cell (i,j,k) -> my world cell (i-24, j-24, k-24)
ii = (g.X[g.idx] + 24) * 49 * 49 + (g.Y[g.idx] + 24) * 49 + (g.Z[g.idx] + 24)
tm, hm, nm = t[ii], h[ii], n[ii]
assert np.array_equal(z['matter'].ravel()[ii], g.matter[g.idx]), 'matter masks differ'
Um = 2 * (hm - tm) / (hm + tm)
ruler = nm / 20.0
H = lambda u: 1 + u / 2
dU = Um - U
out['U_mc_vs_exact'] = dict(rms=float(np.sqrt((dU[outm] ** 2).mean())), mean=float(dU[outm].mean()))
# ruler tests in the region between the lumps where the cross term is largest
r1 = np.sqrt(g.X ** 2 + g.Y ** 2 + g.Z ** 2)[g.idx]; r2 = np.sqrt((g.X - 10) ** 2 + g.Y ** 2 + g.Z ** 2)[g.idx]
reg = outm & (r1 >= 3) & (r2 >= 3) & (r1 <= 9) & (r2 <= 9)
U1s, U2s = x1 * U1, x2 * U2
sumrule = H(Um) ** 2
prod = H(U1s * Um / (U1s + U2s)) ** 2 * H(U2s * Um / (U1s + U2s)) ** 2  # split the measured U in the exact proportions
cross = (sumrule - prod)
d_sum = ruler - sumrule; d_prod = ruler - prod
out['ruler'] = dict(cells=int(reg.sum()), sum_rule_mean=float(d_sum[reg].mean()), sum_rule_sem=float(d_sum[reg].std() / np.sqrt(reg.sum())),
                    product_mean=float(d_prod[reg].mean()), cross_term_mean=float(cross[reg].mean()),
                    all_cells_sum_rule_mean=float(d_sum[outm].mean()), all_cells_sum_rule_rms=float(np.sqrt((d_sum[outm] ** 2).mean())))
# clock: ticks/heat vs T/H(U) is an identity of the read-out; check vs exact U instead
clock = tm / hm
cl_pred = (1 - U / 2) / (1 + U / 2)
out['clock_vs_exactU'] = dict(mean=float((clock - cl_pred)[reg].mean()), sem=float((clock - cl_pred)[reg].std() / np.sqrt(reg.sum())))
out['seconds'] = time.time() - t0
print(json.dumps(out, indent=1))
json.dump(out, open('results/b_run205check.json', 'w'), indent=1)
