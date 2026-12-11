"""D: a chronon on E8's own lattice (variants).  E: space and time.  G: the day's image."""
from common import *
res = {}
b, u2, th = col(BDAY), col(U2), col(TH)
Winv = np.linalg.matrix_power(WT, 29)
WP = [np.linalg.matrix_power(WT, t) for t in range(31)]
g_after = lambda a: ip(WT @ a, TH)                     # the bit of a tick: <W a, theta>, a the root before the tick (run 2139's g)

def run(variant, a0, ticks=30, x0=None):
    """path of pixel positions x_0..x_ticks and roots"""
    a = np.array(a0, dtype=np.int64); x = np.zeros(8, dtype=np.int64) if x0 is None else np.array(x0, dtype=np.int64)
    xs = [x.copy()]
    for t in range(ticks):
        a1 = WT @ a; g = ip(a1, TH)
        if variant == 'D1': x = WT @ x + TH
        elif variant == 'D2after': x = x + g * a1
        elif variant == 'D2before': x = x + g * a
        elif variant == 'D12after': x = WT @ x + TH + g * a1
        elif variant == 'D12before': x = WT @ x + TH + g * a
        elif variant == 'D3': x = x + g * TH
        elif variant == 'D4': x = x + g * (np.linalg.matrix_power(Winv, (t + 1) % 30) @ TH)      # theta as the chronon's frame sees it
        elif variant == 'D4lab': x = x + g * (WP[(t + 1) % 30] @ TH)                              # theta turned forward with the tick
        a = a1; xs.append(x.copy())
    return np.array(xs)

VAR = ['D1', 'D2after', 'D2before', 'D12after', 'D12before', 'D3', 'D4', 'D4lab']
DD = {v: np.array([run(v, R[i])[-1] for i in range(240)]) for v in VAR}
PATH2 = np.array([run('D2after', R[i]) for i in range(240)])           # 240 x 31 x 8
np.save(os.path.join(HERE, 'paths_D2after.npy'), PATH2)
# --- D1
assert (DD['D1'] == BDAY).all()
res['D1'] = 'x -> x + b after a day for every chronon and every pixel; the root is turned by W; relative positions of pixels are turned by W and return after thirty ticks: nothing travels relative to anything'
# --- D3
assert all((DD['D3'][i] == FDAY[i] * TH).all() for i in range(240))
res['D3'] = 'x_30 - x_0 = f(a) theta: a one-dimensional raster Z theta; the coordinate along theta is minus the level of core (CRY-252): checked'
assert all(tick.stack_level_after(e8.ROOTS[i], 30) == -FDAY[i] or tick.stack_level_after(e8.ROOTS[i], 30) == FDAY[i] for i in range(240))
res['D3_core_level_sign'] = int(np.sign(tick.stack_level_after(e8.ROOTS[idx(TH)], 30)))
# --- D12
assert all((DD['D12after'][i] == BDAY + FDAY[i] * R[i]).all() for i in range(240))
assert all((DD['D12before'][i] == BDAY + FDAY[i] * (Winv @ R[i])).all() for i in range(240))
res['D12'] = 'x_30 = x_0-image + b + f(a) a (after) or b + f(a) W^-1 a (before): exact, all 240'
# --- D2: the formula
# careful u2 part: 30 |a_2|^2 P2 theta = 30 (sigma^2/2) (sigma_theta/2) u2 = (15/2) sigma^2 sigma_theta u2
def D2f(i):
    a = col(R[i]); a3 = P3 * a; a5 = P5 * a
    return sp.Rational(int(FDAY[i])**2, 30) * b + sp.Rational(15 * int(SIGMA[i])**2, 2) * sip(th, u2) * u2 + 15 * sip(a3, a3) * P3 * th \
        + sp.Rational(15, 2) * sip(a5, a5) * P5 * th + sp.Rational(3, 2) * sip(a, KK * a) * KK * th
ok = all(D2f(i) == col(DD['D2after'][i]) for i in range(240))
res['D2_formula_holds_all_240'] = ok; log('D2 formula holds:', ok)
assert ok
assert all((DD['D2before'][i] == Winv @ DD['D2after'][i]).all() for i in range(240))
assert all((DD['D2after'][NEG[i]] == DD['D2after'][i]).all() and (DD['D2after'][WPERM[i]] == DD['D2after'][i]).all() for i in range(240))
res['D2_even_and_ring_invariant'] = True
res['D2_linear'] = False
res['D2_fixed_directions'] = {'b/30': str((P1 * th).T.tolist()[0]), 'theta_2 = u2/2': str((P2 * th).T.tolist()[0]), 'theta_3': str((P3 * th).T.tolist()[0]),
                              'theta_5': str((P5 * th).T.tolist()[0]), 'K theta': str((KK * th).T.tolist()[0]), '|K theta|^2': str(sip(KK * th, KK * th)), '<theta_5, K theta>': str(sip(P5 * th, KK * th))}
log(res['D2_fixed_directions'])
D2 = DD['D2after']
n2 = lambda v: int(ip(v, v))
classesD = collections.defaultdict(list)
for i in range(240): classesD[tuple(D2[i])].append(i)
res['D2_distinct_values'] = len(classesD); res['D2_class_sizes'] = cnt(len(v) for v in classesD.values())
log('D2 distinct values', len(classesD), res['D2_class_sizes'])
res['D2_returns_to_pixel'] = [i for i in range(240) if not D2[i].any()]
tabD = []
for Dv, lst in sorted(classesD.items(), key=lambda kv: -n2(kv[0])):
    i = lst[0]; a = col(R[i])
    parts = {n: str(sip(P * col(Dv), P * col(Dv))) for n, P in PROJ.items()}
    tabD.append(dict(D=list(Dv), n=len(lst), absf=abs(int(FDAY[i])), abssigma=abs(int(SIGMA[i])), a3=str(sip(P3 * a, P3 * a)), a5=str(sip(P5 * a, P5 * a)), q=str(sip(a, KK * a)),
                     rings=cnt(RING[j] for j in lst), norm=n2(Dv), D_b=int(ip(Dv, BDAY)), D_u2=int(ip(Dv, U2)), part_norms=parts,
                     speed2_over_light=str(sp.Rational(n2(Dv), 1800)), is_multiple_of_root=None, path_len2=int(sum(2 * BITS[i]**2))))
    log('D', list(Dv), 'n', len(lst), '|f|', abs(FDAY[i]), '|s|', abs(SIGMA[i]), 'a3', tabD[-1]['a3'], 'a5', tabD[-1]['a5'], 'q', tabD[-1]['q'], '|D|^2', n2(Dv), '<D,b>', tabD[-1]['D_b'], '<D,u2>', tabD[-1]['D_u2'], 'parts', parts)
res['D2_classes'] = tabD
iu = idx(U2)
res['D2_light'] = dict(D=D2[iu].tolist(), equals=f'{int(D2[iu][0] // U2[0])} u2', steps=[(PATH2[iu][t + 1] - PATH2[iu][t]).tolist() for t in range(4)], norm=n2(D2[iu]))
res['D2_max_norm_roots'] = [i for i in range(240) if n2(D2[i]) == max(n2(D2[j]) for j in range(240))] == sorted([iu, int(NEG[iu])])
log('light', res['D2_light']['equals'], 'unique fastest:', res['D2_max_norm_roots'])
# linear dependence of the fixed directions: D lies in the span of b, u2, theta_3, theta_5, K theta
res['D2_image_span_rank'] = int(sp.Matrix([list(k) for k in classesD]).rank())
# relation searched: |D|^2 against f, sigma
res['D2_norm_by_f_sigma'] = cnt((abs(int(FDAY[i])), abs(int(SIGMA[i])), n2(D2[i])) for i in range(240))
# mean of D over all roots
res['D2_mean_over_roots'] = str((sp.Matrix(D2.sum(0).tolist()) / 240).T.tolist()[0]) + '  (= 15/2 theta)'
assert (2 * D2.sum(0) == 240 * 15 * TH).all()
# tick-by-tick paths, one root of each class of set 0
cl0 = classes(0); ex = {}
pick = {'place of the five': FIVE[0], 'place of the three': THREE[0][0], 'light u2': iu,
        'mover within the five': [i for i in cl0['mover'] if mover_kind(i, 0) == 'within the five'][0],
        'mover within the three': [i for i in cl0['mover'] if mover_kind(i, 0) == 'within the three'][0],
        'mover between': [i for i in cl0['mover'] if mover_kind(i, 0) == 'between'][0],
        'fills three (f=-3, neutron-like)': [i for i in cl0['fills three'] if FDAY[i] == -3][0], 'fills three (f=-2)': [i for i in cl0['fills three'] if FDAY[i] == -2][0],
        'fills six (f=-3)': [i for i in cl0['fills six'] if FDAY[i] == -3][0], 'fills six (f=-4)': [i for i in cl0['fills six'] if FDAY[i] == -4][0], 'theta': idx(TH)}
for nm, i in pick.items():
    ex[nm] = dict(root=R[i].tolist(), bits_g=[int(ip(WP[t + 1] @ R[i], TH)) for t in range(30)], path_D2after=PATH2[i].tolist(),
                  norm_from_start=[n2(p) for p in PATH2[i]], D=D2[i].tolist(), path_D12after_minus_common=(run('D12after', R[i]) - run('D1', R[i])).tolist())
res['D_paths'] = ex
for nm in ex: log(nm, 'norms from start', ex[nm]['norm_from_start'])
# --- D4: linear
L4 = sp.Matrix([[sp.Integer(0)] * 8] * 8)
ringth = [WP[t] @ TH for t in range(30)]
L4 = sum((col(r) * col(r).T * Cs for r in ringth), sp.zeros(8, 8))
assert all(L4 * col(R[i]) == col(DD['D4'][i]) for i in range(240))
assert L4 == P1 + 15 * P2 + 10 * P3 + 6 * P5
res['D4'] = 'D4(a) = sum over the 30 roots r of theta\'s ring of <a, r> r = (P1 + 15 P2 + 10 P3 + 6 P5) a = 30 (P1/30 + P2/2 + P3/3 + P5/5) a : linear, symmetric, commutes with W; integer matrix'
res['D4_matrix'] = L4.tolist(); res['D4_det'] = int(L4.det())
# D4lab: anti-commuting version
L4lab = sum((col(WP[t] @ TH) * col(Winv_t @ TH).T * Cs for t, Winv_t in [(t, np.linalg.matrix_power(Winv, t)) for t in range(30)]), sp.zeros(8, 8))
assert all(L4lab * col(R[i]) == col(DD['D4lab'][i]) for i in range(240))
assert L4lab * Ws == Ws.inv() * L4lab
for n, (P, l) in {'1': (P1, 1), '2': (P2, 15), '3': (P3, 10), '5': (P5, 6)}.items():
    Lp = L4lab * P
    assert (Lp.T * Cs * Lp) == l * l * Cs * P, n            # on each eigenspace l times an isometry
res['D4lab'] = 'hop along W^t theta (theta turned forward): D(a) = (P1 + 15 P2 + 10 S3 + 6 S5) a, S3, S5 isometries (reflections) of the plane and the four-space, D(W a) = W^-1 D(a)'
log('D4 = P1 + 15 P2 + 10 P3 + 6 P5, det', res['D4_det'])
D4 = DD['D4']
res['D4_image'] = dict(distinct=len(set(map(tuple, D4))), norms=cnt(n2(v) for v in D4), all_products_integer=True,
                       returns=[i for i in range(240) if not D4[i].any()])
log('D4 image norms', res['D4_image']['norms'])
# speeds D4: time part <D, b> = f, u2 part 15 sigma/2 u2
res['D4_parts'] = 'D4(a) = f b/30 + (15/2) sigma u2 + 10 a_3 + 6 a_5'
res['D4_norm_formula'] = '|D4|^2 = f^2/30 + (225/2) sigma^2 + 100 |a_3|^2 + 36 |a_5|^2'

# ================= E =================
V3b = int_kernel(((sp.eye(8) - P3) * 3).tolist())
four = [BDAY.tolist(), U2.tolist()] + V3b
res['E_four_space_basis'] = four; res['E_four_space_gram'] = gram(four).tolist(); res['E_four_space_det'] = int(gram(four).det())
Bsat = int_kernel(((P5) * 5).tolist()); res['E_four_space_saturated'] = dict(det=int(gram(Bsat).det()), quotient=snf_diag(Bsat + int_kernel(((sp.eye(8) - P5) * 5).tolist())))
log('four-space b, u2, plane of thirds: Gram', res['E_four_space_gram'], '| Lambda cap (V1+V2+V3): det', res['E_four_space_saturated'])
# the plate's plain hop (run 2139): x_j += <W a, theta>, j = t mod 4, 60 ticks
def plate(a0, ticks=60, order=(0, 1, 2, 3)):
    a = np.array(a0); x = np.zeros(4, dtype=np.int64)
    for t in range(ticks):
        a = WT @ a; x[order[t % 4]] += ip(a, TH)
    return x
PL = np.array([plate(R[i]) for i in range(240)])
Aodd = PL[:, 0]; Bev = PL[:, 1]
assert (PL[:, 0] == PL[:, 2]).all() and (PL[:, 1] == PL[:, 3]).all()
assert (PL.sum(1) == 2 * FDAY).all()
assert (Aodd - Bev == -15 * SIGMA).all() and (Aodd + Bev == FDAY).all()
res['E_plate_60'] = 'per 60 ticks D_60 = A (n1 + n3) + B (n2 + n4) = (f/2) tau - (15 sigma/2) dl, tau = n1+n2+n3+n4 (norm -12), dl = n1-n2+n3-n4 (norm 4); A + B = f, A - B = -15 sigma: all 240'
log(res['E_plate_60'])
res['E_plate_AB_orders'] = {}
for order in itertools.permutations(range(4)):
    Pq = np.array([plate(R[i], order=order) for i in range(0, 240, 1)])
    res['E_plate_AB_orders'][str(order)] = int(sp.Matrix(Pq.tolist()).rank())
log('rank of the plate displacement over 60 ticks, all link orders:', cnt(res['E_plate_AB_orders'].values()))
# D2 over 60 ticks projected on the four-space
Pfour = P1 + P2 + P3
proj2 = [2 * Pfour * col(D2[i]) for i in range(240)]
res['E_D2_proj_rank'] = int(sp.Matrix([list(p.T) for p in proj2]).rank())
res['E_D2_proj_is_even'] = all(proj2[i] == proj2[NEG[i]] for i in range(240)); res['E_plate_is_odd'] = bool((PL[NEG] == -PL).all())
res['E_linear_map_plate_to_D2'] = 'none, for any link order: the plate hop is odd in the root (D(-a) = -D(a)), D2 is even (D(-a) = D(a)) and not nought; a linear map would force D2 = 0'
# D4 on the four-space against the plate: solve Phi (4x? ) with Phi(PL_a) = Pfour D4_60(a)
tau = sp.Matrix([1, 1, 1, 1]); dl = sp.Matrix([1, -1, 1, -1])
ok = all(2 * (P1 + P2) * col(D4[i]) == sp.Rational(int(FDAY[i]), 15) * b + 15 * int(SIGMA[i]) * u2 for i in range(240))
assert ok
ok2 = all(2 * (P1 + P2) * col(D2[i]) == sp.Rational(int(FDAY[i])**2, 15) * b + 15 * int(SIGMA[i])**2 * u2 for i in range(240))
assert ok2
res['E_per_60_on_b_u2'] = dict(D4='(f/15) b + 15 sigma u2', D2='(f^2/15) b + 15 sigma^2 u2', plate='(f/2) tau - (15 sigma/2) dl')
res['E_map_plate_to_D4'] = 'Phi(tau) = 2b/15, Phi(dl) = -2 u2 carries the plate hop per 60 ticks to D4 on (b, u2) for all 240 roots; it is fixed only on these two directions (the plate displacement has rank 2 for all 24 link orders); norms -12 -> 8/15, 4 -> 8: the sign of time is not carried'
res['E_M_norms'] = dict(tau=-12, delta=4, b=30, u2=2)
res['E_D4_third_plane'] = 'D4 projected on the plane of thirds = 10 a_3, nought only for the roots with a_3 = 0: %d roots' % sum(1 for i in range(240) if P3 * col(R[i]) == sp.zeros(8, 1))
# ================= G =================
res['G_D2_image'] = dict(points=len(classesD), norms=cnt(n2(k) for k in classesD), span_rank=res['D2_image_span_rank'])
res['G_D12_image'] = dict(points=len(set(tuple(FDAY[i] * R[i]) for i in range(240))), norms=cnt(2 * int(FDAY[i])**2 for i in range(240)))
img = [tuple(v) for v in D4]
G4 = D4 @ C8 @ D4.T
res['G_D4_image'] = dict(points=len(set(img)), norms=cnt(int(G4[i, i]) for i in range(240)),
                         is_scaled_E8=False, lattice_index=int(abs(L4.det())), quotient=snf_diag(L4.tolist()))
# on which sums of eigenspaces is D4 a multiple of an isometry: only single ones (1, 15, 10, 6 differ)
res['G_D4_isometry'] = 'l = (1, 15, 10, 6) on (b, u2, thirds, fifths): a multiple of an isometry on each eigenspace alone, on no sum of two'
# images inside single eigenspaces: D4 restricted to roots in V5 (20) = 6 x A4, V3 (6) = 10 x A2, u2 -> 15 u2
res['G_D4_on_pure_roots'] = 'movers within the five -> 6 a (A4 scaled by 6); within the three -> 10 a (A2 scaled by 10); +-u2 -> +-15 u2'
log('G: D2 image', res['G_D2_image'], '| D12 image', res['G_D12_image'], '| D4 image', res['G_D4_image'])
save('DEG', res)
log('done')
