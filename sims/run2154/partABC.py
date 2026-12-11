"""A: the tick as a linear map.  B: lattices of movers.  C: the affine tick on points."""
from common import *
res = {}
# ================= A =================
assert P1 + P2 + P3 + P5 == sp.eye(8)
for n, P in PROJ.items():
    assert P * P == P and P * Ws == Ws * P and (Cs * P).T == Cs * P        # orthogonal projectors commuting with W
assert KK * KK == 5 * P5 and KK * P5 == KK and (Cs * KK).T == Cs * KK and KK * Ws == Ws * KK
ranks = {n: P.rank() for n, P in PROJ.items()}
log('ranks', ranks)
b, u2, th = col(BDAY), col(U2), col(TH)
assert P1 == b * b.T * Cs / 30 and P2 == u2 * u2.T * Cs / 2
assert Ws * b == b and Ws * u2 == -u2
# W on each eigenspace: minimal polynomial
x = sp.symbols('x')
assert (Ws * Ws + Ws + sp.eye(8)) * P3 == sp.zeros(8, 8)
assert (Ws**4 + Ws**3 + Ws**2 + Ws + sp.eye(8)) * P5 == sp.zeros(8, 8)
res['charpoly'] = str(sp.factor(Ws.charpoly(x).as_expr()))
log('charpoly', res['charpoly'])
res['ranks'] = ranks
res['P1'] = str((30 * P1).tolist()) + ' / 30'; res['P2'] = str((2 * P2).tolist()) + ' / 2'
res['P3'] = str((3 * P3).tolist()) + ' / 3'; res['P5'] = str((5 * P5).tolist()) + ' / 5'
res['K'] = str(KK.tolist())
den = lambda M: sp.ilcm(*[sp.fraction(e)[1] for e in M])
res['denominators'] = {n: int(den(P)) for n, P in PROJ.items()} | {'K': int(den(KK))}
log('denominators', res['denominators'])
# lattices cut out: Lambda ∩ V_i = integer kernel of (1 - P_i)
LAT = {}
for n, P in PROJ.items():
    d = den(P)
    B = int_kernel(((sp.eye(8) - P) * d).tolist())
    G = gram(B); rts = roots_in(B)
    LAT[n] = B
    res['lattice_V' + n] = dict(rank=len(B), det=int(G.det()), roots=len(rts), min_norm=int(min(G[i, i] for i in range(len(B)))), basis=B)
    log('Lambda cap V' + n, 'rank', len(B), 'det', G.det(), 'roots in it', len(rts))
    # projection lattice P_i Lambda: its dual; index = det
allB = sum(LAT.values(), [])
res['sum_of_four_index'] = int(abs(sp.Matrix(allB).det())); res['sum_of_four_quotient'] = snf_diag(allB)
log('index of Zb + A1 + A2 + A4 in E8:', res['sum_of_four_index'], res['sum_of_four_quotient'])
# is the lattice in V3 spanned by its roots, in V5 by its roots
for n in ('3', '5'):
    rts = roots_in(LAT[n]); Br = hnf([R[i] for i in rts])
    res['V%s_root_lattice_det' % n] = int(gram(Br).det())
# components of every root
def comps(i):
    a = col(R[i]); a3 = P3 * a; a5 = P5 * a
    return (int(FDAY[i]), int(SIGMA[i]), sip(a3, a3), sip(a5, a5), sip(a, KK * a))
COMP = [comps(i) for i in range(240)]
for i in range(240):
    f, s, n3, n5, q = COMP[i]
    assert sp.Rational(f * f, 30) + sp.Rational(s * s, 2) + n3 + n5 == 2
    assert 5 * n5**2 - q**2 >= 0
res['root_component_types'] = cnt((f, s, str(n3), str(n5), str(q)) for f, s, n3, n5, q in COMP)
log('distinct (f, sigma, |a3|^2, |a5|^2, <a,Ka>):', len(res['root_component_types']))
log('distinct (|f|, |sigma|, |a3|^2, |a5|^2, q):', len(set((abs(f), abs(s), n3, n5, q) for f, s, n3, n5, q in COMP)))
tab = {}
for s in (0, 1):
    cl = classes(s)
    for nm, lst in cl.items():
        if nm == 'mover':
            for kind in ('within the five', 'within the three', 'between'):
                sub = [i for i in lst if mover_kind(i, s) == kind]
                tab[f'set {s}: mover {kind} ({len(sub)})'] = cnt(tuple(str(v) for v in COMP[i]) for i in sub)
        else:
            tab[f'set {s}: {nm} ({len(lst)})'] = cnt(tuple(str(v) for v in COMP[i]) for i in lst)
res['class_components (f, sigma, |a3|^2, |a5|^2, <a,Ka>)'] = tab
for k, v in tab.items():
    if k.startswith('set 0'): log(k, v)
cl0 = classes(0)
m5 = [i for i in cl0['mover'] if mover_kind(i, 0) == 'within the five']; m3 = [i for i in cl0['mover'] if mover_kind(i, 0) == 'within the three']
assert all(P5 * col(R[i]) == col(R[i]) for i in m5) and all(P3 * col(R[i]) == col(R[i]) for i in m3)
res['L1_movers_in_eigenspaces'] = True
# theta
cth = comps(idx(TH)); res['theta_components'] = [str(v) for v in cth]; log('theta (f, sigma, |3|^2, |5|^2, q):', cth, 'ring', RING[idx(TH)])
# grade
for s in (0, 1):
    S = sum(R[i] for i in SETS[s]); sg = -1 if s == 1 else 1
    assert (2 * S == -3 * (BDAY + sg * U2)).all()
    w = (BDAY + sg * U2) // 2
    assert all(sum(PR[i, j] for j in SETS[s]) == -3 * (FDAY[i] + sg * SIGMA[i]) // 2 for i in range(240))
res['grade'] = 'grade_s(x) = (1/3) sum_k <x, h_k> = -<x, w_s>, w_0 = (b + u2)/2, w_1 = (b - u2)/2; w = 15 P1(.) ... : -<x,(P1 + P2) (b +- u2)>/2, i.e. the grade reads only the parts of x on the fixed line and on the reversed line'

# ================= B =================
def lat(gen_idx_pairs):
    return hnf([R[i] - R[j] for i, j in gen_idx_pairs])
B_five = lat([(i, j) for i in FIVE for j in FIVE if i != j])
B_three = lat([(i, j) for i in THREE[0] for j in THREE[0] if i != j])
B_three1 = lat([(i, j) for i in THREE[1] for j in THREE[1] if i != j])
B_56 = {s: lat([(i, j) for i in SETS[s] for j in SETS[s] if i != j]) for s in (0, 1)}
B_four = lat([(i, j) for i in FIVE[:4] for j in FIVE[:4] if i != j])
def info(B, name):
    G = gram(B); r = roots_in(B)
    d = dict(rank=len(B), det=int(G.det()), roots=len(r))
    res['B_' + name] = d; log(name, d); return r
r5 = info(B_five, 'movers within the five'); r3 = info(B_three, 'movers within the three'); info(B_56[0], '56 movers, set 0'); info(B_56[1], '56 movers, set 1'); r4 = info(B_four, 'four of the five places')
same = lambda A, B: all(in_lattice(A, v) for v in B) and all(in_lattice(B, v) for v in A)
res['B_same_lattices'] = {'five = Lambda cap V5': same(B_five, LAT['5']), 'three = Lambda cap V3': same(B_three, LAT['3']), 'three(set 0) = three(set 1)': same(B_three, B_three1),
                          'A7(set 0) = A7(set 1)': same(B_56[0], B_56[1])}
log(res['B_same_lattices'])
# A7 = grade-0 layer; E8 / (A7 + Z w)
for s in (0, 1):
    w = (BDAY + (1 if s == 0 else -1) * U2) // 2
    K0 = int_kernel([(w @ C8).tolist()])
    res[f'B_A7_is_grade0_layer_set{s}'] = same(K0, B_56[s])
    res[f'B_E8_over_A7_plus_Zw_set{s}'] = snf_diag(B_56[s] + [w.tolist()])
    res[f'B_w_norm_set{s}'] = int(ip(w, w))
    # cosets of A7 in the grade-0... layers: number of roots by grade
    res[f'B_roots_by_grade_set{s}'] = cnt(int(-ip(R[i], w)) for i in range(240))
log('A7 is the grade-0 layer:', res['B_A7_is_grade0_layer_set0'], res['B_A7_is_grade0_layer_set1'], '| E8/(A7+Zw):', res['B_E8_over_A7_plus_Zw_set0'], '| roots by grade', res['B_roots_by_grade_set0'])
# index and quotient
res['B_A4_A4still_index'] = None
still = [i for i in range(240) if P5 * col(R[i]) == sp.zeros(8, 1)]
B_still = hnf([R[i] for i in still]); res['B_still_five'] = dict(roots=len(still), rank=len(B_still), det=int(gram(B_still).det()))
res['B_two_fives_quotient'] = snf_diag(B_five + B_still)
log('still A4:', res['B_still_five'], 'E8/(A4 + A4):', res['B_two_fives_quotient'])
res['B_A3_plus_complement'] = dict(det=int(gram(B_four).det()), neighbours=len(r4))
# what the tick keeps
keeps = lambda B, k=1: all(in_lattice(B, (np.linalg.matrix_power(WT, k) @ np.array(v))) for v in B)
res['B_tick_keeps'] = {'A4 (five)': keeps(B_five), 'A2 (three)': keeps(B_three), 'A7 set 0': keeps(B_56[0]), 'A7 set 0 under two ticks': keeps(B_56[0], 2),
                       'W maps A7 set 0 onto A7 set 1': all(in_lattice(B_56[1], WT @ np.array(v)) for v in B_56[0]),
                       'A3 (four of five)': keeps(B_four), 'A3 under W^5': keeps(B_four, 5), 'A3 under W^6': keeps(B_four, 6)}
log(res['B_tick_keeps'])
wp = [int(WPERM[i]) for i in FIVE]; res['B_W_on_five'] = [FIVE.index(k) for k in wp]
res['B_W_on_joiners'] = [JOIN.index(int(WPERM[i])) for i in JOIN]; res['B_joiner_sigma'] = [int(SIGMA[i]) for i in JOIN]

# ================= C =================
# s_0 on the stack: (alpha, n) -> (s_theta alpha, n + <alpha, theta>).  Read alpha + n delta as the function x -> <alpha, x> + n;
# g acts on functions by (g phi)(x) = phi(g^-1 x).  Then s_0 on points is x -> s_theta x + theta (the mirror <x, theta> = 1):
for i in range(0, 240, 7):
    a = R[i]; xs = np.arange(8) * 3 - 5
    sx = xs - ip(xs, TH) * TH + TH
    assert ip(a - ip(a, TH) * TH, xs) + ip(a, TH) == ip(a, sx)       # (s_0 phi)(x) = phi(s_0 x), s_0 an involution
A = lambda xv: WT @ xv + TH                                         # the eight (linear) first, the ninth last: standard order
# stack check against core: n after k ticks = phi(A^-k x) - <W^k a, x>... check with x = 0: (A-tick phi)(0) = phi(A^-1 0)
Winv = np.linalg.matrix_power(WT, 29)
Ainv = lambda xv: Winv @ (xv - TH)
for i in range(0, 240, 11):
    for k in (1, 2, 7, 30):
        xx = np.zeros(8, dtype=np.int64)
        for _ in range(k): xx = Ainv(xx)
        assert tick.stack_level_after(e8.ROOTS[i], k) == ip(R[i], xx), (i, k)
res['C_affine_tick'] = 'A x = W x + theta (theta = (2,3,4,6,5,4,3,2)); the stack level of core after k ticks is n_k(alpha) = <alpha, A^(-k) 0>'
rng = np.random.default_rng(2154)
for _ in range(20):
    x0 = rng.integers(-9, 10, 8); xx = x0.copy()
    for _ in range(30): xx = A(xx)
    assert (xx - x0 == BDAY).all()
res['C_day'] = 'A^30 x = x + b for every x; b = (3,6,8,15,10,6,3,1) = -(sum of the five places)'
assert (sum(R[i] for i in FIVE) == -BDAY).all()
res['C_theta_parts'] = {n: str((P * th).T.tolist()[0]) for n, P in PROJ.items()}
res['C_theta_part_norms'] = {n: str(sip(P * th, P * th)) for n, P in PROJ.items()}
log('theta parts norms', res['C_theta_part_norms'])
# axis: (1 - W) x0 = theta - P1 theta, x0 orthogonal to b
x0 = (sp.eye(8) - Ws + P1).inv() * (th - P1 * th)
assert Ws * x0 + th == x0 + b / 30 and sip(x0, b) == 0
res['C_axis_point'] = str(x0.T.tolist()[0]); res['C_axis_denominator'] = int(den(x0)); res['C_axis_norm'] = str(sip(x0, x0))
res['C_axis_parts'] = {n: str((P * x0).T.tolist()[0]) for n, P in PROJ.items()}
log('axis point', res['C_axis_point'], 'norm', res['C_axis_norm'])
res['C_fixed_point'] = 'none: <A x, b> = <x, b> + 1'
# order of A on the transverse part: A^k x - x0 = W^k (x - x0) + k b/30
# layers
for s in (0, 1):
    w = (BDAY + (1 if s == 0 else -1) * U2) // 2
    res[f'C_grade_step_set{s}'] = f'grade_{s}(A x) = grade_{1-s}(x) - <theta, w_{s}> = grade_{1-s}(x) - {int(ip(TH, w))}'
    res[f'C_grade_two_ticks_set{s}'] = int(-ip(WT @ TH + TH, w))
log(res['C_grade_step_set0'], '|', res['C_grade_step_set1'], '| two ticks:', res['C_grade_two_ticks_set0'], res['C_grade_two_ticks_set1'])
# two ticks: A^2 x = W^2 x + (W theta + theta); within a layer of set s: translation part
t2 = WT @ TH + TH
res['C_two_tick_vector'] = dict(v=t2.tolist(), norm=int(ip(t2, t2)), is_root=tuple(t2) in INDEX, f=int(ip(t2, BDAY)), sigma=int(ip(t2, U2)))
# after a day, within a layer: b = 15/8 w + (part in A7's space)
for s in (0, 1):
    w = (BDAY + (1 if s == 0 else -1) * U2) // 2
    par = 8 * BDAY - 15 * w
    res[f'C_day_within_layer_set{s}'] = dict(eight_times_part_in_A7_space=par.tolist(), norm_of_part=str(sp.Rational(int(ip(par, par)), 64)))
# does A act on lattice points with finite orbits modulo the day shift? orbit of 0 for 30 ticks
xx = np.zeros(8, dtype=np.int64); path = [xx.tolist()]
for _ in range(30):
    xx = A(xx); path.append(xx.tolist())
res['C_path_of_origin'] = path
res['C_path_of_origin_are_roots'] = [tuple(p) in INDEX for p in path[1:]]
res['C_path_norms'] = [int(ip(p, p)) for p in path]
log('norms along the path of the origin', res['C_path_norms'])
save('ABC', res)
log('done')
