"""run1404: what moves: the machine's step drawn on the stack and the web. An atlas run, exact.
Run from the repo root:  .venv/bin/python sims/run1404/run.py   (writes sims/run1404/results.json)
PUT IN: the step is the mirrors, as two half-steps, F (closing node, nodes 7, 5, 2, 3) first, then
G (nodes 8, 6, 4, 1; with all ten on, the tenth node too). Coordinates as tower/stack.py: E8 part x,
frame = count on the closing node less count on the tenth, level = count on the tenth node.
No gates, no lattice, no measurements. Whole numbers and fractions; mpmath only for the one stretch."""
import sys, json
sys.path.insert(0, '.')
from fractions import Fraction as Fr
from collections import Counter
import sympy as sp
import mpmath as mp
from tower import e8, stack

C10, MARKS = stack.C10, stack.DELTA
TH = e8.THETA
T = (1, 0, 0, 3, 0, 2, 0, 1)
F_NODES = [8, 6, 4, 1, 2]        # indices: closing, 7, 5, 2, 3
G9_NODES = [7, 5, 3, 0]          # nodes 8, 6, 4, 1
G10_NODES = [9, 7, 5, 3, 0]      # the tenth with them
OUT = {}


def mir(i, v): return stack.mirror(C10, i, v)


def half(nodes, v):
    for i in nodes: v = mir(i, v)
    return v


def Fh(v): return half(F_NODES, v)
def G9(v): return half(G9_NODES, v)
def G10(v): return half(G10_NODES, v)
def D9(v): return G9(Fh(v))
def D10(v): return G10(Fh(v))
def tenth(v): return mir(9, v)


def xnl(v): return (stack.xpart(v), stack.frame10(v), stack.level(v))


def vec(x, n, l):
    c = n + l
    return tuple(x[i] + c * MARKS[i] for i in range(8)) + (c, l)


def pr(a, b): return sum(a[i] * e8.CARTAN[i][j] * b[j] for i in range(8) for j in range(8))
def q(x): return pr(x, x)
def form(v, w=None): return stack.form(C10, v, w)
def add(a, b): return tuple(p + r for p, r in zip(a, b))
def sub(a, b): return tuple(p - r for p, r in zip(a, b))
def scl(c, a): return tuple(c * p for p in a)
def place(x): return vec(x, q(x) // 2 - 1, 1)
def power(f, k, v):
    for _ in range(k): v = f(v)
    return v


ZERO = (0,) * 8
ROOTS = list(e8.ROOTS)
assert len(ROOTS) == 240 and all(q(r) == 2 for r in ROOTS)
N4 = sorted({add(r, s) for r in ROOTS for s in ROOTS if pr(r, s) == 0})
assert len(N4) == 2160
PLACES_X = [ZERO] + ROOTS + N4                      # the 2401 places with x squared at most four
SAMPLES = [vec(x, n, l) for x in (ZERO, TH, ROOTS[5], N4[7], scl(3, TH)) for n in (-2, 0, 3) for l in (-1, 0, 1, 2)]

# ============================================================== 1. THE NINE ON THE WEB
o = OUT['1_nine_on_web'] = {}
o['level_kept_by_each_of_nine'] = all(stack.level(mir(i, v)) == stack.level(v) for i in range(9) for v in SAMPLES)
o['form_kept_by_each_of_ten'] = all(form(mir(i, v)) == form(v) for i in range(10) for v in SAMPLES)

# the double half-step as  x -> W x + level * t
E = [tuple(1 if i == j else 0 for i in range(8)) for j in range(8)]
Wcols = [xnl(D9(vec(e, 0, 0)))[0] for e in E]
def Wap(x): return tuple(sum(Wcols[j][i] * x[j] for j in range(8)) for i in range(8))
tD = xnl(D9(vec(ZERO, 0, 1)))[0]
o['t_double_half_step'] = list(tD)
o['t_square'] = q(tD)
Gcols = [xnl(G9(vec(e, 0, 0)))[0] for e in E]
def Gap(x): return tuple(sum(Gcols[j][i] * x[j] for j in range(8)) for i in range(8))
o['t_is_minus_G_of_top_root'] = (tD == tuple(-c for c in Gap(TH)))
o['x_rule_holds'] = all(xnl(D9(v))[0] == add(Wap(xnl(v)[0]), scl(xnl(v)[2], tD)) for v in SAMPLES)
# frame rule of one double half-step: n -> n + x.phi + c*level
phi = [xnl(D9(vec(e, 0, 0)))[1] for e in E]          # frame step of basis vectors at level 0
cD = xnl(D9(vec(ZERO, 0, 1)))[1]
o['frame_step_one_double'] = {'phi_counts': phi, 'per_level': cD,
    'holds': all(xnl(D9(v))[1] == xnl(v)[1] + sum(phi[i] * xnl(v)[0][i] for i in range(8)) + cD * xnl(v)[2] for v in SAMPLES)}
# half-steps separately
tF = xnl(Fh(vec(ZERO, 0, 1)))[0]
o['F_on_level'] = {'t_F': list(tF), 'is_minus_top_root': tF == tuple(-c for c in TH),
                   'frame_rule_n_plus_x_theta_plus_level': all(xnl(Fh(v))[1] == xnl(v)[1] + pr(xnl(v)[0], TH) + xnl(v)[2] for v in SAMPLES),
                   'G_keeps_frame_and_adds_no_step': all(xnl(G9(v))[1] == xnl(v)[1] for v in SAMPLES) and xnl(G9(vec(ZERO, 0, 1)))[0] == ZERO}
# the day
day = lambda v: power(D9, 30, v)
beta = xnl(day(vec(ZERO, 0, 1)))[0]
o['day_shift_of_nought_place'] = list(beta)
o['day_shift_is'] = 'T' if beta == T else ('-T' if beta == tuple(-c for c in T) else 'other')
sg = 1 if beta == T else -1
o['day_rule_x_plus_level_T__frame_plus_xT_plus_15_level'] = all(
    xnl(day(v))[0] == add(xnl(v)[0], scl(sg * xnl(v)[2], T)) and
    xnl(day(v))[1] == xnl(v)[1] + sg * pr(xnl(v)[0], T) + 15 * xnl(v)[2] for v in SAMPLES)
o['W_order'] = next(k for k in range(1, 61) if all(power(Wap, k, e) == e for e in E))
o['W_fixes_T'] = Wap(T) == T
o['t_dot_T'] = pr(tD, T)

# the axis and the kept radii (fractions)
A = sp.Matrix(e8.CARTAN)
Wm = sp.Matrix(8, 8, lambda i, j: Wcols[j][i])
Tm = sp.Matrix(T)
tm = sp.Matrix(tD)
I8 = sp.eye(8)
def proj(c):
    P = sp.zeros(8, 8); Wk = sp.eye(8)
    for k in range(30):
        P += c(k) * Wk; Wk = Wm * Wk
    return P / 30
P1 = proj(lambda k: 1)
P2 = proj(lambda k: (-1) ** k)
P3 = proj(lambda k: 2 if k % 3 == 0 else -1)
P5 = proj(lambda k: 4 if k % 5 == 0 else -1)
o['projectors'] = {'sum_is_identity': (P1 + P2 + P3 + P5) == I8, 'ranks_1_2_3_5': [P1.rank(), P2.rank(), P3.rank(), P5.rank()],
                   'P1_is_T_T_over_30': P1 == Tm * Tm.T * A / 30}
u = P1 * tm
Mst = (Wm - I8).col_join(Tm.T * A)
rhs = (u - tm).col_join(sp.Matrix([0]))
p_axis = (Mst.T * Mst).LUsolve(Mst.T * rhs)
assert Mst * p_axis == rhs
o['axis_point_p'] = [str(c) for c in p_axis]
o['axis_point_p_pairings_with_nodes_1_to_8'] = [str(c) for c in (A * p_axis)]
o['axis_point_p_pairing_with_top_root'] = str((sp.Matrix(TH).T * A * p_axis)[0])
o['axis_point_p_square'] = str((p_axis.T * A * p_axis)[0])
o['step_along_axis'] = [str(c) for c in u]           # = T/30 times t.T


def radii(v):
    """for a web vector: (h, r2^2, r3^2, r5^2) about the axis of its level: y = x - level*p."""
    x, n, l = xnl(v)
    y = sp.Matrix(x) - l * p_axis
    out = [(Tm.T * A * y)[0]]
    for P in (P2, P3, P5):
        z = P * y
        out.append((z.T * A * z)[0])
    return out


def rad_s(v): return [str(c) for c in radii(v)]
def dist2(v): return sum(radii(v)[1:])

chk = [place(x) for x in (ZERO, TH, ROOTS[17], N4[100], scl(4, TH))] + [vec(ROOTS[3], 0, 2), vec(ROOTS[9], 1, 0), vec(TH, 2, -1)]
o['radii_kept_by_F_and_by_G'] = all(radii(Fh(v))[1:] == radii(v)[1:] and radii(G9(v))[1:] == radii(v)[1:] for v in chk)
hF = {str(radii(Fh(v))[0] + radii(v)[0]) + ' * level ' + str(xnl(v)[2]) for v in chk}
hG = {str(radii(G9(v))[0] + radii(v)[0]) + ' * level ' + str(xnl(v)[2]) for v in chk}
o['h_under_F__h_plus_Fh'] = sorted(hF)
o['h_under_G__h_plus_Gh'] = sorted(hG)
o['h_moves_by_level_each_double'] = all(radii(D9(v))[0] - radii(v)[0] == sg * xnl(v)[2] for v in chk)

# the places with x squared at most four: where they stand about the axis
rows = []
for x in PLACES_X:
    r = radii(place(x))
    rows.append((q(x), r[0], r[1], r[2], r[3]))
d2 = Counter((sq, r2 + r3 + r5) for sq, h, r2, r3, r5 in rows)
o['places_distance_sq_from_axis'] = {
    'count_places': len(rows),
    'distinct_distances': len({d for (_, d) in d2}),
    'nearest': [{'x_sq': sq, 'dist_sq': str(d), 'count': c} for (sq, d), c in sorted(d2.items(), key=lambda kv: kv[0][1])[:8]],
    'farthest': [{'x_sq': sq, 'dist_sq': str(d), 'count': c} for (sq, d), c in sorted(d2.items(), key=lambda kv: kv[0][1])[-3:]],
    'nought_place': {'h': str(rows[0][1]), 'r2_sq': str(rows[0][2]), 'r3_sq': str(rows[0][3]), 'r5_sq': str(rows[0][4]),
                     'dist_sq': str(sum(rows[0][2:]))},
    'h_histogram': {str(k): c for k, c in sorted(Counter(int(h) for _, h, *_ in rows).items())},
    'any_place_on_axis': any(r2 + r3 + r5 == 0 for _, h, r2, r3, r5 in rows)}
# is any lattice point on the axis at all? the axis is p + s T; needs p + sT whole for some s
den = [sp.fraction(c)[1] for c in p_axis]
frac_ok = []
for s_num in range(0, 30):
    pt = p_axis + sp.Rational(s_num, 30) * Tm
    frac_ok.append(all(c.is_integer for c in pt))
o['axis_holds_a_place'] = any(frac_ok)

# fixed places among the 2401
def fixed_by(f): return sum(1 for x in PLACES_X if f(place(x)) == place(x))
o['fixed_places_among_2401'] = {
    'by_F': fixed_by(Fh), 'by_G': fixed_by(G9), 'by_double': fixed_by(D9), 'by_day': fixed_by(day), 'by_tenth': fixed_by(tenth),
    'F_fixed_are_x.theta=-1_and_perp_nodes_7_5_2_3': {x for x in PLACES_X if Fh(place(x)) == place(x)} ==
        {x for x in PLACES_X if pr(x, TH) == -1 and all(pr(x, E[j]) == 0 for j in (6, 4, 1, 2))},
    'G_fixed_are_perp_nodes_8_6_4_1': {x for x in PLACES_X if G9(place(x)) == place(x)} ==
        {x for x in PLACES_X if all(pr(x, E[j]) == 0 for j in (7, 5, 3, 0))},
    'F_fixed_by_x_sq': dict(Counter(q(x) for x in PLACES_X if Fh(place(x)) == place(x))),
    'G_fixed_by_x_sq': dict(Counter(q(x) for x in PLACES_X if G9(place(x)) == place(x)))}

# three places followed for a day, double half-step by double half-step
def follow9(v, steps=30):
    tab = []
    for k in range(steps + 1):
        x, n, l = xnl(v)
        tab.append({'k': k, 'x': list(x), 'x_sq': q(x), 'x_dot_T': pr(x, T), 'frame': n, 'level': l})
        v = D9(v)
    return tab
FAR = scl(4, TH)
o['follow_a_day'] = {'nought_place': follow9(place(ZERO)), 'place_of_top_root': follow9(place(TH)),
                     'far_place_4_theta': follow9(place(FAR)), 'level_two_root_theta_frame0': follow9(vec(TH, 0, 2)),
                     'stack_thing_theta_frame0': follow9(vec(TH, 0, 0))}
# two places: the difference only turns
xa, xb = ZERO, N4[0]
va, vb = place(xa), place(xb)
dif = []
for k in range(31):
    dif.append(list(sub(xnl(va)[0], xnl(vb)[0]))); va, vb = D9(va), D9(vb)
o['difference_of_two_places_returns_after_30'] = dif[0] == dif[30]
o['difference_of_two_places_first_return'] = next(k for k in range(1, 31) if dif[k] == dif[0])
# several days: the frame of a place goes as a square
vv = place(ZERO); dd = []
for d in range(6):
    x, n, l = xnl(vv); dd.append({'day': d, 'x_sq': q(x), 'frame': n}); vv = day(vv)
o['nought_place_over_days'] = dd

# ============================================================== 2. THE TENTH
o = OUT['2_tenth'] = {}
o['swaps_level_and_frame_keeps_x'] = all(xnl(tenth(v)) == (xnl(v)[0], xnl(v)[2], xnl(v)[1]) for v in SAMPLES)
o['frame_nought_fixed'] = all(tenth(vec(r, 0, 0)) == vec(r, 0, 0) for r in ROOTS)
o['frame_one_onto_places_of_roots'] = {tenth(vec(r, 1, 0)) for r in ROOTS} == {place(r) for r in ROOTS}
o['tenth_root_is_nought_place'] = place(ZERO) == tuple([0] * 9 + [1])
o['nought_place_to_its_opposite'] = tenth(place(ZERO)) == tuple(-c for c in place(ZERO))
sig = stack.sigma3
tab = []
for n in (-2, -1, 0, 1, 2, 3):
    tab.append({'what': 'stack, frame %d' % n, 'count': 240, 'before_level_frame': [0, n], 'after_level_frame': [n, 0],
                'reads_as': 'itself' if n == 0 else ('places of the 240 roots' if n == 1 else ('opposites of the places of the 240 roots' if n == -1 else 'roots of x squared 2 at level %d, frame 0' % n))})
for m in range(0, 6):
    cnt = 1 if m == 0 else 240 * sig(m)
    tab.append({'what': 'places with x squared %d' % (2 * m), 'count': cnt, 'before_level_frame': [1, m - 1], 'after_level_frame': [m - 1, 1],
                'reads_as': {0: 'its own opposite', 1: 'the stack at frame one', 2: 'itself (fixed)'}.get(m, 'level %d, frame 1' % (m - 1))})
for n in (0, 1, 2, 3):
    m = 1 + 2 * n
    cnt = stack.roots_at(2, n)
    tab.append({'what': 'level two, frame %d (x squared %d)' % (n, 2 + 4 * n), 'count': cnt, 'before_level_frame': [2, n], 'after_level_frame': [n, 2],
                'reads_as': {0: 'the stack at frame two', 1: 'places with x squared 6', 2: 'itself (fixed)'}.get(n, 'level %d, frame 2' % n)})
o['table'] = tab
# counted, not only the formula: places x^2=6 that land on level two
o['null_direction_delta_goes_to'] = list(xnl(tenth(vec(ZERO, 1, 0))))

# ============================================================== 3. ALL TEN AS A STEP
o = OUT['3_all_ten'] = {}
o['tenth_joins'] = 'G (the half of nodes 8, 6, 4, 1): it hangs on the closing node, which is in F'
B = [tuple(1 if i == j else 0 for i in range(10)) for j in range(10)]
M = sp.Matrix(10, 10, lambda i, j: D10(B[j])[i])
xs = sp.symbols('x')
cp = M.charpoly(xs).as_expr()
lehmer = xs**10 + xs**9 - xs**7 - xs**6 - xs**5 - xs**4 - xs**3 + xs + 1
o['charpoly'] = str(cp)
o['charpoly_is_lehmer'] = sp.expand(cp - lehmer) == 0
o['charpoly_irreducible'] = sp.Poly(cp, xs).is_irreducible
M9 = sp.Matrix(9, 9, lambda i, j: D9(B[j])[i])
o['charpoly_nine_on_stack_factored'] = str(sp.factor(M9.charpoly(xs).as_expr()))
mp.mp.dps = 40
rts = mp.polyroots([1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1], maxsteps=400, extraprec=200)
lam = max(r.real for r in rts if abs(r.imag) < mp.mpf(10) ** -30)
o['stretch_per_double_half_step'] = mp.nstr(lam, 25)
o['stretch_per_half_step_on_average'] = mp.nstr(mp.sqrt(lam), 25)
o['stretch_in_thirty_doubles'] = mp.nstr(lam ** 30, 12)
o['doubles_to_double'] = mp.nstr(mp.log(2) / mp.log(lam), 8)
o['other_roots_moduli'] = sorted({mp.nstr(abs(r), 12) for r in rts})
o['other_roots_angles_in_turns'] = sorted({mp.nstr(abs(mp.arg(r)) / (2 * mp.pi), 10) for r in rts if abs(r.imag) > mp.mpf(10) ** -30})
mu = mp.sqrt(lam) + 1 / mp.sqrt(lam)
o['mu_neighbour_factor'] = mp.nstr(mu, 25)
# the weights: each node's weight times mu = sum of its neighbours' weights (tree: from the tenth node inward)
uw = [None] * 10
uw[9] = mp.mpf(1); uw[8] = mu * uw[9]; uw[7] = mu * uw[8] - uw[9]
uw[6] = mu * uw[7] - uw[8]; uw[5] = mu * uw[6] - uw[7]; uw[4] = mu * uw[5] - uw[6]; uw[3] = mu * uw[4] - uw[5]
uw[1] = uw[3] / mu; uw[2] = mu * uw[3] - uw[4] - uw[1]; uw[0] = uw[2] / mu
o['weights_closing_residual'] = mp.nstr(mu * uw[2] - uw[3] - uw[0], 5)
isF = [i in F_NODES for i in range(10)]
ep = [uw[i] if isF[i] else mp.sqrt(lam) * uw[i] for i in range(10)]
em = [uw[i] if isF[i] else uw[i] / mp.sqrt(lam) for i in range(10)]
def Mapply(v): return [sum(mp.mpf(int(M[i, j])) * v[j] for j in range(10)) for i in range(10)]
o['e_plus_check'] = mp.nstr(max(abs(a - lam * b) for a, b in zip(Mapply(ep), ep)), 5)
o['e_minus_check'] = mp.nstr(max(abs(a - b / lam) for a, b in zip(Mapply(em), em)), 5)
def formf(v, w): return sum(v[i] * C10[i][j] * w[j] for i in range(10) for j in range(10))
o['e_plus_length'] = mp.nstr(formf(ep, ep), 5)
o['e_plus_e_minus_pairing'] = mp.nstr(formf(ep, em), 20)
names = ['node 1', 'node 2', 'node 3', 'node 4 (hub)', 'node 5', 'node 6', 'node 7', 'node 8', 'closing', 'tenth']
o['weights_on_nodes'] = [{'node': names[i], 'half': 'F' if isF[i] else 'G', 'mark_of_stack': (list(MARKS) + [0])[i],
                          'weight_u': mp.nstr(uw[i], 15), 'stretched_e_plus': mp.nstr(ep[i], 15), 'shrunk_e_minus': mp.nstr(em[i], 15)} for i in range(10)]
def xnl_f(v):
    l = v[9]; n = v[8] - v[9]
    return [v[i] - v[8] * MARKS[i] for i in range(8)], n, l
def prf(a, b): return sum(a[i] * e8.CARTAN[i][j] * b[j] for i in range(8) for j in range(8))
pax = [mp.mpf(int(sp.fraction(c)[0])) / int(sp.fraction(c)[1]) for c in p_axis]
for nm, e in (('e_plus', ep), ('e_minus', em)):
    x, n, l = xnl_f(e)
    xi = [c / l for c in x]
    y = [a - b for a, b in zip(xi, pax)]
    hh = prf(y, [mp.mpf(c) for c in T])
    o[nm + '_in_coordinates'] = {'frame_over_level': mp.nstr(n / l, 15), 'x_over_level': [mp.nstr(c, 12) for c in xi],
                                 'x_over_level_square': mp.nstr(prf(xi, xi), 15), 'twice_frame_over_level': mp.nstr(2 * n / l, 15),
                                 'h_along_nines_axis': mp.nstr(hh, 12), 'dist_sq_from_nines_axis': mp.nstr(prf(y, y) - hh * hh / 30, 12)}
xp = [c / xnl_f(ep)[2] for c in xnl_f(ep)[0]]; xmn = [c / xnl_f(em)[2] for c in xnl_f(em)[0]]
dxi = [a - b for a, b in zip(xp, xmn)]
o['xi_plus_minus_xi_minus_square'] = mp.nstr(prf(dxi, dxi), 15)

pe = formf(ep, em)
def ab(v):
    vf = [mp.mpf(c) for c in v]
    a = formf(vf, em) / pe; b = formf(vf, ep) / pe
    return a, b


def follow10(v, halves=60, back=False):
    tab = []
    for k in range(halves + 1):
        x, n, l = xnl(v)
        tab.append({'half_step': -k if back else k, 'level': l, 'frame': n, 'x_sq': q(x)})
        if back: v = Fh(v) if k % 2 == 1 else G10(v)
        else: v = Fh(v) if k % 2 == 0 else G10(v)
    return tab

starts = {'thing_top_root_frame0': vec(TH, 0, 0), 'thing_hub_root_frame0': vec(E[3], 0, 0), 'thing_node1_root_frame0': vec(E[0], 0, 0),
          'place_nought': place(ZERO), 'place_of_top_root': place(TH), 'place_far_4_theta': place(FAR)}
fl = o['follow_sixty_half_steps'] = {}
for nm, v in starts.items():
    a, b = ab(v)
    fw = follow10(v); bw = follow10(v, back=True)
    fl[nm] = {'start_level_frame_xsq': [fw[0]['level'], fw[0]['frame'], fw[0]['x_sq']], 'a_along_stretched': mp.nstr(a, 10), 'b_along_shrunk': mp.nstr(b, 10),
              'turning_part_sq': mp.nstr(form(v) - 2 * a * b * pe, 10), 'forward': fw, 'backward': bw,
              'level_ratio_last_double': mp.nstr(mp.mpf(fw[60]['level']) / fw[58]['level'], 12) if fw[58]['level'] else None}
# kinds over all 240 things of frame nought and the 2401 places
def kind(v):
    a, b = ab(v)
    return ('up' if a > 0 else 'down') + ' forward, ' + ('up' if b > 0 else 'down') + ' backward'
o['kinds_240_things_frame0'] = dict(Counter(kind(vec(r, 0, 0)) for r in ROOTS))
o['kinds_2401_places'] = dict(Counter(kind(place(x)) for x in PLACES_X))
def lvl_after(v, k):
    for i in range(k): v = Fh(v) if i % 2 == 0 else G10(v)
    return stack.level(v)
L60 = [lvl_after(vec(r, 0, 0), 60) for r in ROOTS]
o['level_after_60_halves_240_things'] = {'min': min(L60), 'max': max(L60), 'positive': sum(1 for c in L60 if c > 0), 'negative': sum(1 for c in L60 if c < 0), 'nought': L60.count(0)}
L10 = Counter(lvl_after(vec(r, 0, 0), 10) for r in ROOTS)
o['level_after_10_halves_240_things'] = {str(k): c for k, c in sorted(L10.items())}
L2 = Counter(lvl_after(vec(r, 0, 0), 2) for r in ROOTS)
o['level_after_2_halves_240_things'] = {str(k): c for k, c in sorted(L2.items())}
L4 = Counter(lvl_after(vec(r, 0, 0), 4) for r in ROOTS)
o['level_after_4_halves_240_things'] = {str(k): c for k, c in sorted(L4.items())}
o['turning_part_sq_range_240'] = [mp.nstr(min(2 - 2 * ab(vec(r, 0, 0))[0] * ab(vec(r, 0, 0))[1] * pe for r in ROOTS), 8),
                                  mp.nstr(max(2 - 2 * ab(vec(r, 0, 0))[0] * ab(vec(r, 0, 0))[1] * pe for r in ROOTS), 8)]
# does the E8 part or anything return? orbit of delta and of a root: first return within 2000 doubles
def first_return(v, kmax=600):
    w = v
    for k in range(1, kmax + 1):
        w = D10(w)
        if w == v: return k
    return None
o['first_return_within_600_doubles'] = {'top_root_frame0': first_return(vec(TH, 0, 0)), 'delta': first_return(vec(ZERO, 1, 0)), 'nought_place': first_return(place(ZERO))}
# the stack's null direction under ten
dl = []
v = vec(ZERO, 1, 0)
for k in range(0, 13):
    x, n, l = xnl(v); dl.append({'double': k, 'level': l, 'frame': n, 'x_sq': q(x)}); v = D10(v)
o['delta_followed'] = dl

# ============================================================== 4. KEPT THINGS
o = OUT['4_kept'] = {}
ex = {'thing_top_root_frame0': vec(TH, 0, 0), 'thing_top_root_frame1': vec(TH, 1, 0), 'place_nought': place(ZERO), 'place_of_top_root': place(TH),
      'place_x_sq_4': place(N4[0]), 'place_far_4_theta': place(FAR), 'level_two_theta_frame0': vec(TH, 0, 2)}
rowsk = []
for nm, v in ex.items():
    w = tenth(v)
    rowsk.append({'what': nm, 'before': {'level': xnl(v)[2], 'frame': xnl(v)[1], 'form': form(v), 'h_r2_r3_r5': rad_s(v), 'dist_sq': str(dist2(v))},
                  'after_tenth': {'level': xnl(w)[2], 'frame': xnl(w)[1], 'form': form(w), 'h_r2_r3_r5': rad_s(w), 'dist_sq': str(dist2(w))}})
o['tenth_on_kept_numbers'] = rowsk
o['nine_keep_level_form_r2_r3_r5_over_a_day'] = all(
    [xnl(w)[2], form(w)] + radii(w)[1:] == [xnl(v)[2], form(v)] + radii(v)[1:]
    for v in ex.values() for w in [power(D9, k, v) for k in (1, 7, 30)])
o['r_values_of_240_things_frame0'] = {str(k): c for k, c in Counter(tuple(str(c) for c in radii(vec(r, 0, 0))) for r in ROOTS).most_common()}

# ============================================================== 5. TWO THINGS
o = OUT['5_two_things'] = {}
pairs_kept = True
import random
random.seed(1)
pool = [vec(r, n, 0) for r in ROOTS[::7] for n in (0, 1)] + [place(x) for x in PLACES_X[::40]]
for _ in range(400):
    a, b = random.choice(pool), random.choice(pool)
    if not (form(Fh(a), Fh(b)) == form(a, b) == form(G9(a), G9(b)) == form(G10(a), G10(b))): pairs_kept = False
o['pairings_kept_by_F_G_and_G_with_tenth'] = pairs_kept
# two places that meet
y6 = next(add(add(r, s), t) for r in ROOTS for s in ROOTS if pr(r, s) == 0 for t in ROOTS if pr(r, t) == 0 and pr(s, t) == 0)
a, b = place(ZERO), place(y6)
o['two_places_meeting'] = {'x_of_second': list(y6), 'pairing': form(a, b), 'sum_form': form(add(a, b)), 'sum_level': stack.level(add(a, b))}
tb = []
for k in range(31):
    s = add(a, b); x, n, l = xnl(s)
    tb.append({'k': k, 'pairing': form(a, b), 'sum_level': l, 'sum_frame': n, 'sum_x_sq': q(x), 'sum_x_dot_T': pr(x, T),
               'difference_x': list(sub(xnl(b)[0], xnl(a)[0]))})
    a, b = D9(a), D9(b)
o['two_places_meeting']['over_a_day'] = tb
# a thing of the frame and a place: the split of the kept pairing
def split_table(thing, plc, f_half, g_half, halves=60):
    tb = []
    a, b = thing, plc
    for k in range(halves + 1):
        xa, na, la = xnl(a); xb, nb, lb = xnl(b)
        tb.append({'half_step': k, 'e8_part': pr(xa, xb), 'frame_level_part': -(na * lb + la * nb), 'pairing': form(a, b),
                   'thing_level_frame': [la, na], 'place_level_frame': [lb, nb], 'place_x_sq': q(xb)})
        f = f_half if k % 2 == 0 else g_half
        a, b = f(a), f(b)
    return tb
rest = next(r for r in ROOTS if pr(r, T) == 0 and pr(r, TH) == 0)
mover3 = next(r for r in ROOTS if pr(r, T) == 3)
o['thing_and_place_nine'] = {
    'top_root_frame0__nought_place': {'frames_a_day_of_thing': pr(TH, T), 'table': split_table(vec(TH, 0, 0), place(ZERO), Fh, G9)},
    'thing_at_rest__place_of_top_root': {'thing': list(rest), 'frames_a_day_of_thing': 0, 'table': split_table(vec(rest, 0, 0), place(TH), Fh, G9)},
    'thing_3_frames_a_day__nought_place': {'thing': list(mover3), 'frames_a_day_of_thing': 3, 'table': split_table(vec(mover3, 0, 0), place(ZERO), Fh, G9)}}
o['thing_and_place_ten'] = {
    'top_root_frame0__nought_place': split_table(vec(TH, 0, 0), place(ZERO), Fh, G10, halves=20)}
o['frames_a_day_counts_240'] = {str(k): c for k, c in sorted(Counter(pr(r, T) for r in ROOTS).items())}

json.dump(OUT, open('sims/run1404/results.json', 'w'), indent=1, default=str)


# ---------------------------------------------------------------- the atlas's data file (tables a page can draw)
R = OUT
def tb(i, title, says, cols, rows): return {'id': i, 'title': title, 'says': says, 'columns': cols, 'rows': rows}
one, three, four, five = R['1_nine_on_web'], R['3_all_ten'], R['4_kept'], R['5_two_things']
ATLAS = {
 'note': 'notes/atlas-stack-web/what-moves.md', 'run': 'sims/run1404', 'date': '2026-11-28', 'standing': 'an atlas: computed exactly, one round, not read hostile; names assumed; nothing adopted',
 'put_in': ['the step is the mirrors (a picture, CRY-020)', 'two half-steps, uncut, as HalfSteps.lean: F = closing node and nodes 7, 5, 2, 3; G = nodes 8, 6, 4, 1; F first',
            'with all ten on, the tenth node joins G (it hangs on the closing node, which is in F)',
            'coordinates: E8 part x; level = count on the tenth node; frame = count on the closing node less count on the tenth; form = x squared less twice level times frame',
            'a place is a root at level one (CRY-241); the day vector T = (1,0,0,3,0,2,0,1) on nodes 1 to 8, square 30', 'the files\' signs'],
 'tables': [
  tb('nine_rules', 'What the nine do to a web vector (x, frame, level)', 'Each level is carried into itself; the E8 part is turned and pushed by a fixed step times the level.',
     ['move', 'E8 part x goes to', 'frame goes to', 'level'],
     [['half-step F', 'F\'s E8 part of x, less level times the top root', 'frame + (x paired with the top root) + level', 'kept'],
      ['half-step G', 'G\'s E8 part of x', 'kept', 'kept'],
      ['double half-step (F then G)', 'W x + level times t, t = ' + str(one['t_double_half_step']) + ' (a root)', 'frame + (count of x on node 8) + level', 'kept'],
      ['day (thirty doubles)', 'x + level times T', 'frame + (x paired with T) + 15 times level', 'kept']]),
  tb('nought_place_day', 'The nought place followed for a day under the nine', 'It moves one unit along T each double half-step and lands on T after thirty; its frame is half its square less one.',
     ['double half-step', 'x squared', 'x paired with T', 'frame'], [[r['k'], r['x_sq'], r['x_dot_T'], r['frame']] for r in one['follow_a_day']['nought_place']]),
  tb('nought_place_days', 'The nought place day by day', 'The frame goes as the square of the days: 15 d squared less one.', ['day', 'x squared', 'frame'],
     [[r['day'], r['x_sq'], r['frame']] for r in one['nought_place_over_days']]),
  tb('places_about_axis', 'The 2401 places of square at most four, by squared distance from the centre line (nearest eight classes)', 'No place is on the centre line; the nought place is among the nearest.',
     ['x squared', 'distance squared', 'count'], [[r['x_sq'], r['dist_sq'], r['count']] for r in one['places_distance_sq_from_axis']['nearest']]),
  tb('fixed_places', 'Places that stay, among the 2401', 'Only G and the tenth mirror keep any place.', ['under', 'count', 'which'],
     [['half-step F', one['fixed_places_among_2401']['by_F'], 'none at all: parity (the pairing with the top root would have to be odd and is even)'],
      ['half-step G', one['fixed_places_among_2401']['by_G'], 'x at right angles to nodes 8, 6, 4, 1: a sheet of four directions; 1, 8, 24 at squares 0, 2, 4'],
      ['double half-step', one['fixed_places_among_2401']['by_double'], 'none'], ['a day', one['fixed_places_among_2401']['by_day'], 'none: every place moves by T'],
      ['the tenth mirror', one['fixed_places_among_2401']['by_tenth'], 'the places of square four (level one, frame one)']]),
  tb('things_by_kept', 'The 240 things of a frame by what the nine keep', 'Frames a day and the three squared radii (two-fold line, three-fold plane, five-fold four); they add with (frames a day) squared over 30 to 2.',
     ['frames a day', 'r2 squared', 'r3 squared', 'r5 squared', 'count'],
     sorted([list(eval(k)) + [c] for k, c in four['r_values_of_240_things_frame0'].items()], key=lambda r: (-abs(int(r[0])), int(r[0])))),
  tb('tenth', 'The tenth mirror: what it exchanges', 'It swaps level and frame and keeps the E8 part. Counts 1, 240, 2160 counted here; larger ones by the formula of tower/stack.py (run 1346).',
     ['what', 'count', 'level, frame before', 'level, frame after', 'reads as'], [[r['what'], r['count'], r['before_level_frame'], r['after_level_frame'], r['reads_as']] for r in R['2_tenth']['table']]),
  tb('weights', 'The stretched direction on the ten nodes', 'Weights u with (each weight) times mu = the sum of its neighbours\' weights, mu = ' + three['mu_neighbour_factor'][:14] + '; the stretched direction is u with G\'s nodes times the root of the stretch, the shrunk one with G\'s nodes divided by it.',
     ['node', 'half', 'mark (stack)', 'weight u', 'stretched', 'shrunk'], [[r['node'], r['half'], r['mark_of_stack'], r['weight_u'], r['stretched_e_plus'], r['shrunk_e_minus']] for r in three['weights_on_nodes']]),
  tb('ten_numbers', 'All ten: the numbers', 'One direction is stretched by a fixed factor each double half-step; four planes turn by amounts that are no whole share of a turn.', ['what', 'value'],
     [['polynomial of the double half-step', three['charpoly'] + ' (Lehmer\'s; does not split)'], ['stretch a double half-step', three['stretch_per_double_half_step']],
      ['stretch in thirty', three['stretch_in_thirty_doubles']], ['double half-steps to double', three['doubles_to_double']],
      ['turns of the four planes (shares of a full turn)', ', '.join(three['other_roots_angles_in_turns'])], ['the nine\'s turns on the stack, for comparison', '1/5, 1/3, 2/5, 1/2 (and two that stay)'],
      ['stretched direction: frame over level', three['e_plus_in_coordinates']['frame_over_level'] + ' = 1 / stretch'], ['shrunk direction: frame over level', three['e_minus_in_coordinates']['frame_over_level'] + ' = stretch'],
      ['stretched direction: x over level, squared', three['e_plus_in_coordinates']['x_over_level_square'] + ' = 2 / stretch'],
      ['stretched: along the nine\'s centre line, from the nought place', three['e_plus_in_coordinates']['h_along_nines_axis']], ['shrunk: along the centre line', three['e_minus_in_coordinates']['h_along_nines_axis']],
      ['both: squared distance from the centre line', three['e_plus_in_coordinates']['dist_sq_from_nines_axis']]]),
  tb('kinds', 'Which way a thing runs under all ten', 'By the sign of its part along the stretched direction (forward) and along the shrunk one (backward).', ['kind', 'of the 240 things of frame nought', 'of the 2401 places'],
     [[k, three['kinds_240_things_frame0'].get(k, 0), three['kinds_2401_places'].get(k, 0)] for k in ('up forward, up backward', 'up forward, down backward', 'down forward, up backward', 'down forward, down backward')]),
 ] + [tb('follow_' + nm, 'Sixty half-steps of all ten: ' + nm, 'level, frame, square of the E8 part, forward and backward; a=' + d['a_along_stretched'] + ' b=' + d['b_along_shrunk'] + ' turning part squared ' + d['turning_part_sq'],
         ['half-step', 'level', 'frame', 'x squared', 'level (backward)', 'frame (backward)', 'x squared (backward)'],
         [[f['half_step'], f['level'], f['frame'], f['x_sq'], b['level'], b['frame'], b['x_sq']] for f, b in zip(d['forward'], d['backward'])]) for nm, d in three['follow_sixty_half_steps'].items()] + [
  tb('tenth_on_kept', 'What the nine keep and the tenth changes, on seven examples', 'Level, form, and the three squared radii about the level\'s centre line, before and after the tenth mirror.',
     ['what', 'level', 'frame', 'h, r2, r3, r5 squared', 'level after', 'frame after', 'h, r2, r3, r5 squared after'],
     [[r['what'], r['before']['level'], r['before']['frame'], r['before']['h_r2_r3_r5'], r['after_tenth']['level'], r['after_tenth']['frame'], r['after_tenth']['h_r2_r3_r5']] for r in four['tenth_on_kept_numbers']]),
  tb('two_places', 'Two places that meet, over a day of the nine', 'The pairing stays minus one; their sum is one thing at level two, drifting two T a day.',
     ['double half-step', 'pairing', 'sum: level', 'sum: frame', 'sum: x squared', 'sum: x paired with T'],
     [[r['k'], r['pairing'], r['sum_level'], r['sum_frame'], r['sum_x_sq'], r['sum_x_dot_T']] for r in five['two_places_meeting']['over_a_day']]),
 ] + [tb('seen_' + nm, 'A thing seen from a place, the nine, sixty half-steps: ' + nm, 'The kept pairing split into its E8 part and its frame-and-level part; frames a day of the thing: ' + str(d['frames_a_day_of_thing']),
         ['half-step', 'E8 part', 'frame-and-level part', 'pairing', 'square of the place\'s x'], [[r['half_step'], r['e8_part'], r['frame_level_part'], r['pairing'], r['place_x_sq']] for r in d['table']])
      for nm, d in five['thing_and_place_nine'].items()] + [
  tb('seen_ten', 'A thing seen from a place, all ten, twenty half-steps: the top root at frame nought and the nought place', 'With the tenth on, both change level; the split still adds to the kept pairing.',
     ['half-step', 'E8 part', 'frame-and-level part', 'pairing', 'thing: level, frame', 'place: level, frame'],
     [[r['half_step'], r['e8_part'], r['frame_level_part'], r['pairing'], r['thing_level_frame'], r['place_level_frame']] for r in five['thing_and_place_ten']['top_root_frame0__nought_place']])],
 'shapes': ['everything on a sheet drifting together, T a day times the level (shape, not a result)', 'a centre line that no place lies on (shape, not a result)',
            'growth by a fixed factor with all ten on (shape, not a result)', 'nothing comes back with all ten on (shape, not a result)',
            'frame = square of the E8 part over twice the level, the level in the place of a mass (shape, not a result)'],
}
import os
os.makedirs('notes/atlas-stack-web', exist_ok=True)
json.dump(ATLAS, open('notes/atlas-stack-web/what-moves.json', 'w'), indent=1, default=str, ensure_ascii=False)

# ---------------------------------------------------------------- a short print
def show(d, keys):
    for k in keys: print('  ', k, ':', d[k])
print('1'); show(OUT['1_nine_on_web'], [k for k in OUT['1_nine_on_web'] if k not in ('follow_a_day',)])
print('2'); show(OUT['2_tenth'], [k for k in OUT['2_tenth'] if k != 'table'])
print('3'); show(OUT['3_all_ten'], [k for k in OUT['3_all_ten'] if k not in ('follow_sixty_half_steps',)])
for nm, d in OUT['3_all_ten']['follow_sixty_half_steps'].items():
    print('  ', nm, d['a_along_stretched'], d['b_along_shrunk'], d['turning_part_sq'], d['level_ratio_last_double'])
    print('     fwd', [(r['level'], r['frame'], r['x_sq']) for r in d['forward'][:13]], '...', [(r['level'], r['frame'], r['x_sq']) for r in d['forward'][-1:]])
    print('     bwd', [(r['level'], r['frame'], r['x_sq']) for r in d['backward'][:9]], '...', [(r['level'], r['frame'], r['x_sq']) for r in d['backward'][-1:]])
print('4'); show(OUT['4_kept'], OUT['4_kept'].keys())
print('5'); show(OUT['5_two_things'], ['pairings_kept_by_F_G_and_G_with_tenth', 'frames_a_day_counts_240'])
print('  ', {k: v for k, v in OUT['5_two_things']['two_places_meeting'].items() if k != 'over_a_day'})
for nm, d in OUT['5_two_things']['thing_and_place_nine'].items():
    print('  ', nm, [(r['e8_part'], r['frame_level_part']) for r in d['table'][::2]])
print('   ten', [(r['e8_part'], r['frame_level_part'], r['thing_level_frame'], r['place_level_frame']) for r in OUT['5_two_things']['thing_and_place_ten']['top_root_frame0__nought_place']])
