"""run2155: do E12's four null links map onto b, u2 and the plane of thirds so that the tick is respected? Parts A to E. Exact."""
from common import *
from fractions import Fraction
from sympy.matrices.normalforms import smith_normal_form
RES = {}
I4 = sp.eye(4)
links = [sp.Matrix([int(i == j) for j in range(4)]) for i in range(4)]

# =====================================================================================================================
log('A: forms on V4 kept by the tick')
syms = sp.symbols('s0:10')
S = sp.zeros(4, 4); k = 0
for i in range(4):
    for j in range(i, 4):
        S[i, j] = S[j, i] = syms[k]; k += 1
sol = sp.solve(list(WV.T * S * WV - S), syms, dict=True)[0]
free = [s for s in syms if s not in sol]
Sgen = S.subs(sol)
basis = [Sgen.subs({f: int(f == g) for f in free}) for g in free]
span = sp.Matrix([list(M_) for M_ in basis]); tgt = sp.Matrix([list(E1), list(E2), list(E3)])
assert len(free) == 3 and span.rank() == 3 and sp.Matrix.vstack(span, tgt).rank() == 3
# also bilinear, not assumed symmetric
gs = sp.symbols('g0:16'); Bm = sp.Matrix(4, 4, gs)
nb = 16 - sp.Matrix([[sp.diff(e, s) for s in gs] for e in (WV.T * Bm * WV - Bm)]).rank()
sig = {}
for c in itertools.product((-1, 1), repeat=3):
    ev = [c[0], c[1], c[2], c[2]]
    sig[str(c)] = (sum(1 for e in ev if e > 0), sum(1 for e in ev if e < 0))
RES['A'] = {'dim_symmetric_invariant_forms': len(free), 'dim_all_invariant_bilinear_forms': nb,
            'signatures_by_signs_c1_c2_c3': sig,
            '(3,1)': 'c1<0<c2,c3 (b time-like)  or  c2<0<c1,c3 (u2 time-like)'}
log('  invariant symmetric forms:', len(free), ' bilinear:', nb, ' signatures:', sig)

# =====================================================================================================================
log('B: isometries of M with spectrum 1, -1, cube roots')
B = {}
# (1) permutations of the links times +-1; and with space inversion added
PERMS = [perm_matrix(p) for p in itertools.permutations(range(4))]
G48 = PERMS + [-g for g in PERMS]
PINV = sp.Matrix.hstack(*[TAU / 2 - l for l in links])              # tau fixed, space reversed
assert is_isom(PINV) and PINV * TAU == TAU
G96 = G48 + [PINV * g for g in G48]
assert len({tuple(g) for g in G96}) == 96
cps = collections.Counter(str(cp(g).as_expr().factor()) for g in G48)
cps96 = collections.Counter(str(cp(g).as_expr().factor()) for g in G96)
hit48 = [g for g in G48 if cp(g) == TARGET]; hit96 = [g for g in G96 if cp(g) == TARGET]
quarter = [g for g in G48 if g * TAU == TAU and g * DELP == -DELP and cp(g) == sp.Poly(x_**4 - 1, x_)]
S6 = [g for g in G96 if g * TAU == TAU and cp(g) == sp.Poly((x_ - 1) * (x_ + 1) * (x_**2 - x_ + 1), x_)]
B['perm_pm'] = {'with_tick_spectrum_among_48': len(hit48), 'among_96_with_space_inversion': len(hit96),
                'charpolys_48': dict(cps), 'charpolys_96': dict(cps96),
                'four_cycles_tau_fixed_deltaprime_reversed': [vs(g * links[0]) + '...' for g in quarter],
                'n_quarter': len(quarter), 'cube_S6_(1,-1,sixth roots)_tau_fixed': len(S6)}
log('  among 48:', len(hit48), ' among 96:', len(hit96), ' quarter turns with tau fixed, delta\' reversed:', len(quarter), ' S6:', len(S6))
# the cube's S6 sends the tetrahedron to the opposite one
s6 = S6[0]
B['S6_example_images'] = [vs(s6 * l) for l in links]

# (2) tau fixed, reversed axis a body diagonal: 8 maps
GT = {}
for i in range(4):
    v2 = 4 * links[i] - TAU
    for sense in (1, -1):
        g = g_from(TAU, v2, sense)
        GT[(i, sense)] = g
gt = GT[(0, 1)]
img = [gt * l for l in links]
opp = [TAU / 2 - l for l in links]
B['g_tau'] = {'count_with_tau_fixed_axis_a_link': len(GT), 'matrix_axis1': gt,
              'images_of_links': [vs(v) for v in img],
              'images_space_parts': [vs(space(v)) for v in img], 'images_T': [str(Tof(v)) for v in img],
              'n1_to_opposite_corner': img[0] == opp[0],
              'how_many_images_are_opposite_corners': sum(1 for v in img if v in opp),
              'images_are_links': sum(1 for v in img if v in links),
              'integer': all(t.is_integer for t in gt),
              'rule': 'n_1 -> tau/2 - n_1 ; n_k -> n_k\' + (3n_1 - n_2 - n_3 - n_4)/6',
              'check_rule': all((gt * links[k] - (3 * links[0] - links[1] - links[2] - links[3]) / 6) in links for k in (1, 2, 3)),
              'orbit_of_n2': [vs(gt**j * links[1]) for j in range(6)]}
log('  g_tau images of links:', B['g_tau']['images_of_links'])
# (3) tau fixed: which space axes allow a rational g
axes = []
for a in itertools.product(range(0, 8), repeat=3):
    if a == (0, 0, 0) or sp.igcd(*a) != 1 or tuple(sorted(a)) != a: continue
    n = sum(t * t for t in a)
    if is_sq(sp.Rational(n, 3)): axes.append(a)
B['tau_fixed_rational_axes_up_to_7_sorted'] = [str(a) for a in axes]
def from_space(a):          # x in M with T = 0 and space part a (cube side 1): x = sum a.s_i ... solve
    sol_ = sp.Matrix.vstack(S2.T / 2, sp.ones(1, 4)).solve(sp.Matrix(list(a) + [0]))
    return sol_
ex = from_space((1, 1, 5)); gx = g_from(TAU, ex * 2, 1)
B['axis_(1,1,5)'] = {'vector': vs(ex * 2), 'norm': str(qM(ex * 2)), 'g': gx}
B['cube_edge_with_tau_fixed'] = str(g_from(TAU, DELP, 1))
# (4) delta' reversed, some other fixed vector
dl = []
for v in itertools.product(range(-4, 5), repeat=4):
    v1 = sp.Matrix(v)
    if qM(v1, DELP) != 0 or qM(v1) >= 0 or sp.igcd(*v) != 1 or Tof(v1) <= 0: continue
    if is_sq(-qM(v1) * qM(DELP)):
        dl.append((int(-qM(v1)), int(Tof(v1)), v))
dl.sort()
gd = g_from(sp.Matrix(dl[0][2]), DELP, 1)
sp_v = space(sp.Matrix(dl[0][2]))
B['deltaprime_reversed'] = {'possible_with_tau_fixed': False,
                            'fixed_vectors_found_in_box_4': len(dl), 'first': [str(d) for d in dl[:6]],
                            'example_fixed': vs(dl[0][2]), 'its_norm': -dl[0][0], 'its_T': dl[0][1], 'its_space_part': vs(sp_v),
                            'speed_sq_over_light_sq': str((sp_v.T * sp_v)[0, 0] / (sp.Rational(3, 4) * dl[0][1]**2)),
                            'g': gd, 'integer': all(t.is_integer for t in gd)}
log('  delta\' reversed: fixed vectors (norm, T, v):', dl[:4])
# (5) family (b): fixed space-like, reversed time-like
gb = g_from(4 * links[0] - TAU, TAU, 1)
B['family_b_example'] = {'fixed': vs(4 * links[0] - TAU), 'reversed': 'tau', 'g': gb, 'images_of_links': [vs(gb * l) for l in links]}
# (6) lattice automorphisms: integer isometries, images of links among null vectors in a box
BOX = 4
nulls = [sp.Matrix(v) for v in itertools.product(range(-BOX, BOX + 1), repeat=4)
         if any(v) and sum(t * t for t in v) == sum(v)**2]
nn = np.array([[int(t) for t in v] for v in nulls]); Gn = np.eye(4, dtype=int) - 1
prod = nn @ Gn @ nn.T
found = []; n_auto = 0
N = len(nulls)
adj = [np.nonzero(prod[i] == -1)[0] for i in range(N)]
for i in range(N):
    for j in adj[i]:
        cj = np.intersect1d(adj[i], adj[j])
        for k_ in cj:
            for l_ in np.intersect1d(cj, adj[k_]):
                g = nn[[i, j, k_, l_]].T
                n_auto += 1
                tr = int(np.trace(g))
                if tr != -1: continue
                gm = sp.Matrix(g.tolist())
                if cp(gm) == TARGET: found.append(gm)
cls = collections.Counter(); reps = {}
for g in found:
    v1, v2, pl = eig_parts(g)
    key = (int(qM(v1)), int(qM(v2)))
    cls[key] += 1; reps.setdefault(key, g)
B['lattice_automorphisms'] = {'box': BOX, 'null_vectors_in_box': N, 'integer_isometries_in_box': n_auto,
                              'with_tick_spectrum': len(found),
                              'classes_by_(norm fixed, norm reversed) of primitive vectors': {str(k_): v for k_, v in sorted(cls.items())},
                              'representatives': {str(k_): {'g': g, 'fixed': vs(eig_parts(g)[0]), 'reversed': vs(eig_parts(g)[1]),
                                                           'images_of_links': [vs(g * l) for l in links]} for k_, g in reps.items()},
                              'any_with_fixed_vector_along_tau': any(eig_parts(g)[0].cross if False else (sp.Matrix.hstack(eig_parts(g)[0], TAU).rank() == 1) for g in found),
                              'any_with_reversed_along_tau': any(sp.Matrix.hstack(eig_parts(g)[1], TAU).rank() == 1 for g in found),
                              'any_permuting_links': any(all((g * l) in links for l in links) for g in found)}
log('  lattice automorphisms in box:', n_auto, ' with the spectrum:', len(found), ' classes:', dict(cls))
# the predicted one
v1z = links[0] + links[1]; v2z = links[0] - links[1]
gz = g_from(v1z, v2z, 1)
B['g_Z'] = {'fixed': vs(v1z), 'reversed': vs(v2z), 'g': gz, 'integer': all(t.is_integer for t in gz),
            'images_of_links': [vs(gz * l) for l in links],
            'is_transposition_times_third_turn': True,
            'space_part_reversed': vs(space(v2z)), 'space_part_fixed': vs(space(v1z)), 'T_fixed': str(Tof(v1z)),
            'tetrahedron_images_space': [vs(space(gz * l)) for l in links]}
assert all(t.is_integer for t in gz)
log('  g_Z integer, images of links:', B['g_Z']['images_of_links'])
RES['B'] = B

# =====================================================================================================================
log('C: intertwiners Phi g = W Phi')
Cc = {}
ph = sp.symbols('p0:16')
def intertwiners(g):
    Ph = sp.Matrix(4, 4, ph)
    eqs = list(Ph * g - WV * Ph)
    A = sp.Matrix([[sp.diff(e, s) for s in ph] for e in eqs])
    return [sp.Matrix(4, 4, list(v)) for v in A.nullspace()]
def pulled_form(Phi, g):
    """(c1, c2, c3) with Phi^T q Phi = GM, or None"""
    c = sp.symbols('c1 c2 c3')
    s_ = sp.solve(list(Phi.T * qform(*c) * Phi - GM), c, dict=True)
    return tuple(s_[0][t] for t in c) if s_ else None
W0 = (b + u2) / 2; W1 = (b - u2) / 2
PROJL = sp.Matrix.hstack(*[v4c(PV4 * sp.eye(8)[:, j]) for j in range(8)])      # generators of P_V4(Lambda), V4 coords
STILL = [i for i in range(240) if P5 * col(R[i]) == sp.zeros(8, 1)]
assert len(STILL) == 20
STILLB = sp.Matrix.hstack(*[v4c(col(R[i])) for i in STILL])
def lat_basis(gen):          # columns generators (rational, V4 coords) -> basis matrix (columns)
    d = sp.ilcm(*[sp.Rational(t).q for t in gen])
    rows = c54.hnf([[int(t * d) for t in gen[:, j]] for j in range(gen.cols)])
    return sp.Matrix(rows).T / d
LATS = {'still A4 = Lambda cap V4': lat_basis(STILLB), 'P_V4(Lambda) = dual of the still A4': lat_basis(PROJL),
        'Zb + A1 + A2': sp.eye(4), 'dual of Zb + A1 + A2': sp.diag(sp.Rational(1, 30), sp.Rational(1, 2), sp.Matrix([[2, -1], [-1, 2]]).inv())}
assert abs((LATS['still A4 = Lambda cap V4'].T * GV * LATS['still A4 = Lambda cap V4']).det()) == 5
def inside(Phi, Lb):
    X = Lb.inv() * Phi
    return all(t.is_integer for t in X)
def index_in(Phi, Lb):
    return abs((Lb.inv() * Phi).det())
def phi_lattice(basis_, Lb):
    """Z-basis of {p in Q^4 : sum p_i Phi_i maps M into L}"""
    rows = []
    for r_ in range(4):
        for c_ in range(4):
            rows.append([(Lb.inv() * Bi)[r_, c_] for Bi in basis_])
    A = sp.Matrix(rows)
    d = sp.ilcm(*[sp.Rational(t).q for t in A])
    Hn = sp.Matrix(c54.hnf([[int(t * d) for t in A.row(i)] for i in range(A.rows)])) / d
    return Hn.inv()          # columns: the basis of the dual lattice of the rows

places5 = [col(R[i]) for i in c54.FIVE]
places3 = {s_: [col(R[i]) for i in c54.THREE[s_]] for s_ in (0, 1)}
Cc['V4_parts_of_places'] = {'five': [vs(v4c(v)) for v in places5],
                           'three_set0': [vs(v4c(v)) for v in places3[0]], 'three_set1': [vs(v4c(v)) for v in places3[1]],
                           'theta': vs(v4c(th)), 'basis': '(b, u2, r1, r2), r1 = %s, r2 = %s' % (vs(r1), vs(r2))}
thV = v4c(th)
ringV = [WV**j * thV for j in range(6)]

def describe(name, g, Phi):
    c = pulled_form(Phi, g)
    im = [Phi * l for l in links]
    d = {'Phi_columns_(b,u2,r1,r2)': [vs(v) for v in im], 'intertwines': Phi * g == WV * Phi,
         'isometry_for_(c1,c2,c3)': [str(t) for t in c], 'b_time_like': c[0] < 0,
         'Phi(tau)': vs(Phi * TAU), "Phi(delta')": vs(Phi * DELP),
         'agrees_with_2154_on_tau': Phi * TAU == sp.Matrix([sp.Rational(2, 15), 0, 0, 0]),
         'agrees_with_2154_on_deltaprime': Phi * DELP == sp.Matrix([0, -2, 0, 0]),
         'into': {k_: inside(Phi, Lb) for k_, Lb in LATS.items()},
         'index_in_still_A4': str(index_in(Phi, LATS['still A4 = Lambda cap V4'])),
         'links_that_are_V4_parts_of_theta_ring': [[j for j in range(6) if ringV[j] == v] for v in im],
         'links_that_are_V4_parts_of_added_places': [[(s_, k_) for s_ in (0, 1) for k_ in range(3) if v4c(places3[s_][k_]) == v] for v in im],
         'links_as_8_vectors': [vs(BV * v) for v in im],
         'E8_norms_of_images': [str((v.T * GV * v)[0, 0]) for v in im]}
    return d

for name, g in (('g_tau (tau fixed, axis link 1)', gt), ('g_Z (lattice automorphism)', gz), ("g_delta' (delta' reversed, moving frame)", gd),
                ('family b (tau reversed)', gb)):
    bas = intertwiners(g)
    e = {'dim_of_intertwiners': len(bas)}
    # every invertible intertwiner is an isometry for one q: test on a generic combination
    gen = sum(((k_ + 2) * Bi for k_, Bi in enumerate(bas)), sp.zeros(4, 4))
    e['generic_combination_is_isometry_for'] = [str(t) for t in pulled_form(gen, g)]
    v1, v2, pl = eig_parts(g)
    e['fixed'] = vs(v1); e['reversed'] = vs(v2); e['q(fixed)'] = str(qM(v1)); e['q(reversed)'] = str(qM(v2))
    e['c1_class'] = 'q(v1)/30 times squares = %s x squares' % (qM(v1) / 30); e['c2_class'] = '%s x squares' % (qM(v2) / 2)
    e['lattice_families'] = {}
    for k_, Lb in LATS.items():
        Hd = phi_lattice(bas, Lb)
        gens = [sum((Hd[i, j] * bas[i] for i in range(4)), sp.zeros(4, 4)) for j in range(4)]
        e['lattice_families'][k_] = {'rank': Hd.rank(), 'generators_Phi(tau),Phi(n1)': [(vs(P_ * TAU), vs(P_ * links[0])) for P_ in gens]}
    Cc[name] = e
    log('  ', name, 'dim', len(bas), 'generic isometry for', e['generic_combination_is_isometry_for'])

# Phi_Z: n1+n2 -> b, n1-n2 -> u2, A2 -> A2
basz = intertwiners(gz)
p_ = sp.symbols('q0:4')
gen = sum((p_[i] * basz[i] for i in range(4)), sp.zeros(4, 4))
cands = []
A2c = [sp.Matrix([0, 0, 1, 0]), sp.Matrix([0, 0, 0, 1]), sp.Matrix([0, 0, 1, 1]), sp.Matrix([0, 0, -1, 0]), sp.Matrix([0, 0, 0, -1]), sp.Matrix([0, 0, -1, -1])]
N_ = sp.Matrix.vstack((GM * links[0]).T, (GM * links[1]).T).nullspace()
p3 = links[2] - links[0] - links[1]                      # the A2 root in n_3 = n_1 + n_2 + p_3
assert qM(p3) == 2 and qM(p3, links[0]) == 0 and qM(p3, links[1]) == 0
for e1 in (1,):
    for e2 in (1, -1):
        for rt in A2c:
            eqs = list(gen * (links[0] + links[1]) - sp.Matrix([e1, 0, 0, 0])) + list(gen * (links[0] - links[1]) - sp.Matrix([0, e2, 0, 0])) + list(gen * p3 - rt)
            s_ = sp.solve(eqs, p_, dict=True)
            if s_: cands.append(gen.subs(s_[0]))
PhiZ = [P_ for P_ in cands if P_ * links[0] == v4c(W0)][0]
Cc['Phi_Z'] = describe('Phi_Z', gz, PhiZ)
Cc['Phi_Z']['how_many_such_(sign of u2, six turns)'] = len(cands)
Cc['Phi_Z']['n1_n2_are_grade_vectors_(b+-u2)/2'] = [PhiZ * links[0] == v4c(W0), PhiZ * links[1] == v4c(W1)]
Cc['Phi_Z']['W_swaps_images_of_n1_n2'] = WV * PhiZ * links[0] == PhiZ * links[1]
Cc['Phi_Z']['n3,n4 = b + root'] = [vs(PhiZ * links[k_] - sp.Matrix([1, 0, 0, 0])) for k_ in (2, 3)]
Cc['Phi_Z']['pulled_back_theta_part'] = vs(PhiZ.inv() * thV)
Cc['Phi_Z']['q_M_of_it'] = str(qM(PhiZ.inv() * thV))
log('  Phi_Z:', Cc['Phi_Z']['Phi_columns_(b,u2,r1,r2)'], Cc['Phi_Z']['isometry_for_(c1,c2,c3)'], Cc['Phi_Z']['into'], 'index', Cc['Phi_Z']['index_in_still_A4'])

# Phi_tau: tau -> 2b/15, 4n1 - tau -> -+6 u2, weights -> weights such that a link goes to P_V4 theta
bast = intertwiners(gt)
gen = sum((p_[i] * bast[i] for i in range(4)), sp.zeros(4, 4))
cands = []
for kk in (1, 2, 3):
    eqs = list(gen * links[kk] - thV)
    s_ = sp.solve(eqs, p_, dict=True)
    if s_: cands.append((kk, gen.subs(s_[0])))
Cc['Phi_tau_candidates_(link k -> P_V4 theta)'] = len(cands)
kk, PhiT = cands[0]
Cc['Phi_tau'] = describe('Phi_tau', gt, PhiT)
Cc['Phi_tau']['link_sent_to_theta_part'] = kk + 1
Cc['Phi_tau']['Phi(4n1 - tau)'] = vs(PhiT * (4 * links[0] - TAU))
Cc['Phi_tau']['six_ring_of_n2_under_g_goes_to_theta_ring'] = all((PhiT * gt**j * links[kk]) == ringV[j] for j in range(6))
Cc['Phi_tau']['n1_image_in_P_V4(Lambda)'] = inside(sp.Matrix.hstack(PhiT * links[0], sp.zeros(4, 3)), LATS['P_V4(Lambda) = dual of the still A4'])
Cc['Phi_tau']['2 x image in P_V4(Lambda)'] = inside(2 * PhiT, LATS['P_V4(Lambda) = dual of the still A4'])
Cc['Phi_tau']['3 x image in P_V4(Lambda)'] = inside(3 * PhiT, LATS['P_V4(Lambda) = dual of the still A4'])
log('  Phi_tau:', Cc['Phi_tau']['Phi_columns_(b,u2,r1,r2)'], Cc['Phi_tau']['isometry_for_(c1,c2,c3)'], Cc['Phi_tau']['into'])
# Phi_places: links 2,3,4 -> the three added places of set 0
cands = []
for perm in itertools.permutations(range(3)):
    for s_set in (0, 1):
        eqs = []
        for k_ in range(3):
            eqs += list(gen * links[1 + k_] - v4c(places3[s_set][perm[k_]]))
        s_ = sp.solve(eqs, p_, dict=True)
        if s_: cands.append((s_set, perm, gen.subs(s_[0])))
Cc['Phi_places_candidates'] = len(cands)
if cands:
    s_set, perm, PhiP = cands[0]
    Cc['Phi_places'] = describe('Phi_places', gt, PhiP)
    Cc['Phi_places']['set'] = s_set
    Cc['Phi_places']['six_images_of_ring_are_the_six_added_places'] = sorted(vs(PhiP * gt**j * links[1]) for j in range(6)) == sorted(vs(v4c(v)) for s__ in (0, 1) for v in places3[s__])
    Cc['Phi_places']['image_of_n1_and_its_opposite'] = [vs(PhiP * links[0]), vs(PhiP * gt * links[0])]
    log('  Phi_places:', Cc['Phi_places']['Phi_columns_(b,u2,r1,r2)'], Cc['Phi_places']['isometry_for_(c1,c2,c3)'])

# (iii) both tau and delta' as run 2154: needs tau fixed, delta' reversed
both = []
for nm, g in (('g_tau', gt), ('g_Z', gz), ("g_delta'", gd)):
    bas = intertwiners(g); gen_ = sum((p_[i] * bas[i] for i in range(4)), sp.zeros(4, 4))
    s_ = sp.solve(list(gen_ * TAU - sp.Matrix([sp.Rational(2, 15), 0, 0, 0])) + list(gen_ * DELP - sp.Matrix([0, -2, 0, 0])), p_, dict=True)
    rk = max((gen_.subs(s_[0]).subs({t: 1 for t in p_}).rank() if s_ else 0), 0)
    both.append((nm, 'solvable' if s_ else 'no', 'largest rank %d' % rk,
                 "Phi(delta') forced to have no plane part: the plane map is nought" if s_ and rk < 4 else ''))
# over Q(sqrt3): the turn by a third about the cube edge
X_ = sp.Matrix([1, 1, -1, -1]); Z_ = sp.Matrix([1, -1, -1, 1])
Bq = sp.Matrix.hstack(TAU, DELP, X_, Z_)
Rq = sp.Matrix([[-sp.Rational(1, 2), -sp.sqrt(3) / 2], [sp.sqrt(3) / 2, -sp.Rational(1, 2)]])
gq = (Bq * sp.diag(1, -1, Rq) * Bq.inv()).applyfunc(sp.simplify)
assert (gq.T * GM * gq - GM).applyfunc(sp.simplify) == sp.zeros(4, 4)
# Phi over Q(sqrt3): tau -> 2b/15, delta' -> -2u2, X -> mu r1, Z -> mu (r1 + 2 r2)/sqrt3
mu = sp.symbols('mu', positive=True)
PhiQ = sp.Matrix.hstack(sp.Matrix([sp.Rational(2, 15), 0, 0, 0]), sp.Matrix([0, -2, 0, 0]), mu * sp.Matrix([0, 0, 1, 0]), mu * sp.Matrix([0, 0, 1, 2]) / sp.sqrt(3)) * Bq.inv()
okq = (PhiQ * gq - WV * PhiQ).applyfunc(sp.simplify) == sp.zeros(4, 4) or (PhiQ * gq.inv() - WV * PhiQ).applyfunc(sp.simplify) == sp.zeros(4, 4)
c_ = sp.symbols('c1 c2 c3')
sq = sp.solve([sp.simplify(e) for e in (PhiQ.T * qform(*c_) * PhiQ - GM)], c_, dict=True)
Cc['both_tau_and_deltaprime_as_run2154'] = {'rational_g_tried': both, 'obstruction': "q(tau) q(delta') = -48, not minus a square: needs sqrt 3",
                                            'over_Q(sqrt3)_exists': bool(okq), 'g_entries': gq, '(c1,c2,c3)': str(sq)}
log('  both tau and delta\' with a rational g:', both, ' over Q(sqrt3):', okq, sq)

# the five weights of the still A4
ck = []
w3 = [-sp.Matrix([0, 0, sp.Rational(2, 3), sp.Rational(1, 3)])]      # first try had +: differences were then not roots (slip, see notes)
w3 = [WV**j * w3[0] for j in range(3)]
cfive = [sp.Matrix([sp.Rational(1, 15), 0, 0, 0]) + w for w in w3] + [sp.Matrix([-sp.Rational(1, 10), sp.Rational(1, 2), 0, 0]), sp.Matrix([-sp.Rational(1, 10), -sp.Rational(1, 2), 0, 0])]
Gc = sp.Matrix(5, 5, lambda i, j: (cfive[i].T * GV * cfive[j])[0, 0])
diffs = {vs(cfive[i] - cfive[j]) for i in range(5) for j in range(5) if i != j}
still = {vs(v4c(col(R[i]))) for i in STILL}
assert Gc == sp.eye(5) - sp.ones(5, 5) / 5 and diffs == still
permW = [[j for j in range(5) if WV * cfive[i] == cfive[j]][0] for i in range(5)]
c_ = sp.symbols('c1 c2 c3')
Gq = sp.Matrix(5, 5, lambda i, j: (cfive[i].T * qform(*c_) * cfive[j])[0, 0])
nullsol = sp.solve([Gq[0, 0], Gq[3, 3]], c_[1:], dict=True)[0]
Gq0 = Gq.subs(nullsol).applyfunc(sp.factor)
five = {'weights_(b,u2,r1,r2)': [vs(v) for v in cfive], 'Gram_is_1_minus_J_over_5': Gc == sp.eye(5) - sp.ones(5, 5) / 5,
        'differences_are_the_20_still_roots': diffs == still, 'tick_permutes_them_as': permW,
        'b = 5(c1+c2+c3)': sum(cfive[:3], sp.zeros(4, 1)) * 5 == sp.Matrix([1, 0, 0, 0]), 'u2 = c4 - c5': cfive[3] - cfive[4] == sp.Matrix([0, 1, 0, 0]),
        'q_Gram_general': Gq, 'all_five_null_needs': str(nullsol), 'q_Gram_then': Gq0,
        'Gram_links': '1 - J (4x4, det -3, signature (3,1))', 'Gram_five_weights': '1 - J/5 (5x5, rank 4, positive)',
        'det_1_minus_J_5x5': -4}
# images of links in terms of the five weights
Cm = sp.Matrix.hstack(*cfive[:4])
five['Phi_Z links in c1..c4 (c5 = -c1-c2-c3-c4)'] = [vs(Cm.inv() * (PhiZ * l)) for l in links]
five['Phi_tau links in c1..c4'] = [vs(Cm.inv() * (PhiT * l)) for l in links]
five['grade vectors: (b+u2)/2, (b-u2)/2 in c1..c5 symmetric form'] = '(b+u2)/2 = -2 c4 - 3 c5 ; (b-u2)/2 = -3 c4 - 2 c5'
assert v4c(W0) == -2 * cfive[3] - 3 * cfive[4]
# pre-images of the five under Phi_Z and Phi_tau
five['Phi_Z^-1 of the five (link coords)'] = [vs(PhiZ.inv() * v) for v in cfive]
five['their M-Gram'] = sp.Matrix(5, 5, lambda i, j: qM(PhiZ.inv() * cfive[i], PhiZ.inv() * cfive[j]))
five['Phi_tau^-1 of the five (link coords)'] = [vs(PhiT.inv() * v) for v in cfive]
five['their M-Gram (Phi_tau)'] = sp.Matrix(5, 5, lambda i, j: qM(PhiT.inv() * cfive[i], PhiT.inv() * cfive[j]))
Cc['still_five'] = five
log('  five weights: Gram ok', five['Gram_is_1_minus_J_over_5'], ' tick perm', permW, ' all null needs', nullsol, Gq0.tolist())
RES['C'] = Cc

# =====================================================================================================================
log('D: E12\'s own tick')
D = {}
cp12 = sp.Poly(W12.charpoly(x_).as_expr(), x_)
ten = sp.Poly(x_**10 - x_**8 - x_**5 - x_**2 + 1, x_)
D['charpoly'] = str(cp12.as_expr().factor()); D['ten_irreducible'] = ten.is_irreducible
D['eigenvalue_1'] = (W12 - sp.eye(12)).rank() < 12; D['eigenvalue_-1'] = (W12 + sp.eye(12)).rank() < 12
D['ten_at_1'] = int(ten.eval(1)); D['ten_at_-1'] = int(ten.eval(-1))
D['real_roots_of_ten'] = [str(sp.N(r_, 12)) for r_ in sp.real_roots(ten)]
D['roots_on_unit_circle_angles_over_2pi'] = sorted(round(float(sp.arg(r_) / (2 * sp.pi)), 6) for r_ in sp.Poly(ten, x_).nroots(n=20) if abs(abs(r_) - 1) < 1e-9)
Kb = (W12**2 + W12 + sp.eye(12)).nullspace()
Kb = [v * sp.ilcm(*[sp.Rational(t).q for t in v]) for v in Kb]
Km = sp.Matrix.hstack(*Kb)
D['K_basis'] = [vs(v) for v in Kb]; D['K_Gram'] = Km.T * G12 * Km
KE = Km[:8, :]; KM = Km[8:, :]
D['K_E8_part_rank'] = KE.rank(); D['K_M_part_rank'] = KM.rank()
D['K_E8_part_in_plane_of_thirds'] = P3 * KE == KE
D['K_E8_part_in_V4'] = PV4 * KE == KE
D['K_E8_part_projections_ranks_P1_P2_P3_P5'] = [(P_ * KE).rank() for P_ in (P1, P2, P3, P5)]
D['K_E8_Gram'] = KE.T * Cs * KE; D['K_M_Gram'] = KM.T * GM * KM
D['K_M_part'] = [vs(KM[:, j]) for j in range(2)]
perpM = (KM.T * GM).nullspace()
D['M_plane_perp'] = [vs(v) for v in perpM]; D['perp_Gram'] = sp.Matrix(2, 2, lambda i, j: qM(perpM[i], perpM[j]))
D['K_M_plane_contains'] = {'T=0 (pure space)': all(Tof(KM[:, j]) == 0 for j in range(2)),
                          'space parts': [vs(space(KM[:, j])) for j in range(2)], 'T': [str(Tof(KM[:, j])) for j in range(2)]}
D['M_invariant_under_W12'] = (W12[:8, 8:] == sp.zeros(8, 4)); D['E8_invariant_under_W12'] = (W12[8:, :8] == sp.zeros(4, 8))
# does K's E8 part turn as the tick's plane? W12 on K vs W on KE
D['W KE == (W12 Km)_E8'] = Ws * KE == (W12 * Km)[:8, :]
D['W^-1 KE == (W12 Km)_E8'] = Ws.inv() * KE == (W12 * Km)[:8, :]
ActK = Km.solve((W12 * Km)) if False else (Km.T * Km).inv() * Km.T * (W12 * Km)
D['W12_on_K'] = ActK
ActE = (KE.T * KE).inv() * KE.T * (Ws * KE) if KE.rank() == 2 else None
D['W_on_K_E8_part_(if a plane kept by W)'] = ActE
D['W keeps span of K_E8'] = sp.Matrix.hstack(KE, Ws * KE).rank() == KE.rank()
# intertwiners E12 -> V4:  Phi W12 = W Phi
ph48 = sp.symbols('f0:48'); Ph = sp.Matrix(4, 12, ph48)
A = sp.Matrix([[sp.diff(e, s) for s in ph48] for e in (Ph * W12 - WV * Ph)])
ns = A.nullspace()
D['dim_intertwiners_E12_to_V4'] = len(ns)
D['their_images_lie_in_plane_of_thirds'] = all(sp.Matrix(4, 12, list(v))[:2, :] == sp.zeros(2, 12) for v in ns)
D['max_rank_of_an_intertwiner'] = max(sp.Matrix(4, 12, list(sum(((k_ + 1) * v for k_, v in enumerate(ns)), sp.zeros(48, 1)))).rank(), 0) if ns else 0
# and M -> V4 with the M-block of W12 (M is kept as a quotient? check blocks)
WMM = W12[8:, 8:]
D['W12_block_M_to_M'] = WMM; D['block_charpoly'] = str(sp.Poly(WMM.charpoly(x_).as_expr(), x_).as_expr().factor())
D['block_is_isometry_of_M'] = is_isom(WMM)
Ph = sp.Matrix(4, 4, ph)
A = sp.Matrix([[sp.diff(e, s) for s in ph] for e in (Ph * WMM - WV * Ph)])
D['dim_intertwiners_(M block)_to_V4'] = len(A.nullspace())
log('  charpoly', D['charpoly'], ' ten irreducible', D['ten_irreducible'], ' K_E8 in plane of thirds', D['K_E8_part_in_plane_of_thirds'],
    ' K_M rank', D['K_M_part_rank'], ' intertwiners E12->V4', D['dim_intertwiners_E12_to_V4'])
# deformation: weaken one edge of E12's diagram
C12 = sp.Matrix(spacetime.cartan(12))
s = sp.symbols('s')
ORDER = (12, 11, 10, 9, 8, 7, 6, 1, 5, 3, 2, 4)
def cox(Cm):
    M_ = sp.eye(12)
    for i in reversed(ORDER):
        Rf = sp.eye(12)
        for j in range(12):
            Rf[i - 1, j] -= Cm[i - 1, j]
        M_ = Rf * M_
    return M_
assert sp.Poly(cox(C12).charpoly(x_).as_expr(), x_) == cp12
dfm = {}
for (i, j) in ((9, 10), (8, 9)):
    Cd = C12.copy(); Cd[i - 1, j - 1] = Cd[j - 1, i - 1] = -s
    pol = sp.Poly(sp.expand(cox(Cd).charpoly(x_).as_expr()), x_)
    fac = sp.factor(pol.as_expr())
    at0 = sp.factor(pol.as_expr().subs(s, 0))
    q3, r3 = sp.div(pol.as_expr(), x_**2 + x_ + 1, x_)
    rem = sp.simplify(r3)
    loci = {}
    for sv in (0, sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(3, 4), sp.Rational(9, 10), 1):
        rr = sp.Poly(pol.as_expr().subs(s, sv), x_).nroots(n=15, maxsteps=200)
        loci[str(sv)] = sorted([(round(float(abs(r_)), 5), round(float(sp.arg(r_) / (2 * sp.pi)), 5)) for r_ in rr if sp.im(r_) >= -1e-12])
    dfm['edge %d-%d' % (i, j)] = {'charpoly_in_s': str(fac), 'at_s=0': str(at0), 'x^2+x+1_divides_for_all_s': rem == 0, 'remainder': str(rem),
                                 'roots_(modulus, angle/2pi)_upper_half_by_s': loci}
    log('  cut edge', i, j, ': at s=0', at0, '; x^2+x+1 for all s:', rem == 0)
    log('     ', fac)
D['deformation'] = dfm
RES['D'] = D

# =====================================================================================================================
log('E: the hop carried to M')
E = {}
Rq_ = [col(R[i]) for i in range(240)]
THK = [Ws.inv()**(t + 1) * th for t in range(30)]              # W^(-t-1) theta, the hop direction of tick t
THKV = [v4c(v) for v in THK]
GT_ = np.array([[int(sip(Rq_[i], THK[t])) for t in range(30)] for i in range(240)])     # g_t = <W^(t+1) a, theta>
D4 = P1 + 15 * P2 + 10 * P3 + 6 * P5
assert all(sum((int(GT_[i, t]) * THK[t] for t in range(30)), sp.zeros(8, 1)) == D4 * Rq_[i] for i in range(0, 240, 7))
A3N = [sip(P3 * a, P3 * a) for a in Rq_]
types = collections.defaultdict(list)
for i in range(240):
    types[(abs(int(FDAY[i])), abs(int(SIGMA[i])), A3N[i])].append(i)

def carry(name, Phi, cs):
    out = {}
    Pi = Phi.inv()
    steps = [Pi * v for v in THKV]                               # the step in M of tick t, per unit bit (period 6)
    out['step_vectors_(link coords), ticks 0..5'] = [vs(v) for v in steps[:6]]
    out['step_q'] = [str(qM(v)) for v in steps[:6]]; out['step_T'] = [str(Tof(v)) for v in steps[:6]]
    out['step_space'] = [vs(space(v)) for v in steps[:6]]
    out['steps_are_links'] = [[k_ + 1 for k_ in range(4) if v == links[k_]] for v in steps[:6]]
    out['steps_null_for_E12s_form'] = all(qM(v) == 0 for v in steps[:6])
    out['period_of_step_vectors'] = min(p for p in (1, 2, 3, 6) if all(steps[t] == steps[(t + p) % 30] for t in range(30)))
    c1, c2, c3 = cs
    rows = []; cnt = collections.Counter(); cnt_tick = collections.Counter()
    lightS = None
    for key in sorted(types, key=lambda k_: (-k_[1], -k_[2], k_[0])):
        i = types[key][0]
        f, sg, a3 = key
        dayV = v4c(D4 * Rq_[i]); dM = Pi * dayV
        q = qM(dM)
        formula = c1 * sp.Rational(f * f, 30) + c2 * sp.Rational(225 * sg * sg, 2) + c3 * 100 * a3
        assert q == formula
        for j in types[key]:
            assert qM(Pi * v4c(D4 * Rq_[j])) == q
        sp2 = (space(dM).T * space(dM))[0, 0]
        kind = 'stays' if dM == sp.zeros(4, 1) else 'time-like' if q < 0 else 'null' if q == 0 else 'space-like'
        cnt[kind] += len(types[key])
        if key == (0, 2, 0): lightS = c2 * 450
        rows.append({'|f|': f, '|sigma|': sg, '|a3|^2': str(a3), 'roots': len(types[key]), 'T_per_day_(|.|)': str(abs(Tof(dM))),
                     'interval_per_day': str(q), 'kind': kind, 'space_sq_per_day_in_tau_frame': str(sp2),
                     'space_sq_in_Phis_own_frame = q + c1 f^2/30 removed': str(q - c1 * sp.Rational(f * f, 30))})
    for r_ in rows:
        own = sp.Rational(r_['space_sq_in_Phis_own_frame = q + c1 f^2/30 removed'])
        r_['speed_sq_over_light_sq_(ticks as time, own frame)'] = str(own / lightS)
        r_['faster_than_light'] = own > lightS
    out['classes'] = rows; out['counts_by_kind'] = dict(cnt)
    out['interval_formula'] = 'q(D4 a) = (%s) f^2/30 + (%s) 225 sigma^2/2 + (%s) 100 |a_3|^2' % (c1, c2, c3)
    out['roots_faster_than_light_(ticks as time)'] = sum(r_['roots'] for r_ in rows if r_['faster_than_light'])
    # per tick: light and a few
    iu = [i for i in range(240) if (R[i] == U2).all()][0]
    path = [sp.zeros(4, 1)]
    for t in range(30):
        path.append(path[-1] + int(GT_[iu, t]) * steps[t])
    out['light_bits_first_6'] = [int(t) for t in GT_[iu, :6]]
    out['light_path_first_7'] = [vs(v) for v in path[:7]]
    out['light_T_first_7'] = [str(Tof(v)) for v in path[:7]]
    out['light_space_first_7'] = [vs(space(v)) for v in path[:7]]
    out['light_per_day'] = vs(path[30]); out['light_per_day_space'] = vs(space(path[30])); out['light_per_day_T'] = str(Tof(path[30]))
    sp_l = space(path[30]); out['light_speed_sq_per_tick_sq_(cube side 1, tau frame)'] = str((sp_l.T * sp_l)[0, 0] / 900)
    out['light_interval_per_day'] = str(qM(path[30]))
    # per-tick interval of single hops: q(g_t step) = g_t^2 q(step)
    out['single_hop_interval'] = 'g_t^2 x %s' % out['step_q'][0]
    # are positions lattice points? denominators over all roots and ticks
    den = 1
    for i in range(0, 240):
        pos = sp.zeros(4, 1)
        for t in range(30):
            if GT_[i, t]:
                pos = pos + int(GT_[i, t]) * steps[t]
                den = sp.ilcm(den, *[sp.Rational(z).q for z in pos])
    out['common_denominator_of_all_positions_(link coords)'] = int(den)
    return out

E['Phi_tau'] = carry('Phi_tau', PhiT, [sp.Rational(t) for t in Cc['Phi_tau']['isometry_for_(c1,c2,c3)']])
E['Phi_Z'] = carry('Phi_Z', PhiZ, [sp.Rational(t) for t in Cc['Phi_Z']['isometry_for_(c1,c2,c3)']])
for nm in ('Phi_tau', 'Phi_Z'):
    log('  ', nm, E[nm]['counts_by_kind'], ' steps null:', E[nm]['steps_null_for_E12s_form'], ' steps are links:', E[nm]['steps_are_links'],
        ' light/day', E[nm]['light_per_day'], ' faster than light:', E[nm]['roots_faster_than_light_(ticks as time)'])
    for r_ in E[nm]['classes']: log('     ', r_)
# choice-free statements
E['for_any_q_with_c1<0<c2,c3'] = {'time-like always': 'the 10 roots with sigma = 0 = a_3, f = +-6 (the five places and their opposites)',
                                  'stay': 'the 20 movers within the five (no V4 part)',
                                  'space-like always': 'f = 0: light (2), the 6 movers within the three',
                                  'the rest': 'sign depends on c1 : c2 : c3',
                                  'count_f=0_nonzero': sum(len(v) for k_, v in types.items() if k_[0] == 0 and (k_[1] or k_[2]))}
E['run2139_per_60_ticks'] = 'interval 225 sigma^2 - 3 f^2 ; here (Phi_tau) per 60 ticks: 4 x per day'
RES['E'] = E

# =====================================================================================================================
log('part 2: additions after the first look')
X = {}
# family b inside the cube's group with time reversed; the cube's S6 is minus it
famb = [g for g in G96 if cp(g) == TARGET]
X['family_b_in_the_96'] = {'count': len(famb), 'all_reverse_tau': all(g * TAU == -TAU for g in famb),
                           'all_are_minus_an_S6': all((-g) in S6 for g in famb),
                           'images_of_links_example': [vs(famb[0] * l) for l in links],
                           'rule': 'n_i -> n_sigma(i) - tau/2 (sigma a 3-cycle): space parts permuted, T reversed'}
# g_5: three links turned, the fourth reflected
g5 = sp.Matrix([[0, 0, 1, 1], [1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 0, -1]])
assert is_isom(g5) and cp(g5) == TARGET
v15, v25, pl5 = eig_parts(g5)
refl = lambda v: sp.eye(4) - 2 * v * (GM * v).T / qM(v)
v6 = sp.Matrix([1, 1, 1, -2])
X['g_5'] = {'g': g5, 'images_of_links': [vs(g5 * l) for l in links], 'fixed': vs(v15), 'reversed': vs(v25), 'q': [str(qM(v15)), str(qM(v25))],
            'plane': [vs(p) for p in pl5], 'is_(3-cycle of links 1,2,3) x (reflection in n1+n2+n3-2n4)': g5 == perm_matrix((1, 2, 0, 3)) * refl(v6),
            'reflection_integer': all(t.is_integer for t in refl(v6)), 'in_the_box_search': g5 in found,
            'fixed_T_and_space': [str(Tof(v15)), vs(space(v15))], 'reversed_T_and_space': [str(Tof(v25)), vs(space(v25))],
            'speed_of_fixed_frame_over_light': '1/3 (space |s_4|, T = 3)',
            'tetrahedron_images_space': [vs(space(g5 * l)) for l in links]}
Phi5 = sp.Matrix.hstack(cfive[0], cfive[1], cfive[2], -cfive[3])
if Phi5 * g5 != WV * Phi5:
    g5 = g5.inv(); assert Phi5 * g5 == WV * Phi5
    X['g_5']['note'] = 'the inverse turn is the one Phi_5 intertwines; images: ' + str([vs(g5 * l) for l in links])
d5 = describe('Phi_5', g5, Phi5)
d5['image_is_all_of_P_V4(Lambda)'] = str(index_in(Phi5, LATS['P_V4(Lambda) = dual of the still A4']))
d5['5 x image in still A4'] = inside(5 * Phi5, LATS['still A4 = Lambda cap V4'])
d5['links -> c1, c2, c3, -c4 ; g(n4) -> -c5'] = (Phi5 * g5 * links[3] == -cfive[4])
d5['pulled_back_theta_part'] = vs(Phi5.inv() * thV); d5['its_q'] = str(qM(Phi5.inv() * thV))
d5['theta part = -(c_j + c_5)'] = [j + 1 for j in range(3) if thV == -(cfive[j] + cfive[4])]
d5['added places set0 = c_5 - c_k, set1 = c_4 - c_k'] = [sorted(vs(v4c(v)) for v in places3[0]) == sorted(vs(cfive[4] - cfive[k_]) for k_ in range(3)),
                                                         sorted(vs(v4c(v)) for v in places3[1]) == sorted(vs(cfive[3] - cfive[k_]) for k_ in range(3))]
d5['pulled_back_theta_ring'] = [vs(Phi5.inv() * v) for v in ringV]
d5['pulled_back_b, u2'] = [vs(Phi5.inv() * sp.Matrix([1, 0, 0, 0])), vs(Phi5.inv() * sp.Matrix([0, 1, 0, 0]))]
d5['pulled_back_added_places_set0'] = [vs(Phi5.inv() * v4c(v)) for v in places3[0]]
d5['pulled_back_added_places_set1'] = [vs(Phi5.inv() * v4c(v)) for v in places3[1]]
d5['q_of_added_places'] = [str(qM(Phi5.inv() * v4c(v))) for v in places3[0]]
d5['pulled_back_five_places_(V4 part = -b/5)'] = vs(Phi5.inv() * v4c(places5[0]))
d5['pulled_back_grade_vectors'] = [vs(Phi5.inv() * v4c(W0)), vs(Phi5.inv() * v4c(W1))]
X['Phi_5'] = d5
log('  g_5', X['g_5']['images_of_links'], ' Phi_5 isometry for', d5['isometry_for_(c1,c2,c3)'], ' into', d5['into'], ' index in P_V4(Lambda):', d5['image_is_all_of_P_V4(Lambda)'])
log('  Phi_5^-1 theta part', d5['pulled_back_theta_part'], 'q', d5['its_q'], ' places', d5['pulled_back_added_places_set0'], d5['q_of_added_places'])
E['Phi_5'] = carry('Phi_5', Phi5, [sp.Rational(t) for t in d5['isometry_for_(c1,c2,c3)']])
log('  Phi_5 carry:', E['Phi_5']['counts_by_kind'], 'steps', E['Phi_5']['step_vectors_(link coords), ticks 0..5'], 'q', E['Phi_5']['step_q'],
    'den', E['Phi_5']['common_denominator_of_all_positions_(link coords)'], 'faster', E['Phi_5']['roots_faster_than_light_(ticks as time)'])
for r_ in E['Phi_5']['classes']: log('     ', {k_: v for k_, v in r_.items() if 'tau_frame' not in k_})
log('  light under Phi_5 per day', E['Phi_5']['light_per_day'], E['Phi_5']['light_path_first_7'])
# Phi_tau against run 2154's Phi on delta'
im = PhiT * DELP
X['Phi_tau(delta_prime)'] = {'value_(b,u2,r1,r2)': vs(im), 'b_and_u2_parts_equal_run2154s_(0,-2)': (im[0], im[1]) == (0, -2),
                             'plane_part_norm': str((sp.Matrix([0, 0, im[2], im[3]]).T * GV * sp.Matrix([0, 0, im[2], im[3]]))[0, 0])}
# does Phi_tau carry the plate's 60-tick hop to twice D4's day on the b and u2 parts
okp = True
for i in range(240):
    plate = sp.Rational(int(FDAY[i]), 2) * TAU - sp.Rational(15 * int(SIGMA[i]), 2) * DELP
    d4 = 2 * v4c(D4 * Rq_[i]); pi_ = PhiT * plate
    okp &= (pi_[0] == d4[0] and pi_[1] == d4[1])
X['Phi_tau(plate hop per 60 ticks) = 2 D4 on the b and u2 parts, all 240'] = bool(okp)
X['Phi_tau smallest into dual of Zb+A1+A2'] = 'generators of the family: Phi(tau) = 2b/15, u2 part of Phi(n1) = 3u2/2: Phi_tau is the generator (up to signs and sixth turns)'
# K against the plane of thirds
wts = [sp.Matrix([0, 0, sp.Rational(2, 3), sp.Rational(1, 3)])]
KEc = [v4c(KE[:, j]) for j in range(2)]
X['K'] = {'E8_parts_(b,u2,r1,r2)': [vs(v) for v in KEc], 'E8_parts_are_3_x_weights_(norm 6)': [str((v.T * GV * v)[0, 0]) for v in KEc],
          'E8_parts_in_A2_root_lattice': all(t.is_integer for v in KEc for t in v),
          'M_parts': D['K_M_part'], 'M_parts_norm': [str(qM(KM[:, j])) for j in range(2)],
          'M_plane_is_orthogonal_to_links': [k_ + 1 for k_ in range(4) if all(qM(KM[:, j], links[k_]) == 0 for j in range(2))],
          'ratio_of_norms_E8_part_over_M_part': '3', 'c3_if_read_as_a_Phi_on_the_plane': '1/3'}
# the deformation, compactly
for ed, v in D['deformation'].items():
    for sv, l in v['roots_(modulus, angle/2pi)_upper_half_by_s'].items():
        log('   ', ed, 's =', sv, l)
RES['X'] = X
for k_, v in RES.items():
    save(k_, v)
log('done')
