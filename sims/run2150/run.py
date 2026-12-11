"""run2150: which sets of chronons hold together under E12's own tick (the full hop of run 2142 arm A / run 2147).
Exact integers / rationals (sympy, Python ints); mpmath 50 digits only for the sizes of c_+; floats only for display and
for the box searches (records re-evaluated at 50 digits)."""
from common import *
import sympy, itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from mpmath import mp, mpf
mp.dps = 50
RES = {}
def dump():
    json.dump(J(RES), open(os.path.join(HERE, 'results.json'), 'w'), indent=1)

# ================================================================ setup
x_ = sympy.symbols('x')
Ws = sympy.Matrix(W12.tolist()); Gs = sympy.Matrix(G.tolist())
cp = sympy.factor(Ws.charpoly(x_).as_expr())
SAL = x_**10 - x_**8 - x_**5 - x_**2 + 1
PH3 = x_**2 + x_ + 1
assert sympy.expand(cp - SAL * PH3) == 0 and sympy.Poly(SAL, x_).is_irreducible
assert (W12.T @ G @ W12 == G).all()
N3 = O((Ws * Ws + Ws + sympy.eye(12)).tolist())
W8 = O(WT)
W10 = np.linalg.matrix_power(W8, 10); W20 = W10 @ W10
cp8 = sympy.factor(sympy.Matrix(WT.tolist()).charpoly(x_).as_expr())
RES['setup'] = dict(charpoly_W12=str(cp), charpoly_W_on_E8=str(cp8), isometry=True)
progress('setup', f"charpoly W12 = {cp}; charpoly of W on E8 = {cp8}")

# ================================================================ task 1: K
B = O([[0, 0, 1, 0, -1, 0, 0, -1, 0, -1, 1, 0], [3, 3, 5, 6, 4, 3, 3, 1, 1, -1, 0, 1]])   # run 2147's basis
assert all((N3 @ b == 0).all() for b in B)
ker = (Ws * Ws + Ws + sympy.eye(12)).nullspace()
assert len(ker) == 2
minors = [int(B[0][i] * B[1][k] - B[0][k] * B[1][i]) for i in range(12) for k in range(i + 1, 12)]
saturated = math.gcd(*minors) == 1
BE, BL = B[:, :8], B[:, 8:]
gramK = (B @ G @ B.T).tolist(); gramE = (BE @ O(C8) @ BE.T).tolist(); gramL = (BL @ GM @ BL.T).tolist()
# W on E8: the plane V_3 and its six roots
V3N = W8 @ W8 + W8 + np.eye(8, dtype=object)
six = [i for i in range(240) if (V3N @ O(R[i]) == 0).all()]
moved = [i for i in range(240) if (W10 @ O(R[i]) != O(R[i])).any()]
img10 = [INDEX[tuple(int(v) for v in W10 @ O(R[i]))] for i in range(240)]
prod10 = Counter(int(PR[i, img10[i]]) for i in moved)
diff_in_V3 = all((V3N @ (O(R[i]) - O(R[img10[i]])) == 0).all() for i in moved)
diff_is_six = sum(1 for i in moved if tuple(int(v) for v in R[i] - R[img10[i]]) in INDEX and INDEX[tuple(int(v) for v in R[i] - R[img10[i]])] in six)
# the A2 of the six, and (1 - W^10) A2
A2basis = None
for i in six:
    for k in six:
        if PR[i, k] == -1:
            A2basis = O([R[i], R[k]]); break
    if A2basis is not None: break
def coords(vecs, basis):
    """rational coordinates of each row of vecs in the row basis (rank 2); None if not in the span"""
    Bm = sympy.Matrix(basis.tolist()).T
    out = []
    for v in vecs:
        sol = (Bm.T * Bm).inv() * Bm.T * sympy.Matrix([int(c) for c in v])
        out.append(None if (Bm * sol - sympy.Matrix([int(c) for c in v])) != sympy.zeros(len(v), 1) else [sympy.Rational(c) for c in sol])
    return out
cK = coords(BE, A2basis)
KE_in_V3 = all(c is not None for c in cK)
KE_index_in_A2 = abs(sympy.Matrix(cK).det()) if KE_in_V3 else None
D = O([O(R[i]) - O(R[img10[i]]) for i in six])                       # g - W^10 g
cD = coords(D, BE)
D_in_KE = all(c is not None and all(q.q == 1 for q in c) for c in cD)
D_span_index = None
if D_in_KE:
    ints = [[int(q) for q in c] for c in cD]
    D_span_index = math.gcd(*[abs(a[0] * b[1] - a[1] * b[0]) for a in ints for b in ints if a != b])
# does the E8 projection intertwine W_12 on K with W on E8?
intertw = all(((W12 @ b)[:8] == W8 @ b[:8]).all() for b in B)
intertw10 = all(((W12 @ b)[:8] == W10 @ b[:8]).all() for b in B)
intertw20 = all(((W12 @ b)[:8] == W20 @ b[:8]).all() for b in B)
# six shortest vectors of K
short = []
for u in range(-3, 4):
    for v in range(-3, 4):
        k = u * B[0] + v * B[1]
        if n12(k) == 8:
            short.append(dict(uv=[u, v], E8_part=[int(c) for c in k[:8]], E8_norm=n8(k[:8]), link_part=[int(c) for c in k[8:]], q=qM(k[8:]), T=Tx(k[8:]),
                              space_xyz_times_2=space2(k[8:]), plate_offset=plate(k[8:]),
                              E8_part_as_difference_of_two_of_the_six=[(list(map(int, R[i])), list(map(int, R[j]))) for i in six for j in six if (O(R[i]) - O(R[j]) == k[:8]).all()]))
# exact: the integer states with c_+ = 0.  v(lam) = sum_m lam^m w_m, w_m = sum_j c_(j+1+m) W^j u  (the cofactor of x - lam in SAL)
co = [int(c) for c in reversed(sympy.Poly(SAL, x_).all_coeffs())]   # c_0..c_10
u0 = O([0] * 8 + [1, 0, 0, 0])
Wpow_u = [u0]
for j in range(9): Wpow_u.append(W12 @ Wpow_u[-1])
wm = [sum((co[j + 1 + m] * Wpow_u[j] for j in range(0, 10 - m)), O([0] * 12)) for m in range(10)]
WM = sympy.Matrix([[int(c) for c in w] for w in wm])                 # 10 x 12
rank_wm = WM.rank()
# check: (W - lam) v(lam) = 0 as a polynomial identity mod SAL  <=> for every Salem root; verified numerically below
# integer s with <s, w_m> = 0 for all m:
perp = (WM * Gs).nullspace()
perpM = sympy.Matrix.hstack(*perp).T
same_as_K = (perpM.rank() == 2 and sympy.Matrix.vstack(perpM, sympy.Matrix(B.tolist())).rank() == 2)
RES['task1_K'] = dict(
    basis_a_x=[[int(c) for c in b] for b in B], saturated_primitive=bool(saturated),
    gram=gramK, gram_E8_part=gramE, gram_link_part=gramL,
    E8_parts_lie_in_V3=bool(KE_in_V3), index_of_E8_parts_in_the_A2_of_the_six=str(KE_index_in_A2),
    g_minus_W10_g_lie_in_K_E8=bool(D_in_KE), index_of_span_of_g_minus_W10_g_in_K_E8=D_span_index,
    link_parts=[dict(x=[int(c) for c in b[8:]], T=Tx(b[8:]), space_xyz_times_2=space2(b[8:]), q=qM(b[8:]), plate=plate(b[8:])) for b in B],
    link_part_lattice_det=int(sympy.Matrix(gramL).det()),
    six_shortest=short,
    W12_on_K_projects_to_W_on_E8=bool(intertw), to_W10=bool(intertw10), to_W20=bool(intertw20),
    W10_moves=len(moved), W10_fixes=240 - len(moved), products_a_W10a=dict(prod10), differences_in_V3=bool(diff_in_V3),
    moved_roots_whose_difference_is_one_of_the_six=diff_is_six, the_six=[list(map(int, R[i])) for i in six],
    rank_of_rational_span_of_v_minus_coefficients=rank_wm, integer_states_with_c_plus_zero_equal_K=bool(same_as_K),
    real_nongrowing_subspace_dim=11, real_bounded_subspace_dim=10,
    note="c_+(s) is proportional to <s, v(1/rho)>, v(lam) = sum_m lam^m w_m with w_m integer vectors; 1, lam, .., lam^9 are independent over Q (SAL irreducible), so an integer s has c_+ = 0 iff <s, w_m> = 0 for all m; c_- the same with lam = rho: the same ten conditions")
progress('task 1', f"K Gram {gramK} = E8 {gramE} + links {gramL}; E8 parts in V_3: {KE_in_V3}, index in A2 of the six: {KE_index_in_A2}; g - W^10 g in K_E8: {D_in_KE}, their span has index {D_span_index} in K_E8; "
         f"integer c_+ = 0 states = K: {same_as_K} (rank of conditions {rank_wm}); W12|K projects to W: {intertw}, W^10: {intertw10}, W^20: {intertw20}; W^10 moves {len(moved)}, products {dict(prod10)}")
dump()

# ---------------------------------------------------------------- c_+ at 50 digits
rho = mp.findroot(lambda z: z**10 - z**8 - z**5 - z**2 + 1, mpf('1.2612'))
def vlam(lam):
    return [sum(mpf(int(wm[m][i])) * lam**m for m in range(10)) for i in range(12)]
vp = vlam(rho); vm = vlam(1 / rho)
sc = vp[8]; vp = [c / sc for c in vp]
def form(a, b):
    return sum(a[i] * int(G[i][k]) * b[k] for i in range(12) for k in range(12) if G[i][k] != 0)
res_p = max(abs(sum(int(W12[i][k]) * vp[k] for k in range(12)) - rho * vp[i]) for i in range(12))
res_m = max(abs(sum(int(W12[i][k]) * vm[k] for k in range(12)) - vm[i] / rho) for i in range(12))
Nn = form(vp, vm)
cplus_co = [sum(int(G[i][k]) * vm[k] for k in range(12)) / Nn for i in range(12)]      # c_+(s) = sum cplus_co[i] s_i
cminus_co = [sum(int(G[i][k]) * vp[k] for k in range(12)) / form(vm, vp) for i in range(12)]
def cplus(s):
    return sum(cplus_co[i] * int(s[i]) for i in range(12))
FE = np.array([float(c) for c in cplus_co[:8]]); FL = np.array([float(c) for c in cplus_co[8:]])
vpT = float(sum(vp[8:])); vp_links = [float(c) for c in vp[8:]]
RES['cplus'] = dict(rho=str(rho)[:24], residuals=[float(res_p), float(res_m)], v_plus_link_part=vp_links, v_plus_T=vpT,
                    c_plus_on_links=[float(c) for c in cplus_co[8:]], c_plus_of_K_basis=[float(cplus(b)) for b in B],
                    c_plus_of_the_six=[float(cplus(list(R[i]) + [0] * 4)) for i in six])
progress('c_+', f"rho = {str(rho)[:14]}; residuals {float(res_p):.1e}, {float(res_m):.1e}; c_+ on links {np.round(FL, 5).tolist()}; on K basis {[float(cplus(b)) for b in B]}; on the six {np.round([float(cplus(list(R[i]) + [0] * 4)) for i in six], 5).tolist()}")

# ================================================================ labels of roots
def lab(i):
    r = e8.ROOTS[i]
    ol = labels.old_label(r); tl = labels.tick_frame_label(r)
    return dict(root=list(r), counts=list(tick.counts(r)), day_sum=int(tick.day_sum(r)), sigma_a_u2=int(O(R[i]) @ O(C8) @ O(U2)),
                old=dict(kind=ol.kind, generation=str(ol.generation), colour=str(ol.colour), T3=str(ol.T3), Y=str(ol.Y), charge=str(ol.charge)),
                tick_frame=dict(kind=tl.kind, generation=str(tl.generation), colour=str(tl.colour), T3=str(tl.T3), Y=str(tl.Y), charge=str(tl.charge)))

# ================================================================ task 2 (P): chronons on the plate = an E8 root at any pixel
def in_K_E8(d):
    c = coords([d], BE)[0]
    if c is None or any(q.q != 1 for q in c): return None
    return [int(q) for q in c]
pairs = []
for i in range(240):
    for k in range(240):
        if i == k: continue
        d = O(R[k]) - O(R[i])
        if n8(d) not in (6,): continue           # K_E8 = 3 x A2 has norms 6(u^2+uv+v^2): only 6 is <= 8
        uv = in_K_E8(d)
        if uv is None: continue
        kk = uv[0] * B[0] + uv[1] * B[1]
        pairs.append((i, k, [int(c) for c in kk[8:]]))
# completeness check without the norm filter
allpairs = sum(1 for i in range(240) for k in range(240) if i != k and in_K_E8(O(R[k]) - O(R[i])) is not None) if True else None
adj = defaultdict(dict)
for (i, k, off) in pairs: adj[i][k] = off
verts = sorted(adj)
cliques = []
for n in range(3, 7):
    for c in itertools.combinations(verts, n):
        if all(c[b] in adj[c[a]] for a in range(n) for b in range(a + 1, n)):
            cliques.append(c)
maxcl = max((len(c) for c in cliques), default=2)
def follow(states, nt=240):
    """exact paths of a list of 12-vectors; returns per-tick arrays"""
    S = [O(s) for s in states]
    return [[MT[t] @ s for s in S] for t in range(nt + 1)]
def set_report(states, name, nt=240):
    path = follow(states, nt)
    n = len(states)
    d0 = [[states_j - states_i for states_j in map(O, states)] for states_i in map(O, states)]
    # internal periods
    def period(mats):
        for p in range(1, 121):
            if all((mats[p] @ d0[a][b] == d0[a][b]).all() for a in range(n) for b in range(n)): return p
        return None
    per_turn = period(MT); per_fix = period(WP)
    inK = all((N3 @ d0[a][b] == 0).all() for a in range(n) for b in range(n))
    cps = [float(cplus(s)) for s in states]
    e8norm = [[n8(path[t][m][:8]) for m in range(n)] for t in range(nt + 1)]
    last_root = [max([t for t in range(nt + 1) if e8norm[t][m] == 2], default=None) for m in range(n)]
    first_nonroot = [next((t for t in range(nt + 1) if e8norm[t][m] != 2), None) for m in range(n)]
    ticks_root = [[t for t in range(nt + 1) if e8norm[t][m] == 2][:40] for m in range(n)]
    # max extent of the set, exact, over all ticks
    ext_links = max(max(abs(int(c)) for a in range(n) for b in range(n) for c in (path[t][a][8:] - path[t][b][8:])) for t in range(nt + 1))
    ext_plate = {LAYNAMES[L]: max(max(abs(int(c)) for a in range(n) for b in range(n) for c in ((path[t][a][8:] - path[t][b][8:]) @ O(LAYOUTS[L]))) for t in range(nt + 1)) for L in range(3)}
    # centre: 3 x the centre's link coordinates (kept integer by multiplying by n)
    cen = [sum((path[t][m][8:] for m in range(n)), O([0, 0, 0, 0])) for t in range(nt + 1)]
    cenT = [Tx(c) / n for c in cen]
    sumE8 = [[int(c) for c in sum((path[t][m][:8] for m in range(n)), O([0] * 8))] for t in range(nt + 1)]
    frames = {}
    for t in list(range(0, 61)):
        frames[str(t)] = dict(links=[[int(c) for c in path[t][m][8:]] for m in range(n)],
                              rel_to_first=[[int(c) for c in path[t][m][8:] - path[t][0][8:]] for m in range(n)],
                              plate={LAYNAMES[L]: [[int(c) for c in path[t][m][8:] @ O(LAYOUTS[L])] for m in range(n)] for L in range(3)},
                              plate_rel={LAYNAMES[L]: [[int(c) for c in (path[t][m][8:] - path[t][0][8:]) @ O(LAYOUTS[L])] for m in range(n)] for L in range(3)},
                              T=[Tx(path[t][m][8:]) for m in range(n)], E8_norms=e8norm[t])
    plate_period = {LAYNAMES[L]: next((p for p in range(1, 61) if all(frames[str(t)]['plate_rel'][LAYNAMES[L]] == frames[str(t + p)]['plate_rel'][LAYNAMES[L]] for t in range(0, 61 - p))), None) for L in range(3)}
    late = [abs(Tx(path[t + 1][0][8:])) / max(1, abs(Tx(path[t][0][8:]))) for t in (200, 220, 238)]
    return dict(name=name, size=n, states=[[int(c) for c in s] for s in states], E12_norms=[n12(s) for s in states], all_differences_in_K=bool(inK),
                internal_period_fixed_frame=per_fix, internal_period_turning_frame=per_turn, c_plus_of_members=cps, c_plus_all_equal=bool(max(cps) - min(cps) < 1e-40 or all(abs(c - cps[0]) < 1e-30 for c in cps)),
                E8_part_first_tick_not_a_root=first_nonroot, E8_part_last_tick_a_root=last_root, E8_part_root_at_ticks=ticks_root,
                largest_link_coordinate_difference_between_members_over_240_ticks=ext_links, largest_plate_coordinate_difference_over_240_ticks=ext_plate,
                relative_plate_picture_period=plate_period,
                centre_T_at_ticks={str(t): cenT[t] for t in (0, 1, 2, 3, 4, 8, 12, 16, 24, 30, 60, 120, 240)}, late_growth_ratio_of_member_T=late,
                sum_of_E8_parts_at_ticks={str(t): sumE8[t] for t in (0, 1, 2, 3, 4, 12, 30)}, sum_of_E8_parts_norm={str(t): n8(sumE8[t]) for t in (0, 1, 2, 3, 4, 8, 12, 30, 60)},
                frames_0_to_60=frames)
P_sets = []
for c in [c for c in cliques if len(c) == maxcl]:
    offs = [[0, 0, 0, 0]] + [adj[c[0]][c[m]] for m in range(1, len(c))]
    tri_sides = [dict(members=[a, b], pixel_offset=adj[c[a]][c[b]], q=qM(adj[c[a]][c[b]]), T=Tx(adj[c[a]][c[b]]), space_xyz_times_2=space2(adj[c[a]][c[b]]), plate=plate(adj[c[a]][c[b]])) for a in range(len(c)) for b in range(len(c)) if a != b]
    consistent = all([x + y for x, y in zip(adj[c[0]][c[a]], adj[c[a]][c[b]])] == adj[c[0]][c[b]] for a in range(1, len(c)) for b in range(1, len(c)) if a != b)
    sroot = [int(v) for v in sum((O(R[i]) for i in c), O([0] * 8))]
    ent = dict(roots=[lab(i) for i in c], pixel_offsets_from_first=offs, offsets_consistent=bool(consistent), sides=tri_sides, sum_of_roots=sroot,
               total_day_sum=sum(int(tick.day_sum(e8.ROOTS[i])) for i in c), total_sigma=sum(int(O(R[i]) @ O(C8) @ O(U2)) for i in c),
               mutual_products=[int(PR[c[a], c[b]]) for a in range(len(c)) for b in range(a + 1, len(c))],
               is_W10_orbit=bool(set(c) == {c[0], img10[c[0]], img10[img10[c[0]]]}),
               pixel_triangle_gram_M=[[int(O(o1) @ GM @ O(o2)) for o2 in offs[1:]] for o1 in offs[1:]])
    # follow at base pixel 0 and at three other bases
    ent['followed'] = {}
    for bname, base in (('base 0', [0, 0, 0, 0]), ('base n1', [1, 0, 0, 0]), ('base (1,1,1,1)', [1, 1, 1, 1]), ('base x-axis (1,1,-1,-1)', [1, 1, -1, -1])):
        states = [list(map(int, R[c[m]])) + [base[j] + offs[m][j] for j in range(4)] for m in range(len(c))]
        ent['followed'][bname] = set_report(states, bname)
    P_sets.append(ent)
# norm-2 placements of a triangle: all three pixels null (q = 0)
norm2_bases = []
if P_sets:
    offs = P_sets[0]['pixel_offsets_from_first']
    for xb in itertools.product(range(-6, 7), repeat=4):
        if all(qM([xb[j] + o[j] for j in range(4)]) == 0 for o in offs): norm2_bases.append(list(xb))
RES['task2_plate_chronons'] = dict(
    definition="a chronon on the plate: (a, x), a one of E8's 240 roots, x any pixel in Z^4 (E12 norm 2 + q(x))",
    ordered_pairs=len(pairs), ordered_pairs_without_norm_filter=allpairs, unordered_pairs=len(pairs) // 2,
    pairs=[dict(root_A=list(map(int, R[i])), root_B=list(map(int, R[k])), product=int(PR[i, k]), offset_B_minus_A=off, q=qM(off), T=Tx(off), space_xyz_times_2=space2(off), plate=plate(off),
                both_among_the_six=bool(i in six and k in six)) for (i, k, off) in pairs],
    roots_that_occur=len(verts), all_are_the_six=bool(set(verts) == set(six)),
    cliques_by_size=dict(Counter(len(c) for c in cliques)), largest=maxcl, sets_of_largest_size=P_sets,
    bases_in_box_6_where_all_three_states_have_E12_norm_2=len(norm2_bases), examples_of_such_bases=norm2_bases[:12])
progress('task 2 (plate)', f"ordered pairs {len(pairs)} (no norm filter: {allpairs}); roots occurring {len(verts)}, all the six: {set(verts) == set(six)}; cliques {dict(Counter(len(c) for c in cliques))}; "
         f"largest {maxcl}; triangle sum {[e['sum_of_roots'] for e in P_sets]}; period fixed/turning {[(e['followed']['base 0']['internal_period_fixed_frame'], e['followed']['base 0']['internal_period_turning_frame']) for e in P_sets]}; "
         f"first tick not a root (base 0) {[e['followed']['base 0']['E8_part_first_tick_not_a_root'] for e in P_sets]}; norm-2 bases in box 6: {len(norm2_bases)}")
dump()

# ================================================================ task 2 (R): norm-2 vectors of the E12 lattice, E8 part any
# s and s + k both of norm 2  <=>  2<s,k> + <k,k> = 0.  With m = (<s,b1>, <s,b2>) and k = u b1 + v b2:  u m1 + v m2 = -4(u^2 + uv + v^2).
def clique_ks(m1, m2):
    # |k + p|^2 = |p|^2, |p|^2 = m^T Gram^-1 m = (m1^2 - m1 m2 + m2^2)/6;  8(u^2+uv+v^2) <= 4|p|^2
    bound = (m1 * m1 - m1 * m2 + m2 * m2) / 12.0
    L = int(math.isqrt(int(4 * bound / 3) + 1)) + 2
    out = []
    for u in range(-L, L + 1):
        for v in range(-L, L + 1):
            if u * m1 + v * m2 == -4 * (u * u + u * v + v * v): out.append((u, v))
    return out
Ntab = {}
MR = 120
for m1 in range(-MR, MR + 1):
    for m2 in range(-MR, MR + 1):
        Ntab[(m1, m2)] = len(clique_ks(m1, m2))
Nhist = Counter(Ntab.values())
# E8 vectors of norm <= NMAX (Fincke-Pohst in simple-root coordinates)
NMAX = 10
Lc = np.linalg.cholesky(C8.astype(float)).T          # C8 = Lc^T Lc, upper triangular
def fp(bound):
    out = []
    n = 8
    x = [0] * n
    def rec(i, rem):
        if i < 0:
            out.append(tuple(x)); return
        s = sum(Lc[i][j] * x[j] for j in range(i + 1, n))
        r = math.sqrt(max(rem, 0.0)) + 1e-9
        lo = math.ceil((-r - s) / Lc[i][i]); hi = math.floor((r - s) / Lc[i][i])
        for xi in range(lo, hi + 1):
            x[i] = xi
            t = Lc[i][i] * xi + s
            rec(i - 1, rem - t * t)
        x[i] = 0
    rec(n - 1, bound + 1e-6)
    return out
t_fp = time.time()
E8V = np.array(fp(NMAX), dtype=np.int64)
E8N = np.einsum('ij,jk,ik->i', E8V, C8, E8V)
shell_counts = {int(k): int(v) for k, v in sorted(Counter(E8N.tolist()).items())}
e1 = (BE[0] @ O(C8)).astype(np.int64); e2 = (BE[1] @ O(C8)).astype(np.int64)
EP = np.stack([E8V @ e1, E8V @ e2], axis=1)
l1 = (BL[0] @ GM).astype(np.int64); l2 = (BL[1] @ GM).astype(np.int64)
progress('task 2 (R) E8 shells', f"E8 vectors by norm up to {NMAX}: {shell_counts} ({time.time() - t_fp:.1f} s)")
def R_enumeration(box):
    rng = np.arange(-box, box + 1)
    X = np.array(list(itertools.product(rng, repeat=4)), dtype=np.int64)
    QX = (X * X).sum(1) - X.sum(1) ** 2
    XP = np.stack([X @ l1, X @ l2], axis=1)
    sizes = Counter(); n_states = 0; best = []; skipped = Counter()
    members_with_root_E8 = Counter()
    for nrm in range(0, NMAX + 1, 2):
        ea = np.unique(EP[E8N == nrm], axis=0)
        ea_counts = Counter(map(tuple, EP[E8N == nrm].tolist()))
        sel = QX == 2 - nrm
        xp_counts = Counter(map(tuple, XP[sel].tolist()))
        for (a1, a2), ca in ea_counts.items():
            for (p1, p2), cx in xp_counts.items():
                m = (a1 + p1, a2 + p2)
                N = Ntab.get(m)
                if N is None: N = len(clique_ks(*m))
                sizes[N] += ca * cx; n_states += ca * cx
                if N >= 4: best.append((N, nrm, m))
    for q, c in Counter(QX.tolist()).items():
        if 2 - q > NMAX: skipped[2 - q] += c
    return dict(box=box, states_enumerated=n_states, states_by_size_of_the_set_they_belong_to={str(k): v for k, v in sorted(sizes.items())},
                pixels_not_covered_because_E8_norm_above_NMAX=int(sum(skipped.values())), pixels_total=len(X)), best, X, QX
Rres = {}
big_examples = []
for box in (3, 8):
    r, best, X, QX = R_enumeration(box)
    Rres[f'box_{box}'] = r
    progress(f'task 2 (R) box {box}', f"norm-2 states with E8 norm <= {NMAX}: {r['states_enumerated']}; by the size of the set they are in: {r['states_by_size_of_the_set_they_belong_to']}; pixels not covered: {r['pixels_not_covered_because_E8_norm_above_NMAX']} of {r['pixels_total']}")
    if box == 3: best3 = best
    best8 = best
# explicit sets: for box 3 (and box 8 for the largest) build members
def explicit_set(nrm, m, box):
    rng = np.arange(-box, box + 1)
    X = np.array(list(itertools.product(rng, repeat=4)), dtype=np.int64)
    QX = (X * X).sum(1) - X.sum(1) ** 2
    Xs = X[QX == 2 - nrm]; XPs = np.stack([Xs @ l1, Xs @ l2], axis=1)
    Es = E8V[E8N == nrm]; EPs = EP[E8N == nrm]
    for ia in range(len(Es)):
        need = (m[0] - EPs[ia][0], m[1] - EPs[ia][1])
        hit = np.where((XPs[:, 0] == need[0]) & (XPs[:, 1] == need[1]))[0]
        if len(hit):
            s = O(list(map(int, Es[ia])) + list(map(int, Xs[hit[0]])))
            mem = [s + u * B[0] + v * B[1] for (u, v) in clique_ks(*m)]
            return mem
    return None
R_examples = []
seen_sig = set()
for (N, nrm, m) in sorted(set(best3), reverse=True)[:400]:
    sig = (N, nrm)
    if sig in seen_sig: continue
    seen_sig.add(sig)
    mem = explicit_set(nrm, m, 3)
    if mem is None: continue
    rep = set_report([[int(c) for c in s] for s in mem], f"R-set size {N}, first member E8 norm {nrm}", nt=240)
    rep.pop('frames_0_to_60')
    rep['E8_norms_of_members'] = [n8(s[:8]) for s in mem]; rep['q_of_pixels'] = [qM(s[8:]) for s in mem]
    rep['E8_parts_that_are_roots'] = sum(1 for s in mem if n8(s[:8]) == 2)
    rep['members_inside_box_3'] = sum(1 for s in mem if max(abs(int(c)) for c in s[8:]) <= 3)
    rep['pairing_m'] = list(m)
    R_examples.append(rep)
largest8 = sorted(set(best8), reverse=True)[:1]
big = None
if largest8:
    N, nrm, m = largest8[0]
    mem = explicit_set(nrm, m, 8)
    if mem is not None:
        big = dict(size=N, pairing_m=list(m), members=[[int(c) for c in s] for s in mem], E8_norms=[n8(s[:8]) for s in mem], q_of_pixels=[qM(s[8:]) for s in mem],
                   E12_norms=[n12(s) for s in mem], all_differences_in_K=all((N3 @ (a - b) == 0).all() for a in mem for b in mem))
# the size function alone: how large can a set be (lattice points of a coset of K on a circle)?
top = sorted(((v, k) for k, v in Ntab.items()), reverse=True)[:5]
# is every pairing m realised by a lattice vector?  image of Z^12 -> Z^2
PM = sympy.Matrix((B @ G).tolist())
img_minors = [int(PM[0, i] * PM[1, k] - PM[0, k] * PM[1, i]) for i in range(12) for k in range(i + 1, 12)]
RES['task2_norm2_vectors'] = dict(
    definition="a norm-2 vector (a, x) of E12's root lattice, a any vector of the E8 lattice with a.a = 2 - q(x)",
    rule="the set that holds with s is {s + u b1 + v b2 : u m1 + v m2 = -4(u^2 + uv + v^2)}, m = (<s,b1>, <s,b2>): the points of the coset s + K on the circle |k + p| = |p| in K's plane; finite for every s",
    size_function_histogram_for_pairings_up_to_120={str(k): v for k, v in sorted(Nhist.items())}, largest_sizes_for_pairings_up_to_120=[(v, list(k)) for v, k in top],
    pairing_map_index_in_Z2=math.gcd(*img_minors), E8_norm_cap=NMAX, E8_vectors_by_norm=shell_counts,
    enumerations=Rres, examples_in_box_3=R_examples, largest_found_in_box_8=big)
progress('task 2 (R)', f"size function for |m| <= {MR}: {dict(sorted(Nhist.items()))}; examples in box 3: {[(e['size'], e['E8_norms_of_members']) for e in R_examples]}; largest in box 8: {(big['size'], big['E8_norms'], big['all_differences_in_K']) if big else None}")
dump()

# ================================================================ task 3: the three copies of every root
triples = []
seen = set()
for i in moved:
    if i in seen: continue
    tr = (i, img10[i], img10[img10[i]]); seen.update(tr); triples.append(tr)
tri_six = [t for t in triples if t[0] in six]; tri_162 = [t for t in triples if t[0] not in six]
def c8(v): return float(sum(cplus_co[i] * int(v[i]) for i in range(8)))
# exact: (g, dx) in K?  K_E8 has no vector of norm 2
exact_162 = all(in_K_E8(O(R[a]) - O(R[b])) is None for t in tri_162 for a in t for b in t if a != b)
exact_six = all(in_K_E8(O(R[a]) - O(R[b])) is not None for t in tri_six for a in t for b in t if a != b)
same_pixel = Counter()
for t in tri_162:
    vals = tuple(sorted(round(abs(c8(O(R[t[a]]) - O(R[t[b]]))), 5) for a, b in ((0, 1), (1, 2), (2, 0))))
    same_pixel[vals] += 1
# meet in the middle: min over |k_i| <= Bx of |target + FL.k|
def box_min(target, Bx, ntop=1):
    r = np.arange(-Bx, Bx + 1)
    A = (FL[0] * r[:, None] + FL[1] * r[None, :]).ravel(); Bv = (FL[2] * r[:, None] + FL[3] * r[None, :]).ravel()
    order = np.argsort(Bv); Bs = Bv[order]
    want = -(target + A)
    pos = np.searchsorted(Bs, want)
    cands = []
    for sh in (-1, 0):
        p = np.clip(pos + sh, 0, len(Bs) - 1)
        val = np.abs(Bs[p] - want)
        ia = np.argsort(val)[:max(ntop, 3)]
        for a in ia:
            k1, k2 = divmod(int(a), 2 * Bx + 1); k3, k4 = divmod(int(order[p[a]]), 2 * Bx + 1)
            cands.append((float(val[a]), (k1 - Bx, k2 - Bx, k3 - Bx, k4 - Bx)))
    cands = sorted(set(cands))
    return cands[:ntop]
def life(c, L):
    """ticks until the growing part's lattice time |c_+| rho^t |T(v_+)| reaches L links"""
    c = abs(float(c))
    return None if c == 0 else max(0.0, math.log(L / (c * abs(vpT))) / math.log(float(rho)))
def exact_life(d0, Ls=(1, 10, 100)):
    """first tick at which the exact separation's lattice time differs from every value it took in the first 12 ticks... plain: |T(t)| >= max_(t'<12)|T| + L"""
    d0 = O(d0)
    Ts = [Tx((MT[t] @ d0)[8:]) for t in range(NT + 1)]
    base = max(abs(v) for v in Ts[:12])
    return {str(L): next((t for t in range(NT + 1) if abs(Ts[t]) >= base + L), None) for L in Ls}
BOXES = (0, 1, 2, 3, 5, 10, 20, 50, 100, 200, 400)
g_of = {}
t3 = dict(triples_total=len(triples), triples_of_the_six=len(tri_six), triples_of_the_162=len(tri_162),
          the_162_hold_exactly=bool(not exact_162), the_six_triples_hold_exactly=bool(exact_six),
          same_pixel_abs_c_plus_of_the_three_differences=[dict(values=list(k), triples=v) for k, v in sorted(same_pixel.items())])
# the difference roots g = a - W^10 a for the 162: which of the six, how often
gcount = Counter(INDEX[tuple(int(v) for v in R[i] - R[img10[i]])] for i in moved if i not in six)
t3['difference_root_a_minus_W10a_by_which_of_the_six'] = {str(list(map(int, R[g]))): c for g, c in gcount.items()}
rows = []
for g in six:
    cg = c8(R[g]); row = dict(g=list(map(int, R[g])), c_plus_same_pixel=cg, by_box=[])
    for Bx in BOXES:
        if Bx == 0:
            row['by_box'].append(dict(box=0, min_abs_c_plus=abs(cg), offset=[0, 0, 0, 0])); continue
        val, k = box_min(cg, Bx)[0]
        exact_val = abs(float(cplus(list(map(int, R[g])) + list(k))))
        row['by_box'].append(dict(box=Bx, min_abs_c_plus=exact_val, offset=list(k), T=Tx(k), space_xyz_times_2=space2(k), q=qM(k),
                                  ticks_to_1_10_100_links_formula=[life(exact_val, L) for L in (1, 10, 100)],
                                  ticks_exact_integer_paths=exact_life(list(map(int, R[g])) + list(k)) if Bx <= 50 else None))
    rows.append(row)
t3['pair_a_and_W10a_min_abs_c_plus_by_box'] = rows
# a full triple (a, W^10 a, W^20 a): offsets dx12, dx23; the three c_+ are c12, c23, -(c12 + c23)
def triple_best(roots3, Bx, ntop=40):
    d12 = O(R[roots3[1]]) - O(R[roots3[0]]); d23 = O(R[roots3[2]]) - O(R[roots3[1]])
    A = box_min(c8(d12), Bx, ntop); Bc = box_min(c8(d23), Bx, ntop)
    best = None
    for (va, ka) in A:
        ca = float(cplus([int(c) for c in d12] + list(ka)))
        for (vb, kb) in Bc:
            cb = float(cplus([int(c) for c in d23] + list(kb)))
            mx = max(abs(ca), abs(cb), abs(ca + cb))
            if best is None or mx < best[0]: best = (mx, ka, kb, ca, cb)
    return best
tr_rows = []
ex = tri_162[0]
for Bx in (1, 2, 3, 5, 10, 20, 50, 100):
    b = triple_best(ex, Bx)
    d12 = [int(c) for c in O(R[ex[1]]) - O(R[ex[0]])] + list(b[1]); d23 = [int(c) for c in O(R[ex[2]]) - O(R[ex[1]])] + list(b[2])
    tr_rows.append(dict(box=Bx, max_abs_c_plus_of_the_three_differences=b[0], offset_2_minus_1=list(b[1]), offset_3_minus_2=list(b[2]),
                        ticks_to_1_10_100_links_formula=[life(b[0], L) for L in (1, 10, 100)],
                        ticks_exact_integer_paths=[exact_life(d12), exact_life(d23)] if Bx <= 50 else None))
t3['example_triple'] = dict(roots=[lab(i) for i in ex], by_box=tr_rows)
# all 54 triples at box 3: the best max |c_+|
all54 = []
for t in tri_162:
    b = triple_best(t, 3); all54.append(b[0])
t3['all_54_triples_box_3_best_max_abs_c_plus'] = dict(min=min(all54), max=max(all54), distinct=sorted(set(round(v, 9) for v in all54)))
# kinds of the triples in both labelings
def kinds(t):
    return dict(old=[(labels.old_label(e8.ROOTS[i]).kind, str(labels.old_label(e8.ROOTS[i]).generation), str(labels.old_label(e8.ROOTS[i]).colour)) for i in t],
                tick_frame=[(labels.tick_frame_label(e8.ROOTS[i]).kind, str(labels.tick_frame_label(e8.ROOTS[i]).generation), str(labels.tick_frame_label(e8.ROOTS[i]).colour)) for i in t],
                counts=[list(tick.counts(e8.ROOTS[i])) for i in t], day_sums=[int(tick.day_sum(e8.ROOTS[i])) for i in t], sigma=[int(O(R[i]) @ O(C8) @ O(U2)) for i in t])
kk = [kinds(t) for t in tri_162]
t3['what_differs_within_a_triple_of_the_162'] = dict(
    old_kind_same=sum(1 for k in kk if len(set(x[0] for x in k['old'])) == 1), old_generation_same=sum(1 for k in kk if len(set(x[1] for x in k['old'])) == 1), old_colour_same=sum(1 for k in kk if len(set(x[2] for x in k['old'])) == 1),
    tick_kind_same=sum(1 for k in kk if len(set(x[0] for x in k['tick_frame'])) == 1), tick_generation_same=sum(1 for k in kk if len(set(x[1] for x in k['tick_frame'])) == 1), tick_colour_same=sum(1 for k in kk if len(set(x[2] for x in k['tick_frame'])) == 1),
    counts_same=sum(1 for k in kk if len(set(map(tuple, k['counts']))) == 1), day_sum_same=sum(1 for k in kk if len(set(k['day_sums'])) == 1), sigma_same=sum(1 for k in kk if len(set(k['sigma'])) == 1),
    of=len(kk), first_six_triples=kk[:6])
# control: three roots with mutual products +1 that are not W^10 copies
rng = np.random.default_rng(2150)
ctrl = []
tries = 0
while len(ctrl) < 54 and tries < 200000:
    tries += 1
    a, b, c = (int(v) for v in rng.integers(0, 240, 3))
    if PR[a, b] == 1 and PR[b, c] == 1 and PR[a, c] == 1 and img10[a] not in (b, c) and img10[b] not in (a, c) and img10[c] not in (a, b):
        ctrl.append((a, b, c))
ctrl_same = [max(abs(c8(O(R[t[1]]) - O(R[t[0]]))), abs(c8(O(R[t[2]]) - O(R[t[1]]))), abs(c8(O(R[t[0]]) - O(R[t[2]])))) for t in ctrl]
ctrl_box3 = [triple_best(t, 3)[0] for t in ctrl]
ctrl_exact = all(in_K_E8(O(R[a]) - O(R[b])) is None for t in ctrl for a in t for b in t if a != b)
t3['control_54_random_triples_products_plus_1'] = dict(any_holds_exactly=bool(not ctrl_exact),
    same_pixel_max_abs_c_plus=dict(min=min(ctrl_same), median=float(np.median(ctrl_same)), max=max(ctrl_same)),
    box_3_best_max_abs_c_plus=dict(min=min(ctrl_box3), median=float(np.median(ctrl_box3)), max=max(ctrl_box3)),
    the_162_same_pixel_max=0.11651, the_162_box_3=dict(min=min(all54), median=float(np.median(all54)), max=max(all54)))
RES['task3_three_copies'] = t3
progress('task 3', f"triples {len(triples)} = {len(tri_six)} + {len(tri_162)}; the 162's hold exactly: {not exact_162}; the six's: {exact_six}; same pixel |c_+|: {dict(same_pixel)}; "
         f"pair (g, dx) min |c_+| by box: {[(r_['box'], float('%.3g' % r_['min_abs_c_plus'])) for r_ in rows[0]['by_box']]}; example triple by box: {[(r_['box'], float('%.3g' % r_['max_abs_c_plus_of_the_three_differences'])) for r_ in tr_rows]}; "
         f"control same pixel median {np.median(ctrl_same):.4f}, box 3 median {np.median(ctrl_box3):.2e} against the 162's {np.median(all54):.2e}")
dump()

# ================================================================ task 4: near misses
nm = []
for Bx in (1, 2, 3, 4, 5, 7, 10, 15, 20, 30, 50, 70, 100, 150, 200, 300, 400):
    c = box_min(0.0, Bx, 3)
    c = [x for x in c if any(x[1])]
    val, k = c[0]
    ev = abs(float(cplus([0] * 8 + list(k))))
    nm.append(dict(box=Bx, min_abs_c_plus=ev, offset=list(k), T=Tx(k), space_xyz_times_2=space2(k), q=qM(k), c_times_box_cubed=ev * Bx ** 3,
                   ticks_to_1_10_100_links_formula=[life(ev, L) for L in (1, 10, 100)],
                   ticks_exact_integer_paths=exact_life([0] * 8 + list(k)) if Bx <= 50 else None))
run2147_example = dict(offset=[-3, -4, 2, 4], c_plus=float(cplus([0] * 8 + [-3, -4, 2, 4])), ticks_formula=[life(cplus([0] * 8 + [-3, -4, 2, 4]), L) for L in (1, 10, 100)],
                       ticks_exact=exact_life([0] * 8 + [-3, -4, 2, 4]))
# fit: lifetime against log10(box)
xs = np.log10([r_['box'] for r_ in nm]); ys = np.array([r_['ticks_to_1_10_100_links_formula'][0] for r_ in nm]); slope = float(np.polyfit(xs, ys, 1)[0])
slope_c = float(np.polyfit(xs, np.log10([r_['min_abs_c_plus'] for r_ in nm]), 1)[0])
RES['task4_near_misses'] = dict(same_root_two_pixels_by_box=nm, run2147_example=run2147_example, ticks_per_decade_of_c_plus=float(math.log(10) / math.log(float(rho))),
                                fitted_exponent_min_c_plus_against_box=slope_c, fitted_ticks_to_one_link_per_decade_of_box=slope,
                                note="min |c_+| over a box of half-side L falls about as L^-3 (one linear form in four integers); the lifetime is ln(1/|c_+|)/ln(rho), so about 3 x 9.92 ticks per factor ten of separation")
progress('task 4', f"same root, two pixels: min |c_+| by box {[(r_['box'], float('%.2e' % r_['min_abs_c_plus'])) for r_ in nm]}; exponent {slope_c:.2f}; ticks to one link per decade of box {slope:.1f}; run 2147's (-3,-4,2,4): {run2147_example}")
dump()

# ================================================================ task 5: the picture on the plate
t5 = {}
for n_, e in enumerate(P_sets):
    f = e['followed']['base 0']
    fr = f['frames_0_to_60']
    # single chronons for comparison: each member alone (same thing: the dynamics is linear, members do not act on each other)
    ext = {L: [max(max(abs(a[0] - b[0]), abs(a[1] - b[1])) for a in fr[str(t)]['plate'][L] for b in fr[str(t)]['plate'][L]) for t in range(61)] for L in LAYNAMES}
    shapes = {L: len(set(json.dumps(sorted(fr[str(t)]['plate_rel'][L])) for t in range(61))) for L in LAYNAMES}
    Tc = [sum(fr[str(t)]['T']) / 3 for t in range(61)]
    t5[f'triangle_{n_}'] = dict(plate_extent_by_tick=ext, max_plate_extent={L: max(ext[L]) for L in LAYNAMES}, distinct_relative_pictures_in_60_ticks=shapes, relative_picture_period=f['relative_plate_picture_period'],
                                centre_T_by_tick=Tc, centre_T_step_by_tick=[Tc[t + 1] - Tc[t] for t in range(60)],
                                member_T_by_tick=[fr[str(t)]['T'] for t in range(61)],
                                relative_plate_picture_first_13_ticks={L: [fr[str(t)]['plate_rel'][L] for t in range(13)] for L in LAYNAMES},
                                relative_links_first_13_ticks=[fr[str(t)]['rel_to_first'] for t in range(13)])
# single chronons: T at ticks for the six alone and for a few others (x = 0)
single = {}
for i in six + [0, 17, 100]:
    s = O(list(map(int, R[i])) + [0, 0, 0, 0])
    single[str(list(map(int, R[i])))] = dict(c_plus=float(cplus(s)), T_at={str(t): Tx((MT[t] @ s)[8:]) for t in (1, 2, 3, 4, 8, 12, 16, 24, 30, 60)})
t5['single_chronons_at_x0'] = single
RES['task5_plate_picture'] = t5
progress('task 5', f"triangle on the plate: max extent {t5['triangle_0']['max_plate_extent']}; distinct relative pictures {t5['triangle_0']['distinct_relative_pictures_in_60_ticks']}; period {t5['triangle_0']['relative_picture_period']}; "
         f"centre T at ticks 0..12: {[round(v, 2) for v in t5['triangle_0']['centre_T_by_tick'][:13]]}; at 30: {t5['triangle_0']['centre_T_by_tick'][30]:.1f}, at 60: {t5['triangle_0']['centre_T_by_tick'][60]:.3g}")
dump()

# ================================================================ task 6: counting the thirds
ordW = next(n for n in range(1, 200) if (np.linalg.matrix_power(W8, n) == np.eye(8, dtype=object)).all())
cnt_six = [list(tick.counts(e8.ROOTS[i])) for i in six]
bits_six = [list(tick.bits(e8.ROOTS[i]))[:6] for i in six]
# V_3 projection norms of the roots (exact): P_V3 = (2 - W^10 - W^20)/3
PV3 = (2 * np.eye(8, dtype=object) - W10 - W20)
v3n = Counter()
for i in range(240):
    v = PV3 @ O(R[i])
    v3n[str(Fr(int(v @ O(C8) @ v), 9))] += 1
# K-plane projection of (a, 0): exact rational projector
u_, w_, g_ = sympy.gcdex(SAL, PH3, x_)
def polyW(p):
    M = sympy.zeros(12)
    for c in sympy.Poly(p, x_).all_coeffs(): M = M * Ws + c * sympy.eye(12)
    return M
P3s = polyW(sympy.expand(u_ * SAL))
kn = Counter()
ratio = set()
for i in range(240):
    s = sympy.Matrix(list(map(int, R[i])) + [0] * 4); p = P3s * s
    nk = (p.T * Gs * p)[0, 0]; v = PV3 @ O(R[i]); nv = sympy.Rational(int(v @ O(C8) @ v), 9)
    kn[str(nk)] += 1
    if nv != 0: ratio.add(str(nk / nv))
    else: assert nk == 0
det1mW10_on_V3 = sympy.Matrix(cK).det() if KE_in_V3 else None
RES['task6_thirds'] = dict(
    order_of_W=ordW, W10_is_the_turn_by_a_third=True, counts_of_the_six=cnt_six, first_six_bits_of_the_six=bits_six,
    alpha_omega_of_the_six=str(Fr(cnt_six[0][0], 30) * Fr(cnt_six[0][1], 30)),
    squared_length_in_V3_of_the_240_roots=dict(v3n), squared_length_in_K_plane_of_the_240_at_x0=dict(kn), ratio_K_plane_over_V3=sorted(ratio),
    charpoly_W_on_E8=str(cp8), charpoly_W12=str(cp), Phi3_at_1=3, index_of_K_E8_in_A2=str(KE_index_in_A2), gram_K=gramK, gram_K_E8=gramE, gram_K_links=gramL,
    share_of_K_in_E8=str(Fr(gramE[0][0], gramK[0][0])), W12_on_K_projects_to=('W' if intertw else ('W^10' if intertw10 else ('W^20' if intertw20 else 'none'))))
progress('task 6', f"order of W {ordW}; counts of the six {cnt_six[0]}, bits {bits_six[0]}; alpha omega {RES['task6_thirds']['alpha_omega_of_the_six']}; |P_V3 a|^2 over the 240: {dict(v3n)}; K-plane: {dict(kn)}; ratio {sorted(ratio)}; "
         f"K_E8 index in A2 {KE_index_in_A2}; W12|K projects to {RES['task6_thirds']['W12_on_K_projects_to']}")
PROG['done'] = True
progress('done', f"total {time.time() - T0:.1f} s")
dump()
