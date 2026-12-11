"""run2153 part E: the dynamic units.  The full hop is run 2150's (copied from sims/run2150/common.py: T_j, P, W_12);
the plain hop is run 2139's ((x, a) -> (x + <W a, theta> n_j, W a), j = 1 + (t mod 4))."""
from common import *
import sympy
def O(M):
    M = np.asarray(M)
    out = np.empty(M.shape, dtype=object)
    for ix in np.ndindex(M.shape): out[ix] = int(M[ix])
    return out      # Python ints: no overflow (a first start of this script used numpy scalars and overflowed at tick 240)
THROW = TH @ C8
def Tmat(j):
    M = np.zeros((12, 12), dtype=object); M[:8, :8] = LOOP; M[8:, 8:] = np.eye(4, dtype=np.int64)
    row = np.zeros(12, dtype=object); row[:8] = -(THROW @ LOOP)
    for k in range(4):
        if k != j: row[8 + k] = 1
    Hm = np.zeros((12, 12), dtype=object); Hm[:8, :] = np.outer(TH, row); Hm[8 + j, :] = row
    return M + Hm
TJ = [O(Tmat(j)) for j in range(4)]
P = np.zeros((12, 12), dtype=object); P[:8, :8] = np.eye(8, dtype=np.int64)
for k in range(4): P[8 + (k + 1) % 4, 8 + k] = 1
P = O(P); W12 = O(P.T @ TJ[0])
G = np.zeros((12, 12), dtype=object); G[:8, :8] = C8; G[8:, 8:] = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
G = O(G)
GM = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
I12 = O(np.eye(12, dtype=np.int64))
assert all(((T.T @ G @ T) == G).all() for T in TJ) and ((W12.T @ G @ W12) == G).all()
S8 = np.load(os.path.join(HERE, 'sets.npy')).tolist()
H, six0, six1 = S8[0][:5], S8[0][5:], S8[1][5:]
res = {}
E4 = np.eye(4, dtype=np.int64)
linkdiff = {tuple((E4[i] - E4[j]).tolist()): f'n{i+1}-n{j+1}' for i in range(4) for j in range(4) if i != j}

# ---- E1. run 2150's triangles
b1 = O([0, 0, 1, 0, -1, 0, 0, -1, 0, -1, 1, 0]); b2 = O([3, 3, 5, 6, 4, 3, 3, 1, 1, -1, 0, 1])
Kop = W12 @ W12 + W12 + I12
assert not (Kop @ b1).any() and not (Kop @ b2).any()
def inK(v):
    return sympy.Matrix([list(b1), list(b2), list(v)]).rank() == 2 and not (Kop @ O(v)).any()
mov3 = {sub(a, b): (i, j) for i, a in enumerate(six0) for j, b in enumerate(six0) if a != b}
assert sorted(mov3) == sorted(P3)
tri = [idx((-2, -2, -3, -4, -3, -2, -2, -1)), idx((1, 1, 1, 2, 2, 1, 1, 1)), idx((1, 1, 2, 2, 1, 1, 1, 0))]
offs = [(0, 0, 0, 0), (1, 0, -1, 1), (1, -1, 0, 1)]
sides = []
for (a, xa), (b, xb) in itertools.combinations(zip(tri, offs), 2):
    d = list(R[a] - R[b]) + [xa[k] - xb[k] for k in range(4)]
    dx = tuple(xa[k] - xb[k] for k in range(4))
    sides.append({'roots_as_movers_within_the_three (i,j) = r_i - r_j': [mov3[a], mov3[b]], 'difference_in_K': bool(inK(d)), 'pixel_difference': list(dx),
                  'q': int(np.array(dx) @ GM @ np.array(dx)), 'T': sum(dx), 'is_one_of_the_twelve': linkdiff.get(dx) or linkdiff.get(tuple(-x for x in dx)) and '-(' + linkdiff[tuple(-x for x in dx)] + ')' or False})
D3 = np.array([s['pixel_difference'] for s in sides])
res['E1_triangle'] = {'roots': [R[i].tolist() for i in tri], 'each_is_a_mover_within_the_three_added_places': [mov3[i] for i in tri],
                      'sum_zero': not R[tri].sum(0).any(), 'mutual_products': [int(PR[a, b]) for a, b in itertools.combinations(tri, 2)],
                      'W10_cycles_them': [tri.index(int(np.linalg.matrix_power(WPERM_M := None, 1))) if False else None][0],
                      'sides': sides, 'gram_of_pixel_differences': (D3 @ GM @ D3.T).tolist(),
                      'the_six_offsets_of_K': {str(k): (linkdiff.get(k, 'not a difference of two links: n_i - n_j + n_k')) for k in [(0, 1, -1, 0), (0, -1, 1, 0), (1, 0, -1, 1), (-1, 0, 1, -1), (1, -1, 0, 1), (-1, 1, 0, -1)]}}
w10 = lambda r: [r := int(WPERM[r]) for _ in range(10)][-1]
res['E1_triangle']['W10_cycles_them'] = [tri.index(w10(r)) for r in tri]
# the two triangles as closed threes of movers round the three: (r_i - r_j) + (r_j - r_k) + (r_k - r_i) = 0
res['E1_triangle']['as_threes'] = 'g_1 + g_2 + g_3 = 0 is (r_i - r_j) + (r_j - r_k) + (r_k - r_i) = 0, the one closed three of movers on three places (C(3,3) = 1); its two orientations are the two triangles'
log('E1', json.dumps(res['E1_triangle'], default=str)[:1800])

# ---- E3. what W_12 does to the four links and their twelve differences
def lk(k): v = O(np.zeros(12, dtype=np.int64)); v[8 + k] = 1; return v
E3 = {'T_j_on_links (E8 part ; link part)': {f'T_{j+1} n_{k+1}': [list(map(int, (TJ[j] @ lk(k))[:8])), list(map(int, (TJ[j] @ lk(k))[8:]))] for j in range(4) for k in range(4)},
      'W12_on_links': {f'W12 n_{k+1}': [list(map(int, (W12 @ lk(k))[:8])), list(map(int, (W12 @ lk(k))[8:]))] for k in range(4)},
      'W12_on_differences': {f'W12 (n_{i+1}-n_{j+1})': [list(map(int, (W12 @ (lk(i) - lk(j)))[:8])), list(map(int, (W12 @ (lk(i) - lk(j)))[8:]))] for i in range(4) for j in range(4) if i != j}}
stay = [f'n_{i+1}-n_{j+1}' for i in range(4) for j in range(4) if i != j and not (W12 @ (lk(i) - lk(j)))[:8].any()]
E3['differences_W12_keeps_in_M'] = stay
x = sympy.symbols('x'); cp = sympy.factor(sympy.Matrix(W12.tolist()).charpoly(x).as_expr()); E3['charpoly_W12'] = str(cp)
# orbits: does any power of W12 bring a link or a difference back (240 ticks)?  E8-part norm along the orbit
def orbit_info(v):
    s = v.copy(); back = None; norms = []
    for t in range(1, 241):
        s = W12 @ s
        if back is None and (s == v).all(): back = t
        if t <= 12: norms.append(int(s[:8] @ O(C8) @ s[:8]))
    return {'returns_within_240': back, 'E8_part_norm_ticks_1_to_12': norms}
E3['orbit_of_n1'] = orbit_info(lk(0)); E3['orbit_of_n2-n3'] = orbit_info(lk(1) - lk(2)); E3['orbit_of_n1-n3'] = orbit_info(lk(0) - lk(2))
# is there an invariant sublattice of M? rational subspace of M kept by W12: intersect M with its images
Mb = sympy.Matrix([[1 if r == 8 + k else 0 for k in range(4)] for r in range(12)])   # columns: links
def cap(Asub, Bsub):
    ns = Asub.row_join(-Bsub).nullspace()
    return sympy.Matrix.hstack(*[Asub * n[:Asub.shape[1], :] for n in ns]) if ns else sympy.zeros(12, 0)
W12s = sympy.Matrix(W12.tolist()); cur = Mb; dims = [4]
for _ in range(5):
    cur = cap(cur, W12s * cur)
    dims.append(cur.shape[1])
    if cur.shape[1] == 0: break
E3['dimension_of_M_cap_W12M_cap_W12^2M...'] = dims
# the turn of the links alone (P): rings on links, on the twelve differences, on the six difference-chronons
perm = lambda k: (k + 1) % 4
dd = [(i, j) for i in range(4) for j in range(4) if i != j]
def rings_of(items, f):
    seen = set(); out = []
    for it in items:
        if it in seen: continue
        o = [it]
        while f(o[-1]) != it: o.append(f(o[-1]))
        seen |= set(o); out.append(len(o))
    return sorted(out)
E3['link_turn_rings'] = {'links': rings_of(range(4), perm), 'twelve_differences': rings_of(dd, lambda p: (perm(p[0]), perm(p[1]))),
                         'six_difference_chronons (n_i-n_j with its opposite)': rings_of([frozenset(p) for p in dd], lambda p: frozenset(perm(k) for k in p))}
E3['tick_rings'] = {'five_places': [5], 'six_joiners': [6], 'three_added_places_under_two_ticks': [3], 'the_two_sets_of_eight': [2],
                    'ring_lengths_of_all_240_roots': cnt(RING.tolist()),
                    'movers_of_a_set_under_two_ticks': 'within five: 5; within three: 3; between: 15'}
E3['by_hand'] = ('A map F from a set X of roots to links (or to their differences) with F(W a) = turn(F(a)) sends a ring of length L onto a ring whose length divides L. '
                 'The turn has rings of 4 on links and on the twelve differences; no ring of the tick has a length divisible by 4 (lengths divide 30). So none exists, for any set of roots. '
                 'For difference-chronons (n_i - n_j with its opposite) the turn has one ring of 2, {n_1-n_3, n_2-n_4}, and one of 4: a map exists exactly from rings of even length onto the ring of 2: '
                 'the clock of two. E.g. the six joiners r_0..r_5 -> n_1-n_3 for even, n_2-n_4 for odd: the two sets of eight go to the two pairs of opposite links.')
res['E3'] = E3
log('E3', json.dumps({k: v for k, v in E3.items() if k not in ('T_j_on_links (E8 part ; link part)', 'W12_on_differences')}, default=str)[:2500])
log('W12 on differences', json.dumps(E3['W12_on_differences'])[:1500])
log('T_j on links', json.dumps(E3['T_j_on_links (E8 part ; link part)'])[:900])
save('E', res)

# ---- E2. two chronons on two places
BITW = (R @ C8 @ TH)                      # <a, theta>
def plain_path(r, ticks):
    """run 2139's hop for one root from x = 0: list of positions (link coordinates)"""
    xpos = np.zeros(4, dtype=np.int64); out = [xpos.copy()]
    for t in range(ticks):
        r = int(WPERM[r]); xpos[t % 4] += BITW[r]; out.append(xpos.copy())
    return np.array(out)
def full_path(s, ticks):
    s = O(s); out = [s.copy()]
    for t in range(ticks):
        s = TJ[t % 4] @ s; out.append(s.copy())
    return out
pairs = {'within five': [(H[i], H[j]) for i in range(5) for j in range(5) if i != j],
         'within three': [(a, b) for a in six0 for b in six0 if a != b],
         'five and three': [(a, b) for a in H for b in six0] + [(b, a) for a in H for b in six0]}
offsets = {'same pixel': [(0, 0, 0, 0)], 'one link apart': [tuple(s * E4[k]) for k in range(4) for s in (1, -1)],
           'a difference of two links apart': list(linkdiff)}
E2 = {'plain_hop': {}, 'full_hop': {}}; odd = []
for name, pp in pairs.items():
    # plain hop: relative path = path of the mover (linearity), checked; period; where it goes
    per = collections.Counter(); visited = collections.Counter(); lin = True; maxq = []; steps = collections.Counter(); d60 = collections.Counter()
    for a, b in pp:
        pa, pb, pm = plain_path(a, 120), plain_path(b, 120), plain_path(sub(a, b), 120)
        lin &= bool(((pa - pb) == pm).all())
        rel = pm
        p = next((k for k in range(1, 121) if (rel[k:] == rel[:-k]).all()), None); per[p] += 1
        d60[tuple(rel[60].tolist())] += 1
        pts = {tuple(v.tolist()) for v in rel}
        visited[len(pts)] += 1
        maxq.append(max(abs(int(v @ GM @ v)) for v in rel))
        for t in range(120): steps[int(np.abs(rel[t + 1] - rel[t]).sum())] += 1
        last = rel
    E2['plain_hop'][name] = {'pairs': len(pp), 'relative_path_is_the_path_of_the_mover': lin, 'period_of_relative_path (ticks; None = drifts)': cnt(per.elements()),
                             'distinct_relative_pixels_visited_in_120': cnt(visited.elements()), 'links_stepped_per_tick (0, 1 or 2): ticks': {str(k): v for k, v in sorted(steps.items())},
                             'relative_displacement_after_60': cnt(d60.elements()), 'example_relative_path_first_21': last[:21].tolist()}
    log('plain', name, {k: v for k, v in E2['plain_hop'][name].items() if k != 'example_relative_path_first_21'})
    # full hop
    rows = {}
    for oname, offs in offsets.items():
        sup = {12: [], 20: [], 60: [], 120: [], 240: []}; back = collections.Counter(); rootness = collections.Counter(); ink = 0
        for a, b in pp:
            for dx in offs:
                sa = full_path(list(R[a]) + [0, 0, 0, 0], 240); sb = full_path(list(R[b]) + list(dx), 240)
                d0 = sa[0] - sb[0]; ink += inK(list(d0))
                ret = [t for t in range(1, 241) if ((sa[t] - sb[t]) == d0).all()]; back[tuple(ret) if ret else None] += 1
                if ret: odd.append({'a': R[a].tolist(), 'b': R[b].tolist(), 'pixel_of_b_minus_pixel_of_a': list(map(int, dx)), 'difference_equals_start_at_ticks': ret, 'link_part_sup_at_240': max(abs(int(v)) for v in (sa[240] - sb[240])[8:])})
                for t in sup: sup[t].append(max(abs(int(v)) for v in (sa[t] - sb[t])[8:]))
                first = next((t for t in range(1, 241) if int(sa[t][:8] @ O(C8) @ sa[t][:8]) != 2 or int(sb[t][:8] @ O(C8) @ sb[t][:8]) != 2), None)
                rootness[first] += 1
        rows[oname] = {'starts': len(pp) * len(offs), 'difference_in_K': ink, 'difference_returns_at_tick': cnt(back.elements()),
                       'largest_link_coordinate_of_the_difference (min, median, max) at tick': {str(t): [min(v), sorted(v)[len(v) // 2], max(v)] for t, v in sup.items()},
                       'first_tick_an_E8_part_is_not_a_root': cnt(rootness.elements())}
    E2['full_hop'][name] = rows
    log('full', name, json.dumps(rows, default=str)[:1500])
# a single chronon on a place under the plain hop: where it is after 20, 60 ticks
E2['plain_hop']['one_chronon_on_a_place_of_five: position after 20, 60'] = [plain_path(H[0], 60)[20].tolist(), plain_path(H[0], 60)[60].tolist()]
E2['plain_hop']['one_chronon_on_an_added_place: position after 12, 60'] = [plain_path(six0[0], 60)[12].tolist(), plain_path(six0[0], 60)[60].tolist()]
E2['by_hand'] = ('Both hops are linear in the state (a, x). So the difference of two chronons moves exactly as one chronon carrying the mover h_i - h_j, started at the pixel difference: '
                 'automatic, true for any two roots with product +1. What is not automatic: the mover within the five has pure period 5 and one within the three pure period 3, '
                 'so under the plain hop the relative path closes after lcm(5,4) = 20 and lcm(3,4) = 12 ticks (each link meets each phase once, and the bits of a period add to nought).')
E2['full_hop']['starts_whose_difference_comes_back_once'] = odd
res['E2'] = E2
save('E', res)
