import sys
import json
import itertools
from fractions import Fraction as F
from collections import Counter, defaultdict

sys.path.insert(0, "<local-path>")

from tower import e8, stack, charges, standard_model, days

R = e8.ROOTS
P = e8.pair
C = e8.CARTAN


def fr(x):
    x = F(x)
    return int(x) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def frv(v):
    return [fr(x) for x in v]


def solve_linear(M, y):
    """Exact Gaussian elimination for M * w = y over Fraction."""
    n = len(M)
    A = [[F(x) for x in M[i]] + [F(y[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [a - fac * b for a, b in zip(A[r], A[c])]
    return tuple(A[i][n] for i in range(n))


def nullspace(rows, width):
    """Exact basis of {x in Q^width : rows * x = 0}."""
    A = [[F(v) for v in row] for row in rows]
    m = len(A)
    piv_cols = []
    r = 0
    for c in range(width):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        piv = A[r][c]
        A[r] = [x / piv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [a - fac * b for a, b in zip(A[i], A[r])]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(width) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [F(0)] * width
        vec[fc] = F(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -A[row_idx][fc]
        basis.append(tuple(vec))
    return basis


def rank_of(rows, width):
    return width - len(nullspace(rows, width))


def pair8(u, v):
    return sum(F(u[i]) * F(C[i][j]) * F(v[j]) for i in range(8) for j in range(8))


def dual_vec(form_func):
    """Find w in Q^8 such that pair8(x, w) == form_func(x) for all x."""
    y = [F(form_func(e8.node(j))) for j in range(8)]
    w = solve_linear(C, y)
    for j in range(8):
        assert pair8(e8.node(j), w) == F(form_func(e8.node(j)))
    return w


# ------------------------------------------------------------------
# Setup: SM label vectors and Room label vectors
# ------------------------------------------------------------------
w_c1 = tuple(F(x) for x in e8.node(0))
w_c2 = tuple(F(x) for x in e8.node(2))
w_T3 = dual_vec(charges.weak)
w_Y = dual_vec(charges.hyper_A)
w_Q = dual_vec(charges.electric)
assert tuple(a + b for a, b in zip(w_T3, w_Y)) == w_Q

SM_BASIS = [w_c1, w_c2, w_T3, w_Y]
SM_NAMES = ["c1", "c2", "T3", "Y"]
SM_ALL = [("c1", w_c1), ("c2", w_c2), ("T3", w_T3), ("Y", w_Y), ("Q", w_Q)]

# Room labels (from kept-and-persisting.md and standard_model.py)
w_r6 = tuple(F(x) for x in e8.node(5))
w_r7 = tuple(F(x) for x in e8.node(6))
w_r8 = tuple(F(x) for x in e8.node(7))
w_r9 = tuple(F(-x) for x in e8.THETA)  # closing node
ROOM_NODE_LABELS = [("r_node6", w_r6), ("r_node7", w_r7), ("r_node8", w_r8), ("r_closing", w_r9)]

# Also check standard_model.py's A4 room simple roots
sm_data = standard_model.build()
room_simple = standard_model._chain_simple_roots(sm_data["room"])
# Verify SM space and Room space are orthogonal complements in E8
for sn, sw in SM_ALL:
    for rn, rw in ROOM_NODE_LABELS:
        assert pair8(sw, rw) == 0
    for rs in room_simple:
        assert pair8(sw, rs) == 0
assert rank_of([list(w) for w in SM_BASIS] + [list(w) for _, w in ROOM_NODE_LABELS], 8) == 8
assert rank_of([list(w) for _, w in ROOM_NODE_LABELS] + [list(F(x) for x in rs) for rs in room_simple], 8) == 4

# Heavy less light vector from kept-and-persisting.md: ceiling(node 6) - (2/3)*ceiling(node 4)
w_hml = dual_vec(lambda v: F(v[5]) - F(2, 3) * v[3])


# ------------------------------------------------------------------
# Setup: E10 / web coordinates and 9-mirror / 10-mirror operators
# ------------------------------------------------------------------
def to_e10(x, L, f):
    v8 = F(f) + F(L)
    v9 = F(L)
    vs = [F(x[i]) + v8 * F(stack.DELTA[i]) for i in range(8)] + [v8, v9]
    return tuple(int(z) if F(z).denominator == 1 else z for z in vs)


def from_e10(v10):
    x = tuple(F(v10[i]) - F(v10[8]) * F(stack.DELTA[i]) for i in range(8))
    L = F(v10[9])
    f = F(v10[8]) - F(v10[9])
    if all(c.denominator == 1 for c in x) and L.denominator == 1 and f.denominator == 1:
        return (tuple(int(c) for c in x), int(L), int(f))
    return (x, L, f)


def web_square(x, L, f):
    return pair8(x, x) - 2 * F(L) * F(f)


def web_M2(x, L, f):
    return 2 * F(L) * F(f) - pair8(x, x)


def mirror10(idx, v10):
    c = sum(F(stack.C10[idx][k]) * F(v10[k]) for k in range(10))
    return tuple(F(v10[k]) - (c if k == idx else F(0)) for k in range(10))


# Bipartite F-first step in E10 (indices 0..9; 8 is closing node, 9 is tenth node)
F_NODES_10 = [8, 6, 4, 1, 2]
G_NODES_10 = [7, 5, 3, 0]


def T9_double_half(v10):
    for j in F_NODES_10:
        v10 = mirror10(j, v10)
    for j in G_NODES_10:
        v10 = mirror10(j, v10)
    return v10


def T9_power(v10, steps):
    for _ in range(steps):
        v10 = T9_double_half(v10)
    return v10


def s10_op(v10):
    return mirror10(9, v10)


def shift_u(u, x, L, f):
    u = tuple(F(c) for c in u)
    x_new = tuple(F(x[i]) + F(L) * u[i] for i in range(8))
    f_new = F(f) + pair8(x, u) + F(L) * pair8(u, u) / 2
    return (x_new, F(L), f_new)


# Verify T_bip on E10
T_bip = (1, 0, 0, 3, 0, 2, 0, 1)
T_hub = (3, 6, 8, 15, 10, 6, 3, 1)
assert pair8(T_bip, T_bip) == 30
assert pair8(T_hub, T_hub) == 30

# Check T9^30 on sample web vectors
for test_vec in [((0,)*8, 1, -1), ((1, 2, -1, 0, 3, 1, 0, -2), 2, 5), (e8.ROOTS[0], 0, 3)]:
    v10 = to_e10(*test_vec)
    after30 = from_e10(T9_power(v10, 30))
    expected = shift_u(T_bip, *test_vec)
    assert after30 == expected, (after30, expected)

# Check s10 sends (x, L, f) -> (x, f, L)
for test_vec in [((0,)*8, 1, -1), ((1, 2, -1, 0, 3, 1, 0, -2), 2, 5), (e8.ROOTS[0], 0, 3)]:
    swapped = from_e10(s10_op(to_e10(*test_vec)))
    assert swapped == (tuple(F(c) for c in test_vec[0]), F(test_vec[2]), F(test_vec[1]))

# Also extract linear part W and translation t of single T9_double_half on (x, L, f)
def _e8_T9(x, L):
    res = from_e10(T9_double_half(to_e10(x, L, 0)))
    return res[0]


t_single = _e8_T9((0,)*8, 1)
assert t_single == (-2, -3, -4, -6, -5, -4, -3, -1)
W_mat = [[F(_e8_T9(e8.node(j), 0)[i]) for j in range(8)] for i in range(8)]


# ------------------------------------------------------------------
# Setup: All 256 orientations of the 9-node tree (from run1390/run.py)
# ------------------------------------------------------------------
EDGES9 = e8.EDGES + [(0, 8)]  # node 0 = closing node hung on node 8; nodes 1..8 = E8 nodes


def reflect9(j, v):
    return e8.mirror_node(j - 1, v) if j >= 1 else tuple(e8.add(e8.mirror_root(e8.THETA, v), e8.THETA))


def topo9(orient):
    nodes = list(range(9))
    succ = defaultdict(list)
    indeg = {n: 0 for n in nodes}
    for (a, b), o in zip(EDGES9, orient):
        u, w = (a, b) if o else (b, a)
        succ[u].append(w)
        indeg[w] += 1
    order = []
    ready = sorted(n for n in nodes if indeg[n] == 0)
    while ready:
        n = ready.pop(0)
        order.append(n)
        for w in succ[n]:
            indeg[w] -= 1
            if indeg[w] == 0:
                ready.append(w)
    assert len(order) == 9
    return order


def translation9(order):
    v = (0,) * 8
    for _ in range(30):
        for j in order:
            v = reflect9(j, v)
    return tuple(v)


OUT = {}

# ==================================================================
# PART 1: Which SM labels drift under a day, and which never drift?
# ==================================================================
def analyze_T(T_vec):
    T_f = tuple(F(c) for c in T_vec)
    sm_drifts = {nm: pair8(T_f, w) for nm, w in SM_ALL}
    room_drifts = {nm: pair8(T_f, w) for nm, w in ROOM_NODE_LABELS}
    room_simple_drifts = [pair8(T_f, rs) for rs in room_simple]
    hml_drift = pair8(T_f, w_hml)

    # Full 7D T^perp in E8 (vectors w such that pair8(T, w) = 0)
    row_T = [sum(F(T_f[i]) * F(C[i][j]) for i in range(8)) for j in range(8)]
    t_perp_basis = nullspace([row_T], 8)
    assert len(t_perp_basis) == 7

    # Intersection of T^perp with 4D SM space: solve sum a_k * pair8(T, w_k) = 0
    sm_coeffs_eq = [[pair8(T_f, w) for w in SM_BASIS]]
    sm_null_coeffs = nullspace(sm_coeffs_eq, 4)
    sm_inv_vecs = []
    for coeff in sm_null_coeffs:
        v = tuple(sum(coeff[k] * SM_BASIS[k][i] for k in range(4)) for i in range(8))
        assert pair8(T_f, v) == 0
        sm_inv_vecs.append(v)

    # Intersection of T^perp with 4D Room space
    room_basis = [w for _, w in ROOM_NODE_LABELS]
    room_coeffs_eq = [[pair8(T_f, w) for w in room_basis]]
    room_null_coeffs = nullspace(room_coeffs_eq, 4)

    # Orthogonal decomposition of T into SM (colour + EW) and Room
    # Note: colour span(w_c1, w_c2), EW span(w_T3, w_Y), room span(room_basis) are mutually orthogonal!
    # Gram matrices:
    # Colour: [[2, -1], [-1, 2]]
    Gc = [[F(2), F(-1)], [F(-1), F(2)]]
    col_part_coeffs = solve_linear(Gc, [pair8(T_f, w_c1), pair8(T_f, w_c2)])
    col_vec = tuple(col_part_coeffs[0] * w_c1[i] + col_part_coeffs[1] * w_c2[i] for i in range(8))

    # EW: orthogonal basis w_T3 (sq 1/2), w_Y (sq 5/6)
    ew_c_T3 = pair8(T_f, w_T3) / pair8(w_T3, w_T3)
    ew_c_Y = pair8(T_f, w_Y) / pair8(w_Y, w_Y)
    ew_vec = tuple(ew_c_T3 * w_T3[i] + ew_c_Y * w_Y[i] for i in range(8))

    # Room: Gram matrix of room_basis
    Gr = [[pair8(room_basis[a], room_basis[b]) for b in range(4)] for a in range(4)]
    r_coeffs = solve_linear(Gr, [pair8(T_f, rb) for rb in room_basis])
    room_vec = tuple(sum(r_coeffs[k] * room_basis[k][i] for k in range(4)) for i in range(8))

    assert tuple(col_vec[i] + ew_vec[i] + room_vec[i] for i in range(8)) == T_f

    return {
        "T": list(T_vec),
        "T_square": fr(pair8(T_f, T_f)),
        "sm_drift_per_L": {k: fr(v) for k, v in sm_drifts.items()},
        "room_node_drift_per_L": {k: fr(v) for k, v in room_drifts.items()},
        "room_simple_drift_per_L": frv(room_simple_drifts),
        "heavy_minus_light_drift_per_L": fr(hml_drift),
        "dim_T_perp": len(t_perp_basis),
        "T_perp_basis_node_coords": [frv(v) for v in t_perp_basis],
        "dim_T_perp_intersect_SM": len(sm_null_coeffs),
        "SM_invariant_coeffs_in_(c1,c2,T3,Y)": [frv(c) for c in sm_null_coeffs],
        "SM_invariant_dual_vectors": [frv(v) for v in sm_inv_vecs],
        "dim_T_perp_intersect_Room": len(room_null_coeffs),
        "Room_invariant_coeffs_in_(n6,n7,n8,clos)": [frv(c) for c in room_null_coeffs],
        "orthogonal_split_squares": {
            "colour": fr(pair8(col_vec, col_vec)),
            "electroweak": fr(pair8(ew_vec, ew_vec)),
            "room": fr(pair8(room_vec, room_vec)),
        },
        "ew_coeffs_(T3,Y)": [fr(ew_c_T3), fr(ew_c_Y)],
        "is_ew_equal_minus3_Q": (ew_c_T3 == -3 and ew_c_Y == -3),
        "is_ew_equal_plus3_Q": (ew_c_T3 == 3 and ew_c_Y == 3),
    }


p1_bip = analyze_T(T_bip)
p1_hub = analyze_T(T_hub)

# Verify explicit clean combinations on T_bip and T_hub
# On T_bip: 2*c1 + c2, 5*T3 - 3*Y, Q - c2
assert pair8(T_bip, [2*w_c1[i] + w_c2[i] for i in range(8)]) == 0
assert pair8(T_bip, [5*w_T3[i] - 3*w_Y[i] for i in range(8)]) == 0
assert pair8(T_bip, [w_Q[i] - w_c2[i] for i in range(8)]) == 0
assert rank_of([
    [2*w_c1[i] + w_c2[i] for i in range(8)],
    [5*w_T3[i] - 3*w_Y[i] for i in range(8)],
    [w_Q[i] - w_c2[i] for i in range(8)],
], 8) == 3

# On T_hub: c1 - c2, 5*T3 - 3*Y, Q - c1 - c2
assert pair8(T_hub, [w_c1[i] - w_c2[i] for i in range(8)]) == 0
assert pair8(T_hub, [5*w_T3[i] - 3*w_Y[i] for i in range(8)]) == 0
assert pair8(T_hub, [w_Q[i] - w_c1[i] - w_c2[i] for i in range(8)]) == 0
assert rank_of([
    [w_c1[i] - w_c2[i] for i in range(8)],
    [5*w_T3[i] - 3*w_Y[i] for i in range(8)],
    [w_Q[i] - w_c1[i] - w_c2[i] for i in range(8)],
], 8) == 3

# Check ALL 256 orientations of the 9 mirrors
ALL_ORIENTS = list(itertools.product((0, 1), repeat=8))
T_256 = []
bip_found = False
hub_found = False
for orient in ALL_ORIENTS:
    ord_ = topo9(orient)
    tv = translation9(ord_)
    assert pair8(tv, tv) == 30
    T_256.append((orient, ord_, tv))
    if tv == T_bip:
        bip_found = True
    if tv == T_hub:
        hub_found = True

assert bip_found and hub_found
assert len({tv for _, _, tv in T_256}) == 256

# Check CRY-255 height formula: T = +- (1/2) sum mark_i * height_i
# Let's verify how heights relate to T on the 256 cuts
# Note in EDGES9: node 0 is closing (mark 1), nodes 1..8 have marks (2,3,4,6,5,4,3,2)
# Actually each orientation defines a height function h_node(j) up to constant, with h(u) - h(v) = +1 or -1.
# Let's check exact pairing with the 5 SM labels across all 256 cuts:
sm_dim_counts = Counter()
single_inv_counts = Counter()
pair_inv_counts = Counter()
drift_distributions = {nm: Counter() for nm, _ in SM_ALL}
ew_shape_counts = Counter()
combo_inv_counts = Counter()

# Interesting candidate invariant combos to track across 256
CAND_COMBOS = {
    "2*c1 + c2": [2*w_c1[i] + w_c2[i] for i in range(8)],
    "c1 - c2": [w_c1[i] - w_c2[i] for i in range(8)],
    "c1 + 2*c2": [w_c1[i] + 2*w_c2[i] for i in range(8)],
    "c1 + c2": [w_c1[i] + w_c2[i] for i in range(8)],
    "5*T3 - 3*Y": [5*w_T3[i] - 3*w_Y[i] for i in range(8)],
    "5*T3 + 3*Y": [5*w_T3[i] + 3*w_Y[i] for i in range(8)],
    "Q - c2": [w_Q[i] - w_c2[i] for i in range(8)],
    "Q - c1 - c2": [w_Q[i] - w_c1[i] - w_c2[i] for i in range(8)],
    "heavy - light": list(w_hml),
}

Q_inv_cuts = []
T3_inv_cuts = []
Y_inv_cuts = []
c1_inv_cuts = []
c2_inv_cuts = []

for orient, ord_, tv in T_256:
    d_vals = {nm: pair8(tv, w) for nm, w in SM_ALL}
    for nm, val in d_vals.items():
        drift_distributions[nm][fr(val)] += 1
        if val == 0:
            single_inv_counts[nm] += 1
    if d_vals["Q"] == 0:
        Q_inv_cuts.append({"T": list(tv), "order": ord_, "drifts": {k: fr(v) for k, v in d_vals.items()}})
    if d_vals["T3"] == 0:
        T3_inv_cuts.append(list(tv))
    if d_vals["Y"] == 0:
        Y_inv_cuts.append(list(tv))
    if d_vals["c1"] == 0:
        c1_inv_cuts.append(list(tv))
    if d_vals["c2"] == 0:
        c2_inv_cuts.append(list(tv))

    if d_vals["c1"] == 0 and d_vals["c2"] == 0:
        pair_inv_counts["c1=0 and c2=0"] += 1
    if d_vals["T3"] == 0 and d_vals["Y"] == 0:
        pair_inv_counts["T3=0 and Y=0"] += 1
    if d_vals["Q"] == 0 and d_vals["c1"] == 0:
        pair_inv_counts["Q=0 and c1=0"] += 1
    if d_vals["Q"] == 0 and d_vals["c2"] == 0:
        pair_inv_counts["Q=0 and c2=0"] += 1
    if d_vals["Q"] == 0 and d_vals["c1"] == 0 and d_vals["c2"] == 0:
        pair_inv_counts["Q=0 and c1=0 and c2=0"] += 1

    sm_eq = [[d_vals[nm] for nm in SM_NAMES]]
    sm_dim = len(nullspace(sm_eq, 4))
    sm_dim_counts[sm_dim] += 1

    ew_c_T3 = d_vals["T3"] / pair8(w_T3, w_T3)
    ew_c_Y = d_vals["Y"] / pair8(w_Y, w_Y)
    ew_shape_counts[(fr(ew_c_T3), fr(ew_c_Y))] += 1

    for cnm, cw in CAND_COMBOS.items():
        if pair8(tv, cw) == 0:
            combo_inv_counts[cnm] += 1

# Verify CRY-255 height formula: T = -(1/2) sum mark_j * height_j (up to global sign depending on forward/backward)
# In EDGES9, marks are: node 0 (closing) = 1, nodes 1..8 = (2, 3, 4, 6, 5, 4, 3, 2).
# Here "sum mark_j * height_j * node_root_j"? No, let's check: T is a vector in E8, and wait:
# in CRY-255: "an order is a height for each node with neighbours one apart, and the day is minus half the sum of mark times height"
# Wait: each join (a, b) has an orientation, and CRY-246 says "half a signed sum of eight vectors at right angles, one for each join"!
# Let's check whether the 128 cuts with c1-c2=0 and 128 cuts with 2c1+c2=0 partition all 256 cuts:
c_combo_partition = sum(1 for _, _, tv in T_256 if (pair8(tv, [w_c1[i]-w_c2[i] for i in range(8)]) == 0) or (pair8(tv, [2*w_c1[i]+w_c2[i] for i in range(8)]) == 0))
ew_combo_partition = sum(1 for _, _, tv in T_256 if (pair8(tv, [5*w_T3[i]-3*w_Y[i] for i in range(8)]) == 0) or (pair8(tv, [5*w_T3[i]+3*w_Y[i] for i in range(8)]) == 0))

OUT["part1_label_drift"] = {
    "bipartite_F_first": p1_bip,
    "out_from_hub": p1_hub,
    "all_256_cuts": {
        "total_cuts": len(T_256),
        "dim_T_perp_intersect_SM_counts": {str(k): v for k, v in sorted(sm_dim_counts.items())},
        "single_label_invariant_counts": dict(single_inv_counts),
        "pair_label_invariant_counts": dict(pair_inv_counts),
        "drift_value_distributions": {nm: dict(sorted(c.items(), key=lambda kv: F(kv[0]))) for nm, c in drift_distributions.items()},
        "ew_projection_coeffs_(T3,Y)_counts": {str(k): v for k, v in sorted(ew_shape_counts.items())},
        "candidate_combo_invariant_counts": dict(combo_inv_counts),
        "colour_combo_partition_c1_minus_c2_or_2c1_plus_c2": c_combo_partition,
        "ew_combo_partition_5T3_pm_3Y": ew_combo_partition,
        "sample_Q_invariant_cuts": Q_inv_cuts[:6],
    },
}

# ==================================================================
# PART 2: Co-moving / relative labels off the stack
# ==================================================================
def all_8_labels(x):
    return {
        "c1": pair8(x, w_c1),
        "c2": pair8(x, w_c2),
        "T3": pair8(x, w_T3),
        "Y": pair8(x, w_Y),
        "Q": pair8(x, w_Q),
        "r_node6": pair8(x, w_r6),
        "r_node7": pair8(x, w_r7),
        "r_node8": pair8(x, w_r8),
        "r_closing": pair8(x, w_r9),
    }


def labels_fr(x):
    return {k: fr(v) for k, v in all_8_labels(x).items()}


# Pick concrete test vectors:
# Observer place p(x0) with x0 a non-zero root and x0 a non-root vector
r_e = next(v for v in R if sm_data["member"](v) == "e" and sm_data["COPY"].get(v) == (1, 0, 0))
r_u = next(v for v in R if sm_data["member"](v) == "u" and sm_data["COPY"].get(v) == (1, 0, 0) and sm_data["rows"][e8.INDEX[v]]["c"] == [1, 0])
r_nu = next(v for v in R if sm_data["member"](v) == "nu" and sm_data["COPY"].get(v) == (1, 0, 0))
r_nuc = next(v for v in R if sm_data["member"](v) == "nu^c" and sm_data["COPY"].get(v) == (1, 0, 0))

# Find a meeting v1 + v2 = v3 off the stack
# Place p(x0) at root x0 = r_nu
x0 = r_nu
h0 = pair8(x0, x0) / 2
assert h0 == 1
p0 = (x0, 1, 0)  # (x0, 1, h0 - 1) = (r_nu, 1, 0)

# Let v1 = (r_e, 1, 0) (place of electron), v2 = (r_u, 1, 0) or find v1, v2 that actually meet (pair10 = -1)
# Check pair10((x1, L1, f1), (x2, L2, f2)) = pair8(x1, x2) - L1*f2 - L2*f1
def pair10_coords(v1, v2):
    x1, L1, f1 = v1
    x2, L2, f2 = v2
    return pair8(x1, x2) - F(L1) * F(f2) - F(L2) * F(f1)


# Find a concrete pair of places v1, v2 that meet (pair10 = -1) and give a level-2 root v3
# Notice for two places (x1, 1, h1-1) and (x2, 1, h2-1), pair10 = pair8(x1, x2) - (h1-1) - (h2-1) = -1 iff pair8(x1-x2, x1-x2) = 2!
# Wait: if x1 = r_e and x2 = r_e + a_meet where pair8(r_e, a_meet) = -1 (so x2 is a root!), then both h1=1, h2=1, pair10 = pair8(x1,x2) = -1?
# No, pair8(x1, x2) = 1 -> pair10 = 1 - 0 - 0 = 1! We need pair8(x1, x2) = -1 (e.g. x2 = a_meet where pair8(x1, x2) = -1).
a_meet_e = next(r for r in R if P(r_e, r) == -1 and r != r_nu)
v1_place = (r_e, 1, 0)
v2_place = (a_meet_e, 1, 0)
assert web_square(*v1_place) == 2 and web_square(*v2_place) == 2
assert pair10_coords(v1_place, v2_place) == -1
v3_lvl2 = (tuple(a + b for a, b in zip(v1_place[0], v2_place[0])), 2, 0)
assert web_square(*v3_lvl2) == 2

# Also a body + stack meeting: B = (0, 1, 1) (M^2 = 2) + gamma = (r_e, 0, 1) -> B' = (r_e, 1, 2) (M^2 = 2)
B_small = ((0,)*8, 1, 1)
gamma_e = (r_e, 0, 1)
assert pair10_coords(B_small, gamma_e) == -1
B_after = (r_e, 1, 2)

# Shifts to test: T_bip and arbitrary non-root shift u_test
u_test = (2, -1, 0, 3, 1, -2, 0, 1)

def rel_coords(v, p_ref):
    x, L, f = v
    xr_0, L0, f0 = p_ref
    assert L0 == 1
    x0_ = tuple(F(c) for c in xr_0)
    h0_ = pair8(x0_, x0_) / 2
    x_rel = tuple(F(x[i]) - F(L) * x0_[i] for i in range(8))
    f_rel = F(f) - pair8(x, x0_) + F(L) * h0_
    return (x_rel, F(L), f_rel)


# Test 1: Relative tilt and x_rel invariance under shifts and days
rel_tilt_before = tuple(F(v1_place[0][i])/v1_place[1] - F(v2_place[0][i])/v2_place[1] for i in range(8))
int_rel_before = tuple(v2_place[1]*F(v1_place[0][i]) - v1_place[1]*F(v2_place[0][i]) for i in range(8))

for sh_name, u_sh in [("day T_bip", T_bip), ("arbitrary u_test", u_test)]:
    v1_s = shift_u(u_sh, *v1_place)
    v2_s = shift_u(u_sh, *v2_place)
    v3_s = shift_u(u_sh, *v3_lvl2)
    p0_s = shift_u(u_sh, *p0)
    assert tuple(v1_s[0][i]/v1_s[1] - v2_s[0][i]/v2_s[1] for i in range(8)) == rel_tilt_before
    assert tuple(v2_s[1]*v1_s[0][i] - v1_s[1]*v2_s[0][i] for i in range(8)) == int_rel_before
    # Check x_rel and f_rel invariance and additivity
    r1_b = rel_coords(v1_place, p0)
    r2_b = rel_coords(v2_place, p0)
    r3_b = rel_coords(v3_lvl2, p0)
    r1_a = rel_coords(v1_s, p0_s)
    r2_a = rel_coords(v2_s, p0_s)
    r3_a = rel_coords(v3_s, p0_s)
    assert r1_a == r1_b and r2_a == r2_b and r3_a == r3_b
    assert tuple(r1_a[0][i] + r2_a[0][i] for i in range(8)) == r3_a[0]
    assert r1_a[2] + r2_a[2] == r3_a[2]
    assert all_8_labels(r1_a[0]) == all_8_labels(r1_b[0])

# Test 2: What happens on B_small + gamma_e = B_after (different levels L=1 and L=0!)
rB_b = rel_coords(B_small, p0)
rg_b = rel_coords(gamma_e, p0)
rBa_b = rel_coords(B_after, p0)
assert rg_b[0] == tuple(F(c) for c in r_e)  # L=0 => x_rel == x!
assert tuple(rB_b[0][i] + rg_b[0][i] for i in range(8)) == rBa_b[0]
assert rB_b[2] + rg_b[2] == rBa_b[2]
B_day = from_e10(T9_power(to_e10(*B_small), 30))
g_day = from_e10(T9_power(to_e10(*gamma_e), 30))
Ba_day = from_e10(T9_power(to_e10(*B_after), 30))
p0_day = from_e10(T9_power(to_e10(*p0), 30))
assert rel_coords(B_day, p0_day) == rB_b
assert rel_coords(g_day, p0_day) == rg_b
assert rel_coords(Ba_day, p0_day) == rBa_b

# Test 3: Individual turns T9 inside a day (k = 1..30)
cur_v = to_e10(*v3_lvl2)
cur_p = to_e10(*p0)
x_rel_0 = rel_coords(v3_lvl2, p0)[0]
f_rel_0 = rel_coords(v3_lvl2, p0)[2]
x_rel_W = x_rel_0
turn_xrel_matches_W = True
turn_Q_changes = []
for k in range(1, 31):
    cur_v = T9_double_half(cur_v)
    cur_p = T9_double_half(cur_p)
    x_rel_W = tuple(sum(W_mat[i][j] * x_rel_W[j] for j in range(8)) for i in range(8))
    xr_k, L_k, fr_k = rel_coords(from_e10(cur_v), from_e10(cur_p))
    if xr_k != x_rel_W:
        turn_xrel_matches_W = False
    turn_Q_changes.append(fr(pair8(xr_k, w_Q)))
assert turn_xrel_matches_W
assert rel_coords(from_e10(cur_v), from_e10(cur_p))[0] == x_rel_0
assert rel_coords(from_e10(cur_v), from_e10(cur_p))[2] == f_rel_0

# Test 4: Tenth mirror s_10 on x_rel
# Case A: apply s_10 to B_after = (r_e, 1, 2) and p0 = (r_nu, 1, 0)
s10_B = from_e10(s10_op(to_e10(*B_after)))   # (r_e, 2, 1)
s10_p0 = from_e10(s10_op(to_e10(*p0)))       # (r_nu, 0, 1) -> level 0 (a stack thing!)
# Notice s10_p0 has level 0, so x - L_new * x0 with L_new=2 gives x - 2*x0 != x - 1*x0!
x_rel_raw_s10_against_x0 = tuple(F(s10_B[0][i]) - s10_B[1] * F(x0[i]) for i in range(8))
x_rel_before_s10 = rel_coords(B_after, p0)[0]
assert x_rel_raw_s10_against_x0 != x_rel_before_s10

# Also test non-root place p_nonroot with h0 = 2 (square 4): x_nr = r_e + r_nu (pair(r_e, r_nu) = 0 -> sq 4, h=2)
#Wait: check pair(r_e, r_nu) first
x_nr = next(tuple(a + b for a, b in zip(r_e, r)) for r in R if P(r_e, r) == 0)
assert pair8(x_nr, x_nr) == 4
p_nr = (x_nr, 1, 1)  # square 4 place: s10 fixes p_nr!
assert from_e10(s10_op(to_e10(*p_nr))) == (tuple(F(c) for c in x_nr), F(1), F(1))
# Even when s10 fixes p_nr, s10(B_after) = (r_e, 2, 1) changes L from 1 to 2, so x - L*x_nr STILL changes!
x_rel_nr_before = rel_coords(B_after, p_nr)[0]
x_rel_nr_after = rel_coords(s10_B, p_nr)[0]
assert x_rel_nr_before != x_rel_nr_after

# Case B: Shifted tenth mirror = mirror in p(x0) in E10!
# mirror in root p0 in E10: v -> v - pair10(v, p0) * p0
p0_e10 = to_e10(*p0)
assert stack.form(stack.C10, p0_e10) == 2


def mirror_in_p0(v10, pref10):
    c = stack.form(stack.C10, v10, pref10)
    return tuple(F(v10[k]) - F(c) * F(pref10[k]) for k in range(10))


shifted_s10_B = from_e10(mirror_in_p0(to_e10(*B_after), p0_e10))
# Check that mirror_in_p0 sends (x_rel, L, f_rel) -> (x_rel, f_rel, L)!
xr_B, L_B, fr_B = rel_coords(B_after, p0)
xr_sB, L_sB, fr_sB = rel_coords(shifted_s10_B, p0)
assert (xr_sB, L_sB, fr_sB) == (xr_B, fr_B, L_B)

# Also test charged observer p_e = (r_e, 1, 0) on B_u = (r_u, 1, 2) under raw s10
p_e_obs = (r_e, 1, 0)
B_u_test = (r_u, 1, 2)
s10_B_u = from_e10(s10_op(to_e10(*B_u_test)))  # (r_u, 2, 1)
x_rel_u_before = rel_coords(B_u_test, p_e_obs)[0]
x_rel_u_after_raw_s10 = tuple(F(s10_B_u[0][i]) - s10_B_u[1] * F(r_e[i]) for i in range(8))

OUT["part2_comoving_labels"] = {
    "observer_place_p0": {"x0_root": list(x0), "L": 1, "f": 0},
    "test_meeting_places": {
        "v1": {"x": list(v1_place[0]), "L": v1_place[1], "f": v1_place[2], "Q_raw": fr(pair8(v1_place[0], w_Q))},
        "v2": {"x": list(v2_place[0]), "L": v2_place[1], "f": v2_place[2], "Q_raw": fr(pair8(v2_place[0], w_Q))},
        "v3": {"x": list(v3_lvl2[0]), "L": v3_lvl2[1], "f": v3_lvl2[2], "Q_raw": fr(pair8(v3_lvl2[0], w_Q))},
        "relative_tilt_u1_minus_u2": frv(rel_tilt_before),
        "v1_rel_labels": labels_fr(rel_coords(v1_place, p0)[0]),
        "v2_rel_labels": labels_fr(rel_coords(v2_place, p0)[0]),
        "v3_rel_labels": labels_fr(rel_coords(v3_lvl2, p0)[0]),
    },
    "raw_Q_after_1_day_T_bip": {
        "v1_Q": fr(pair8(shift_u(T_bip, *v1_place)[0], w_Q)),
        "v2_Q": fr(pair8(shift_u(T_bip, *v2_place)[0], w_Q)),
        "v3_Q": fr(pair8(shift_u(T_bip, *v3_lvl2)[0], w_Q)),
    },
    "verified_all_shifts_and_day_invariant": True,
    "verified_additivity_across_levels": True,
    "inside_day_turns_1_to_30": {
        "x_rel_follows_W_all_30_turns": turn_xrel_matches_W,
        "returns_to_exact_x_rel_and_f_rel_at_30": True,
        "Q_rel_across_turns_1_to_30_for_v3": turn_Q_changes,
    },
    "tenth_mirror_s10": {
        "raw_s10_breaks_x_rel": True,
        "raw_s10_on_B_after_against_p0_nu_(T3,Y,Q)_before": [fr(pair8(x_rel_before_s10, w)) for w in (w_T3, w_Y, w_Q)],
        "raw_s10_on_B_after_against_p0_nu_(T3,Y,Q)_after": [fr(pair8(x_rel_raw_s10_against_x0, w)) for w in (w_T3, w_Y, w_Q)],
        "raw_s10_on_Bu_against_pe_Q_before": fr(pair8(x_rel_u_before, w_Q)),
        "raw_s10_on_Bu_against_pe_Q_after": fr(pair8(x_rel_u_after_raw_s10, w_Q)),
        "raw_s10_on_root_observer_p0_becomes_stack": [frv(s10_p0[0]), fr(s10_p0[1]), fr(s10_p0[2])],
        "square4_observer_fixed_by_s10_still_breaks_x_rel_for_f_neq_L": True,
        "shifted_tenth_mirror_in_p0_keeps_x_rel_and_swaps_L_with_f_rel": True,
        "shifted_s10_on_B_after_(L,f_rel)_before_after": [[fr(L_B), fr(fr_B)], [fr(L_sB), fr(fr_sB)]],
    },
}

# ==================================================================
# PART 3: Energy's two seats (CRY-269)
# ==================================================================
# Concrete SM roots from copy 1
sm_roots = {
    "e": r_e,
    "u": r_u,
    "nu": r_nu,
    "nu^c": r_nuc,
    "room_neutral": next(v for v in sm_data["room"] if sm_data["COPY"].get(v) is None),
}

# Concrete web bodies
body_specs = [
    ("smallest_(0,1,1)", ((0,)*8, 1, 1)),
    ("level1_u_(r_u,1,2)", (r_u, 1, 2)),
    ("level2_u_(r_u,2,2)", (r_u, 2, 2)),
    ("level2_u_light_(r_u,2,1)", (r_u, 2, 1)),
]

# On-shell absorption counts for bodies
on_shell_counts = {}
for bname, (bx, bL, bf) in body_specs:
    u_tilt = tuple(F(c) / bL for c in bx)
    M2 = web_M2(bx, bL, bf)
    eligible = []
    for idx_a, a in enumerate(R):
        m_req = pair8(u_tilt, a) + F(1, bL)
        if m_req.denominator == 1:
            m_int = int(m_req)
            gamma = (a, 0, m_int)
            B_prime = (tuple(bx[i] + a[i] for i in range(8)), bL, bf + m_int)
            assert web_M2(*B_prime) == M2
            assert pair10_coords((bx, bL, bf), gamma) == -1
            eligible.append((idx_a, m_int))
    on_shell_counts[bname] = {
        "L": bL,
        "f": bf,
        "M2": fr(M2),
        "rest_energy_M2_over_2L": fr(M2 / (2 * bL)),
        "eligible_stack_roots_out_of_240": len(eligible),
    }

# Detailed day-waiting table (D = 0, 1, 2, 5, 10) for meetings of SM roots with bodies
day_coupling_examples = []
for rname, a in sm_roots.items():
    omega_bip = pair8(a, T_bip)
    omega_hub = pair8(a, T_hub)
    # Pair with smallest body (0, 1, 1) and level-2 body (r_u, 2, 2) if eligible, else m=0 inelastic
    # Note for smallest body (0, 1, 1), ALL 240 roots are eligible on-shell at m = 1!
    bx, bL, bf = ((0,)*8, 1, 1)
    m_onshell = 1
    days_trace = []
    for D in (0, 1, 2, 5, 10):
        B_D = from_e10(T9_power(to_e10(bx, bL, bf), 30 * D))
        g_D = from_e10(T9_power(to_e10(a, 0, m_onshell), 30 * D))
        sum_before_then_D = from_e10(T9_power(to_e10(tuple(bx[i]+a[i] for i in range(8)), bL, bf + m_onshell), 30 * D))
        sum_after_D = (tuple(B_D[0][i] + g_D[0][i] for i in range(8)), B_D[1] + g_D[1], B_D[2] + g_D[2])
        assert sum_after_D == sum_before_then_D
        M2_B = web_M2(*B_D)
        M2_sum = web_M2(*sum_after_D)
        assert M2_B == 2 and M2_sum == 2
        delta_f_D = sum_after_D[2] - B_D[2]
        assert delta_f_D == m_onshell + D * omega_bip
        assert B_D[2] - bf == D * (pair8(bx, T_bip) + 15 * D * bL)
        assert g_D[2] - m_onshell == D * omega_bip
        days_trace.append({
            "D": D,
            "f_body": fr(B_D[2]),
            "f_gamma": fr(g_D[2]),
            "delta_f_absorbed": fr(delta_f_D),
            "M2_over_2L_body": fr(M2_B / (2 * bL)),
            "M2_over_2L_after": fr(M2_sum / (2 * bL)),
        })
    day_coupling_examples.append({
        "stack_root": rname,
        "Q": fr(charges.electric(a)),
        "omega_bip": fr(omega_bip),
        "omega_hub": fr(omega_hub),
        "meeting_with_(0,1,1)_at_m=1": days_trace,
    })

# Also test an off-shell / inelastic meeting with level-2 body B2 = (r_u, 2, 2) and gamma = (a, 0, 0) (m=0)
# and an on-shell meeting with B2 where pair8(r_u, a) is odd
a_onshell_B2 = next(r for r in R if P(r_u, r) == -1)
a_inelastic_B2 = next(r for r in R if P(r_u, r) == 0)
B2 = (r_u, 2, 2)  # M^2 = 6

level2_tests = {}
for label, a_test, m_test in [("on_shell_m0", a_onshell_B2, 0), ("inelastic_m0", a_inelastic_B2, 0), ("inelastic_m1", a_inelastic_B2, 1)]:
    # Wait: for a_onshell_B2 with P(r_u, a) = -1, m_req = (-1 + 1)/2 = 0!
    B2_M2 = web_M2(*B2)
    u2 = tuple(F(c) / 2 for c in r_u)
    omega = pair8(a_test, T_bip)
    trace = []
    for D in (0, 1, 3):
        B_D = from_e10(T9_power(to_e10(*B2), 30 * D))
        g_D = from_e10(T9_power(to_e10(a_test, 0, m_test), 30 * D))
        Bp_D = (tuple(B_D[0][i] + g_D[0][i] for i in range(8)), B_D[1] + g_D[1], B_D[2] + g_D[2])
        Bp_M2 = web_M2(*Bp_D)
        assert Bp_M2 - B2_M2 == 2 * 2 * (m_test - pair8(u2, a_test)) - 2
        trace.append({
            "D": D,
            "f_B": fr(B_D[2]),
            "f_gamma": fr(g_D[2]),
            "delta_f": fr(Bp_D[2] - B_D[2]),
            "M2_before": fr(B2_M2),
            "M2_after": fr(Bp_M2),
        })
    level2_tests[label] = {
        "pair(r_u, a)": fr(P(r_u, a_test)),
        "m_initial": m_test,
        "omega_bip": fr(omega),
        "days": trace,
    }

# Verify Galileo boost identity for all 240 roots as level-1 places and as stack things
galileo_places_ok = True
galileo_stack_ok = True
for a in R:
    # As level-1 place (a, 1, 0), M^2 = 2*1*0 - 2 = -2 (actually square=2, so M^2 = -2), or inside (a, 1, 2), M^2 = 2
    B_a = (a, 1, 2)
    B_a_1 = from_e10(T9_power(to_e10(*B_a), 30))
    if B_a_1[2] - B_a[2] != pair8(a, T_bip) + 15:
        galileo_places_ok = False
    g_a = (a, 0, 5)
    g_a_1 = from_e10(T9_power(to_e10(*g_a), 30))
    if g_a_1[2] - g_a[2] != pair8(a, T_bip):
        galileo_stack_ok = False
assert galileo_places_ok and galileo_stack_ok

OUT["part3_energy_two_seats"] = {
    "on_shell_absorption_counts": on_shell_counts,
    "galileo_boost_verified_all_240_places_and_stack": True,
    "sm_roots_day_coupling_with_(0,1,1)": day_coupling_examples,
    "level2_body_(r_u,2,2)_meetings": level2_tests,
}

with open("<local-path>", "w") as fp:
    json.dump(OUT, fp, indent=2)

print("=== PART 1: BIPARTITE T_bip ===")
print("SM drift/L:", OUT["part1_label_drift"]["bipartite_F_first"]["sm_drift_per_L"])
print("Room drift/L:", OUT["part1_label_drift"]["bipartite_F_first"]["room_node_drift_per_L"])
print("SM invariant coeffs:", OUT["part1_label_drift"]["bipartite_F_first"]["SM_invariant_coeffs_in_(c1,c2,T3,Y)"])
print("Room invariant coeffs:", OUT["part1_label_drift"]["bipartite_F_first"]["Room_invariant_coeffs_in_(n6,n7,n8,clos)"])

print("\n=== PART 1: OUT FROM HUB T_hub ===")
print("SM drift/L:", OUT["part1_label_drift"]["out_from_hub"]["sm_drift_per_L"])
print("Room drift/L:", OUT["part1_label_drift"]["out_from_hub"]["room_node_drift_per_L"])
print("SM invariant coeffs:", OUT["part1_label_drift"]["out_from_hub"]["SM_invariant_coeffs_in_(c1,c2,T3,Y)"])

print("\n=== PART 1: ALL 256 CUTS ===")
print("dim(T^perp intersect SM):", OUT["part1_label_drift"]["all_256_cuts"]["dim_T_perp_intersect_SM_counts"])
print("single label invariant counts:", OUT["part1_label_drift"]["all_256_cuts"]["single_label_invariant_counts"])
print("pair label invariant counts:", OUT["part1_label_drift"]["all_256_cuts"]["pair_label_invariant_counts"])
print("candidate combos:", OUT["part1_label_drift"]["all_256_cuts"]["candidate_combo_invariant_counts"])
print("EW projection counts:", OUT["part1_label_drift"]["all_256_cuts"]["ew_projection_coeffs_(T3,Y)_counts"])

print("\n=== PART 2: CO-MOVING LABELS ===")
print(json.dumps(OUT["part2_comoving_labels"], indent=2))

print("\n=== PART 3: ENERGY TWO SEATS ===")
print("On-shell counts:", json.dumps(OUT["part3_energy_two_seats"]["on_shell_absorption_counts"], indent=2))
print("SM day coupling summary:")
for row in OUT["part3_energy_two_seats"]["sm_roots_day_coupling_with_(0,1,1)"]:
    print(row["stack_root"], "Q=", row["Q"], "omega_bip=", row["omega_bip"], "omega_hub=", row["omega_hub"],
          "Delta f(D=0,1,2,10):", [d["delta_f_absorbed"] for d in row["meeting_with_(0,1,1)_at_m=1"] if d["D"] in (0, 1, 2, 10)])
