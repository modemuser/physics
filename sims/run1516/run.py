import sys
import json
import time
import itertools
from fractions import Fraction as F
from collections import Counter, defaultdict

sys.path.insert(0, "<local-path>")

from tower import e8, stack, charges, standard_model, days

t0 = time.time()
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


def pair8(u, v):
    return sum(F(u[i]) * F(C[i][j]) * F(v[j]) for i in range(8) for j in range(8))


def vadd(u, v):
    return tuple(F(a) + F(b) for a, b in zip(u, v))


def vsub(u, v):
    return tuple(F(a) - F(b) for a, b in zip(u, v))


def vscale(c, u):
    return tuple(F(c) * F(a) for a in u)


def dual_vec(form_func):
    """Find w in Q^8 such that pair8(x, w) == form_func(x) for all x."""
    y = [F(form_func(e8.node(j))) for j in range(8)]
    w = solve_linear(C, y)
    for j in range(8):
        assert pair8(e8.node(j), w) == F(form_func(e8.node(j)))
    return w


def det_mat(M):
    return e8.det(M)


# ==================================================================
# PART 1: Exact E8 charge-vector geometry
# ==================================================================
def z_gut_form(v):
    return (F(5) * charges.weak(v) - F(3) * charges.hyper_A(v)) / 8


def z_alt_form(v):
    return (F(5) * charges.weak(v) + F(3) * charges.hyper_A(v)) / 8


def bl_form(v):
    return F(charges.bl3(v), 3)


def hml_form(v):
    """heavy less light: ceiling 5 - (2/3) ceiling 3 (kept-and-persisting.md)."""
    return F(v[5]) - F(2, 3) * F(v[3])


w_c1 = tuple(F(x) for x in e8.node(0))
w_c2 = tuple(F(x) for x in e8.node(2))
w_T3 = dual_vec(charges.weak)
w_Y = dual_vec(charges.hyper_A)
w_Q = dual_vec(charges.electric)
w_Z = dual_vec(z_gut_form)
w_Z_alt = dual_vec(z_alt_form)
w_BL = dual_vec(bl_form)
w_HML = dual_vec(hml_form)

w_r6 = tuple(F(x) for x in e8.node(5))
w_r7 = tuple(F(x) for x in e8.node(6))
w_r8 = tuple(F(x) for x in e8.node(7))
w_rclos = tuple(F(-x) for x in e8.THETA)

assert w_Q == vadd(w_T3, w_Y)
assert w_Z == vsub(vscale(F(5, 8), w_T3), vscale(F(3, 8), w_Y))
assert w_Z == vsub(w_T3, vscale(F(3, 8), w_Q))
assert w_Z_alt == vadd(vscale(F(5, 8), w_T3), vscale(F(3, 8), w_Y))

CHARGE_VECS = [
    ("w_c1", w_c1),
    ("w_c2", w_c2),
    ("w_T3", w_T3),
    ("w_Y", w_Y),
    ("w_Q", w_Q),
    ("w_Z", w_Z),
    ("w_BL", w_BL),
    ("w_HML", w_HML),
    ("w_r6", w_r6),
    ("w_r7", w_r7),
    ("w_r8", w_r8),
    ("w_rclos", w_rclos),
]

gram_matrix = [
    [fr(pair8(u, v)) for _, v in CHARGE_VECS]
    for _, u in CHARGE_VECS
]

# Verify exact squared lengths and ratios
assert pair8(w_T3, w_T3) == F(1, 2)
assert pair8(w_Y, w_Y) == F(5, 6)
assert pair8(w_Q, w_Q) == F(4, 3)
assert pair8(w_Z, w_Z) == F(5, 16)
assert pair8(w_T3, w_Y) == 0
assert pair8(w_Q, w_Z) == 0
sin2_gut = pair8(w_T3, w_T3) / pair8(w_Q, w_Q)
assert sin2_gut == F(3, 8)

# Verify uniqueness of Z_GUT in span(w_T3, w_Y)
ew_orth_null = nullspace([[pair8(w_T3, w_Q), pair8(w_Y, w_Q)]], 2)
assert len(ew_orth_null) == 1
assert ew_orth_null[0] == (F(-5, 3), F(1))  # proportional to (5, -3): 5*T3 - 3*Y

# Orthogonal decomposition of w_BL and w_HML across (colour, EW, A3=blind(5), 1D room complement)
a3_basis = [
    tuple(F(x) for x in e8.node(6)),
    tuple(F(x) for x in e8.node(7)),
    tuple(F(-x) for x in e8.THETA),
]
assert set(tuple(int(x) for x in v) for v in e8.blind(5)) == {
    v for v in R if all(pair8(v, e8.node(j)) == 0 for j in range(5))
}
for av in a3_basis:
    assert all(pair8(av, e8.node(j)) == 0 for j in range(5))
G_a3 = [[pair8(a3_basis[i], a3_basis[j]) for j in range(3)] for i in range(3)]
assert det_mat(G_a3) == 4

v_1D = tuple(F(x) for x in (2, 3, 4, 6, 5, 0, 0, 0))
assert pair8(v_1D, v_1D) == 20
for sm_v in [w_c1, w_c2, w_T3, w_Y]:
    assert pair8(v_1D, sm_v) == 0
for av in a3_basis:
    assert pair8(v_1D, av) == 0

G_col = [[pair8(w_c1, w_c1), pair8(w_c1, w_c2)], [pair8(w_c2, w_c1), pair8(w_c2, w_c2)]]


def decompose_vec(vec):
    """Exact orthogonal decomposition of vec into (colour, T3, Y, A3, v_1D)."""
    col_c = solve_linear(G_col, [pair8(vec, w_c1), pair8(vec, w_c2)])
    col_v = vadd(vscale(col_c[0], w_c1), vscale(col_c[1], w_c2))
    c_T3 = pair8(vec, w_T3) / pair8(w_T3, w_T3)
    c_Y = pair8(vec, w_Y) / pair8(w_Y, w_Y)
    ew_v = vadd(vscale(c_T3, w_T3), vscale(c_Y, w_Y))
    a3_c = solve_linear(G_a3, [pair8(vec, av) for av in a3_basis])
    a3_v = (F(0),) * 8
    for ck, av in zip(a3_c, a3_basis):
        a3_v = vadd(a3_v, vscale(ck, av))
    c_1d = pair8(vec, v_1D) / pair8(v_1D, v_1D)
    v1d_part = vscale(c_1d, v_1D)
    room_v = vadd(a3_v, v1d_part)
    total = vadd(vadd(col_v, ew_v), room_v)
    assert total == tuple(F(x) for x in vec)
    return {
        "col_coeffs_(w_c1,w_c2)": col_c,
        "col_vec": col_v,
        "col_sq": pair8(col_v, col_v),
        "ew_coeffs_(w_T3,w_Y)": (c_T3, c_Y),
        "ew_vec": ew_v,
        "ew_sq": pair8(ew_v, ew_v),
        "a3_coeffs_(n7,n8,-THETA)": a3_c,
        "a3_vec": a3_v,
        "a3_sq": pair8(a3_v, a3_v),
        "v1d_coeff": c_1d,
        "v1d_vec": v1d_part,
        "v1d_sq": pair8(v1d_part, v1d_part),
        "room_vec": room_v,
        "room_sq": pair8(room_v, room_v),
    }


bl_decomp = decompose_vec(w_BL)
hml_decomp = decompose_vec(w_HML)

print("=== PART 1: Charge-vector geometry ===")
for name, vec in CHARGE_VECS:
    print(f"  {name:8s}: sq = {str(fr(pair8(vec, vec))):>6s}, dual = {frv(vec)}")
print(f"  w_T3^2 / w_Q^2 = {fr(sin2_gut)}")
print(f"  w_Z = (5/8) w_T3 - (3/8) w_Y, sq = {fr(pair8(w_Z, w_Z))}, (w_Q, w_Z) = {fr(pair8(w_Q, w_Z))}")
print(f"  w_BL  decomp: col_sq={fr(bl_decomp['col_sq'])}, ew_coeffs_(T3,Y)={frv(bl_decomp['ew_coeffs_(w_T3,w_Y)'])}, "
      f"ew_sq={fr(bl_decomp['ew_sq'])}, a3_sq={fr(bl_decomp['a3_sq'])}, v1d_coeff={fr(bl_decomp['v1d_coeff'])}, "
      f"v1d_sq={fr(bl_decomp['v1d_sq'])}, room_sq={fr(bl_decomp['room_sq'])}")
print(f"  w_HML decomp: col_sq={fr(hml_decomp['col_sq'])}, ew_coeffs_(T3,Y)={frv(hml_decomp['ew_coeffs_(w_T3,w_Y)'])}, "
      f"ew_sq={fr(hml_decomp['ew_sq'])}, a3_sq={fr(hml_decomp['a3_sq'])}, v1d_coeff={fr(hml_decomp['v1d_coeff'])}, "
      f"v1d_sq={fr(hml_decomp['v1d_sq'])}, room_sq={fr(hml_decomp['room_sq'])}")


# ==================================================================
# PART 2: Complete anatomy of ALL 256 day vectors T of EDGES9
# ==================================================================
EDGES9 = e8.EDGES + [(0, 8)]  # 8 edges; 0 is closing node on node 8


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


T_bip = (1, 0, 0, 3, 0, 2, 0, 1)
T_hub = (3, 6, 8, 15, 10, 6, 3, 1)

all_cuts = []
for orient in itertools.product((0, 1), repeat=8):
    ord_ = topo9(orient)
    tv = translation9(ord_)
    assert pair8(tv, tv) == 30
    dec = decompose_vec(tv)
    assert dec["col_sq"] == 8 and dec["ew_sq"] == 12 and dec["room_sq"] == 10
    all_cuts.append({
        "orient": orient,
        "ord": ord_,
        "tv": tv,
        "dec": dec,
        "z_kept": (pair8(tv, w_Z) == 0),
        "c_T3": fr(dec["ew_coeffs_(w_T3,w_Y)"][0]),
        "c_Y": fr(dec["ew_coeffs_(w_T3,w_Y)"][1]),
        "c1_m_c2_kept": (pair8(tv, vsub(w_c1, w_c2)) == 0),
        "c1_drift": fr(pair8(tv, w_c1)),
        "v1d_coeff": fr(dec["v1d_coeff"]),
        "hml_kept": (pair8(tv, w_HML) == 0),
    })

assert len({c["tv"] for c in all_cuts}) == 256
bip_orient = next(c["orient"] for c in all_cuts if c["tv"] == T_bip)
hub_orient = next(c["orient"] for c in all_cuts if c["tv"] == T_hub)

# Walsh-Hadamard check: T = sum_{k=0..7} s_k * u_k, s_k = +1 if o_k == 1 else -1
edge_vecs = []
for k in range(8):
    vk = tuple(
        sum(F(c["tv"][i]) * (1 if c["orient"][k] == 1 else -1) for c in all_cuts) / 256
        for i in range(8)
    )
    edge_vecs.append(vk)

is_exact_edge_sum = True
for c in all_cuts:
    pred = tuple(
        sum(edge_vecs[k][i] * (1 if c["orient"][k] == 1 else -1) for k in range(8))
        for i in range(8)
    )
    if pred != tuple(F(x) for x in c["tv"]):
        is_exact_edge_sum = False
        break

edge_gram = [[fr(pair8(edge_vecs[a], edge_vecs[b])) for b in range(8)] for a in range(8)]

ew_classes = Counter()
col_classes = Counter()
col_orth_classes = Counter()
room_splits = Counter()
a3_classes = Counter()
v1d_classes = Counter()
room_vecs_set = Counter()
col_inv_summary = Counter()
hml_inv_count = 0

for c in all_cuts:
    tv = c["tv"]
    dec = c["dec"]
    ew_classes[(c["c_T3"], c["c_Y"])] += 1
    assert c["z_kept"] ^ (pair8(tv, w_Z_alt) == 0)

    cc = dec["col_coeffs_(w_c1,w_c2)"]
    col_classes[(fr(cc[0]), fr(cc[1]))] += 1
    c_t3col = pair8(tv, w_c1) / 2
    c_h8col = pair8(tv, vadd(w_c1, vscale(2, w_c2))) / 6
    col_orth_classes[(fr(c_t3col), fr(c_h8col))] += 1

    if c["c1_m_c2_kept"]:
        col_inv_summary["c1 - c2"] += 1
    if pair8(tv, vadd(vscale(2, w_c1), w_c2)) == 0:
        col_inv_summary["2*c1 + c2"] += 1
    if pair8(tv, vadd(w_c1, vscale(2, w_c2))) == 0:
        col_inv_summary["c1 + 2*c2"] += 1
    if pair8(tv, vadd(w_c1, w_c2)) == 0:
        col_inv_summary["c1 + c2"] += 1
    if c["hml_kept"]:
        hml_inv_count += 1

    room_splits[(fr(dec["a3_sq"]), fr(dec["v1d_sq"]))] += 1
    a3_classes[tuple(fr(x) for x in dec["a3_coeffs_(n7,n8,-THETA)"])] += 1
    v1d_classes[c["v1d_coeff"]] += 1
    room_vecs_set[tuple(fr(x) for x in dec["room_vec"])] += 1


def find_linear_bit_dependence(key_name):
    matches = []
    for mask in range(1, 256):
        vals_0 = set()
        vals_1 = set()
        for c in all_cuts:
            o = c["orient"]
            par = sum(o[k] for k in range(8) if (mask >> k) & 1) & 1
            val = c[key_name]
            if par == 0:
                vals_0.add(val)
            else:
                vals_1.add(val)
        if len(vals_0) == 1 and len(vals_1) == 1 and vals_0 != vals_1:
            bits = [k for k in range(8) if (mask >> k) & 1]
            matches.append({
                "bits": bits,
                "edges": [EDGES9[k] for k in bits],
                "par0_val": next(iter(vals_0)),
                "par1_val": next(iter(vals_1)),
            })
    return matches


dep_z_kept = find_linear_bit_dependence("z_kept")
dep_c_T3 = find_linear_bit_dependence("c_T3")
dep_c_Y = find_linear_bit_dependence("c_Y")
dep_col_c1_m_c2 = find_linear_bit_dependence("c1_m_c2_kept")
dep_col_c1 = find_linear_bit_dependence("c1_drift")
dep_v1d = find_linear_bit_dependence("v1d_coeff")
dep_hml = find_linear_bit_dependence("hml_kept")

edge_vec_decomps = []
for k, vk in enumerate(edge_vecs):
    dk = decompose_vec(vk)
    edge_vec_decomps.append({
        "edge_idx": k,
        "edge": list(EDGES9[k]),
        "vec": frv(vk),
        "sq": fr(pair8(vk, vk)),
        "col_coeffs": frv(dk["col_coeffs_(w_c1,w_c2)"]),
        "col_sq": fr(dk["col_sq"]),
        "ew_coeffs_(T3,Y)": frv(dk["ew_coeffs_(w_T3,w_Y)"]),
        "ew_sq": fr(dk["ew_sq"]),
        "a3_coeffs": frv(dk["a3_coeffs_(n7,n8,-THETA)"]),
        "a3_sq": fr(dk["a3_sq"]),
        "v1d_coeff": fr(dk["v1d_coeff"]),
        "v1d_sq": fr(dk["v1d_sq"]),
    })

print("\n=== PART 2: 256 cuts of EDGES9 ===")
print(f"  is_exact_edge_sum = {is_exact_edge_sum}")
print(f"  bip_orient = {bip_orient}, hub_orient = {hub_orient}")
for ed in edge_vec_decomps:
    print(f"  edge {ed['edge_idx']} {ed['edge']}: sq={ed['sq']}, col={ed['col_coeffs']}, ew={ed['ew_coeffs_(T3,Y)']}, a3={ed['a3_coeffs']}, v1d={ed['v1d_coeff']}")
print(f"  EW classes: {dict(ew_classes)}")
print(f"  dep_z_kept: {dep_z_kept}")
print(f"  dep_c_T3: {dep_c_T3}")
print(f"  dep_c_Y: {dep_c_Y}")
print(f"  Colour classes (w_c1, w_c2): {dict(col_classes)}")
print(f"  Colour inv counts: {dict(col_inv_summary)}")
print(f"  dep_col_c1_m_c2: {dep_col_c1_m_c2}")
print(f"  dep_col_c1: {dep_col_c1}")
print(f"  Room splits (A3^2, 1D^2): {dict(room_splits)}")
print(f"  v1d_coeff classes: {dict(v1d_classes)}")
print(f"  dep_v1d: {dep_v1d}")
print(f"  hml_kept count: {hml_inv_count}/256, dep_hml: {dep_hml}")
print(f"  A3_coeffs distinct: {len(a3_classes)}, counts = {dict(a3_classes)}")


# ==================================================================
# PART 3: Exact gauge & gravitational anomaly sums across 4 copies + sectors
# ==================================================================
sm = standard_model.build()
LAB = standard_model.LAB
MIRRORS = [tuple(-x for x in t) for t in LAB]


def state_charges(v):
    c1, c2 = charges.colour(v)
    T3 = F(P(v, e8.node(1)), 2)
    Y = charges.hyper_A(v)
    Q = charges.electric(v)
    Z = z_gut_form(v)
    BL = bl_form(v)
    HML = hml_form(v)
    return {
        "c1": F(c1),
        "c2": F(c2),
        "C2_col": F(c1 * c1 + c1 * c2 + c2 * c2),
        "T3": T3,
        "Y": Y,
        "Q": Q,
        "Z_GUT": Z,
        "B_minus_L": BL,
        "HML": HML,
    }


def anomaly_sums(roots):
    sums = {
        "count": len(roots),
        "sum_Y": F(0),
        "sum_Y3": F(0),
        "sum_T3sq_Y": F(0),
        "sum_C2col_Y": F(0),
        "sum_Q": F(0),
        "sum_Q3": F(0),
        "sum_Z": F(0),
        "sum_Z3": F(0),
        "sum_T3sq_Z": F(0),
        "sum_C2col_Z": F(0),
        "sum_BL": F(0),
        "sum_BL3": F(0),
        "sum_T3sq_BL": F(0),
        "sum_C2col_BL": F(0),
        "sum_HML": F(0),
        "sum_HML3": F(0),
        "sum_T3sq_HML": F(0),
        "sum_C2col_HML": F(0),
    }
    for v in roots:
        sc = state_charges(v)
        Y, T3, C2 = sc["Y"], sc["T3"], sc["C2_col"]
        Q, Z, BL, HML = sc["Q"], sc["Z_GUT"], sc["B_minus_L"], sc["HML"]
        sums["sum_Y"] += Y
        sums["sum_Y3"] += Y ** 3
        sums["sum_T3sq_Y"] += (T3 ** 2) * Y
        sums["sum_C2col_Y"] += C2 * Y
        sums["sum_Q"] += Q
        sums["sum_Q3"] += Q ** 3
        sums["sum_Z"] += Z
        sums["sum_Z3"] += Z ** 3
        sums["sum_T3sq_Z"] += (T3 ** 2) * Z
        sums["sum_C2col_Z"] += C2 * Z
        sums["sum_BL"] += BL
        sums["sum_BL3"] += BL ** 3
        sums["sum_T3sq_BL"] += (T3 ** 2) * BL
        sums["sum_C2col_BL"] += C2 * BL
        sums["sum_HML"] += HML
        sums["sum_HML3"] += HML ** 3
        sums["sum_T3sq_HML"] += (T3 ** 2) * HML
        sums["sum_C2col_HML"] += C2 * HML
    return {k: (v if k == "count" else fr(v)) for k, v in sums.items()}


copy_anomalies = {}
copy_member_tables = {}
for idx_c, t in enumerate(LAB, 1):
    vs = [v for v in R if sm["COPY"].get(v) == t]
    assert len(vs) == 16
    copy_anomalies[f"copy_{idx_c}_{t}"] = anomaly_sums(vs)
    mem_rows = defaultdict(list)
    for v in vs:
        nm = sm["member"](v)
        sc = state_charges(v)
        mem_rows[nm].append({k: fr(val) for k, val in sc.items()})
    summary = {}
    for nm in standard_model.MEMBERS:
        distinct = sorted({(r["T3"], r["Y"], r["Q"], r["Z_GUT"], r["B_minus_L"], r["HML"]) for r in mem_rows[nm]})
        summary[nm] = [
            {"T3": d[0], "Y": d[1], "Q": d[2], "Z_GUT": d[3], "B_minus_L": d[4], "HML": d[5]}
            for d in distinct
        ]
    copy_member_tables[f"copy_{idx_c}_{t}"] = summary

mirror_anomalies = {}
for idx_c, t in enumerate(MIRRORS, 1):
    vs = [v for v in R if sm["COPY"].get(v) == t]
    assert len(vs) == 16
    mirror_anomalies[f"mirror_{idx_c}_{t}"] = anomaly_sums(vs)

sector_roots = defaultdict(list)
for r_info in sm["rows"]:
    v = R[r_info["i"]]
    sector_roots[r_info["g"]].append(v)

sector_anomalies = {}
for g_name in ["matter", "weakpair", "coltrip", "leptoquark", "slab5", "carriers", "nocharge"]:
    sector_anomalies[g_name] = anomaly_sums(sector_roots[g_name])
sector_anomalies["all_64_matter"] = anomaly_sums([v for v in R if sm["COPY"].get(v) in LAB])
sector_anomalies["all_64_mirror"] = anomaly_sums([v for v in R if sm["COPY"].get(v) in MIRRORS])
sector_anomalies["all_240_roots"] = anomaly_sums(R)


def halfF_E8(v):
    w = e8.mirror_root(e8.THETA, v)
    for j in (6, 4, 1, 2):
        w = e8.mirror_node(j, w)
    return tuple(int(x) for x in w)


def halfF_frame_step(v):
    return P(v, e8.THETA)


for v in R:
    assert halfF_E8(halfF_E8(v)) == v
    v9 = tuple(v) + (0,)
    for j in (8, 6, 4, 1, 2):
        v9 = stack.mirror(stack.C9, j, v9)
    assert stack.w_of(v9) == halfF_E8(v)
    assert stack.frame_of(v9) == halfF_frame_step(v)

halfF_delta_counts = Counter()
for idx_c, t in enumerate(LAB, 1):
    vs = [v for v in R if sm["COPY"].get(v) == t]
    for v in vs:
        w = halfF_E8(v)
        nm_v = sm["member"](v)
        t_w = sm["COPY"].get(w)
        nm_w = sm["member"](w)
        c_w = LAB.index(t_w) + 1
        sc_v = state_charges(v)
        sc_w = state_charges(w)
        d_T3 = sc_w["T3"] - sc_v["T3"]
        d_Y = sc_w["Y"] - sc_v["Y"]
        d_Q = sc_w["Q"] - sc_v["Q"]
        d_Z = sc_w["Z_GUT"] - sc_v["Z_GUT"]
        d_BL = sc_w["B_minus_L"] - sc_v["B_minus_L"]
        d_HML = sc_w["HML"] - sc_v["HML"]
        assert abs(d_Q) == 1
        key = (
            idx_c, nm_v, c_w, nm_w,
            halfF_frame_step(v),
            fr(d_T3), fr(d_Y), fr(d_Q), fr(d_Z), fr(d_BL), fr(d_HML),
        )
        halfF_delta_counts[key] += 1

halfF_summary = []
for key, cnt in sorted(halfF_delta_counts.items()):
    halfF_summary.append({
        "from_copy": key[0],
        "from_member": key[1],
        "to_copy": key[2],
        "to_member": key[3],
        "count": cnt,
        "frame_step": key[4],
        "d_T3": key[5],
        "d_Y": key[6],
        "d_Q": key[7],
        "d_Z_GUT": key[8],
        "d_BL": key[9],
        "d_HML": key[10],
    })

halfF_240_deltas = Counter()
for v in R:
    w = halfF_E8(v)
    sc_v = state_charges(v)
    sc_w = state_charges(w)
    halfF_240_deltas[(
        fr(sc_w["Q"] - sc_v["Q"]),
        fr(sc_w["Z_GUT"] - sc_v["Z_GUT"]),
        fr(sc_w["B_minus_L"] - sc_v["B_minus_L"]),
        fr(sc_w["HML"] - sc_v["HML"]),
    )] += 1

print("\n=== PART 3: Anomaly sums ===")
for k, v in copy_anomalies.items():
    print(f"  {k}: {v}")
for k, v in sector_anomalies.items():
    print(f"  sector {k:14s}: {v}")
print("  B-L (bl3/3) and HML (v5 - 2/3 v3) per member in copy 1 vs copy 4:")
for nm in standard_model.MEMBERS:
    print(f"    {nm:4s}: copy1={copy_member_tables[f'copy_1_{LAB[0]}'][nm]} | copy4={copy_member_tables[f'copy_4_{LAB[3]}'][nm]}")
print("  halfF on 64 matter roots (grouped by copy, member):")
for row in halfF_summary:
    print(f"    c{row['from_copy']} {row['from_member']:4s} -> c{row['to_copy']} {row['to_member']:4s} (x{row['count']}, df={row['frame_step']:+d}): "
          f"dT3={row['d_T3']}, dY={row['d_Y']}, dQ={row['d_Q']}, dZ={row['d_Z_GUT']}, dBL={row['d_BL']}, dHML={row['d_HML']}")


# ==================================================================
# PART 4: E13_Phi8 x-parts (b0..b3, CRY-284)
# ==================================================================
def cartan_N(N):
    M = [[0] * N for _ in range(N)]
    for i in range(8):
        for j in range(8):
            M[i][j] = e8.CARTAN[i][j]
    for i in range(N):
        M[i][i] = 2
    for i in range(8, N):
        M[i - 1][i] = M[i][i - 1] = -1
    return M


C13 = cartan_N(13)


def mirror_N(CN, idx, v):
    c = sum(CN[idx][k] * v[k] for k in range(len(v)))
    return tuple(v[k] - (c if k == idx else 0) for k in range(len(v)))


F13_0 = [2, 1, 4, 6, 8, 10, 12]
G13_0 = [0, 3, 5, 7, 9, 11]


def T13_step(v):
    for j in F13_0:
        v = mirror_N(C13, j, v)
    for j in G13_0:
        v = mirror_N(C13, j, v)
    return v


b0 = (1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0)
b1 = (1, 0, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0)
b2 = (0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, 0)
b3 = (0, 1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1, -1)

assert T13_step(b0) == b2
assert T13_step(b2) == b3
assert T13_step(b3) == b1
assert T13_step(b1) == tuple(-x for x in b0)

B13 = [b0, b1, b2, b3]
for i in range(4):
    assert sum(b * C13[r][c] * d for r, b in enumerate(B13[i]) for c, d in enumerate(B13[i])) == 4


def xpart_13(v13):
    k1 = v13[10]
    omega = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)
    c10 = tuple(v13[i] - k1 * omega[i] for i in range(10))
    return stack.xpart(c10)


e13_phi8_rows = []
cycle_vecs = [("b0", b0), ("b2", b2), ("b3", b3), ("b1", b1)]
for name, bv in cycle_vecs:
    xp = xpart_13(bv)
    sc = state_charges(xp)
    e13_phi8_rows.append({
        "name": name,
        "v13": list(bv),
        "x": list(xp),
        "x_sq": fr(pair8(xp, xp)),
        "c1": fr(sc["c1"]),
        "c2": fr(sc["c2"]),
        "T3": fr(sc["T3"]),
        "Y": fr(sc["Y"]),
        "Q": fr(sc["Q"]),
        "Z_GUT": fr(sc["Z_GUT"]),
        "B_minus_L": fr(sc["B_minus_L"]),
        "HML": fr(sc["HML"]),
    })

print("\n=== PART 4: E13_Phi8 x-parts along 8-cycle ===")
for row in e13_phi8_rows:
    print(f"  {row['name']}: x={row['x']}, sq={row['x_sq']}, c=({row['c1']},{row['c2']}), "
          f"T3={row['T3']}, Y={row['Y']}, Q={row['Q']}, Z_GUT={row['Z_GUT']}, B-L={row['B_minus_L']}, HML={row['HML']}")


OUT = {
    "meta": {
        "run": 1516,
        "date": "2026-11-28",
        "elapsed_sec": round(time.time() - t0, 4),
    },
    "part1_charge_geometry": {
        "labels": [nm for nm, _ in CHARGE_VECS],
        "duals_in_node_coords": {nm: frv(vec) for nm, vec in CHARGE_VECS},
        "gram_matrix": gram_matrix,
        "w_Z_alt": frv(w_Z_alt),
        "sin2_theta_W_textbook": fr(sin2_gut),
        "ew_orth_to_Q_nullspace_in_(T3,Y)": frv(ew_orth_null[0]),
        "w_BL_decomposition": {
            "col_coeffs_(w_c1,w_c2)": frv(bl_decomp["col_coeffs_(w_c1,w_c2)"]),
            "col_sq": fr(bl_decomp["col_sq"]),
            "ew_coeffs_(w_T3,w_Y)": frv(bl_decomp["ew_coeffs_(w_T3,w_Y)"]),
            "ew_sq": fr(bl_decomp["ew_sq"]),
            "a3_coeffs_(n7,n8,-THETA)": frv(bl_decomp["a3_coeffs_(n7,n8,-THETA)"]),
            "a3_sq": fr(bl_decomp["a3_sq"]),
            "v1d_coeff": fr(bl_decomp["v1d_coeff"]),
            "v1d_sq": fr(bl_decomp["v1d_sq"]),
            "room_sq": fr(bl_decomp["room_sq"]),
            "total_sq": fr(pair8(w_BL, w_BL)),
        },
        "w_HML_decomposition": {
            "col_coeffs_(w_c1,w_c2)": frv(hml_decomp["col_coeffs_(w_c1,w_c2)"]),
            "col_sq": fr(hml_decomp["col_sq"]),
            "ew_coeffs_(w_T3,w_Y)": frv(hml_decomp["ew_coeffs_(w_T3,w_Y)"]),
            "ew_sq": fr(hml_decomp["ew_sq"]),
            "a3_coeffs_(n7,n8,-THETA)": frv(hml_decomp["a3_coeffs_(n7,n8,-THETA)"]),
            "a3_sq": fr(hml_decomp["a3_sq"]),
            "v1d_coeff": fr(hml_decomp["v1d_coeff"]),
            "v1d_sq": fr(hml_decomp["v1d_sq"]),
            "room_sq": fr(hml_decomp["room_sq"]),
            "total_sq": fr(pair8(w_HML, w_HML)),
        },
        "v_1D": frv(v_1D),
        "v_1D_sq": fr(pair8(v_1D, v_1D)),
        "a3_basis": [frv(av) for av in a3_basis],
        "a3_gram_det": fr(det_mat(G_a3)),
    },
    "part2_256_cuts": {
        "EDGES9": [list(e) for e in EDGES9],
        "bip_orient": list(bip_orient),
        "hub_orient": list(hub_orient),
        "is_exact_signed_sum_over_edges": is_exact_edge_sum,
        "edge_vecs_decomposition": edge_vec_decomps,
        "edge_vecs_gram": edge_gram,
        "ew_coeffs_(T3,Y)_counts": {str(k): v for k, v in sorted(ew_classes.items())},
        "ew_bit_dependences": {
            "Z_GUT_kept": dep_z_kept,
            "coeff_T3": dep_c_T3,
            "coeff_Y": dep_c_Y,
        },
        "colour_coeffs_(w_c1,w_c2)_counts": {str(k): v for k, v in sorted(col_classes.items())},
        "colour_coeffs_orth_(T3col,H8col)_counts": {str(k): v for k, v in sorted(col_orth_classes.items())},
        "colour_invariant_counts": dict(col_inv_summary),
        "colour_bit_dependences": {
            "c1_minus_c2_kept": dep_col_c1_m_c2,
            "c1_drift": dep_col_c1,
        },
        "room_splits_(A3_sq,1D_sq)_counts": {str(k): v for k, v in sorted(room_splits.items())},
        "v1d_coeff_counts": dict(v1d_classes),
        "v1d_bit_dependences": dep_v1d,
        "hml_kept_count": hml_inv_count,
        "hml_bit_dependences": dep_hml,
        "a3_coeffs_(n7,n8,-THETA)_counts": {str(k): v for k, v in sorted(a3_classes.items())},
        "distinct_room_vecs_count": len(room_vecs_set),
    },
    "part3_anomalies_and_halfF": {
        "copy_anomalies": copy_anomalies,
        "mirror_anomalies": mirror_anomalies,
        "copy_member_tables": copy_member_tables,
        "sector_anomalies": sector_anomalies,
        "halfF_on_64_matter": halfF_summary,
        "halfF_on_240_deltas_(dQ,dZ,dBL,dHML)": {str(k): v for k, v in sorted(halfF_240_deltas.items())},
    },
    "part4_E13_Phi8": {
        "cycle_x_charges": e13_phi8_rows,
    },
}

with open("<local-path>", "w") as f:
    json.dump(OUT, f, indent=2)

print(f"\nDone in {OUT['meta']['elapsed_sec']}s; saved sims/run1516/results.json")
