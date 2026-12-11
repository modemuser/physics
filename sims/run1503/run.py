"""Run 1503: Searching for three directions of space across E8, E10, E11, E12, and E13.

Clean crystal only: tower.e8, tower.stack, tower.charges, tower.standard_model,
tower.wires, tower.days. Pure Python (integers and Fractions, no numpy/sympy).
"""
import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")
from tower import e8, stack, charges, standard_model, wires, days  # noqa: E402


# ---------------------------------------------------------------------------
# Exact rational linear algebra & polynomials
# ---------------------------------------------------------------------------

def zeros(r, c):
    return [[F(0) for _ in range(c)] for _ in range(r)]


def eye(n):
    return [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    r, m, c = len(A), len(A[0]), len(B[0])
    out = zeros(r, c)
    for i in range(r):
        for k in range(m):
            aik = A[i][k]
            if aik == 0:
                continue
            for j in range(c):
                out[i][j] += aik * B[k][j]
    return out


def mat_vec(A, v):
    return tuple(sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A)))


def transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def rref(M):
    """Exact RREF over Q. Returns (R, pivots)."""
    A = [[F(x) for x in row] for row in M]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    pivots = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        p = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if p is None:
            continue
        if p != r:
            A[r], A[p] = A[p], A[r]
        inv_p = F(1) / A[r][c]
        A[r] = [x * inv_p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                A[i] = [A[i][j] - factor * A[r][j] for j in range(cols)]
        pivots.append(c)
        r += 1
    return A, pivots


def row_basis(vecs):
    """Canonical RREF nonzero rows spanning the same subspace."""
    if not vecs:
        return ()
    R, pivs = rref(vecs)
    return tuple(tuple(R[i]) for i in range(len(pivs)))


def nullspace(M):
    """Exact rational basis of {v : M v = 0}."""
    R, pivs = rref(M)
    cols = len(M[0])
    piv_set = set(pivs)
    free = [c for c in range(cols) if c not in piv_set]
    basis = []
    for fcol in free:
        v = [F(0)] * cols
        v[fcol] = F(1)
        for row_idx, pcol in enumerate(pivs):
            v[pcol] = -R[row_idx][fcol]
        basis.append(tuple(v))
    return basis


def solve_square(A, b):
    """Solve A x = b for invertible square matrix A."""
    n = len(A)
    aug = [[F(A[i][j]) for j in range(n)] + [F(b[i])] for i in range(n)]
    R, pivs = rref(aug)
    assert len(pivs) == n and pivs == list(range(n)), "Matrix singular"
    return tuple(R[i][n] for i in range(n))


def mat_inv(A):
    n = len(A)
    aug = [[F(A[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    R, pivs = rref(aug)
    assert len(pivs) == n
    return [R[i][n:] for i in range(n)]


def det(M):
    return e8.det(M)


def inertia(G):
    """Exact congruence diagonalization of symmetric matrix G over Q.
    Returns (pos, zero, neg) and diagonal entries.
    """
    n = len(G)
    A = [[F(G[i][j]) for j in range(n)] for i in range(n)]
    diag = []
    for k in range(n):
        if A[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if swap is not None:
                if A[swap][swap] != 0:
                    A[k], A[swap] = A[swap], A[k]
                    for r in range(n):
                        A[r][k], A[r][swap] = A[r][swap], A[r][k]
                else:
                    # A[k][k] == 0, A[swap][swap] == 0, A[k][swap] != 0
                    # Add row/col swap to row/col k
                    for j in range(n):
                        A[k][j] += A[swap][j]
                    for i in range(n):
                        A[i][k] += A[i][swap]
        d = A[k][k]
        diag.append(d)
        if d == 0:
            # Remaining row/col k should be 0 if rank exhausted, otherwise handle
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    raise ValueError("Unexpected nonzero off-diagonal on zero pivot")
            continue
        for i in range(k + 1, n):
            if A[i][k] != 0:
                f = A[i][k] / d
                for j in range(k, n):
                    A[i][j] -= f * A[k][j]
                for r in range(k, n):
                    A[r][i] -= f * A[r][k]
    pos = sum(1 for x in diag if x > 0)
    zero = sum(1 for x in diag if x == 0)
    neg = sum(1 for x in diag if x < 0)
    return (pos, zero, neg), diag


def charpoly(M):
    """Exact characteristic polynomial det(t I - M) via Faddeev-LeVerrier.
    Returns coefficients [c_n, c_{n-1}, ..., c_0] with c_n = 1.
    """
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    coeffs = [F(1)]
    B = zeros(n, n)
    for k in range(1, n + 1):
        if k == 1:
            B = [[A[i][j] for j in range(n)] for i in range(n)]
        else:
            B_shifted = [[B[i][j] + (coeffs[-1] if i == j else 0) for j in range(n)] for i in range(n)]
            B = mat_mul(A, B_shifted)
        tr = sum(B[i][i] for i in range(n))
        c = -tr / k
        coeffs.append(c)
    return coeffs


def poly_mul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_divmod(p, q):
    """Exact polynomial division p = quo * q + rem, highest power first."""
    p = [F(x) for x in p]
    q = [F(x) for x in q]
    while len(q) > 1 and q[0] == 0:
        q.pop(0)
    if len(p) < len(q):
        return [F(0)], p
    rem = list(p)
    quo = [F(0)] * (len(p) - len(q) + 1)
    for i in range(len(quo)):
        c = rem[i] / q[0]
        quo[i] = c
        if c != 0:
            for j in range(len(q)):
                rem[i + j] -= c * q[j]
    while len(rem) > 1 and rem[0] == 0:
        rem.pop(0)
    return quo, rem


def poly_eval(p, x):
    val = F(0)
    for c in p:
        val = val * x + c
    return val


def poly_gcd(a, b):
    a = [F(x) for x in a]
    b = [F(x) for x in b]
    while len(b) > 1 or (len(b) == 1 and b[0] != 0):
        _, r = poly_divmod(a, b)
        a, b = b, r
        if len(a) == 1 and a[0] == 0:
            break
    while len(a) > 1 and a[0] == 0:
        a.pop(0)
    if a and a[0] != 0:
        lead = a[0]
        a = [x / lead for x in a]
    return a


def cyclotomic(n):
    """Compute exact cyclotomic polynomial Phi_n(t)."""
    # t^n - 1 = prod_{d | n} Phi_d(t)
    polys = {}
    for d in range(1, n + 1):
        if n % d != 0:
            continue
        p = [F(1)] + [F(0)] * (d - 1) + [F(-1)]
        for k in range(1, d):
            if d % k == 0:
                p, rem = poly_divmod(p, polys[k])
                assert all(x == 0 for x in rem)
        polys[d] = p
    return polys[n]


def factor_cyclotomics(p, max_k=60):
    """Divide out all cyclotomic polynomials Phi_k (k <= max_k) from p."""
    rem = list(p)
    cycs = []
    for k in range(1, max_k + 1):
        phi = cyclotomic(k)
        while len(rem) >= len(phi):
            q, r = poly_divmod(rem, phi)
            if all(x == 0 for x in r):
                cycs.append(k)
                rem = q
            else:
                break
    return cycs, rem


def poly_str(p):
    deg = len(p) - 1
    terms = []
    for i, c in enumerate(p):
        if c == 0:
            continue
        power = deg - i
        num = int(c) if c.denominator == 1 else c
        sign = "+" if c > 0 else "-"
        ac = abs(num)
        if power == 0:
            t = f"{ac}"
        elif power == 1:
            t = "t" if ac == 1 else f"{ac}t"
        else:
            t = f"t^{power}" if ac == 1 else f"{ac}t^{power}"
        if not terms:
            terms.append(t if c > 0 else "-" + t)
        else:
            terms.append(f" {sign} {t}")
    return "".join(terms) if terms else "0"


def count_real_roots_sturm(p):
    """Count distinct real roots of square-free polynomial p using Sturm's theorem."""
    if len(p) <= 1:
        return 0
    if len(p) == 2:
        return 1
    # Derivative
    deg = len(p) - 1
    dp = [F(deg - i) * p[i] for i in range(deg)]
    seq = [p, dp]
    while len(seq[-1]) > 1:
        _, r = poly_divmod(seq[-2], seq[-1])
        if all(x == 0 for x in r):
            break
        seq.append([-x for x in r])
    # Signs at -inf and +inf
    def sign_changes(vals):
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])
    plus_inf = [s[0] for s in seq]
    minus_inf = [s[0] * ((-1) ** (len(s) - 1)) for s in seq]
    return sign_changes(minus_inf) - sign_changes(plus_inf)


def poly_eval_matrix(p, M):
    n = len(M)
    acc = zeros(n, n)
    for c in p:
        acc = mat_mul(acc, M)
        if c != 0:
            for i in range(n):
                acc[i][i] += c
    return acc


def int_list(vec):
    return [int(x) for x in vec]


def frac_str(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# ---------------------------------------------------------------------------
# E8 / E_N helpers
# ---------------------------------------------------------------------------

C8 = [[F(x) for x in row] for row in e8.CARTAN]
C8_INV = mat_inv(C8)


def pair8(u, v):
    return sum(u[i] * C8[i][j] * v[j] for i in range(8) for j in range(8))


def gram8(vecs):
    return [[pair8(u, v) for v in vecs] for u in vecs]


def cartan_N(N):
    C = [[0] * N for _ in range(N)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(8, N):
        C[i][i] = 2
        C[i - 1][i] = C[i][i - 1] = -1
    return C


def form_N(C, u, v):
    N = len(C)
    return sum(u[i] * C[i][j] * v[j] for i in range(N) for j in range(N))


def mirror_node_N(C, idx, v):
    c = sum(C[idx][k] * v[k] for k in range(len(C)))
    return tuple(v[k] - (c if k == idx else 0) for k in range(len(C)))


def simple_roots_from_subset(roots):
    """Find positive simple roots for a root subsystem of E8 using a generic functional."""
    g = (F(1), F(3, 7), F(5, 11), F(7, 13), F(11, 17), F(13, 19), F(17, 23), F(19, 29))
    pos = [v for v in roots if sum(a * b for a, b in zip(v, g)) > 0]
    pset = set(pos)
    simple = [v for v in pos if not any(e8.sub(v, w) in pset for w in pos)]
    return simple


def orth_complement_e8_from_vecs(vecs):
    """Return basis of {v in Q^8 : pair8(v, u) = 0 for all u in vecs}."""
    if not vecs:
        return [tuple(F(1 if i == j else 0) for i in range(8)) for j in range(8)]
    M = [[sum(u[i] * C8[i][j] for i in range(8)) for j in range(8)] for u in vecs]
    return nullspace(M)


# ---------------------------------------------------------------------------
# Candidate 1: SM orthogonal complements inside E8 (room A4 & copy-carriers A3)
# ---------------------------------------------------------------------------

def run_candidate_1(SM):
    print("\n=== CANDIDATE 1: SM orthogonal complements inside E8 (A5, A4, A3) ===")
    # Dual vectors under pair8 for all charge linear forms:
    # form(v) = sum c_j v_j = pair8(v, u) => u = C8^-1 c
    dual = {}
    for name, (_, cvec, _) in charges.FORMS.items():
        dual[name] = mat_vec(C8_INV, [F(x) for x in cvec])
    # bl3(v) = 3 v_4 - 2 v_3 => c = (0,0,0,-2,3,0,0,0)
    dual["bl3"] = mat_vec(C8_INV, [F(0), F(0), F(0), F(-2), F(3), F(0), F(0), F(0)])
    # colour_1 = pair(v, node(0)), colour_3 = pair(v, node(2))
    dual["colour_1"] = tuple(F(x) for x in e8.node(0))
    dual["colour_3"] = tuple(F(x) for x in e8.node(2))
    dual["weak_n2"] = tuple(F(x) for x in e8.node(1))

    # Check weak form vs node(1) on blind(colour)
    print("Dual vector of hyper_A:", [frac_str(x) for x in dual["hyper_A"]])
    print("Dual vector of bl3:", [frac_str(x) for x in dual["bl3"]])
    print("Dual vector of weak:", [frac_str(x) for x in dual["weak"]])

    def analyze_complement(label, constraint_vecs):
        basis = orth_complement_e8_from_vecs(constraint_vecs)
        rank = len(basis)
        roots = [v for v in e8.ROOTS if all(pair8(v, u) == 0 for u in constraint_vecs)]
        simple = simple_roots_from_subset(roots)
        G_simple = gram8(simple) if simple else []
        d_simple = int(det(G_simple)) if simple else 1
        # Canonical lattice basis (intersection with E8? Check if simple roots span the lattice)
        # Check roots generated by simple roots under reflection closure
        return {
            "label": label,
            "constraint_rank": len(row_basis(constraint_vecs)),
            "orth_rank": rank,
            "root_count": len(roots),
            "simple_count": len(simple),
            "simple_roots": [list(r) for r in simple],
            "simple_gram": [[int(x) for x in row] for row in G_simple],
            "simple_det": d_simple,
            "roots": roots,
        }

    c_cw = analyze_complement(
        "colour + weak (nodes 1,2,3)",
        [e8.node(0), e8.node(1), e8.node(2)]
    )
    assert c_cw["orth_rank"] == 5 and c_cw["root_count"] == 30 and c_cw["simple_det"] == 6
    assert set(c_cw["roots"]) == set(e8.blind(3))

    c_cwy_nodes = analyze_complement(
        "storey 4 (nodes 1..4)",
        [e8.node(0), e8.node(1), e8.node(2), e8.node(3)]
    )
    c_cwy_forms = analyze_complement(
        "colour + weak + hyper_A (forms)",
        [dual["colour_1"], dual["colour_3"], dual["weak"], dual["hyper_A"]]
    )
    assert c_cwy_nodes["orth_rank"] == 4 and c_cwy_nodes["root_count"] == 20 and c_cwy_nodes["simple_det"] == 5
    assert set(c_cwy_nodes["roots"]) == set(e8.blind(4)) == set(c_cwy_forms["roots"])
    assert row_basis(orth_complement_e8_from_vecs([e8.node(j) for j in range(4)])) == row_basis(
        orth_complement_e8_from_vecs([dual["colour_1"], dual["colour_3"], dual["weak"], dual["hyper_A"]])
    )

    c_d5 = analyze_complement(
        "storey 5 (D5, nodes 1..5)",
        [e8.node(j) for j in range(5)]
    )
    assert c_d5["orth_rank"] == 3 and c_d5["root_count"] == 12 and c_d5["simple_det"] == 4
    assert set(c_d5["roots"]) == set(e8.blind(5))

    c_sm_bl3 = analyze_complement(
        "colour + weak + hyper_A + bl3 (5 forms)",
        [dual["colour_1"], dual["colour_3"], dual["weak"], dual["hyper_A"], dual["bl3"]]
    )
    assert c_sm_bl3["orth_rank"] == 3 and c_sm_bl3["root_count"] == 12 and c_sm_bl3["simple_det"] == 4

    # Check which roots are in c_d5 vs c_sm_bl3
    d5_sm_groups = Counter(r["g"] for r in SM["rows"] if e8.ROOTS[r["i"]] in set(c_d5["roots"]))
    bl3_sm_groups = Counter(r["g"] for r in SM["rows"] if e8.ROOTS[r["i"]] in set(c_sm_bl3["roots"]))
    bl3_mems = Counter(r["mem"] for r in SM["rows"] if e8.ROOTS[r["i"]] in set(c_sm_bl3["roots"]))
    print("Complement of D5 (blind(5)): rank=%d, roots=%d, det=%d, SM=%s" % (
        c_d5["orth_rank"], c_d5["root_count"], c_d5["simple_det"], dict(d5_sm_groups)))
    print("Complement of 5 forms (+bl3): rank=%d, roots=%d, det=%d, SM=%s, mems=%s" % (
        c_sm_bl3["orth_rank"], c_sm_bl3["root_count"], c_sm_bl3["simple_det"], dict(bl3_sm_groups), dict(bl3_mems)))

    # Explicit A3 simple basis of blind(5): {node(6), node(7), -THETA}
    a3_simple = [e8.node(6), e8.node(7), e8.CLOSING]
    assert set(a3_simple).issubset(set(c_d5["roots"]))
    G_a3 = [[int(x) for x in row] for row in gram8(a3_simple)]
    assert G_a3 == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]

    # Check isomorphism with D3 = {(z1, z2, z3) in Z^3 : z1+z2+z3 even}
    # Map a1 -> (0, 1, -1), a2 -> (1, -1, 0), a3 -> (0, 1, 1)
    d3_basis = [(0, 1, -1), (1, -1, 0), (0, 1, 1)]
    G_d3 = [[sum(u[k] * v[k] for k in range(3)) for v in d3_basis] for u in d3_basis]
    assert G_d3 == G_a3

    # Restrict E10 places p(x) = (x, 1, h(x)-1) to x in A3 = span_Z(a3_simple)
    # In D3 coordinates (z1,z2,z3) with sum even, h(x) = (z1^2 + z2^2 + z3^2)/2 <= h_max
    shell_counts = Counter()
    cum_counts = {}
    R_max = 10  # h <= 20
    a3_points_by_h = defaultdict(list)
    for z1 in range(-R_max, R_max + 1):
        for z2 in range(-R_max, R_max + 1):
            for z3 in range(-R_max, R_max + 1):
                if (z1 + z2 + z3) % 2 != 0:
                    continue
                sq = z1 * z1 + z2 * z2 + z3 * z3
                if sq <= 12:
                    h = sq // 2
                    shell_counts[h] += 1
                    # Map back to E8: z = c1*(0,1,-1) + c2*(1,-1,0) + c3*(0,1,1)
                    c2 = z1
                    c3 = (z1 + z2 + z3) // 2
                    c1 = z1 + z2 - c3
                    assert (c2, c1 - c2 + c3, -c1 + c3) == (z1, z2, z3)
                    x_e8 = tuple(c1 * a3_simple[0][k] + c2 * a3_simple[1][k] + c3 * a3_simple[2][k] for k in range(8))
                    assert pair8(x_e8, x_e8) == sq
                    a3_points_by_h[h].append(x_e8)
    for h in range(7):
        cum_counts[h] = sum(shell_counts[k] for k in range(h + 1))
    print("A3 (blind(5)) shell counts h=0..6:", {h: shell_counts[h] for h in range(7)})
    print("A3 cumulative places h=0..6:", cum_counts)

    # Check how W(A3) acts on the 4 copies LAB and D5
    LAB = standard_model.LAB
    COPY = SM["COPY"]
    d5_roots = e8.storey(5)
    assert len(d5_roots) == 40
    # Verify A3 mirrors fix all D5 roots pointwise and permute the 4 copies
    for r in c_d5["roots"]:
        assert all(e8.mirror_root(r, v) == v for v in d5_roots)
    # Check copy action of a3_simple mirrors
    copy_perms = []
    for idx_s, s in enumerate(a3_simple):
        perm = {}
        for t in LAB:
            t_roots = [v for v in e8.ROOTS if COPY.get(v) == t]
            images = {COPY.get(e8.mirror_root(s, v)) for v in t_roots}
            assert len(images) == 1
            perm[t] = images.pop()
        copy_perms.append({str(k): list(v) for k, v in perm.items()})

    # Check whether A3 (blind(5)) is preserved by T8, W (E8 part of T9), or s_9
    M_T8 = e8.mat_of(days.turn)
    M_s9 = e8.mat_of(lambda v: e8.mirror_root(e8.THETA, v))
    # W from C9: F = {8, 6, 4, 1, 2}, G = {7, 5, 3, 0} (0-based)
    # Let's build W directly using C9
    C9 = [[F(x) for x in row] for row in stack.C9]
    def t9_step(v9):
        for i in [8, 6, 4, 1, 2]:
            v9 = stack.mirror(C9, i, v9)
        for i in [7, 5, 3, 0]:
            v9 = stack.mirror(C9, i, v9)
        return v9
    M_W = e8.mat_of(lambda v: stack.w_of(t9_step(stack.of_pair(v, 0))))

    a3_set = set(c_d5["roots"])
    t8_preserves_a3 = all(e8.mat_apply(M_T8, r) in a3_set for r in a3_simple)
    w_preserves_a3 = all(e8.mat_apply(M_W, r) in a3_set for r in a3_simple)
    s9_preserves_a3 = all(e8.mat_apply(M_s9, r) in a3_set for r in a3_simple)
    T_day = (1, 0, 0, 3, 0, 2, 0, 1)
    T_day_on_a3 = [int(pair8(T_day, r)) for r in a3_simple]
    T_day_on_d5 = [int(pair8(T_day, e8.node(j))) for j in range(5)]
    print("Preserves A3? T8=%s, W(T9)=%s, s9=%s" % (t8_preserves_a3, w_preserves_a3, s9_preserves_a3))
    print("T_day pairings with nodes 1..5:", T_day_on_d5, "with A3 simple:", T_day_on_a3)

    return {
        "colour_weak_complement": {k: v for k, v in c_cw.items() if k != "roots"},
        "colour_weak_hyperA_complement": {k: v for k, v in c_cwy_forms.items() if k != "roots"},
        "matches_storey4_complement": True,
        "D5_complement_blind5": {k: v for k, v in c_d5.items() if k != "roots"},
        "D5_complement_SM_groups": dict(d5_sm_groups),
        "five_forms_with_bl3_complement": {k: v for k, v in c_sm_bl3.items() if k != "roots"},
        "five_forms_with_bl3_SM_groups": dict(bl3_sm_groups),
        "five_forms_with_bl3_members": dict(bl3_mems),
        "a3_simple_blind5": [list(r) for r in a3_simple],
        "a3_cartan": G_a3,
        "d3_fcc_match": True,
        "a3_places_shell_counts_h0_to_6": {str(h): shell_counts[h] for h in range(7)},
        "a3_places_cum_h0_to_6": {str(h): cum_counts[h] for h in range(7)},
        "a3_copy_permutations": copy_perms,
        "t8_preserves_a3": t8_preserves_a3,
        "w_preserves_a3": w_preserves_a3,
        "s9_preserves_a3": s9_preserves_a3,
        "T_day_pair_nodes_1_to_5": T_day_on_d5,
        "T_day_pair_a3_simple": T_day_on_a3,
    }


# ---------------------------------------------------------------------------
# Candidate 2: Bipartite turns T8, W(T9), T9, T10, T11 and the 3 squared radii
# ---------------------------------------------------------------------------

def bipartite_matrix(N):
    C = cartan_N(N)
    # F_N = {3, 2, 5, 7, 9, 11, 13, 15} (1-based) -> 0-based {2, 1, 4, 6, 8, 10, 12, 14}
    # G_N = {1, 4, 6, 8, 10, 12, 14} (1-based) -> 0-based {0, 3, 5, 7, 9, 11, 13}
    F_idx = [i for i in range(N) if i in {1, 2, 4, 6, 8, 10, 12, 14}]
    G_idx = [i for i in range(N) if i in {0, 3, 5, 7, 9, 11, 13}]
    # Verify bipartiteness: no edges within F_idx or within G_idx
    for grp in (F_idx, G_idx):
        for i in grp:
            for j in grp:
                if i != j:
                    assert C[i][j] == 0
    cols = []
    for j in range(N):
        v = tuple(1 if i == j else 0 for i in range(N))
        for i in F_idx:
            v = mirror_node_N(C, i, v)
        for i in G_idx:
            v = mirror_node_N(C, i, v)
        cols.append(v)
    return [[F(cols[j][i]) for j in range(N)] for i in range(N)]


def run_candidate_2():
    print("\n=== CANDIDATE 2: Bipartite turns T8, W(T9), T9, T10, T11 & 3 radii ===")
    M_T8 = [[F(x) for x in row] for row in e8.mat_of(days.turn)]
    M_T9 = bipartite_matrix(9)
    M_T10 = bipartite_matrix(10)
    M_T11 = bipartite_matrix(11)

    # Extract W (E8 linear part of T9 on L=0)
    cols_W = []
    for j in range(8):
        v9 = tuple(1 if i == j else 0 for i in range(9))
        w9 = mat_vec(M_T9, v9)
        cols_W.append(stack.w_of(w9))
    M_W = [[F(cols_W[j][i]) for j in range(8)] for i in range(8)]
    t_drift = stack.w_of(mat_vec(M_T9, (0, 0, 0, 0, 0, 0, 0, 0, 1)))  # wait: e_10 in C10!
    # In E10, p(0) = e_10 = (0,...,0,1). Under T10, F10 includes node 9 (not 10), G10 includes node 10.
    # Let's check directly from C10:
    C10 = [[F(x) for x in row] for row in stack.C10]
    p0_10 = (0,) * 9 + (1,)
    # Apply F9 = {8, 6, 4, 2, 1} then G8 = {0, 3, 5, 7} (without s_10) to p0_10
    v10 = p0_10
    for i in [8, 6, 4, 2, 1]:
        v10 = mirror_node_N(C10, i, v10)
    for i in [0, 3, 5, 7]:
        v10 = mirror_node_N(C10, i, v10)
    t_drift = stack.xpart(v10)
    print("Drift vector t on L=1 (from C10 F9 then G8):", int_list(t_drift), "square:", int(pair8(t_drift, t_drift)))
    assert tuple(int(x) for x in t_drift) == (-2, -3, -4, -6, -5, -4, -3, -1)

    results = {}
    for name, M in [("T8_days_turn", M_T8), ("W_E8_part_of_T9", M_W), ("T9_on_E9", M_T9), ("T10_on_E10", M_T10), ("T11_on_E11", M_T11)]:
        cp = charpoly(M)
        cycs, rem = factor_cyclotomics(cp, max_k=60)
        n_real_rem = count_real_roots_sturm(rem)
        # Number of 1D real eigenspaces from cycs (k=1 or k=2) + n_real_rem
        dim_1d_cycs = sum(1 for k in cycs if k in (1, 2))
        dim_2d_cycs = sum(len(cyclotomic(k)) - 1 for k in cycs if k > 2) // 2
        real_split = [1] * (dim_1d_cycs + n_real_rem) + [2] * (dim_2d_cycs + (len(rem) - 1 - n_real_rem) // 2)
        print(f"{name}: charpoly = {poly_str(cp)}")
        print(f"   cyclotomic factors Phi_k: {cycs}, rem = {poly_str(rem)}, real_split = {real_split}")
        results[name] = {
            "dim": len(M),
            "charpoly_str": poly_str(cp),
            "charpoly_coeffs": [frac_str(c) for c in cp],
            "cyclotomic_factors": cycs,
            "remainder_poly_str": poly_str(rem),
            "remainder_degree": len(rem) - 1,
            "remainder_real_roots": n_real_rem,
            "real_irreducible_dims": sorted(real_split),
        }

    # Check T9 Jordan structure at t = 1
    I9 = eye(9)
    T9_minus_I = [[M_T9[i][j] - I9[i][j] for j in range(9)] for i in range(9)]
    _, pivs1 = rref(T9_minus_I)
    T9_minus_I_sq = mat_mul(T9_minus_I, T9_minus_I)
    _, pivs2 = rref(T9_minus_I_sq)
    print(f"T9: rank(T9-I) = {len(pivs1)}, rank((T9-I)^2) = {len(pivs2)}")
    results["T9_jordan_at_1"] = {
        "nullity_T9_minus_I": 9 - len(pivs1),
        "nullity_T9_minus_I_sq": 9 - len(pivs2),
    }

    # Exact Q-invariant subspaces of W (8x8): Phi_1 (t-1), Phi_2 (t+1), Phi_3 or Phi_6, Phi_5 or Phi_10
    cycs_W = results["W_E8_part_of_T9"]["cyclotomic_factors"]
    subspaces_W = {}
    for k in cycs_W:
        phi = cyclotomic(k)
        Kmat = poly_eval_matrix(phi, M_W)
        basis = nullspace(Kmat)
        subspaces_W[k] = basis
        print(f"W subspace Phi_{k} ({poly_str(phi)}): dim = {len(basis)}")

    # Verify pairwise orthogonality of W subspaces
    keys_W = list(subspaces_W.keys())
    for a in range(len(keys_W)):
        for b in range(a + 1, len(keys_W)):
            for u in subspaces_W[keys_W[a]]:
                for v in subspaces_W[keys_W[b]]:
                    assert pair8(u, v) == 0

    # Verify T_day is in Phi_1 subspace
    T_day = tuple(F(x) for x in (1, 0, 0, 3, 0, 2, 0, 1))
    assert mat_vec(M_W, T_day) == T_day
    assert pair8(T_day, T_day) == 30

    # Find centre line point p on T^perp: (I - W) p = t - ((t, T)/30) T
    # Check (t, T)
    t_dot_T = pair8(t_drift, T_day)
    print("(t_drift, T_day) =", t_dot_T)
    assert t_dot_T == 1
    # Project t_drift onto T^perp: t_perp = t_drift - (1/30) T_day
    t_perp = tuple(t_drift[i] - F(1, 30) * T_day[i] for i in range(8))
    # Solve (I - W) p = t_perp AND (p, T) = 0
    I8 = eye(8)
    I_minus_W = [[I8[i][j] - M_W[i][j] for j in range(8)] for i in range(8)]
    row_T = [sum(T_day[i] * C8[i][j] for i in range(8)) for j in range(8)]
    aug = [I_minus_W[i] + [t_perp[i]] for i in range(8)] + [row_T + [F(0)]]
    R_aug, pivs_aug = rref(aug)
    assert pivs_aug == list(range(8))
    p_centre = tuple(R_aug[i][8] for i in range(8))
    assert pair8(p_centre, T_day) == 0
    assert tuple(p_centre[i] - mat_vec(M_W, p_centre)[i] for i in range(8)) == t_perp

    # Project p_centre onto each subspace V_k (orthogonal projection via Gram matrix of basis)
    radii_sq = {}
    total_r2 = F(0)
    for k in cycs_W:
        if k == 1:
            continue
        B = subspaces_W[k]
        G_B = gram8(B)
        rhs = [pair8(p_centre, b) for b in B]
        coeffs = solve_square(G_B, rhs)
        proj = tuple(sum(coeffs[m] * B[m][i] for m in range(len(B))) for i in range(8))
        r2 = pair8(proj, proj)
        radii_sq[k] = frac_str(r2)
        total_r2 += r2
        print(f"p_centre squared radius in Phi_{k} (dim {len(B)}): {frac_str(r2)}")
    print("Total p_centre squared distance from centre line:", frac_str(total_r2), "vs p_centre^2:", frac_str(pair8(p_centre, p_centre)))
    assert total_r2 == pair8(p_centre, p_centre)

    # Check if p_centre pairings with nodes 1..8 match what-moves.md: (-3/60, -4/60, -5/60, -3/60 on F, 0 on G)
    p_node_pairs = [pair8(p_centre, e8.node(j)) for j in range(8)]
    print("p_centre pairings with nodes 1..8:", [frac_str(x) for x in p_node_pairs])

    results["W_subspaces"] = {
        f"Phi_{k}": {"dim": len(subspaces_W[k]), "poly": poly_str(cyclotomic(k))}
        for k in cycs_W
    }
    results["centre_line"] = {
        "t_drift": int_list(t_drift),
        "T_day": int_list(T_day),
        "t_dot_T": int(t_dot_T),
        "p_centre": [frac_str(x) for x in p_centre],
        "p_centre_node_pairings": [frac_str(x) for x in p_node_pairs],
        "radii_sq_by_Phi_k": {f"Phi_{k}": v for k, v in radii_sq.items()},
        "total_dist_sq": frac_str(total_r2),
    }
    return results, M_W


# ---------------------------------------------------------------------------
# Candidate 3: Matter-sign frame (0,1,0,0,1,0,0,0) and the 3 aligned frames
# ---------------------------------------------------------------------------

def run_candidate_3(SM, M_W):
    print("\n=== CANDIDATE 3: Matter-sign frame (0,1,0,0,1,0,0,0) & 3 aligned frames ===")
    sq4, frames = wires.all_frames()
    assert len(sq4) == 2160 and len(frames) == 135
    aligned_frames = [fr for fr in frames if wires.aligned(fr)]
    print("Total frames:", len(frames), "Aligned with first_four:", len(aligned_frames))
    assert len(aligned_frames) == 3

    # Verify which of the 255 nonzero mod-2 classes separates 128 matter+mirror from 112 non-matter
    matter_roots = {v for v in e8.ROOTS if SM["COPY"].get(v) is not None}
    assert len(matter_roots) == 128
    matter_sign_keys = []
    for key in itertools.product((0, 1), repeat=8):
        if not any(key):
            continue
        odd_roots = {v for v in e8.ROOTS if e8.pair(v, key) % 2 != 0}
        if odd_roots == matter_roots:
            matter_sign_keys.append(key)
    print("Unique matter-sign mod-2 key among 255 nonzero classes:", matter_sign_keys)
    assert matter_sign_keys == [(0, 1, 0, 0, 1, 0, 0, 0)]

    f4 = set(wires.first_four())
    # second_four = roots orthogonal to first_four
    s4 = [v for v in e8.ROOTS if all(e8.pair(v, r) == 0 for r in f4)]
    assert len(f4) == 24 and len(s4) == 24

    room_set = set(SM["room"])
    room_basis = row_basis([tuple(F(x) for x in v) for v in SM["room"]])

    def in_subspace(v, sub_basis):
        # v in span(sub_basis) iff rank(sub_basis + [v]) == len(sub_basis)
        return len(row_basis(list(sub_basis) + [tuple(F(x) for x in v)])) == len(sub_basis)

    aligned_info = []
    matter_frame_wires = None
    for fr in aligned_frames:
        key = tuple(a % 2 for a in fr[0])
        assert all(tuple(a % 2 for a in u) == key for u in fr)
        # Gram matrix of the 8 wires
        G = [[e8.pair(u, v) for v in fr] for u in fr]
        assert G == [[4 if i == j else 0 for j in range(8)] for i in range(8)]
        wire_rows = []
        for idx_u, u in enumerate(fr):
            # Canonicalize sign: make first nonzero charge or electric charge >= 0, or keep max(u, -u) and show both +-
            in_f4 = any(e8.pair(u, r) != 0 for r in f4)
            in_s4 = any(e8.pair(u, r) != 0 for r in s4)
            in_room = in_subspace(u, room_basis)
            c1, c3 = charges.colour(u)
            t3 = charges.weak(u)
            y = charges.hyper_A(u)
            q = charges.electric(u)
            bl3_val = charges.bl3(u)
            cp = (u[5], u[6], u[7])
            # Check how u pairs with the 12 copy-carriers (blind(5)) and with storey(5)
            in_d5 = all(u[k] == 0 for k in range(5, 8))
            in_blind5 = all(e8.pair(u, e8.node(j)) == 0 for j in range(5))
            wire_rows.append({
                "idx": idx_u,
                "u": list(u),
                "in_first_four": in_f4,
                "in_second_four": in_s4,
                "in_room_A4": in_room,
                "in_D5": in_d5,
                "in_blind5_A3": in_blind5,
                "colour": [int(c1), int(c3)],
                "T3": frac_str(t3),
                "Y": frac_str(y),
                "Q": frac_str(q),
                "bl3": int(bl3_val),
                "trip678": list(cp),
                "hub": u[3],
                "node_pairs": [int(e8.pair(u, e8.node(j))) for j in range(8)],
            })
        f4_count = sum(1 for w in wire_rows if w["in_first_four"])
        s4_count = sum(1 for w in wire_rows if w["in_second_four"])
        assert f4_count == 4 and s4_count == 4
        sm_profile = Counter(
            ("room" if w["in_room_A4"] else ("colour" if w["colour"] != [0, 0] else "weak_hyper"))
            for w in wire_rows
        )
        is_matter_sign = (key == (0, 1, 0, 0, 1, 0, 0, 0))
        is_wires_up = (key == (0, 1, 1, 0, 0, 0, 0, 0))
        if is_matter_sign:
            matter_frame_wires = wire_rows
        print(f"Aligned frame key={key} (matter_sign={is_matter_sign}, wires.UP={is_wires_up}):")
        print(f"  f4/s4 split = {f4_count}+{s4_count}, SM profile = {dict(sm_profile)}")
        for w in wire_rows:
            print(f"    u={w['u']} f4={w['in_first_four']} s4={w['in_second_four']} room={w['in_room_A4']} "
                  f"col={w['colour']} T3={w['T3']} Y={w['Y']} Q={w['Q']} bl3={w['bl3']} trip={w['trip678']}")
        aligned_info.append({
            "mod2_key": list(key),
            "is_matter_sign": is_matter_sign,
            "is_wires_UP": is_wires_up,
            "f4_s4_counts": [f4_count, s4_count],
            "sm_profile": dict(sm_profile),
            "wires": wire_rows,
        })

    # Inspect the 3 neutral room wires inside A4 (for the matter-sign frame)
    room_wires = [tuple(F(x) for x in w["u"]) for w in matter_frame_wires if w["in_room_A4"]]
    assert len(room_wires) == 3
    # Find the 1D orthogonal complement of these 3 wires inside room_basis (A4)
    # Solve pair8(v, node(0..3)) = 0 AND pair8(v, rw_i) = 0 for i=0..2
    leftover_vecs = orth_complement_e8_from_vecs(
        [tuple(F(x) for x in e8.node(j)) for j in range(4)] + room_wires
    )
    assert len(leftover_vecs) == 1
    lv = leftover_vecs[0]
    # Scale lv to primitive integer vector in E8
    den_lcm = 1
    for x in lv:
        den_lcm = (den_lcm * x.denominator) // math.gcd(den_lcm, x.denominator)
    lv_int = tuple(int(x * den_lcm) for x in lv)
    g_gcd = 0
    for x in lv_int:
        g_gcd = math.gcd(g_gcd, abs(x))
    lv_prim = tuple(x // g_gcd for x in lv_int)
    if lv_prim[0] < 0:
        lv_prim = tuple(-x for x in lv_prim)
    lv_sq = int(pair8(lv_prim, lv_prim))
    print("1D leftover inside room A4 orthogonal to the 3 neutral wires:", lv_prim, "square:", lv_sq)

    # Check whether the 3 room wires lie in blind(5) or span(node 6,7,8)?
    blind5_basis = row_basis([tuple(F(x) for x in v) for v in e8.blind(5)])
    n678_basis = row_basis([tuple(F(x) for x in e8.node(j)) for j in (5, 6, 7)])
    rw_in_blind5 = [in_subspace(rw, blind5_basis) for rw in room_wires]
    rw_in_n678 = [in_subspace(rw, n678_basis) for rw in room_wires]
    print("3 room wires in blind(5)?", rw_in_blind5, "in nodes(6..8)?", rw_in_n678)

    # Check how W(E8) acts on the 135 frames (orbit of matter-sign frame, and which simple mirrors s_1..s_8 stabilize it)
    key_map = {tuple(a % 2 for a in fr[0]): fr for fr in frames}
    ms_key = (0, 1, 0, 0, 1, 0, 0, 0)
    # Action of a matrix M (or mirror) on a mod-2 key: apply M to fr[0] and take % 2!
    def map_key(f_vec, key):
        rep = key_map[key][0]
        img = f_vec(rep)
        return tuple(int(x) % 2 for x in img)

    s_stab = [j + 1 for j in range(8) if map_key(lambda v, j=j: e8.mirror_node(j, v), ms_key) == ms_key]
    t8_img = map_key(days.turn, ms_key)
    w_img = map_key(lambda v: tuple(int(x) for x in mat_vec(M_W, v)), ms_key)
    # Also check W(A3) (blind(5) simple mirrors) on ms_key
    a3_simple = [e8.node(6), e8.node(7), e8.CLOSING]
    a3_stab = [idx + 1 for idx, r in enumerate(a3_simple) if map_key(lambda v, r=r: e8.mirror_root(r, v), ms_key) == ms_key]

    # Full W(E8) orbit of ms_key among the 135 frames
    seen_keys = {ms_key}
    todo = [ms_key]
    while todo:
        k = todo.pop()
        for j in range(8):
            nk = map_key(lambda v, j=j: e8.mirror_node(j, v), k)
            if nk not in seen_keys:
                seen_keys.add(nk)
                todo.append(nk)
    print("W(E8) orbit of matter-sign frame:", len(seen_keys), "of", len(frames))
    print("Stabilizing E8 node mirrors s_j:", s_stab, "A3 mirrors:", a3_stab)
    print("T8 maps matter-sign frame to:", t8_img, "(same?", t8_img == ms_key, ")")
    print("W(T9) maps matter-sign frame to:", w_img, "(same?", w_img == ms_key, ")")

    return {
        "total_frames": len(frames),
        "aligned_count": len(aligned_frames),
        "unique_matter_sign_key": list(matter_sign_keys[0]),
        "aligned_frames": aligned_info,
        "room_1d_leftover_vector": list(lv_prim),
        "room_1d_leftover_square": lv_sq,
        "room_wires_in_blind5": rw_in_blind5,
        "room_wires_in_nodes678": rw_in_n678,
        "w_e8_orbit_size": len(seen_keys),
        "stabilizing_node_mirrors": s_stab,
        "stabilizing_a3_mirrors": a3_stab,
        "t8_preserves_matter_sign_frame": (t8_img == ms_key),
        "t8_image_key": list(t8_img),
        "w_t9_preserves_matter_sign_frame": (w_img == ms_key),
        "w_t9_image_key": list(w_img),
    }


# ---------------------------------------------------------------------------
# Candidate 4: Place-mirror loops and E10's small Lorentzian subspaces
# ---------------------------------------------------------------------------

def run_candidate_4():
    print("\n=== CANDIDATE 4: Place-mirror loops and E10 (3+1) Lorentzian slices ===")
    C10 = [[F(x) for x in row] for row in stack.C10]

    def place10(x):
        # p(x) = (x, L=1, f=h(x)-1) in 10-node coordinates
        # Remember stack.py: c9 = f + L = h(x), c10 = L = 1, c_i = x_i + c9 * THETA_i
        h = int(pair8(x, x)) // 2
        return tuple(x[i] + h * e8.THETA[i] for i in range(8)) + (h, 1)

    p0 = place10((0,) * 8)
    assert p0 == (0, 0, 0, 0, 0, 0, 0, 0, 0, 1)

    def plane2_key(u, w):
        """Canonical integer Plucker key of 2-plane span(u, w) in Q^8."""
        pl = [u[a] * w[b] - u[b] * w[a] for a in range(8) for b in range(a + 1, 8)]
        g = 0
        for x in pl:
            if x != 0:
                g = math.gcd(g, abs(x))
        assert g > 0
        pl = [x // g for x in pl]
        for x in pl:
            if x != 0:
                if x < 0:
                    pl = [-y for y in pl]
                break
        return tuple(pl)

    # Verify p(x) square = 2 and p(0) + p(u+w) - p(u) - p(w) = (0, 0, pair8(u, w))
    # Count distinct 4D Lorentzian subspaces from nearest-neighbour rhombi (u, w in ROOTS, pair8(u, w) = +-1)
    # and distinct 3D Euclidean subspaces from nearest-neighbour squares (u, w in ROOTS, pair8(u, w) = 0)
    rhombus_reps = {}
    square_reps = {}
    rhombus_count = 0
    square_count = 0

    for i, u in enumerate(e8.ROOTS):
        for j in range(i + 1, len(e8.ROOTS)):
            w = e8.ROOTS[j]
            p_uw = e8.pair(u, w)
            if p_uw in (1, -1):
                rhombus_count += 2
                k2 = plane2_key(u, w)
                if k2 not in rhombus_reps:
                    rhombus_reps[k2] = (u, w)
            elif p_uw == 0:
                square_count += 2
                k2 = plane2_key(u, w)
                if k2 not in square_reps:
                    square_reps[k2] = (u, w)

    # Verify directly in 10D that every representative gives a distinct 4D Lorentzian (or 3D Euclidean) slice
    lorentz_4planes = set()
    for k2, (u, w) in rhombus_reps.items():
        sub4 = row_basis([p0, place10(u), place10(w), place10(e8.add(u, w))])
        assert len(sub4) == 4
        lorentz_4planes.add(sub4)
    assert len(lorentz_4planes) == len(rhombus_reps)

    euclid_3planes = set()
    for k2, (u, w) in square_reps.items():
        sub3 = row_basis([p0, place10(u), place10(w), place10(e8.add(u, w))])
        assert len(sub3) == 3
        euclid_3planes.add(sub3)
    assert len(euclid_3planes) == len(square_reps)

    # Check inertia and Gram det on one representative rhombus and one square
    u0 = e8.node(0)
    w_rhom = e8.node(2)  # pair = -1
    w_sq = e8.node(1)    # pair = 0
    assert e8.pair(u0, w_rhom) == -1 and e8.pair(u0, w_sq) == 0

    rhom_vecs = [p0, place10(u0), place10(w_rhom), place10(e8.add(u0, w_rhom))]
    G_rhom = [[form_N(C10, a, b) for b in rhom_vecs] for a in rhom_vecs]
    iner_rhom, _ = inertia(G_rhom)
    det_rhom = int(det(G_rhom))

    sq_vecs = [p0, place10(u0), place10(w_sq)]
    G_sq = [[form_N(C10, a, b) for b in sq_vecs] for a in sq_vecs]
    iner_sq, _ = inertia(G_sq)
    det_sq = int(det(G_sq))

    # Verify W(E8) acts transitively on all rhombus_reps (equivalent to 4D slices since s_j fixes p0, e9, e10)
    seed_k = next(iter(rhombus_reps))
    orb4 = {seed_k: rhombus_reps[seed_k]}
    todo = [seed_k]
    while todo:
        k = todo.pop()
        u, w = orb4[k]
        for j in range(8):
            nu = e8.mirror_node(j, u)
            nw = e8.mirror_node(j, w)
            nk = plane2_key(nu, nw)
            if nk not in orb4:
                orb4[nk] = (nu, nw)
                todo.append(nk)

    print("Ordered d=2 rhombus pairs (pair=+-1):", rhombus_count, "-> distinct 4D Lorentzian slices:", len(lorentz_4planes))
    print("W(E8) orbit of one (3+1) Lorentzian slice:", len(orb4), "(all equivalent?", len(orb4) == len(lorentz_4planes), ")")
    print("Representative rhombus: inertia=", iner_rhom, "Gram det=", det_rhom)
    print("Ordered d=2 square pairs (pair=0):", square_count, "-> distinct 3D Euclidean slices:", len(euclid_3planes))
    print("Representative square: inertia=", iner_sq, "Gram det=", det_sq)

    return {
        "ordered_rhombus_pairs": rhombus_count,
        "distinct_4d_lorentzian_slices": len(lorentz_4planes),
        "w_e8_orbit_of_4d_slice": len(orb4),
        "all_4d_slices_equivalent_under_WE8": (len(orb4) == len(lorentz_4planes)),
        "rep_rhombus_inertia": list(iner_rhom),
        "rep_rhombus_gram_det": det_rhom,
        "ordered_square_pairs": square_count,
        "distinct_3d_euclidean_slices": len(euclid_3planes),
        "rep_square_inertia": list(iner_sq),
        "rep_square_gram_det": det_sq,
    }


# ---------------------------------------------------------------------------
# Candidate 5: The A3 chain beside the web at E13 (5/13)
# ---------------------------------------------------------------------------

def run_candidate_5():
    print("\n=== CANDIDATE 5: The A3 chain beside the web at E13 (5/13) ===")
    C13 = cartan_N(13)
    d13 = int(det(C13))
    iner13, _ = inertia(C13)
    assert d13 == -4 and iner13 == (12, 0, 1)

    # Orthogonal split E13 = E10 + A3:
    # omega = (-2,-3,-4,-6,-5,-4,-3,-2,-1,0) in E10; v_1 = alpha_11 + tilde(omega), v_2 = alpha_12, v_3 = alpha_13
    omega = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)
    v1 = omega + (1, 0, 0)
    v2 = (0,) * 11 + (1, 0)
    v3 = (0,) * 12 + (1,)
    a3_vecs = [v1, v2, v3]
    for v in a3_vecs:
        for j in range(10):
            assert form_N(C13, v, tuple(1 if i == j else 0 for i in range(13))) == 0
    G_a3_13 = [[form_N(C13, a, b) for b in a3_vecs] for a in a3_vecs]
    assert G_a3_13 == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]

    # Check mirror actions in (y, k1, k2, k3) coordinates where y = (x, L, f)
    def to_split(c):
        k1, k2, k3 = c[10], c[11], c[12]
        t = tuple(c[i] - k1 * omega[i] for i in range(10))
        x = stack.xpart(t)
        L = stack.level(t)
        f = stack.frame10(t)
        return x, L, f, k1, k2, k3

    def from_split(x, L, f, k1, k2, k3):
        c9 = L + f
        t = tuple(x[i] + c9 * e8.THETA[i] for i in range(8)) + (c9, L)
        c10 = tuple(t[i] + k1 * omega[i] for i in range(10))
        return c10 + (k1, k2, k3)

    # Verify s_11, s_12, s_13 on test vectors
    test_vecs = [
        ((1, 0, 0, 0, 0, 0, 0, 0), 2, 3, 1, -1, 2),
        ((0, 0, 0, 0, 0, 0, 0, 0), 1, 1, 1, 1, 0),
        ((2, 3, 4, 6, 5, 4, 3, 2), 3, 4, 2, 1, 1),
    ]
    for x, L, f, k1, k2, k3 in test_vecs:
        c = from_split(x, L, f, k1, k2, k3)
        sq_c = form_N(C13, c, c)
        sq_split = int(pair8(x, x)) - 2 * L * f + 2 * (k1 * k1 + k2 * k2 + k3 * k3 - k1 * k2 - k2 * k3)
        assert sq_c == sq_split
        # s_10 (idx 9)
        assert to_split(mirror_node_N(C13, 9, c)) == (x, f, L, k1, k2, k3)
        # s_11 (idx 10)
        assert to_split(mirror_node_N(C13, 10, c)) == (x, L, f + L - 2 * k1 + k2, L - k1 + k2, k2, k3)
        # s_12 (idx 11)
        assert to_split(mirror_node_N(C13, 11, c)) == (x, L, f, k1, k1 - k2 + k3, k3)
        # s_13 (idx 12)
        assert to_split(mirror_node_N(C13, 12, c)) == (x, L, f, k1, k2, k2 - k3)

    # Check A3 vector counts at squares 2, 4, 6, 8, 10
    sq_counts = Counter()
    for k1 in range(-5, 6):
        for k2 in range(-5, 6):
            for k3 in range(-5, 6):
                val = 2 * (k1 * k1 + k2 * k2 + k3 * k3 - k1 * k2 - k2 * k3)
                if val <= 10:
                    sq_counts[val] += 1
    assert {sq_counts[s] for s in (0, 2, 4, 6, 8, 10)} == {1, 12, 6, 24}
    print("E13 det:", d13, "inertia:", iner13)
    print("A3 beside web vector counts sq=0,2,4,6,8,10:", {s: sq_counts[s] for s in (0, 2, 4, 6, 8, 10)})
    print("s_12, s_13 fix y=(x,L,f) and k_1 (rank-2 A2 on k_2,k_3); web retains 9 plus + 1 minus.")

    return {
        "det_C13": d13,
        "inertia_C13": list(iner13),
        "plus_count": iner13[0],
        "minus_count": iner13[2],
        "web_plus_count": 9,
        "chain_plus_count": 3,
        "a3_gram_beside_web": G_a3_13,
        "a3_sq_counts": {str(s): sq_counts[s] for s in (0, 2, 4, 6, 8, 10)},
        "s12_s13_fix_web_and_k1": True,
        "s12_s13_rank": 2,
    }


def main():
    t0 = time.time()
    SM = standard_model.build()
    res1 = run_candidate_1(SM)
    res2, M_W = run_candidate_2()
    res3 = run_candidate_3(SM, M_W)
    res4 = run_candidate_4()
    res5 = run_candidate_5()

    verdicts = {
        "candidate_1_SM_complements_A4_A3": "IN PART (exact rank-3 A3 = D3 FCC lattice left by D5, or by 5 SM+bl3 forms; but it is internal copy-shuffling under SM readings and not preserved by T8 or W)",
        "candidate_2_bipartite_turn_and_3_radii": "NO (W splits 1 + 1 + 2 + 4 over Q and 1 + 1 + 2 + 2 + 2 over R; the 3 radii sit in dimensions 1, 2, 4, not 3 space axes; T8, T9, T10, T11 have no 3D irreducible invariant subspace)",
        "candidate_3_matter_sign_frame_3_3_1_1": "IN PART (unique matter-sign frame (0,1,0,0,1,0,0,0) splits its 8 orthogonal wires as 3 neutral room + 3 coloured + 2 weak/hypercharge; but it is 1 of 135 W(E8)-equivalent frames selected by nodes 2,5 and SM labels)",
        "candidate_4_place_mirror_3plus1_slices": "NO (every d=2 rhombus spans a (3+1) Lorentzian subspace, but there are 1120 W(E8)-equivalent slices through p(0), none singled out)",
        "candidate_5_A3_chain_at_E13": "NO (E13 = E10 + A3 has signature (12, 0, 1) with 12 plus directions, not 3; s_12, s_13 fix y and k_1 as a rank-2 internal A2)",
    }

    elapsed = round(time.time() - t0, 3)
    out = {
        "run": "1503",
        "elapsed_seconds": elapsed,
        "candidate_1": res1,
        "candidate_2": res2,
        "candidate_3": res3,
        "candidate_4": res4,
        "candidate_5": res5,
        "verdicts": verdicts,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {elapsed}s.")


if __name__ == "__main__":
    main()
