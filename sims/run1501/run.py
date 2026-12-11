"""Run 1501: The mirror ladder E13 to E15 (5/13, 4/14, 3/15).

Clean crystal only: tower.e8, tower.stack, pure Python stdlib (integers and Fractions).
Floats are used ONLY when formatting approximate real roots/eigenvalues for display.
"""
import sys
import json
import time
from fractions import Fraction as F
from collections import deque

sys.path.insert(0, "<local-path>")
from tower import e8, stack

OMEGA = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)  # web (0, 0, -1)
THETA = e8.THETA


# ---------------------------------------------------------------- Diagram C_N and form
def cartan(n):
    """Exact N x N Cartan matrix of C_N (E8 + nodes 9..N along the long arm)."""
    C = [[0] * n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(n):
        C[i][i] = 2
    for i in range(7, n - 1):
        C[i][i + 1] = C[i + 1][i] = -1
    return C


def edges_of(n):
    ed = list(e8.EDGES)
    for i in range(8, n):
        ed.append((i, i + 1))
    return ed


def form(C, v, w=None):
    w = v if w is None else w
    n = len(v)
    return sum(v[i] * C[i][j] * w[j] for i in range(n) for j in range(n))


def pair_node(C, i, v):
    return sum(C[i][j] * v[j] for j in range(len(v)))


def mirror_vec(C, i, v):
    p = pair_node(C, i, v)
    return tuple(v[j] - (p if j == i else 0) for j in range(len(v)))


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    return [[sum(A[i][r] * B[r][j] for r in range(k)) for j in range(m)] for i in range(n)]


def mat_vec(A, v):
    return tuple(sum(row[j] * v[j] for j in range(len(v))) for row in A)


def mat_det(M):
    """Exact integer/Fraction determinant."""
    A = [[F(x) for x in row] for row in M]
    n = len(A)
    d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        piv = A[c][c]
        for r in range(c + 1, n):
            fac = A[r][c] / piv
            if fac != 0:
                for j in range(c, n):
                    A[r][j] -= fac * A[c][j]
    return d


def symmetric_inertia(M):
    """Exact (n_pos, n_zero, n_neg) inertia of symmetric matrix M by congruence."""
    A = [[F(x) for x in row] for row in M]
    n = len(A)
    pos = zero = neg = 0
    i = 0
    while i < n:
        if A[i][i] != 0:
            piv = A[i][i]
            if piv > 0:
                pos += 1
            else:
                neg += 1
            for r in range(i + 1, n):
                fac = A[r][i] / piv
                if fac != 0:
                    for c in range(i, n):
                        A[r][c] -= fac * A[i][c]
                    for r2 in range(i + 1, n):
                        A[r2][r] -= fac * A[r2][i]  # keep symmetry below i
            # Cleaner full congruent elimination:
            i += 1
        else:
            # Look for nonzero diagonal entry in i..n-1
            p = next((r for r in range(i + 1, n) if A[r][r] != 0), None)
            if p is not None:
                A[i], A[p] = A[p], A[i]
                for r in range(n):
                    A[r][i], A[r][p] = A[r][p], A[r][i]
                continue
            # All diagonal entries i..n-1 are 0; look for off-diagonal A[i][p] != 0
            p = next((r for r in range(i + 1, n) if A[i][r] != 0), None)
            if p is None:
                zero += 1
                i += 1
            else:
                # Congruent transform adding row/col p to row/col i makes A[i][i] = 2*A[i][p] != 0
                for c in range(n):
                    A[i][c] += A[p][c]
                for r in range(n):
                    A[r][i] += A[r][p]
                continue
    return (pos, zero, neg)


def symmetric_inertia_clean(M):
    """Clean exact congruent diagonalization for symmetric matrix M."""
    A = [[F(x) for x in row] for row in M]
    n = len(A)
    pos = zero = neg = 0
    for i in range(n):
        if A[i][i] == 0:
            p = next((r for r in range(i + 1, n) if A[r][r] != 0), None)
            if p is not None:
                A[i], A[p] = A[p], A[i]
                for r in range(n):
                    A[r][i], A[r][p] = A[r][p], A[r][i]
            else:
                # Find any nonzero entry in submatrix i..n-1
                found = None
                for r in range(i, n):
                    for c in range(r + 1, n):
                        if A[r][c] != 0:
                            found = (r, c)
                            break
                    if found:
                        break
                if found is None:
                    zero += 1
                    continue
                r, c = found
                if r != i:
                    A[i], A[r] = A[r], A[i]
                    for k in range(n):
                        A[k][i], A[k][r] = A[k][r], A[k][i]
                    if c == i:
                        c = r
                # Now A[i][c] != 0 and A[i][i] == A[c][c] == 0
                for k in range(n):
                    A[i][k] += A[c][k]
                for k in range(n):
                    A[k][i] += A[k][c]
        piv = A[i][i]
        if piv > 0:
            pos += 1
        elif piv < 0:
            neg += 1
        else:
            zero += 1
            continue
        # Symmetric elimination of row i and col i
        for r in range(i + 1, n):
            fac = A[r][i] / piv
            if fac != 0:
                for c in range(i + 1, n):
                    A[r][c] -= fac * A[i][c]
                A[r][i] = F(0)
                A[i][r] = F(0)
    return (pos, zero, neg)


# ---------------------------------------------------------------- Split (y, k)
def y_to_vec10(x, L, f):
    t8 = L + f
    t9 = L
    return tuple(x[i] + t8 * THETA[i] for i in range(8)) + (t8, t9)


def yk_to_vecN(x, L, f, k):
    t = y_to_vec10(x, L, f)
    k1 = k[0] if k else 0
    c10 = tuple(t[i] + k1 * OMEGA[i] for i in range(10))
    return c10 + tuple(k)


def vecN_to_yk(c):
    k = tuple(c[10:])
    k1 = k[0] if k else 0
    t = tuple(c[i] - k1 * OMEGA[i] for i in range(10))
    L = t[9]
    f = t[8] - t[9]
    x = tuple(t[i] - t[8] * THETA[i] for i in range(8))
    return (x, L, f), k


def web_square(x, L, f):
    return e8.pair(x, x) - 2 * L * f


def A_m_form(k):
    m = len(k)
    return 2 * sum(v * v for v in k) - 2 * sum(k[i] * k[i + 1] for i in range(m - 1))


# ---------------------------------------------------------------- Exact real-root test
def is_real_root(C, c):
    """Exact Kac-Moody height-reduction test for a square-2 vector in C_N.

    Returns (bool_is_root, reason_str).
    """
    n = len(C)
    if form(C, c) != 2:
        return False, "not_square_2"
    if all(v == 0 for v in c):
        return False, "zero"
    has_pos = any(v > 0 for v in c)
    has_neg = any(v < 0 for v in c)
    if has_pos and has_neg:
        return False, "mixed_sign_initial"
    cur = tuple(-v for v in c) if has_neg else tuple(c)

    steps = 0
    while True:
        s = sum(cur)
        if s == 1 and all(v in (0, 1) for v in cur):
            return True, "reached_simple"
        pos_nodes = [i for i in range(n) if pair_node(C, i, cur) > 0]
        if not pos_nodes:
            return False, "no_positive_pairing"
        # Pick lowest-index node with positive pairing
        i = pos_nodes[0]
        nxt = mirror_vec(C, i, cur)
        if any(v < 0 for v in nxt):
            return False, "mixed_sign_on_reduction"
        if sum(nxt) >= s:
            return False, "height_did_not_drop"
        cur = nxt
        steps += 1
        if steps > 10000:
            raise RuntimeError("Reduction loop exceeded 10000 steps")


# ---------------------------------------------------------------- Part 1: A_m enumeration
def enumerate_Am(m, max_sq=10):
    """Exhaustively enumerate all k in Z^m with 0 < A_m(k) <= max_sq.

    Uses A_m(k) = k_1^2 + (k_1 - k_2)^2 + ... + (k_{m-1} - k_m)^2 + k_m^2 <= max_sq.
    """
    results = []

    def backtrack(idx, prev, partial_sum, cur):
        if idx == m:
            total = partial_sum + prev * prev
            if 0 < total <= max_sq:
                results.append((total, tuple(cur)))
            return
        # Need partial_sum + (prev - val)^2 <= max_sq
        rem = max_sq - partial_sum
        max_step = int(rem ** 0.5)
        for val in range(prev - max_step, prev + max_step + 1):
            d = prev - val
            nsum = partial_sum + d * d
            if nsum <= max_sq:
                cur.append(val)
                backtrack(idx + 1, val, nsum, cur)
                cur.pop()

    backtrack(0, 0, 0, [])
    return results


# ---------------------------------------------------------------- Part 3: Characteristic poly & Sturm
def faddeev_leverrier(T):
    """Exact integer characteristic polynomial det(tI - T) = sum_{k=0}^n a_k t^{n-k}.

    Returns coefficients [a_0, a_1, ..., a_n] from highest power t^n down to constant term.
    """
    n = len(T)
    I_n = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    M = [[0] * n for _ in range(n)]
    coeffs = [1]  # a_0 = 1
    for k in range(1, n + 1):
        # M_k = T * M_{k-1} + a_{k-1} * I
        if k == 1:
            M = [row[:] for row in I_n]
        else:
            TM = mat_mul(T, M)
            a_prev = coeffs[-1]
            M = [[TM[i][j] + (a_prev if i == j else 0) for j in range(n)] for i in range(n)]
        TM_next = mat_mul(T, M)
        tr = sum(TM_next[i][i] for i in range(n))
        assert tr % k == 0, f"Non-integer Faddeev coefficient at k={k}"
        a_k = -tr // k
        coeffs.append(a_k)
    return coeffs


def poly_eval(p, x):
    acc = 0
    for c in p:
        acc = acc * x + c
    return acc


def poly_divmod_exact(p, q):
    """Exact integer/Fraction polynomial division p = quot * q + rem (highest degree first)."""
    p = [F(c) for c in p]
    q = [F(c) for c in q]
    while len(q) > 1 and q[0] == 0:
        q.pop(0)
    deg_p = len(p) - 1
    deg_q = len(q) - 1
    if deg_p < deg_q:
        return [F(0)], p
    rem = p[:]
    quot = [F(0)] * (deg_p - deg_q + 1)
    for i in range(deg_p - deg_q + 1):
        fac = rem[i] / q[0]
        quot[i] = fac
        if fac != 0:
            for j in range(len(q)):
                rem[i + j] -= fac * q[j]
    # trim leading zeros from rem
    while len(rem) > 1 and rem[0] == 0:
        rem.pop(0)
    return quot, rem


def poly_to_int(p):
    assert all(c.denominator == 1 for c in p)
    return [c.numerator for c in p]


def poly_deriv(p):
    n = len(p) - 1
    return [p[i] * (n - i) for i in range(n)]


def sturm_chain(p):
    """Sturm sequence of square-free polynomial p (highest degree first, Fractions)."""
    p0 = [F(c) for c in p]
    p1 = poly_deriv(p0)
    chain = [p0, p1]
    while len(chain[-1]) > 1:
        _, r = poly_divmod_exact(chain[-2], chain[-1])
        if all(c == 0 for c in r):
            break
        chain.append([-c for c in r])
    return chain


def sturm_variations(chain, x):
    vals = []
    for p in chain:
        v = poly_eval(p, x)
        if v != 0:
            vals.append(1 if v > 0 else -1)
    return sum(1 for i in range(len(vals) - 1) if vals[i] != vals[i + 1])


def poly_gcd(a, b):
    a = [F(c) for c in a]
    b = [F(c) for c in b]
    while any(c != 0 for c in b):
        _, r = poly_divmod_exact(a, b)
        a, b = b, r
    if a[0] != 0:
        lead = a[0]
        a = [c / lead for c in a]
    return a


def squarefree_part(p):
    g = poly_gcd(p, poly_deriv(p))
    q, _ = poly_divmod_exact(p, g)
    return q


def find_largest_real_root(p_int, tol_exp=30):
    """Use Sturm isolation + exact Fraction bisection to find all real roots > 0 and isolate largest."""
    sf = squarefree_part(p_int)
    chain = sturm_chain(sf)
    # Cauchy bound on roots: 1 + max |a_i / a_0|
    bound = F(1 + max(abs(c) for c in p_int[1:]) // abs(p_int[0]))
    total_real = sturm_variations(chain, -bound) - sturm_variations(chain, bound)
    pos_real = sturm_variations(chain, F(0)) - sturm_variations(chain, bound)
    above_1 = sturm_variations(chain, F(1)) - sturm_variations(chain, bound)
    # Isolate the largest root in (1, bound)
    lo, hi = F(1), bound
    # Ensure exact single root in (lo, hi)
    while sturm_variations(chain, lo) - sturm_variations(chain, hi) > 1:
        mid = (lo + hi) / 2
        if sturm_variations(chain, mid) - sturm_variations(chain, hi) >= 1:
            lo = mid
        else:
            hi = mid
    # Narrow until poly_eval changes sign cleanly at endpoints (avoid endpoint root)
    while poly_eval(sf, lo) == 0:
        lo += F(1, 10**6)
    while poly_eval(sf, hi) == 0:
        hi -= F(1, 10**6)
    v_lo = poly_eval(sf, lo)
    target = F(1, 10**tol_exp)
    while hi - lo > target:
        mid = (lo + hi) / 2
        v_mid = poly_eval(sf, mid)
        if v_mid == 0:
            lo = hi = mid
            break
        if (v_lo > 0) == (v_mid > 0):
            lo = mid
            v_lo = v_mid
        else:
            hi = mid
    return {
        "total_real_roots_distinct": total_real,
        "positive_real_roots_distinct": pos_real,
        "roots_above_1": above_1,
        "lo_num": lo.numerator,
        "lo_den": lo.denominator,
        "hi_num": hi.numerator,
        "hi_den": hi.denominator,
        "approx_float": float((lo + hi) / 2),
    }


def nullspace_int(M):
    """Exact integer basis for the nullspace of integer matrix M."""
    A = [[F(x) for x in row] for row in M]
    rows = len(A)
    cols = len(A[0])
    pivots = []
    r = 0
    for c in range(cols):
        p = next((rr for rr in range(r, rows) if A[rr][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        piv = A[r][c]
        A[r] = [x / piv for x in A[r]]
        for rr in range(rows):
            if rr != r and A[rr][c] != 0:
                fac = A[rr][c]
                A[rr] = [A[rr][j] - fac * A[r][j] for j in range(cols)]
        pivots.append((r, c))
        r += 1
    piv_cols = {c for _, c in pivots}
    free_cols = [c for c in range(cols) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [F(0)] * cols
        vec[fc] = F(1)
        for pr, pc in pivots:
            vec[pc] = -A[pr][fc]
        # clear denominators
        from math import gcd
        lcm = 1
        for x in vec:
            lcm = lcm * x.denominator // gcd(lcm, x.denominator)
        ivec = [(x * lcm).numerator for x in vec]
        # normalize sign: first nonzero > 0
        first_nz = next((x for x in ivec if x != 0), 1)
        if first_nz < 0:
            ivec = [-x for x in ivec]
        basis.append(ivec)
    return basis


def format_poly(coeffs):
    n = len(coeffs) - 1
    terms = []
    for i, c in enumerate(coeffs):
        if c == 0:
            continue
        deg = n - i
        if deg == 0:
            s = f"{abs(c)}"
        elif deg == 1:
            s = "t" if abs(c) == 1 else f"{abs(c)}*t"
        else:
            s = f"t^{deg}" if abs(c) == 1 else f"{abs(c)}*t^{deg}"
        if not terms:
            terms.append(s if c > 0 else f"-{s}")
        else:
            terms.append(f"+ {s}" if c > 0 else f"- {s}")
    return " ".join(terms) if terms else "0"


def cyclotomic_polys(max_k=45):
    """Exact cyclotomic polynomials Phi_k for k = 1..max_k via divisor division."""
    cy = {}
    for k in range(1, max_k + 1):
        p = [F(1)] + [F(0)] * (k - 1) + [F(-1)]
        for d in range(1, k):
            if k % d == 0:
                p, rem = poly_divmod_exact(p, cy[d])
                assert all(x == 0 for x in rem)
        cy[k] = p
    out = {}
    for k, p in cy.items():
        name = f"Phi_{k}"
        if k == 1:
            name = "Phi_1 (t-1)"
        elif k == 2:
            name = "Phi_2 (t+1)"
        out[name] = poly_to_int(p)
    return out


# ---------------------------------------------------------------- Part 4: Diagram naming
def classify_component(nodes, edges_sub, inertia, det_val):
    k = len(nodes)
    pos, zero, neg = inertia
    if neg == 0 and zero == 0:
        kind = "finite"
    elif neg == 0 and zero > 0:
        kind = "affine"
    else:
        kind = "indefinite"

    adj = {u: [] for u in nodes}
    for u, v in edges_sub:
        adj[u].append(v)
        adj[v].append(u)
    degs = sorted(len(adj[u]) for u in nodes)
    if k == 1:
        name = "A1"
    elif max(degs) <= 2:
        # tree of max degree <= 2 is A_k
        name = f"A{k}"
    else:
        branch_nodes = [u for u in nodes if len(adj[u]) >= 3]
        if len(branch_nodes) == 1 and len(adj[branch_nodes[0]]) == 3:
            b = branch_nodes[0]
            arms = []
            for nb in adj[b]:
                cnt = 1
                prev, cur = b, nb
                while True:
                    nxts = [w for w in adj[cur] if w != prev]
                    if not nxts:
                        break
                    prev, cur = cur, nxts[0]
                    cnt += 1
                arms.append(cnt)
            arms.sort()
            if arms[:2] == [1, 1]:
                name = f"D{k}"
            elif arms[:2] == [1, 2]:
                name = f"E{k}"
            else:
                name = f"T{arms}"
        else:
            name = f"tree_{k}"
    return name, kind


# ---------------------------------------------------------------- Main
def main():
    t0 = time.time()
    out = {}

    # -------------------------------- Self-tests
    print("=== Self-tests ===")
    carts = {N: cartan(N) for N in range(10, 16)}
    dets = {N: int(mat_det(carts[N])) for N in range(10, 16)}
    for N, d in dets.items():
        assert d == 9 - N, f"det(C_{N}) = {d} != {9 - N}"
    print("Determinants N=10..15:", dets)

    # Check split square(c) == square(y) + A_m(k)
    import random
    rng = random.Random(1501)
    for N in range(11, 16):
        m = N - 10
        C = carts[N]
        for _ in range(100):
            c = tuple(rng.randint(-4, 4) for _ in range(N))
            y, k = vecN_to_yk(c)
            assert yk_to_vecN(*y, k) == c
            sq_direct = form(C, c)
            sq_split = web_square(*y) + A_m_form(k)
            assert sq_direct == sq_split

    # Check reduction test on simple roots, random Weyl images, and known non-roots
    for N in range(10, 16):
        C = carts[N]
        for i in range(N):
            e_i = tuple(1 if j == i else 0 for j in range(N))
            ok, _ = is_real_root(C, e_i)
            assert ok
            ok_neg, _ = is_real_root(C, tuple(-x for x in e_i))
            assert ok_neg
        for _ in range(30):
            ridx = rng.randrange(N)
            v = tuple(1 if j == ridx else 0 for j in range(N))
            for _ in range(15):
                v = mirror_vec(C, rng.randrange(N), v)
            ok, _ = is_real_root(C, v)
            assert ok
    # Known non-roots in E11
    C11 = carts[11]
    assert not is_real_root(C11, yk_to_vecN((0,)*8, 0, 0, (1,)))[0]  # v_1
    r0 = e8.ROOTS[0]
    assert not is_real_root(C11, yk_to_vecN(e8.scale(2, r0), 2, 2, (1,)))[0]  # 2*(r, 1, 1)
    assert not is_real_root(C11, yk_to_vecN((0,)*8, 1, 3, (2,)))[0]  # (0, 1, 3) at k=2
    print("All split and real-root self-tests passed.")

    # -------------------------------- Part 1: A_m enumeration
    print("\n=== Part 1: A_m vectors up to square 10 ===")
    am_data = {}
    am_vectors_by_sq = {}
    for m in range(1, 6):
        vecs = enumerate_Am(m, 10)
        by_sq = {sq: [] for sq in (2, 4, 6, 8, 10)}
        for sq, k in vecs:
            by_sq[sq].append(k)
        am_vectors_by_sq[m] = by_sq
        summary = {}
        for sq in (2, 4, 6, 8, 10):
            ks = by_sq[sq]
            pos_k1 = [k for k in ks if k[0] >= 1 and all(v >= 0 for v in k)]
            # connected: once a zero appears after k1>=1, no later nonzero
            conn = []
            for k in pos_k1:
                seen_zero = False
                ok = True
                for v in k:
                    if v == 0:
                        seen_zero = True
                    elif seen_zero:
                        ok = False
                        break
                if ok:
                    conn.append(k)
            summary[sq] = {
                "m_web": sq // 2 - 1,
                "total": len(ks),
                "nonneg_k1_pos": len(pos_k1),
                "connected_nonneg": len(conn),
            }
        am_data[m] = summary
        print(f"m={m} (E{10+m}): " + ", ".join(
            f"sq={sq}(m_web={sq//2-1}): {summary[sq]['total']}" for sq in (2, 4, 6, 8, 10)
        ))
    out["part1_Am_counts"] = {str(m): {str(sq): v for sq, v in d.items()} for m, d in am_data.items()}

    # -------------------------------- Part 2: Targeted y vectors across E11..E15
    print("\n=== Part 2: Real-root reachability & fixed-y multiplicity ===")
    # Pick concrete E8 vectors:
    r1 = e8.ROOTS[0]
    r2 = next(r for r in e8.ROOTS if e8.pair(r1, r) == 0)
    r3 = next(r for r in e8.ROOTS if e8.pair(r1, r) == 0 and e8.pair(r2, r) == 0)
    r4 = next(r for r in e8.ROOTS if all(e8.pair(a, r) == 0 for a in (r1, r2, r3)))
    r5 = next(r for r in e8.ROOTS if all(e8.pair(a, r) == 0 for a in (r1, r2, r3, r4)))
    x_h0 = (0,) * 8
    x_h1 = r1
    x_h2 = e8.add(r1, r2)
    x_h3 = e8.add(x_h2, r3)
    x_h4 = e8.scale(2, r1)  # square 8, h = 4
    x_h5 = e8.add(e8.add(x_h3, r4), r5)  # square 10, h = 5
    x_h8 = e8.scale(2, x_h2)  # square 16, h = 8
    assert e8.pair(x_h1, x_h1) == 2
    assert e8.pair(x_h2, x_h2) == 4
    assert e8.pair(x_h3, x_h3) == 6
    assert e8.pair(x_h4, x_h4) == 8
    assert e8.pair(x_h5, x_h5) == 10
    assert e8.pair(x_h8, x_h8) == 16

    targets = [
        ("m0_pure_f", (x_h0, 0, 1), 0, "pure frame step"),
        ("m0_pure_L", (x_h0, 1, 0), 0, "pure level step"),
        ("m0_prim_11", (x_h1, 1, 1), 0, "primitive light h=1"),
        ("m0_prim_12", (x_h2, 1, 2), 0, "primitive light h=2"),
        ("m0_mult_22", (x_h4, 2, 2), 0, "double of (r, 1, 1)"),
        ("m1_011", (x_h0, 1, 1), 1, "smallest web body (0, 1, 1)"),
        ("m1_r12", (x_h1, 1, 2), 1, "m_web=1 h=1 L=1 f=2"),
        ("m1_r21", (x_h1, 2, 1), 1, "m_web=1 h=1 L=2 f=1"),
        ("m1_h3_22", (x_h3, 2, 2), 1, "m_web=1 h=3 L=2 f=2"),
        ("m1_h8_33", (x_h8, 3, 3), 1, "m_web=1 h=8 L=3 f=3"),
        ("m2_012", (x_h0, 1, 2), 2, "m_web=2 first kind (0, 1, 2)"),
        ("m2_h2_22", (x_h2, 2, 2), 2, "m_web=2 second kind (x_h2, 2, 2)"),
        ("m3_013", (x_h0, 1, 3), 3, "m_web=3 first kind (0, 1, 3)"),
        ("m3_r22", (x_h1, 2, 2), 3, "m_web=3 second kind (r, 2, 2)"),
        ("m4_014", (x_h0, 1, 4), 4, "m_web=4 level-1 kind (0, 1, 4)"),
        ("m4_022", (x_h0, 2, 2), 4, "m_web=4 double of (0, 1, 1)"),
        ("m4_h2_23", (x_h2, 2, 3), 4, "m_web=4 primitive level-2 (x_h2, 2, 3)"),
        ("m4_h5_33", (x_h5, 3, 3), 4, "m_web=4 primitive level-3 (x_h5, 3, 3)"),
    ]

    part2_results = []
    for label, y, m_web, desc in targets:
        sq_y = web_square(*y)
        assert sq_y == -2 * m_web
        need_Am = 2 - sq_y
        row = {
            "label": label,
            "m_web": m_web,
            "L": y[1],
            "f": y[2],
            "h": e8.pair(y[0], y[0]) // 2,
            "need_Am": need_Am,
            "desc": desc,
            "by_N": {},
        }
        counts_str = []
        for m in range(1, 6):
            N = 10 + m
            C = carts[N]
            candidates = am_vectors_by_sq[m][need_Am]
            reached_k = []
            for k in candidates:
                c = yk_to_vecN(*y, k)
                ok, _ = is_real_root(C, c)
                if ok:
                    reached_k.append(list(k))
            # Verify opposite -y gets exact negated -k
            neg_y = (e8.neg(y[0]), -y[1], -y[2])
            reached_neg = []
            for k in candidates:
                c = yk_to_vecN(*neg_y, k)
                ok, _ = is_real_root(C, c)
                if ok:
                    reached_neg.append(list(k))
            assert sorted(reached_neg) == sorted([[-x for x in k] for k in reached_k])

            # Check arrow-in-the-label rule for forward y
            arrow_ok = all(k[0] >= 1 and all(v >= 0 for v in k) for k in reached_k)
            assert arrow_ok, f"Arrow rule failed at {label}, N={N}: {reached_k}"

            # Check orbits under chain mirrors s_12..s_(10+m) (indices 11..N-1)
            orbits = []
            if reached_k:
                unvisited = {tuple(k) for k in reached_k}
                while unvisited:
                    seed = min(unvisited)
                    orb = {seed}
                    q = deque([seed])
                    while q:
                        cur_k = q.popleft()
                        cur_c = yk_to_vecN(*y, cur_k)
                        for idx in range(11, N):
                            nxt_c = mirror_vec(C, idx, cur_c)
                            _, nxt_k = vecN_to_yk(nxt_c)
                            if nxt_k not in orb:
                                orb.add(nxt_k)
                                q.append(nxt_k)
                    # confirm every element of orb is in reached_k
                    assert orb <= unvisited, f"Orbit escaped reached_k at {label}, N={N}"
                    unvisited -= orb
                    orbits.append(sorted(list(x) for x in orb))

            row["by_N"][str(N)] = {
                "count": len(reached_k),
                "reached_k": sorted(reached_k),
                "num_chain_orbits": len(orbits),
                "orbit_sizes": [len(o) for o in orbits],
                "k1_values": sorted({k[0] for k in reached_k}),
            }
            counts_str.append(f"E{N}:{len(reached_k)}")
        part2_results.append(row)
        print(f"{label:12s} (m_web={m_web}, L={y[1]}, f={y[2]}, h={row['h']}): " + "  ".join(counts_str))
        for m in range(1, 6):
            N = 10 + m
            info = row["by_N"][str(N)]
            if info["count"] > 0 and info["count"] <= 12:
                print(f"    E{N}: {info['count']} (orbits={info['orbit_sizes']}, k1={info['k1_values']}): {info['reached_k']}")
            elif info["count"] > 12:
                print(f"    E{N}: {info['count']} (orbits={info['orbit_sizes']}, k1={info['k1_values']})")

    out["part2_targeted_y"] = part2_results

    # -------------------------------- Part 3: Bipartite Coxeter turns N=10..15
    print("\n=== Part 3: Bipartite Coxeter turns T_N (N=10..15) ===")
    part3_results = []
    cyclos = cyclotomic_polys()
    for N in range(10, 16):
        C = carts[N]
        F_set = {i for i in range(N) if (i + 1) in {3, 2, 5, 7, 9, 11, 13, 15}}
        G_set = {i for i in range(N) if (i + 1) in {1, 4, 6, 8, 10, 12, 14}}
        assert F_set | G_set == set(range(N)) and not (F_set & G_set)
        # Check no edges inside F_set or inside G_set
        for a, b in edges_of(N):
            assert ((a - 1) in F_set) != ((b - 1) in F_set)

        # Build matrix of F_N and G_N (columns are images of basis vectors)
        def half_mat(node_indices):
            cols = []
            for j in range(N):
                v = tuple(1 if r == j else 0 for r in range(N))
                for idx in node_indices:
                    v = mirror_vec(C, idx, v)
                cols.append(v)
            return [[cols[j][i] for j in range(N)] for i in range(N)]

        F_mat = half_mat(sorted(F_set))
        G_mat = half_mat(sorted(G_set))
        I_N = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
        assert mat_mul(F_mat, F_mat) == I_N
        assert mat_mul(G_mat, G_mat) == I_N

        T_mat = mat_mul(G_mat, F_mat)
        # Check T preserves C: T^T * C * T == C
        T_tr = [[T_mat[j][i] for j in range(N)] for i in range(N)]
        assert mat_mul(mat_mul(T_tr, C), T_mat) == C

        det_F = int(mat_det(F_mat))
        det_G = int(mat_det(G_mat))
        det_T = int(mat_det(T_mat))
        cp = faddeev_leverrier(T_mat)
        # Verify exact identity (t - 1) * cp == t^{N+1} - t^{N-1} - t^{N-2} + t^3 + t^2 - 1
        num_poly = [F(1), F(0), F(-1), F(-1)] + [F(0)] * (N - 6) + [F(1), F(1), F(0), F(-1)]
        id_q, id_r = poly_divmod_exact(num_poly, [F(1), F(-1)])
        assert all(x == 0 for x in id_r) and poly_to_int(id_q) == cp
        # Cross-check charpoly at t in {-2, -1, 0, 1, 2}
        for tv in (-2, -1, 0, 1, 2):
            M_check = [[(tv if i == j else 0) - T_mat[i][j] for j in range(N)] for i in range(N)]
            assert int(mat_det(M_check)) == poly_eval(cp, tv)

        # Factor out cyclotomic polynomials
        rem_poly = [F(c) for c in cp]
        cyclo_factors = {}
        for cname, cpoly in cyclos.items():
            mult = 0
            while len(rem_poly) - 1 >= len(cpoly) - 1:
                q, r = poly_divmod_exact(rem_poly, cpoly)
                if all(x == 0 for x in r):
                    mult += 1
                    rem_poly = q
                else:
                    break
            if mult > 0:
                cyclo_factors[cname] = mult
        rem_int = poly_to_int(rem_poly)

        # Check nullspace of T + I if -1 is a root
        neg1_basis = nullspace_int([[T_mat[i][j] + (1 if i == j else 0) for j in range(N)] for i in range(N)])
        if neg1_basis:
            # Verify F(w) = -w, G(w) = w, A_N * w = 0
            for w in neg1_basis:
                assert mat_vec(F_mat, w) == tuple(-x for x in w)
                assert mat_vec(G_mat, w) == tuple(w)

        root_info = find_largest_real_root(rem_int, tol_exp=30)
        root_info["inv_approx_float"] = 1.0 / root_info["approx_float"]
        entry = {
            "N": N,
            "F_nodes_1based": sorted(i + 1 for i in F_set),
            "G_nodes_1based": sorted(i + 1 for i in G_set),
            "det_F": det_F,
            "det_G": det_G,
            "det_T": det_T,
            "charpoly_coeffs": cp,
            "charpoly_str": format_poly(cp),
            "cyclotomic_factors": cyclo_factors,
            "reduced_poly_coeffs": rem_int,
            "reduced_poly_str": format_poly(rem_int),
            "neg1_eigenvectors": neg1_basis,
            "stretch": root_info,
        }
        part3_results.append(entry)
        print(
            f"E{N}: det_T={det_T}, cyclos={cyclo_factors}, "
            f"lambda_{N}~{root_info['approx_float']:.15f}, "
            f"1/lambda_{N}~{root_info['inv_approx_float']:.15f}, "
            f"real_roots_rem={root_info['total_real_roots_distinct']}"
        )
        print(f"     charpoly = {entry['charpoly_str']}")
        print(f"     reduced  = {entry['reduced_poly_str']}")
        if neg1_basis:
            print(f"     eigenvector(-1) = {neg1_basis}")

    out["part3_bipartite_turns"] = part3_results

    # -------------------------------- Part 4: Leave-one-out tables for E13, E14, E15
    print("\n=== Part 4: Leave-one-out tables for E13, E14, E15 ===")
    part4_results = {}
    for N in (13, 14, 15):
        C = carts[N]
        ed = edges_of(N)
        rows = []
        for drop in range(1, N + 1):
            rem_nodes = [u for u in range(1, N + 1) if u != drop]
            rem_edges = [(a, b) for a, b in ed if a != drop and b != drop]
            # connected components
            adj = {u: [] for u in rem_nodes}
            for a, b in rem_edges:
                adj[a].append(b)
                adj[b].append(a)
            seen = set()
            comps = []
            for u in rem_nodes:
                if u not in seen:
                    comp = []
                    dq = deque([u])
                    seen.add(u)
                    while dq:
                        cur = dq.popleft()
                        comp.append(cur)
                        for nb in adj[cur]:
                            if nb not in seen:
                                seen.add(nb)
                                dq.append(nb)
                    comp.sort()
                    comps.append(comp)
            comp_infos = []
            total_det = 1
            total_pos = total_zero = total_neg = 0
            for comp in comps:
                idxs = [u - 1 for u in comp]
                sub_C = [[C[i][j] for j in idxs] for i in idxs]
                sub_edges = [(a, b) for a, b in rem_edges if a in comp and b in comp]
                d_sub = int(mat_det(sub_C))
                iner = symmetric_inertia_clean(sub_C)
                name, kind = classify_component(comp, sub_edges, iner, d_sub)
                total_det *= d_sub
                total_pos += iner[0]
                total_zero += iner[1]
                total_neg += iner[2]
                comp_infos.append({
                    "nodes": comp,
                    "name": name,
                    "kind": kind,
                    "det": d_sub,
                    "inertia": list(iner),
                })
            if total_neg > 0:
                overall_kind = "indefinite"
            elif total_zero > 0:
                overall_kind = "affine"
            else:
                overall_kind = "finite"
            rows.append({
                "dropped_node": drop,
                "components": comp_infos,
                "label": " + ".join(c["name"] for c in comp_infos),
                "det": total_det,
                "inertia": [total_pos, total_zero, total_neg],
                "kind": overall_kind,
            })
        part4_results[f"E{N}"] = rows
        print(f"--- Leave-one-out E{N} ---")
        for r in rows:
            print(f"  drop {r['dropped_node']:2d}: {r['label']:16s} | det={r['det']:4d} | iner={r['inertia']} | {r['kind']}")

    out["part4_leave_one_out"] = part4_results
    out["elapsed_sec"] = round(time.time() - t0, 3)

    with open("<local-path>", "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"\nDone in {out['elapsed_sec']}s. Saved results.json.")


if __name__ == "__main__":
    main()
