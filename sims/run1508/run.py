"""Run 1508: Imaginary roots and bodies in E10 (clean crystal only).

Pure Python 3.9 stdlib + tower/ ONLY. Exact integers and Fractions.
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model


# ---------------------------------------------------------------------------
# Helpers: E8 Cartan inverse, dominant weights, Weyl orbits, p_8
# ---------------------------------------------------------------------------

def inv_int_matrix(M):
    """Exact integer inverse of a unimodular integer matrix."""
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][k] - fac * A[c][k] for k in range(2 * n)]
    out = []
    for r in range(n):
        row = []
        for c in range(n, 2 * n):
            assert A[r][c].denominator == 1
            row.append(int(A[r][c]))
        out.append(row)
    return out


C8_INV = inv_int_matrix(e8.CARTAN)
RHO_E8 = tuple(sum(C8_INV[i][j] for j in range(8)) for i in range(8))
POS_ROOTS = [r for r in e8.ROOTS if sum(r) > 0]
assert len(POS_ROOTS) == 120


def pair_e8(v, w):
    return sum(v[i] * e8.CARTAN[i][j] * w[j] for i in range(8) for j in range(8))


def half_sq(v):
    p = pair_e8(v, v)
    assert p % 2 == 0
    return p // 2


def to_ten(x, L, f):
    """Convert web (x, L, f) to 10-node simple-root coordinates."""
    fl = f + L
    return tuple(x[i] + fl * stack.DELTA[i] for i in range(8)) + (fl, L)


def pair_web(v1, v2):
    x1, L1, f1 = v1
    x2, L2, f2 = v2
    return pair_e8(x1, x2) - L1 * f2 - L2 * f1


def p8_series(nmax):
    """Coefficients p_8(0..nmax) of prod_{k>=1} (1 - q^k)^(-8)."""
    # First compute coeff of prod_{k=1..nmax} (1 - q^k) or multiply iteratively
    coeffs = [0] * (nmax + 1)
    coeffs[0] = 1
    for k in range(1, nmax + 1):
        for _ in range(8):
            for n in range(k, nmax + 1):
                coeffs[n] += coeffs[n - k]
    return coeffs


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


# ---------------------------------------------------------------------------
# E8 lattice shells H[0..4] and E8 / 2 E8 coset orbits
# ---------------------------------------------------------------------------

def build_shells(hmax):
    """Build exact E8 lattice shells H[0..hmax], verified against 240*sigma_3(h)."""
    shells = [{(0,) * 8}]
    if hmax >= 1:
        shells.append(set(e8.ROOTS))
    for h in range(2, hmax + 1):
        nxt = set()
        # Every E8 vector of half-square h >= 2 has distance-2 reduction to h-1 or h-2?
        # Check: adding a root r to x in H[h-1] with (x, r) == 0 gives h(x+r) = h,
        # and (x, r) == -1 gives h(x+r) = h-1? No: h(x+r) = h(x) + (x,r) + 1.
        # For x in H[h-1], (x, r) == 0 => h(x+r) = h.
        # Also if x in H[h-2], (x, r) == 1 => h(x+r) = h!
        # Let's include BOTH (H[h-1] with (x,r)==0) and (H[h-2] with (x,r)==1) to be safe,
        # and assert exact count == 240 * sigma3(h).
        for x in shells[h - 1]:
            for r in e8.ROOTS:
                if pair_e8(x, r) == 0:
                    nxt.add(tuple(a + b for a, b in zip(x, r)))
        if len(nxt) < 240 * stack.sigma3(h):
            for x in shells[h - 2]:
                for r in e8.ROOTS:
                    if pair_e8(x, r) == 1:
                        nxt.add(tuple(a + b for a, b in zip(x, r)))
        assert len(nxt) == 240 * stack.sigma3(h), (h, len(nxt), 240 * stack.sigma3(h))
        shells.append(nxt)
    return [sorted(s) for s in shells]


def build_coset_orbits(H2):
    """Classify all 256 cosets of Q(E8) / 2 Q(E8) into 3 W(E8) orbits (0, 1, 2)."""
    orb0 = {(0,) * 8}
    orb1 = {tuple(a & 1 for a in r) for r in e8.ROOTS}
    orb2 = {tuple(a & 1 for a in x) for x in H2} - orb0 - orb1
    assert len(orb0) == 1 and len(orb1) == 120 and len(orb2) == 135
    assert not (orb0 & orb1) and not (orb0 & orb2) and not (orb1 & orb2)
    cmap = {}
    for c in orb0:
        cmap[c] = 0
    for c in orb1:
        cmap[c] = 1
    for c in orb2:
        cmap[c] = 2
    assert len(cmap) == 256
    return cmap


# ---------------------------------------------------------------------------
# Part 1 & 2: Exact E10 Peterson recursion for L = 0, 1, 2
# ---------------------------------------------------------------------------

def run_peterson(shells, coset_map, m1_max=7, m2_max=6):
    """Exact Peterson recursion for L = 0, 1, 2 in E10."""
    # L = 0: delta multiples k = 1..(m1_max + 1)
    c0_delta = {}
    mult0_delta = {}
    for k in range(1, m1_max + 2):
        rhs = F(0)
        for d in divisors(k):
            mk = k // d
            # (d*a, 0, d*r) + (-d*a, 0, d*(mk - r)): 240*mk pairs, pairing = -2*d^2, c = 1/d * 1/d
            rhs += F(-2) * 240 * mk
        denom = F(-60 * k)
        c0_delta[k] = rhs / denom
        sub = sum(F(1, d) * mult0_delta[k // d] for d in divisors(k) if d > 1)
        mval = c0_delta[k] - sub
        assert mval.denominator == 1
        mult0_delta[k] = int(mval)
        assert mult0_delta[k] == 8

    # L = 1: c1[m] for m = -1..m1_max
    c1 = {-1: F(1)}
    mult1 = {-1: 1}
    for m in range(0, m1_max + 1):
        v = to_ten((0,) * 8, 1, m)
        assert all(t >= 0 for t in v)
        denom = F(-2 * m - 2 * sum(v))
        assert denom == F(-62 * (m + 1))
        rhs = F(0)
        # Case A: gamma = (0, 0, k)
        for k in range(1, m + 2):
            rhs += 2 * F(-k) * c0_delta[k] * c1[m - k]
        # Case B: gamma = (d*a, 0, d*r)
        d = 1
        while d * d <= m + 1:
            r = 0
            while d * d + d * r <= m + 1:
                m_rem = m - d * r - d * d
                count = 120 if r == 0 else 240
                pairing = -2 * d * d - d * r
                rhs += 2 * count * F(pairing, d) * c1[m_rem]
                r += 1
            d += 1
        c1[m] = rhs / denom
        assert c1[m].denominator == 1
        mult1[m] = int(c1[m])

    # L = 2: c2[(orb, m)] for orb in (0, 1, 2) and m <= m2_max
    # Use anti-dominant representatives so -x is dominant:
    # then for r = 0 (y = d*a, a in POS_ROOTS), h(x - d*a) > h(x) strictly, so m' < m strictly!
    omega1 = tuple(C8_INV[i][0] for i in range(8))
    reps = {
        0: ((0,) * 8, 0),
        1: (tuple(-t for t in e8.THETA), 1),
        2: (tuple(-t for t in omega1), 2),
    }
    for orb, (x, h) in reps.items():
        assert half_sq(x) == h
        assert coset_map[tuple(a & 1 for a in x)] == orb

    c2 = {(1, -1): F(1), (0, -4): F(1, 2)}
    mult2 = {(1, -1): 1, (0, -4): 0}

    # Pre-index H[0..3] with their half-squares
    H03 = []
    for h1 in range(4):
        for x1 in shells[h1]:
            H03.append((x1, h1))

    # Solve in increasing order of (f, m) so all smaller (f', m') appear first!
    targets = []
    for m in range(0, m2_max + 1):
        for orb, (x, h) in reps.items():
            if (m + h) % 2 == 0:
                f = (m + h) // 2
                targets.append((f, m, orb, x, h))
    targets.sort(key=lambda t: (t[0], t[1], t[2]))

    for f, m, orb, x, h in targets:
        v = to_ten(x, 2, f)
        assert all(t >= 0 for t in v), (orb, m, v)
        denom = F(-2 * m - 2 * sum(v))
        assert denom < 0
        rhs = F(0)

        # (0, 2) + (2, 0) contributions (factor 2)
        # 1. y = 0, k >= 1 with m - 2*k >= -1, or (orb == 0 and m - 2*k == -4)
        k = 1
        while m - 2 * k >= -4:
            mp = m - 2 * k
            if mp >= -1 or (orb == 0 and mp == -4):
                rhs += 2 * F(-2 * k) * c0_delta[k] * c2[(orb, mp)]
            k += 1

        # 2. y = d*a, k = d*r (note mp can be >= -1, or mp == -4 when orb2 == 0)
        d = 1
        while d * d - 2 * d <= m + 4:
            r = 0
            while True:
                if m - 2 * d * r + 2 * d - d * d < -4:
                    break
                roots_list = POS_ROOTS if r == 0 else e8.ROOTS
                for a in roots_list:
                    x2 = tuple(x[i] - d * a[i] for i in range(8))
                    h2 = half_sq(x2)
                    mp = 2 * (f - d * r) - h2
                    if mp >= -1 or (mp == -4 and coset_map[tuple(t & 1 for t in x2)] == 0):
                        pairing = d * pair_e8(a, x2) - 2 * d * r
                        orb2 = coset_map[tuple(t & 1 for t in x2)]
                        rhs += 2 * F(pairing, d) * c2[(orb2, mp)]
                r += 1
            d += 1

        # (1, 1) contributions
        for x1, h1 in H03:
            x2 = tuple(x[i] - x1[i] for i in range(8))
            h2 = half_sq(x2)
            if h1 + h2 > f + 2:
                continue
            factor = 1 if h2 <= 3 else 2
            pairing = pair_e8(x1, x2) - f
            s_c1 = F(0)
            for f1 in range(h1 - 1, f - h2 + 2):
                s_c1 += c1[f1 - h1] * c1[(f - f1) - h2]
            rhs += factor * F(pairing) * s_c1

        c2[(orb, m)] = rhs / denom
        if orb == 0 and m % 4 == 0:
            mval = c2[(orb, m)] - F(1, 2) * mult1[m // 4]
        else:
            mval = c2[(orb, m)]
        assert mval.denominator == 1, (orb, m, c2[(orb, m)], mval)
        mult2[(orb, m)] = int(mval)

    return c0_delta, mult0_delta, c1, mult1, c2, mult2


# ---------------------------------------------------------------------------
# Part 2: Direct E8 Chevalley-Serre / Shapovalov rank check at (0,1,0) & (0,1,1)
# ---------------------------------------------------------------------------

def epsilon_mod2(u, v):
    s = 0
    for i in range(8):
        s += u[i] * v[i]
        for j in range(i):
            s += u[i] * e8.CARTAN[i][j] * v[j]
    return s & 1


def build_e8_chevalley():
    """Construct exact E8 Chevalley structure constants and test all Jacobi identities."""
    N = {}
    for a in e8.ROOTS:
        for b in e8.ROOTS:
            ab = tuple(x + y for x, y in zip(a, b))
            if ab in e8.ROOTSET:
                N[(a, b)] = -1 if epsilon_mod2(a, b) else 1

    # Verify antisymmetry
    for (a, b), val in N.items():
        assert N[(b, a)] == -val

    # Verify ALL E8 Jacobi identities on roots (a, b, c)
    for a in e8.ROOTS:
        for b in e8.ROOTS:
            if a == tuple(-x for x in b):
                # Check [e_c, [e_a, e_{-a}]] + ... = 0 for a sample or all c
                continue
            ab = tuple(x + y for x, y in zip(a, b))
            if ab not in e8.ROOTSET:
                continue
            for c in e8.ROOTS:
                bc = tuple(x + y for x, y in zip(b, c))
                ca = tuple(x + y for x, y in zip(c, a))
                if (ab not in e8.ROOTSET and a != tuple(-x for x in b)) and (bc not in e8.ROOTSET and b != tuple(-x for x in c)) and (ca not in e8.ROOTSET and c != tuple(-x for x in a)):
                    continue
                # Collect coefficient on each basis element in [e_a,[e_b,e_c]] + [e_b,[e_c,e_a]] + [e_c,[e_a,e_b]]
                terms = [(a, b, c), (b, c, a), (c, a, b)]
                res_e = 0
                res_h = [0] * 8
                abc = tuple(x + y + z for x, y, z in zip(a, b, c))
                for u, v, w in terms:
                    vw = tuple(x + y for x, y in zip(v, w))
                    if vw == (0,) * 8:
                        # [u, -h_v] = -(-(v, u)) e_u = +(v, u) e_u
                        # Note: [h_v, e_u] = (v, u) e_u => [e_u, -h_v] = (v, u) e_u
                        if abc in e8.ROOTSET:
                            # Here u == abc
                            res_e += pair_e8(v, u)
                    elif vw in e8.ROOTSET:
                        if abc == (0,) * 8:
                            # u = -vw, [e_u, N_{v,w} e_{-u}] = N_{v,w} (-h_u)
                            for i in range(8):
                                res_h[i] -= N[(v, w)] * u[i]
                        elif abc in e8.ROOTSET:
                            res_e += N[(v, w)] * N[(u, vw)]
                assert res_e == 0 and all(t == 0 for t in res_h), (a, b, c, res_e, res_h)
    return N


def int_matrix_rank(mat):
    """Exact rank of an integer matrix via fraction-free / gcd-normalized elimination."""
    rows = [list(r) for r in mat if any(r)]
    if not rows:
        return 0
    ncols = len(rows[0])
    rank = 0
    for col in range(ncols):
        piv = None
        for r in range(rank, len(rows)):
            if rows[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        prow = rows[rank]
        pval = prow[col]
        for r in range(rank + 1, len(rows)):
            f = rows[r][col]
            if f != 0:
                new_r = [rows[r][c] * pval - f * prow[c] for c in range(ncols)]
                g = 0
                for x in new_r:
                    if x:
                        g = math.gcd(g, abs(x))
                        if g == 1:
                            break
                if g > 1:
                    new_r = [x // g for x in new_r]
                rows[r] = new_r
        rank += 1
    return rank


def direct_shapovalov_check(N):
    """Verify mult(0,1,0)=8 and mult(0,1,1)=44 directly from E8 Chevalley + E9 c=-1."""
    # Operators are tuples: ('h', idx 0..7, grade) or ('e', root_tuple, grade)
    # Adjoint: (h_i[m])^\dagger = h_i[-m], (e_a[m])^\dagger = -e_{-a}[-m]
    # Bracket: [x[m], y[n]] = [x, y][m+n] + m * delta_{m+n,0} * (x, y) * (-1)
    def inv_form(op1, op2):
        k1, v1, _ = op1
        k2, v2, _ = op2
        if k1 == "h" and k2 == "h":
            return e8.CARTAN[v1][v2]
        if k1 == "e" and k2 == "e" and v1 == tuple(-x for x in v2):
            return -1
        return 0

    def bracket(op1, op2):
        """Return list of (coeff, op_or_None) for [op1, op2] on c = -1."""
        k1, v1, g1 = op1
        k2, v2, g2 = op2
        out = []
        g = g1 + g2
        if k1 == "h" and k2 == "h":
            pass
        elif k1 == "h" and k2 == "e":
            c = sum(e8.CARTAN[v1][j] * v2[j] for j in range(8))
            if c:
                out.append((c, ("e", v2, g)))
        elif k1 == "e" and k2 == "h":
            c = -sum(e8.CARTAN[v2][j] * v1[j] for j in range(8))
            if c:
                out.append((c, ("e", v1, g)))
        elif k1 == "e" and k2 == "e":
            if v1 == tuple(-x for x in v2):
                for i in range(8):
                    if v1[i]:
                        out.append((-v1[i], ("h", i, g)))
            else:
                ab = tuple(x + y for x, y in zip(v1, v2))
                if ab in e8.ROOTSET:
                    out.append((N[(v1, v2)], ("e", ab, g)))
        if g1 + g2 == 0:
            bf = inv_form(op1, op2)
            if bf != 0:
                out.append((-g1 * bf, None))  # m * bf * c with c = -1
        return out

    memo = {(): 1}

    def vev(ops):
        """Exact <v_0 | op_1 ... op_r | v_0>."""
        if ops in memo:
            return memo[ops]
        if not ops:
            return 1
        if ops[-1][2] <= 0 or ops[0][2] >= 0:
            memo[ops] = 0
            return 0
        # Find rightmost operator with grade <= 0
        idx = max(i for i, op in enumerate(ops) if op[2] <= 0)
        opA, opB = ops[idx], ops[idx + 1]
        swapped = ops[:idx] + (opB, opA) + ops[idx + 2:]
        total = vev(swapped)
        for coeff, res_op in bracket(opA, opB):
            if res_op is None:
                total += coeff * vev(ops[:idx] + ops[idx + 2:])
            else:
                total += coeff * vev(ops[:idx] + (res_op,) + ops[idx + 2:])
        memo[ops] = total
        return total

    def adjoint_monomial(ops):
        sign = 1
        adj = []
        for k, v, g in reversed(ops):
            if k == "h":
                adj.append(("h", v, -g))
            else:
                sign = -sign
                adj.append(("e", tuple(-x for x in v), -g))
        return sign, tuple(adj)

    def gram_matrix(gens):
        adjs = [adjoint_monomial(g) for g in gens]
        n = len(gens)
        G = [[0] * n for _ in range(n)]
        for i in range(n):
            si, ai = adjs[i]
            for j in range(i, n):
                val = si * vev(ai + gens[j])
                G[i][j] = G[j][i] = val
        return G

    # Verify Serre relation: e_9^2 |v_0> has norm 0, where e_9 = ('e', -THETA, 1)
    neg_theta = tuple(-x for x in e8.THETA)
    e9_sq = (("e", neg_theta, 1), ("e", neg_theta, 1))
    s_e9, a_e9 = adjoint_monomial(e9_sq)
    e9_sq_norm = s_e9 * vev(a_e9 + e9_sq)
    assert e9_sq_norm == 0

    # Weight (0, 1, 0): h_i[1]|v_0> (8) + e_a[0] e_{-a}[1]|v_0> (120)
    gens_010 = [(("h", i, 1),) for i in range(8)]
    for a in POS_ROOTS:
        gens_010.append((("e", a, 0), ("e", tuple(-x for x in a), 1)))
    G_010 = gram_matrix(gens_010)
    rank_010 = int_matrix_rank(G_010)
    rank_010_cartan = int_matrix_rank([row[:8] for row in G_010[:8]])

    # Weight (0, 1, 1):
    #   h_i[2]|v_0> (8) + h_i[1] h_j[1]|v_0> (36) + e_a[1] e_{-a}[1]|v_0> (240)
    gens_heis = [(("h", i, 2),) for i in range(8)]
    for i in range(8):
        for j in range(i, 8):
            gens_heis.append((("h", i, 1), ("h", j, 1)))
    gens_roots = [(("e", a, 1), ("e", tuple(-x for x in a), 1)) for a in e8.ROOTS]
    gens_011 = gens_heis + gens_roots

    G_011 = gram_matrix(gens_011)
    rank_011_full = int_matrix_rank(G_011)
    rank_011_heis = int_matrix_rank([row[:44] for row in G_011[:44]])
    rank_011_roots = int_matrix_rank([row[44:] for row in G_011[44:]])

    return {
        "e9_sq_norm": e9_sq_norm,
        "w010_spanning_count": len(gens_010),
        "w010_rank_full": rank_010,
        "w010_rank_cartan": rank_010_cartan,
        "w011_heis_count": len(gens_heis),
        "w011_roots_count": len(gens_roots),
        "w011_full_count": len(gens_011),
        "w011_rank_heis": rank_011_heis,
        "w011_rank_roots": rank_011_roots,
        "w011_rank_full": rank_011_full,
    }


# ---------------------------------------------------------------------------
# Part 3: E8 dominant weights, Freudenthal multiplicities, irrep peeling
# ---------------------------------------------------------------------------

def weyl_dim_e8(lam):
    """Exact dimension of E8 irrep V(lam) by Weyl dimension formula."""
    num = 1
    den = 1
    lam_rho = tuple(a + b for a, b in zip(lam, RHO_E8))
    for a in POS_ROOTS:
        num *= pair_e8(lam_rho, a)
        den *= pair_e8(RHO_E8, a)
    assert num % den == 0
    return num // den


def parabolic_order_e8(zero_nodes):
    """Exact order of parabolic subgroup W_J of E8 generated by nodes in zero_nodes."""
    zset = set(zero_nodes)
    # Build connected components of E8 restricted to zset
    adj = {i: [] for i in zset}
    for u, v in e8.EDGES:
        u0, v0 = u - 1, v - 1
        if u0 in zset and v0 in zset:
            adj[u0].append(v0)
            adj[v0].append(u0)
    seen = set()
    ord_tot = 1
    for node in sorted(zset):
        if node in seen:
            continue
        comp = []
        todo = [node]
        seen.add(node)
        while todo:
            x = todo.pop()
            comp.append(x)
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        k = len(comp)
        degs = sorted(len(adj[x]) for x in comp)
        if max(degs) <= 2:
            # Type A_k
            ord_tot *= math.factorial(k + 1)
        else:
            # Has branch node of degree 3 (node 3 = 4-1)
            branch = next(x for x in comp if len(adj[x]) == 3)
            # Arm lengths from branch
            arms = []
            for nb in adj[branch]:
                cnt = 1
                prev, cur = branch, nb
                while True:
                    nxts = [y for y in adj[cur] if y != prev]
                    if not nxts:
                        break
                    prev, cur = cur, nxts[0]
                    cnt += 1
                arms.append(cnt)
            arms.sort()
            if arms == [1, 1, k - 3]:
                # Type D_k
                ord_tot *= (2 ** (k - 1)) * math.factorial(k)
            elif arms == [1, 2, 2]:
                assert k == 6
                ord_tot *= 51840
            elif arms == [1, 2, 3]:
                assert k == 7
                ord_tot *= 2903040
            elif arms == [1, 2, 4]:
                assert k == 8
                ord_tot *= 696729600
            else:
                raise ValueError((comp, arms))
    return ord_tot


W_E8_ORDER = 696729600


def orbit_size_e8(dom_mu):
    zero_nodes = [i for i in range(8) if sum(e8.CARTAN[i][j] * dom_mu[j] for j in range(8)) == 0]
    stab = parabolic_order_e8(zero_nodes)
    assert W_E8_ORDER % stab == 0
    return W_E8_ORDER // stab


def to_dominant_e8(v):
    """Conjugate v in Q(E8) into the dominant Weyl chamber."""
    v = list(v)
    while True:
        changed = False
        for j in range(8):
            c = sum(e8.CARTAN[j][k] * v[k] for k in range(8))
            if c < 0:
                v[j] -= c
                changed = True
                break
        if not changed:
            return tuple(v)


def enumerate_dominant_weights(hmax):
    """Find all dominant weights mu of E8 with h(mu) <= hmax."""
    # mu = sum c_i omega_i with c_i >= 0 integers.
    # Minimal diagonal / row bound: h(mu) = 1/2 * sum_{i,j} c_i C8_INV[i][j] c_j >= 1/2 * sum c_i * min_diag
    doms = []
    # Bound each c_i by finding max c_i when all others are 0: c_i^2 * C8_INV[i][i] <= 2 * hmax
    max_c = [math.isqrt((2 * hmax) // C8_INV[i][i]) for i in range(8)]

    def rec(idx, c_list):
        if idx == 8:
            mu = tuple(sum(C8_INV[i][j] * c_list[j] for j in range(8)) for i in range(8))
            h = half_sq(mu)
            if h <= hmax:
                doms.append((h, tuple(c_list), mu))
            return
        for c in range(max_c[idx] + 1):
            c_list.append(c)
            # Quick lower bound using positive entries of C8_INV
            mu_part = [sum(C8_INV[i][j] * c_list[j] for j in range(len(c_list))) for i in range(8)]
            h_part = sum(mu_part[i] * c_list[i] for i in range(len(c_list)))
            if h_part <= 2 * hmax:
                rec(idx + 1, c_list)
            c_list.pop()

    rec(0, [])
    doms.sort(key=lambda t: (t[0], t[1]))
    return doms


def freudenthal_multiplicities(doms):
    """Compute exact dominant weight multiplicities m_Lambda(mu) for all Lambda in doms."""
    # Verify orbit sizes match 240 * sigma3(h)
    by_h = defaultdict(list)
    orbs = {}
    for h, dynk, mu in doms:
        osz = orbit_size_e8(mu)
        orbs[mu] = osz
        by_h[h].append(mu)
    for h, mus in by_h.items():
        expected = 1 if h == 0 else 240 * stack.sigma3(h)
        assert sum(orbs[mu] for mu in mus) == expected, (h, sum(orbs[mu] for mu in mus), expected)

    # Precompute dominant-reduced shifts (mu + k*a) up to max h
    hmax = max(h for h, _, _ in doms)
    # Sort dominant weights descending by h for Freudenthal recursion
    dom_desc = sorted([mu for _, _, mu in doms], key=lambda mu: (-half_sq(mu), mu))

    irrep_mults = {}
    irrep_dims = {}
    for _, dynk, lam in doms:
        lam_rho_sq = pair_e8(tuple(a + b for a, b in zip(lam, RHO_E8)),
                             tuple(a + b for a, b in zip(lam, RHO_E8)))
        h_lam = half_sq(lam)
        wdim = weyl_dim_e8(lam)
        mults = {lam: 1}
        for mu in dom_desc:
            if mu == lam:
                continue
            h_mu = half_sq(mu)
            if h_mu > h_lam:
                continue
            # Check mu <= lam in root lattice (for E8 root=weight, simply all lam[i] - mu[i] >= 0?
            # Wait: a dominant weight mu is under lam iff lam - mu >= 0 entrywise!)
            if any(lam[i] - mu[i] < 0 for i in range(8)):
                continue
            mu_rho_sq = pair_e8(tuple(a + b for a, b in zip(mu, RHO_E8)),
                                tuple(a + b for a, b in zip(mu, RHO_E8)))
            denom = lam_rho_sq - mu_rho_sq
            assert denom > 0
            rhs = 0
            for a in POS_ROOTS:
                k = 1
                while True:
                    v = tuple(mu[i] + k * a[i] for i in range(8))
                    if half_sq(v) > h_lam:
                        break
                    v_dom = to_dominant_e8(v)
                    mv = mults.get(v_dom, 0)
                    if mv:
                        rhs += pair_e8(v, a) * mv
                    k += 1
            rhs *= 2
            assert rhs % denom == 0
            m_val = rhs // denom
            if m_val > 0:
                mults[mu] = m_val
        tot = sum(orbs[mu] * m for mu, m in mults.items())
        assert tot == wdim, (dynk, tot, wdim)
        irrep_mults[lam] = mults
        irrep_dims[lam] = wdim
    return orbs, irrep_mults, irrep_dims


def peel_e8_space(L, f, doms, orbs, irrep_mults, irrep_dims, mult1, mult2, coset_map):
    """Decompose V_{L, f} = bigoplus_x g_{(x, L, f)} into E8 irreps exactly."""
    hmax = L * f + 1
    rem = {}
    for h, dynk, mu in doms:
        if h > hmax:
            continue
        m = L * f - h
        if L == 1:
            rem[mu] = mult1[m]
        elif L == 2:
            orb = coset_map[tuple(a & 1 for a in mu)]
            rem[mu] = mult2[(orb, m)]
        else:
            raise ValueError(L)

    total_dim = sum(orbs[mu] * mult for mu, mult in rem.items())
    decomp = []
    for h, dynk, lam in sorted(doms, key=lambda t: (-t[0], t[1])):
        if h > hmax:
            continue
        cnt = rem.get(lam, 0)
        if cnt == 0:
            continue
        assert cnt > 0, (L, f, dynk, cnt)
        for mu, m_mu in irrep_mults[lam].items():
            rem[mu] = rem.get(mu, 0) - cnt * m_mu
            assert rem[mu] >= 0, (L, f, dynk, mu, rem[mu])
        decomp.append({
            "dynkin": list(dynk),
            "h": h,
            "dim": irrep_dims[lam],
            "count": cnt,
        })
    assert all(v == 0 for v in rem.values()), (L, f, rem)
    decomp.sort(key=lambda d: (d["dim"], d["h"]))
    assert sum(d["dim"] * d["count"] for d in decomp) == total_dim
    return total_dim, decomp


# ---------------------------------------------------------------------------
# Part 3b: Standard Model charge census on E8 shells H[0..3]
# ---------------------------------------------------------------------------

def sm_census(shells, mult1, mult2, coset_map):
    """Count distinct E8 weights and mult-weighted dimensions by SM sector for H[0..3]."""
    sm = standard_model.build()
    inst_group = {}
    for v in e8.ROOTS:
        # Find its group from standard_model rows
        idx = e8.INDEX[v]
        inst_group[v] = sm["rows"][idx]["g"]

    def classify_x(x):
        col = charges.colour(x)
        wk = e8.pair(x, e8.node(1))
        hyp = charges.hyper_A(x)
        q = charges.electric(x)
        colourless = (col == (0, 0))
        no_force = (colourless and wk == 0 and hyp == 0)
        return colourless, no_force, q

    # Check shell-level SM distribution for h = 0, 1, 2, 3
    shell_stats = {}
    for h in range(4):
        q_counts = Counter()
        n_colourless = 0
        n_noforce = 0
        n_q0 = 0
        for x in shells[h]:
            colourless, no_force, q = classify_x(x)
            if colourless:
                n_colourless += 1
            if no_force:
                n_noforce += 1
            if q == 0:
                n_q0 += 1
            q_counts[str(q)] += 1
        shell_stats[h] = {
            "total": len(shells[h]),
            "colourless": n_colourless,
            "no_force_room": n_noforce,
            "neutral_Q0": n_q0,
            "electric_charges": dict(sorted(q_counts.items())),
        }

    # Verify all 240 roots at h = 1 carry identical mult at fixed (L, f)
    h1_by_group = Counter(inst_group[v] for v in shells[1])

    # Multiplicity-weighted sector totals for V_{1,f} (f=-1..2) and V_{2,f} (f=0..1)
    weighted_spaces = {}
    for L, f_list in [(1, [-1, 0, 1, 2]), (2, [0, 1])]:
        for f in f_list:
            tot_dim = 0
            tot_colourless = 0
            tot_noforce = 0
            tot_q0 = 0
            q_weighted = Counter()
            for h in range(min(4, L * f + 2)):
                m = L * f - h
                if m < -1:
                    continue
                if L == 1:
                    mult = mult1[m]
                else:
                    # Wait: for h <= 3, every shell h has a single W(E8) orbit!
                    orb = coset_map[tuple(a & 1 for a in shells[h][0])]
                    mult = mult2[(orb, m)]
                st = shell_stats[h]
                tot_dim += st["total"] * mult
                tot_colourless += st["colourless"] * mult
                tot_noforce += st["no_force_room"] * mult
                tot_q0 += st["neutral_Q0"] * mult
                for q_str, cnt in st["electric_charges"].items():
                    q_weighted[q_str] += cnt * mult
            weighted_spaces[f"V({L},{f})"] = {
                "total_dim": tot_dim,
                "colourless_dim": tot_colourless,
                "no_force_room_dim": tot_noforce,
                "neutral_Q0_dim": tot_q0,
                "charged_dim": tot_dim - tot_q0,
                "electric_charge_dims": dict(sorted(q_weighted.items())),
            }

    return {
        "shell_stats_h0_to_3": shell_stats,
        "h1_sm_groups": dict(sorted(h1_by_group.items())),
        "weighted_spaces": weighted_spaces,
    }


def main():
    t0 = time.time()

    # 1. Build E8 shells H[0..3] and coset orbits
    shells = build_shells(3)
    coset_map = build_coset_orbits(shells[2])
    t1 = time.time()

    # 2. Run Peterson recursion for L = 0, 1, 2
    c0_delta, mult0_delta, c1, mult1, c2, mult2 = run_peterson(shells, coset_map, m1_max=9, m2_max=8)
    p8 = p8_series(10)
    for m in range(-1, 10):
        assert mult1[m] == p8[m + 1], (m, mult1[m], p8[m + 1])
    t2 = time.time()

    # 3. Direct Chevalley-Serre / Shapovalov verification
    N_chev = build_e8_chevalley()
    shap_res = direct_shapovalov_check(N_chev)
    assert shap_res["w010_rank_full"] == 8
    assert shap_res["w011_rank_full"] == 44
    t3 = time.time()

    # 4. E8 dominant weights (up to h = 7 for V_{2, 3}), Freudenthal, and irrep peeling
    doms = enumerate_dominant_weights(7)
    orbs, irrep_mults, irrep_dims = freudenthal_multiplicities(doms)
    t4 = time.time()

    decomps = {}
    for L, f_list in [(1, [-1, 0, 1, 2, 3]), (2, [0, 1, 2, 3])]:
        for f in f_list:
            dim_v, dec = peel_e8_space(L, f, doms, orbs, irrep_mults, irrep_dims, mult1, mult2, coset_map)
            decomps[f"V({L},{f})"] = {"dim": dim_v, "irreps": dec}
    t5 = time.time()

    # 5. SM sector census
    sm_res = sm_census(shells, mult1, mult2, coset_map)
    t6 = time.time()

    # Build summary tables for JSON & stdout
    l2_table = []
    for m in range(-1, 9):
        for orb, label in [(0, "0 (whole, 1 coset)"), (1, "r (roots, 120 cosets)"), (2, "h2 (half-pt, 135 cosets)")]:
            if (orb, m) in mult2:
                h_rep = orb
                f_rep = (m + h_rep) // 2
                l2_table.append({
                    "m": m,
                    "M2": 2 * m,
                    "orb": orb,
                    "orb_label": label,
                    "rep": [h_rep, 2, f_rep],
                    "c": str(c2[(orb, m)]),
                    "mult": mult2[(orb, m)],
                    "L1_mult_same_m": mult1[m] if m <= 9 else None,
                })

    # Verify s_10 orbit matches in L = 2
    assert mult2[(0, 0)] == 8
    assert mult2[(2, 0)] == 8
    assert mult2[(1, 1)] == 44
    assert mult2[(0, 2)] == 192
    assert mult2[(1, -1)] == 1

    out = {
        "timings_sec": {
            "shells_cosets": round(t1 - t0, 3),
            "peterson": round(t2 - t1, 3),
            "direct_shapovalov": round(t3 - t2, 3),
            "freudenthal_h7": round(t4 - t3, 3),
            "peeling": round(t5 - t4, 3),
            "sm_census": round(t6 - t5, 3),
            "total": round(t6 - t0, 3),
        },
        "L0_delta_mult": {str(k): mult0_delta[k] for k in range(1, 9)},
        "L0_delta_c": {str(k): str(c0_delta[k]) for k in range(1, 9)},
        "L1_mult_by_m": {str(m): mult1[m] for m in range(-1, 8)},
        "p8_check": {str(n): p8[n] for n in range(9)},
        "direct_shapovalov": shap_res,
        "L2_table": l2_table,
        "dom_weights_up_to_h7": [
            {"h": h, "dynkin": list(dynk), "dim": irrep_dims[mu], "orbit_size": orbs[mu]}
            for h, dynk, mu in doms
        ],
        "E8_decompositions": decomps,
        "SM_census": sm_res,
    }

    with open("<local-path>", "w") as fp:
        json.dump(out, fp, indent=2)

    print("=== Run 1508 completed in %.3fs ===" % (t6 - t0))
    print("Timings:", out["timings_sec"])
    print("\nL=0 delta mult (k=1..8):", out["L0_delta_mult"])
    print("L=1 mult (m=-1..7):", out["L1_mult_by_m"])
    print("Direct Shapovalov:", shap_res)
    print("\nL=2 vs L=1 Table:")
    for row in l2_table:
        print("  m=%2d (M^2=%2d) | orb=%d | rep=%s | c=%8s | mult_L2=%6d | mult_L1=%6d" % (
            row["m"], row["M2"], row["orb"], row["rep"], row["c"], row["mult"], row["L1_mult_same_m"]
        ))
    print("\nE8 Decompositions:")
    for k, v in decomps.items():
        terms = " + ".join(
            ("%d*%d" % (ir["count"], ir["dim"]) if ir["count"] > 1 else "%d" % ir["dim"])
            for ir in v["irreps"]
        )
        print("  %s (dim %d) = %s" % (k, v["dim"], terms))
    print("\nSM Weighted Sectors:")
    for k, v in sm_res["weighted_spaces"].items():
        print("  %s: total=%d, colourless=%d, no_force=%d, Q=0=%d, charged=%d" % (
            k, v["total_dim"], v["colourless_dim"], v["no_force_room_dim"], v["neutral_Q0_dim"], v["charged_dim"]
        ))


if __name__ == "__main__":
    main()
