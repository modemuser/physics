"""Run 1545: E_{10} A_9 (SL(10)) level decomposition (l = 0..6) via exact Peterson recursion,
Freudenthal irrep peeling, and exact bridge to E_8 / E_{10} web shells (L, f, h_x, P_F, K_{10}).

Clean crystal only: tower/e8.py, tower/stack.py, tower/charges.py, tower/standard_model.py.
Pure Python 3.9 stdlib only (int, fractions.Fraction, math, collections, json).
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model  # noqa: E402


# ---------------------------------------------------------------------------
# Cartan matrices, A_9 orders, and exact linear conversions
# ---------------------------------------------------------------------------

C10 = stack.C10
DELETED_NODE_IDX = 1  # Bourbaki node 2 (alpha_2), 0-based index 1

# Gravity-line order: (10, 9, 8, 7, 6, 5, 4, 3, 1), 0-based [9, 8, 7, 6, 5, 4, 3, 2, 0]
G_NODES = [9, 8, 7, 6, 5, 4, 3, 2, 0]
# Bourbaki-increasing order: (1, 3, 4, 5, 6, 7, 8, 9, 10), 0-based [0, 2, 3, 4, 5, 6, 7, 8, 9]
B_NODES = [0, 2, 3, 4, 5, 6, 7, 8, 9]
assert G_NODES == list(reversed(B_NODES))

# Verify A_9 Cartan matrix in both orders and attachment of alpha_2
for order, attach_pos in [(G_NODES, 6), (B_NODES, 2)]:
    for i in range(9):
        assert C10[DELETED_NODE_IDX][order[i]] == (-1 if i == attach_pos else 0)
        for j in range(9):
            expected = 2 if i == j else (-1 if abs(i - j) == 1 else 0)
            assert C10[order[i]][order[j]] == expected

# Precompute 10 * C_{A9}^{-1}: (10 * C_{A9}^{-1})_{i,j} = (min(i,j)+1) * (9 - max(i,j))
INV_CA9_10 = [
    [(min(i, j) + 1) * (9 - max(i, j)) for j in range(9)]
    for i in range(9)
]


def pair10(u, v):
    return sum(u[i] * C10[i][j] * v[j] for i in range(10) for j in range(10))


def nrm10(v):
    return pair10(v, v)


def pairing_vec10(v):
    return [sum(C10[i][j] * v[j] for j in range(10)) for i in range(10)]


def v10_to_a9_G(v10):
    """Return (l, p_G) for v10, where l = v_2 and p_G is pairing with G_NODES."""
    l = v10[DELETED_NODE_IDX]
    p_G = tuple(sum(C10[idx][j] * v10[j] for j in range(10)) for idx in G_NODES)
    return l, p_G


def a9_G_to_v10(l, p_G):
    """Invert (l, p_G) -> v10 (returns None if not an integer vector in Q(E_10))."""
    rhs = [p_G[j] + (l if j == 6 else 0) for j in range(9)]
    # Quick 10-ality check: sum_{j=0}^8 (j+1) * rhs[j] % 10 == 0
    if sum((j + 1) * rhs[j] for j in range(9)) % 10 != 0:
        return None
    v_list = [0] * 10
    v_list[DELETED_NODE_IDX] = l
    for i in range(9):
        num = sum(INV_CA9_10[i][j] * rhs[j] for j in range(9))
        assert num % 10 == 0
        v_list[G_NODES[i]] = num // 10
    v10 = tuple(v_list)
    l_chk, p_chk = v10_to_a9_G(v10)
    assert l_chk == l and p_chk == tuple(p_G)
    return v10


def pG_to_pB(p_G):
    return tuple(reversed(p_G))


# ---------------------------------------------------------------------------
# A_9 = SL(10) weight arithmetic, W(A_9) = S_10 orbits, Weyl dim, Freudenthal
# ---------------------------------------------------------------------------

def a9_to_gl10(w):
    """Convert 9-tuple A_9 Dynkin weight w to 10-tuple GL(10) coordinates (x_1..x_10) with x_10 = 0."""
    x = [0] * 10
    acc = 0
    for i in range(8, -1, -1):
        acc += w[i]
        x[i] = acc
    return tuple(x)


def gl10_to_a9(x):
    return tuple(x[i] - x[i + 1] for i in range(9))


def a9_dom(w):
    x = sorted(a9_to_gl10(w), reverse=True)
    return gl10_to_a9(x)


def a9_anti(w):
    x = sorted(a9_to_gl10(w))
    return gl10_to_a9(x)


def a9_pair_10(u, v):
    """Return 10 * (u, v)_{A9} as an exact integer."""
    xu = a9_to_gl10(u)
    xv = a9_to_gl10(v)
    return 10 * sum(a * b for a, b in zip(xu, xv)) - sum(xu) * sum(xv)


def distinct_permutations(seq):
    """Generate all distinct permutations of a sequence cleanly."""
    counts = Counter(seq)
    items = sorted(counts.keys())
    n = len(seq)
    cur = [0] * n
    out = []

    def backtrack(pos):
        if pos == n:
            out.append(tuple(cur))
            return
        for val in items:
            if counts[val] > 0:
                counts[val] -= 1
                cur[pos] = val
                backtrack(pos + 1)
                counts[val] += 1

    backtrack(0)
    return out


def a9_weyl_orbit_v10(l, p_G):
    """Return sorted list of all v10 vectors in the W(A_9) orbit of (l, p_G)."""
    x = a9_to_gl10(p_G)
    perms = distinct_permutations(x)
    out = []
    for xp in perms:
        w = gl10_to_a9(xp)
        v10 = a9_G_to_v10(l, w)
        assert v10 is not None
        out.append(v10)
    return out


def weyl_dim_a9(p):
    """Exact Weyl dimension formula for A_9 = SL(10) irrep with Dynkin label p."""
    num = 1
    den = 1
    for i in range(10):
        for j in range(i + 1, 10):
            num *= (j - i) + sum(p[k] for k in range(i, j))
            den *= (j - i)
    assert num % den == 0
    return num // den


# Precompute the 45 positive roots of A_9 in GL(10) and Dynkin coordinates
A9_POS_ROOTS_GL10 = [(i, j) for i in range(10) for j in range(i + 1, 10)]
A9_RHO_G = (1,) * 9
A9_RHO_GL10 = a9_to_gl10(A9_RHO_G)


def freudenthal_a9_dominant(p_G):
    """Exact Freudenthal weight multiplicities of V(p_G) on all dominant weights q_G <= p_G.
    Returns dict {q_G: mult_in_Vp} and verifies total dimension == weyl_dim_a9(p_G).
    """
    # Enumerate all dominant q_G <= p_G by BFS downward using simple roots of A_9?
    # Better: any dominant q_G in V(p_G) has (q_G, q_G)_{A9} <= (p_G, p_G)_{A9} and same 10-ality,
    # and p_G - q_G in Q_+(A_9) (so sum(v_G) <= sum(v_G(p_G)) and integer).
    # Actually, BFS over dominant weights via q_G - alpha (not always dominant) or directly
    # enumerate all dominant q_G with 10*(q, q) <= 10*(p, p) and same 10-ality, then filter p_G - q_G in Q_+(A_9)!
    bound10 = a9_pair_10(p_G, p_G)
    tenality = sum((j + 1) * p_G[j] for j in range(9)) % 10
    dom_cands = enumerate_dominant_a9_bound(bound10, tenality)

    # Filter to q_G <= p_G in A_9 root lattice (i.e. (C_{A9}^{-1} (p - q))_i? No! p - q in Q_+(A_9)
    # means C_{A9}^{-1} (p - q) is >= 0 AND p - q is in Q(A_9), wait: (C_{A9}^{-1} (p - q))_i = coeff of alpha_i!
    # Wait: coeff of alpha_i in (p - q) IS (C_{A9}^{-1} (p - q))_i! Let's check:
    # A simple root alpha_k has Dynkin label C_{A9}[., k], so C_{A9}^{-1} * (sum c_k alpha_k) = c!!
    # YES! So p - q in Q_+(A_9) iff C_{A9}^{-1} (p - q) is a tuple of NONNEGATIVE INTEGERS!
    valid_q = []
    for q in dom_cands:
        diff = [p_G[j] - q[j] for j in range(9)]
        coeffs10 = [sum(INV_CA9_10[i][j] * diff[j] for j in range(9)) for i in range(9)]
        if all(c >= 0 and c % 10 == 0 for c in coeffs10):
            valid_q.append((sum(c // 10 for c in coeffs10), q))

    valid_q.sort(key=lambda item: item[0])  # increasing distance from p_G
    mults = {p_G: 1}
    p_rho_sq = a9_pair_10(tuple(p_G[i] + 1 for i in range(9)), tuple(p_G[i] + 1 for i in range(9)))

    for dist, q in valid_q:
        if q == p_G:
            continue
        q_rho = tuple(q[i] + 1 for i in range(9))
        denom = p_rho_sq - a9_pair_10(q_rho, q_rho)
        assert denom > 0
        xq = a9_to_gl10(q)
        rhs10 = 0
        for a, b in A9_POS_ROOTS_GL10:
            k = 1
            while True:
                xk = list(xq)
                xk[a] += k
                xk[b] -= k
                wk = gl10_to_a9(xk)
                wk_dom = a9_dom(wk)
                m_wk = mults.get(wk_dom, 0)
                if m_wk == 0:
                    # Wait: could m_wk be 0 at k=1 and nonzero at k=2? No, root strings in irreps are saturated!
                    break
                # 10 * (xk, e_a - e_b)_{A9} = 10 * (xk[a] - xk[b])
                pair_val_10 = 10 * (xk[a] - xk[b])
                rhs10 += 2 * pair_val_10 * m_wk
                k += 1
        assert rhs10 % denom == 0
        val = rhs10 // denom
        if val > 0:
            mults[q] = val

    # Verify Weyl dimension
    dim_sum = 0
    for q, mq in mults.items():
        orb_sz = len(distinct_permutations(a9_to_gl10(q)))
        dim_sum += mq * orb_sz
    wdim = weyl_dim_a9(p_G)
    assert dim_sum == wdim, f"Weyl dim mismatch for {p_G}: {dim_sum} != {wdim}"
    return mults, wdim


def enumerate_dominant_a9_bound(bound10, tenality_mod10):
    """Enumerate all p in Z_{>=0}^9 with 10 * (p, p)_{A9} <= bound10 and sum (j+1)p_j == tenality (mod 10)."""
    out = []
    p = [0] * 9

    def rec(idx, cur_sum_ten, cur_q10):
        if idx == 9:
            if cur_sum_ten % 10 == tenality_mod10:
                out.append(tuple(p))
            return
        max_val = 0
        while True:
            # Incremental contribution of setting p[idx] = val:
            # q10_new = cur_q10 + val^2 * INV[idx][idx] + 2 * val * sum_{i < idx} p[i] * INV[i][idx]
            cross = sum(p[i] * INV_CA9_10[i][idx] for i in range(idx))
            q10_new = cur_q10 + max_val * max_val * INV_CA9_10[idx][idx] + 2 * max_val * cross
            if q10_new > bound10:
                break
            p[idx] = max_val
            rec(idx + 1, cur_sum_ten + (idx + 1) * max_val, q10_new)
            max_val += 1
        p[idx] = 0

    rec(0, 0, 0)
    return out


# ---------------------------------------------------------------------------
# Billiard reduction and web coordinates
# ---------------------------------------------------------------------------

def to_web(v10):
    L = v10[9]
    f = v10[8] - v10[9]
    x = tuple(v10[i] - v10[8] * stack.DELTA[i] for i in range(8))
    return x, L, f


def half_sq8(x):
    p = e8.pair(x, x)
    assert p % 2 == 0
    return p // 2


def pf_parity(v10):
    """Matter parity P_F = (-1)^{v_6} == (-1)^{pair_8(x, alpha_2 + alpha_5)}."""
    x, _, _ = to_web(v10)
    p_v6 = -1 if (v10[5] % 2 == 1) else 1
    p_alg = -1 if (e8.pair(x, e8.add(e8.node(1), e8.node(4))) % 2 == 1) else 1
    assert p_v6 == p_alg
    return p_v6


def billiard_reduce(v10, max_steps=100000):
    """Reduce v10 into anti-dominant chamber K_10 = {v : C_10 v <= 0} (or simple root if real)."""
    cur = list(v10)
    p = pairing_vec10(cur)
    steps = 0
    for _ in range(max_steps):
        idx = next((i for i in range(10) if p[i] > 0), None)
        if idx is None:
            return tuple(cur), steps
        c = p[idx]
        cur[idx] -= c
        for j in range(10):
            if C10[j][idx] != 0:
                p[j] -= c * C10[j][idx]
        steps += 1
    raise RuntimeError("Exceeded max_steps in billiard_reduce")


# ---------------------------------------------------------------------------
# PART 1: Exact Peterson recursion for A_9 levels l = 0..6
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    L_MAX = 6
    print(f"=== Run 1545: E_10 A_9 Level Decomposition (l = 0..{L_MAX}) and Web Bridge ===")

    c_dict = {l: {} for l in range(L_MAX + 1)}      # l -> {v10: Fraction(c_v)}
    mult_vec = {l: {} for l in range(L_MAX + 1)}    # l -> {v10: int(mult)} (for mult > 0)
    mult_dom = {l: {} for l in range(L_MAX + 1)}    # l -> {p_G: int(mult)}
    level_irreps = {}                               # l -> list of irrep dicts
    level_timings = {}

    # l = 0: 45 positive roots of A_9
    t0 = time.time()
    a9_roots = []
    for a in range(9):
        for b in range(a, 9):
            v = [0] * 10
            for k in range(a, b + 1):
                v[G_NODES[k]] = 1
            v = tuple(v)
            assert nrm10(v) == 2
            a9_roots.append(v)
            c_dict[0][v] = F(1)
            mult_vec[0][v] = 1
            for d in range(2, 16):
                c_dict[0][tuple(d * c for c in v)] = F(1, d)
    assert len(a9_roots) == 45
    level_timings[0] = round(time.time() - t0, 4)
    print(f"l = 0: {len(a9_roots)} A_9 positive roots (all nrm=2, mult=1) [{level_timings[0]:.3f}s]")

    # l = 1..L_MAX
    for l in range(1, L_MAX + 1):
        tl = time.time()
        bound10 = 20 + l * l  # v^2 <= 2 <=> 10*(p, p) <= 20 + l^2
        tenality = (-7 * l) % 10
        dom_cands = enumerate_dominant_a9_bound(bound10, tenality)

        # Compute exact v10_anti, nrm, and height for each candidate
        cand_info = []
        for p_G in dom_cands:
            p_anti = a9_anti(p_G)
            v_anti = a9_G_to_v10(l, p_anti)
            assert v_anti is not None
            assert all(x >= 0 for x in v_anti)
            nv = nrm10(v_anti)
            assert nv <= 2 and nv % 2 == 0
            cand_info.append((-nv, sum(v_anti), p_G, v_anti, nv))

        # Process in order of DECREASING nrm (increasing -nv), then increasing height
        cand_info.sort()

        # Pre-populate n*u for n >= 2 dividing l where u is a REAL root (nrm == 2) at level l // n
        for d in range(2, l + 1):
            if l % d == 0:
                l_sub = l // d
                for u, m_u in mult_vec[l_sub].items():
                    if nrm10(u) == 2:
                        nu = tuple(d * c for c in u)
                        # Only need n*u if (nu)^2 > 2 (which is automatic for u^2 = 2, d >= 2)
                        assert nrm10(nu) == 2 * d * d > 2
                        # Since u is real, nu / k for 1 <= k < d has norm 2*(d/k)^2 > 2 -> mult = 0
                        c_dict[l][nu] = F(1, d)

        # Run Peterson on each dominant candidate via its unique A_9-anti-dominant representative
        for _, h_anti, p_G, v_anti, nv in cand_info:
            if v_anti == (0, 1, 0, 0, 0, 0, 0, 0, 0, 0):
                # Simple root alpha_2
                c_val = F(1)
                m_val = 1
            else:
                denom = F(nv - 2 * h_anti)
                assert denom < 0, f"Non-negative denom {denom} at l={l}, v_anti={v_anti}"
                rhs = F(0)
                for l1 in range(0, l // 2 + 1):
                    l2 = l - l1
                    fac = 1 if l1 == l2 else 2
                    d1 = c_dict[l1]
                    d2 = c_dict[l2]
                    for v1, c1 in d1.items():
                        v2 = tuple(v_anti[k] - v1[k] for k in range(10))
                        c2 = d2.get(v2)
                        if c2 is not None:
                            rhs += fac * pair10(v1, v2) * c1 * c2
                c_val = rhs / denom
                sub = F(0)
                for d in range(2, l + 1):
                    if l % d == 0 and all(v_anti[k] % d == 0 for k in range(10)):
                        u_sub = tuple(v_anti[k] // d for k in range(10))
                        m_sub = mult_vec[l // d].get(u_sub, 0)
                        if m_sub:
                            sub += F(m_sub, d)
                m_exact = c_val - sub
                assert m_exact.denominator == 1 and m_exact >= 0, (
                    f"Bad mult {m_exact} at l={l}, p_G={p_G}, v_anti={v_anti}"
                )
                m_val = int(m_exact)

            mult_dom[l][p_G] = m_val
            if c_val != 0 or m_val > 0:
                orb = a9_weyl_orbit_v10(l, p_G)
                for w in orb:
                    if c_val != 0:
                        c_dict[l][w] = c_val
                    if m_val > 0:
                        mult_vec[l][w] = m_val

        # Peel A_9 irreps using Freudenthal
        rem = Counter(mult_dom[l])
        # Sort dominant candidates by decreasing sum(v_G) (strict refinement of A_9 dominance order)
        ordered_p = sorted(
            [p_G for p_G in dom_cands if rem[p_G] > 0],
            key=lambda p: (sum(a9_G_to_v10(l, p)), p),
            reverse=True,
        )
        irreps = []
        for p_G in ordered_p:
            outer = rem[p_G]
            if outer == 0:
                continue
            assert outer > 0
            irr_mults, wdim = freudenthal_a9_dominant(p_G)
            for q_G, inner_m in irr_mults.items():
                rem[q_G] -= outer * inner_m
                assert rem[q_G] >= 0, f"Negative remainder at l={l}, p={p_G}, q={q_G}: {rem[q_G]}"
            v_dom = a9_G_to_v10(l, p_G)
            v_anti = a9_G_to_v10(l, a9_anti(p_G))
            nv = nrm10(v_dom)
            irreps.append({
                "p_G": list(p_G),
                "p_B": list(pG_to_pB(p_G)),
                "dim": wdim,
                "outer_mult": outer,
                "nrm_hw": nv,
                "M2_hw": -nv,
                "v_dom": list(v_dom),
                "v_anti": list(v_anti),
                "dominant_weights": [
                    {
                        "q_G": list(q),
                        "q_B": list(pG_to_pB(q)),
                        "inner_mult": im,
                        "orbit_size": len(distinct_permutations(a9_to_gl10(q))),
                        "nrm": nrm10(a9_G_to_v10(l, q)),
                    }
                    for q, im in sorted(irr_mults.items(), key=lambda kv: (-nrm10(a9_G_to_v10(l, kv[0])), kv[0]))
                ],
            })
        assert all(val == 0 for val in rem.values())
        level_irreps[l] = irreps
        level_timings[l] = round(time.time() - tl, 4)
        total_dim = sum(ir["dim"] * ir["outer_mult"] for ir in irreps)
        distinct_vecs = len(mult_vec[l])
        summary_str = ", ".join(
            f"{ir['outer_mult']}*{ir['dim']}{ir['p_G']}(nrm={ir['nrm_hw']})"
            for ir in irreps
        )
        print(
            f"l = {l}: cands={len(dom_cands)}, distinct_roots={distinct_vecs}, "
            f"total_dim={total_dim}, irreps=[{summary_str}] [{level_timings[l]:.3f}s]"
        )

    # Extra check: verify Peterson gives mult = 0 on a sample nrm = 4 vector at l = 1 and l = 2
    # At l = 1, p_G = [0,0,0,0,0,0,0,0,0]? Wait: sum j p_j == 3 mod 10. Try [0,1,0,0,0,0,0,0,0]? sum=2.
    # Try [0,0,0,0,0,0,0,1,0]? sum=8. Try [1,1,0,0,0,0,0,0,0] -> sum=3, 10*(p,p) = 9+16+2*8 = 41 -> nrm = 4.0!
    sample_nrm4_checks = []
    for l_chk, p_chk in [(1, (1, 1, 0, 0, 0, 0, 0, 0, 0)), (2, (0, 0, 1, 0, 0, 0, 0, 0, 0))]:
        # Wait: for l=2, sum j p_j == 6 mod 10 -> try (1,0,0,0,1,0,0,0,0) (sum=6, 10*(p,p)=9+25+10=44 -> nrm=4)
        if l_chk == 2:
            p_chk = (1, 0, 0, 0, 1, 0, 0, 0, 0)
        v_a = a9_G_to_v10(l_chk, a9_anti(p_chk))
        assert v_a is not None and nrm10(v_a) == 4
        denom = F(4 - 2 * sum(v_a))
        rhs = F(0)
        for l1 in range(0, l_chk // 2 + 1):
            l2 = l_chk - l1
            fac = 1 if l1 == l2 else 2
            for v1, c1 in c_dict[l1].items():
                v2 = tuple(v_a[k] - v1[k] for k in range(10))
                c2 = c_dict[l2].get(v2)
                if c2 is not None:
                    rhs += fac * pair10(v1, v2) * c1 * c2
        c_chk = rhs / denom
        assert c_chk == 0
        sample_nrm4_checks.append({"l": l_chk, "p_G": list(p_chk), "nrm": 4, "peterson_c": 0})
    print(f"Verified sample nrm=4 Peterson checks give c=0: {sample_nrm4_checks}")

    # -----------------------------------------------------------------------
    # PART 2: Exact bridge to E_8, E_9, and E_{10} web shells (L, f, h_x, P_F, K_{10})
    # -----------------------------------------------------------------------
    print("\n=== PART 2: Web-Shell Bridge & E_8 SM Sector Slicing ===")

    # 2A: Slice l = 0..3 (and 4..6) across (L = v_10, f = v_9 - v_10, nrm, P_F)
    web_slices = {}
    for l in range(0, L_MAX + 1):
        by_L = defaultdict(lambda: {"distinct": 0, "weighted_dim": 0, "pf_plus_dim": 0, "pf_minus_dim": 0})
        by_Lf_nrm = Counter()
        for v, m in mult_vec[l].items():
            x, L, f = to_web(v)
            nv = nrm10(v)
            pf = pf_parity(v)
            hx = half_sq8(x)
            assert nv == 2 * hx - 2 * L * f
            by_L[L]["distinct"] += 1
            by_L[L]["weighted_dim"] += m
            if pf == 1:
                by_L[L]["pf_plus_dim"] += m
            else:
                by_L[L]["pf_minus_dim"] += m
            by_Lf_nrm[(L, f, hx, nv, pf)] += m
        web_slices[l] = {
            "by_L": {str(k): dict(v) for k, v in sorted(by_L.items())},
            "by_Lf_hx_nrm_pf": [
                {
                    "L": L, "f": f, "h_x": hx, "nrm": nv, "M2": -nv, "P_F": pf,
                    "weighted_dim": cnt,
                }
                for (L, f, hx, nv, pf), cnt in sorted(by_Lf_nrm.items())
            ],
        }

    for l in range(0, 4):
        print(f"Web L-slice at l = {l}: {web_slices[l]['by_L']}")

    # 2B: E_8 (L = 0, f = 0) slice across l = 0..6 and Standard Model mapping
    sm = standard_model.page_data()
    sm_by_idx = {row["i"]: row for row in sm["rows"]}

    e8_pos_roots = [v for v in e8.ROOTS if sum(v) > 0]
    assert len(e8_pos_roots) == 120
    e8_slice_counts = Counter()
    e8_sm_breakdown = defaultdict(lambda: defaultdict(Counter))

    for l in range(0, L_MAX + 1):
        for v, m in mult_vec[l].items():
            x, L, f = to_web(v)
            if L == 0 and f == 0:
                assert m == 1 and nrm10(v) == 2
                v8 = v[:8]
                assert v8 == x and e8.is_root(v8) and sum(v8) > 0
                row = sm_by_idx[e8.INDEX[v8]]
                e8_slice_counts[l] += 1
                grp = row["g"]
                c_lab = tuple(row["cp"]) if row["cp"] is not None else None
                c_kind = (f"{row['ck']}:{c_lab}") if c_lab is not None else "non_copy"
                pf = pf_parity(v)
                st = row["st"]
                e8_sm_breakdown[l]["group"][grp] += 1
                e8_sm_breakdown[l]["copy_kind"][c_kind] += 1
                e8_sm_breakdown[l]["cell"][row["cell"]] += 1
                e8_sm_breakdown[l]["P_F"][pf] += 1
                e8_sm_breakdown[l]["storey"][st] += 1
                e8_sm_breakdown[l]["block"][row["blk"]] += 1
                if row["mem"] is not None:
                    e8_sm_breakdown[l]["member"][row["mem"]] += 1
                    e8_sm_breakdown[l]["copy_member"][f"{c_kind}:{row['mem']}"] += 1

    assert sum(e8_slice_counts.values()) == 120
    assert dict(e8_slice_counts) == {0: 28, 1: 56, 2: 28, 3: 8}
    print(f"Verified E_8 (L=0, f=0) positive roots slice by l: {dict(e8_slice_counts)} (sum = 120)")
    for l in range(0, 4):
        print(f"  l={l} E_8 SM groups: {dict(e8_sm_breakdown[l]['group'])}, P_F: {dict(e8_sm_breakdown[l]['P_F'])}, storeys: {dict(e8_sm_breakdown[l]['storey'])}")
        print(f"       copy_member: {dict(sorted(e8_sm_breakdown[l]['copy_member'].items()))}")

    # 2C: Explicit inspection of ALL nrm <= 0 roots across l = 0..6 and their K_{10} billiard orbits
    imag_details = {}
    for l in range(0, L_MAX + 1):
        imag_list = []
        k10_summary = Counter()
        m2_web_summary = Counter()
        for v, m in sorted(mult_vec[l].items()):
            nv = nrm10(v)
            if nv <= 0:
                x, L, f = to_web(v)
                hx = half_sq8(x)
                pf = pf_parity(v)
                v_red, bounces = billiard_reduce(v)
                x_r, L_r, f_r = to_web(v_red)
                p_red = pairing_vec10(v_red)
                # Identify K_10 orbit label
                if nv == 0:
                    g = math.gcd(*v_red)
                    assert v_red == tuple(g * c for c in stack.DELTA10)
                    orb_label = "DELTA10" if g == 1 else f"{g}*DELTA10"
                else:
                    orb_label = f"K10(M2={-nv},a={[-c for c in p_red]},L={L_r},f={f_r})"
                    m2_web_summary[(nv, L, f, hx, pf, m)] += 1
                k10_summary[(nv, orb_label, m, pf)] += 1
                if l <= 4:
                    imag_list.append({
                        "v10": list(v),
                        "mult": m,
                        "nrm": nv,
                        "M2": -nv,
                        "L": L,
                        "f": f,
                        "h_x": hx,
                        "P_F": pf,
                        "bounces": bounces,
                        "v_K10": list(v_red),
                        "K10_orbit": orb_label,
                    })
        imag_details[l] = {
            "count_distinct_imag": sum(k10_summary.values()),
            "total_imag_dim": sum(m * cnt for (_, _, m, _), cnt in k10_summary.items()),
            "summary": [
                {"nrm": nv, "M2": -nv, "K10_orbit": lbl, "mult_each": m, "P_F": pf, "vec_count": cnt}
                for (nv, lbl, m, pf), cnt in sorted(k10_summary.items())
            ],
            "timelike_web_slices": [
                {"nrm": nv, "M2": -nv, "L": L, "f": f, "h_x": hx, "P_F": pf, "mult_each": m, "vec_count": cnt}
                for (nv, L, f, hx, pf, m), cnt in sorted(m2_web_summary.items())
            ],
            "vectors": imag_list,
        }
        if k10_summary:
            print(f"Imaginary (nrm <= 0) at l = {l}: {imag_details[l]['summary']}")
            if m2_web_summary:
                print(f"  Timelike web slices at l = {l}: {imag_details[l]['timelike_web_slices']}")

    # 2D: Check l = 3 (440) and l = 6 (first nrm = -2 multiplet) explicitly
    total_time = round(time.time() - t_start, 3)
    print(f"\nCompleted Run 1545 in {total_time:.3f}s.")

    results = {
        "meta": {
            "run": 1545,
            "date": "2026-11-28",
            "runtime_sec": total_time,
            "l_max": L_MAX,
            "G_nodes_1based": [i + 1 for i in G_NODES],
            "B_nodes_1based": [i + 1 for i in B_NODES],
            "deleted_node_1based": DELETED_NODE_IDX + 1,
        },
        "part1_peterson_levels": {
            str(l): {
                "timing_sec": level_timings[l],
                "distinct_root_vectors": len(mult_vec[l]),
                "total_root_space_dim": sum(mult_vec[l].values()),
                "irreps": level_irreps.get(l, []),
            }
            for l in range(0, L_MAX + 1)
        },
        "sample_nrm4_checks": sample_nrm4_checks,
        "part2_web_slices": {str(l): web_slices[l] for l in range(0, L_MAX + 1)},
        "part2_e8_slice": {
            "counts_by_l": {str(k): v for k, v in sorted(e8_slice_counts.items())},
            "sm_breakdown_by_l": {
                str(l): {
                    field: {str(k): v for k, v in sorted(cnt.items(), key=lambda kv: str(kv[0]))}
                    for field, cnt in fields.items()
                }
                for l, fields in sorted(e8_sm_breakdown.items())
            },
        },
        "part2_imaginary_and_k10": {str(l): imag_details[l] for l in range(0, L_MAX + 1)},
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
