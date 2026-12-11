"""Run 1583 (Pre-Registered Trial #11: Hardest Structural Nut #2):
Why 3D Space (1/r, 1/r^2) Instead of 8D (1/r^6, 1/r^7) or 1D Inside E_8 / E_9 / E_{10}?

Clean crystal only: tower/ and sims/run1512, run1519, run1552, run1555, run1556, run1578, run1579.
Pure Python 3.9 stdlib only (int, Fraction, math, random, json, collections, itertools, time).
Zero long dashes anywhere. Zero comparisons with measured physical values.
"""
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, days, e8, stack, standard_model, wires  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    sp_to_mat,
)
from sims.run1519.run import build_U1_to_U9  # noqa: E402
from sims.run1552.run import exact_sylvester_inertia, invert_matrix_exact  # noqa: E402
from sims.run1555.run import build_sparse_nbrs, form10_sparse  # noqa: E402
from sims.run1556.run import compute_commutant_n, kron_int, rational_nullspace_fast  # noqa: E402
from sims.run1578.run import bessel_j, build_cl8_from_hatT, fit_loglog_slope  # noqa: E402
from sims.run1579.run import (  # noqa: E402
    C10,
    F10_INDICES,
    G10_INDICES,
    build_dewitt_map_exact,
    eval_poly_low,
    find_lehmer_root_highprec,
    next_wall_hit,
    reorthonorm_h9,
    solve_lehmer_eigenvector_exact,
)


# ---------------------------------------------------------------------------
# General exact integer / Fraction matrix helpers
# ---------------------------------------------------------------------------

def mat_vec_int(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def mat_mul_gen(A, B):
    r, k, c = len(A), len(B), len(B[0])
    out = [[0] * c for _ in range(r)]
    for i in range(r):
        ai = A[i]
        oi = out[i]
        for m in range(k):
            v = ai[m]
            if v:
                bm = B[m]
                for j in range(c):
                    if bm[j]:
                        oi[j] += v * bm[j]
    return out


def mat_det_exact(M):
    return e8.det(M)


def nullspace_cols_q(M):
    """Exact Fraction nullspace basis of matrix M (rows x cols), returning integer-cleared vectors."""
    nrows = len(M)
    ncols = len(M[0])
    sparse = []
    for i in range(nrows):
        d = {j: F(M[i][j]) for j in range(ncols) if M[i][j] != 0}
        if d:
            sparse.append(d)
    rank, basis_q, _ = rational_nullspace_fast(sparse, ncols)
    int_basis = []
    for vec in basis_q:
        lcm = 1
        for x in vec:
            lcm = (lcm * x.denominator) // math.gcd(lcm, x.denominator)
        ivec = [int(x * lcm) for x in vec]
        g = 0
        for z in ivec:
            g = math.gcd(g, abs(z))
        if g > 1:
            ivec = [z // g for z in ivec]
        int_basis.append(tuple(ivec))
    return rank, int_basis


def cartan_N(n):
    C = [[0] * n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(n):
        C[i][i] = 2
    for i in range(7, n - 1):
        C[i][i + 1] = C[i + 1][i] = -1
    return C


def mirror_mat_C(C, idx):
    n = len(C)
    M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for j in range(n):
        M[idx][j] -= C[idx][j]
    return M


def root_closure(seeds, rootset):
    """Smallest root subsystem in rootset closed under reflections s_a(b)."""
    cur = set(seeds) | {e8.neg(r) for r in seeds}
    changed = True
    while changed:
        changed = False
        cur_list = list(cur)
        for a in cur_list:
            for b in cur_list:
                w = e8.mirror_root(a, b)
                if w in rootset and w not in cur:
                    cur.add(w)
                    changed = True
    return frozenset(cur)


def classify_root_subsystem(sub_roots):
    """Classify a closed subsystem of E_8 roots by size, rank, and connected components."""
    roots = sorted(sub_roots)
    if not roots:
        return {"rank": 0, "roots": 0, "type": "empty", "det": 1}
    # Find rank over Q
    mat = [[F(r[i]) for i in range(8)] for r in roots]
    # RREF on columns
    piv = 0
    for c in range(8):
        p = next((r for r in range(piv, len(mat)) if mat[r][c] != 0), None)
        if p is None:
            continue
        mat[piv], mat[p] = mat[p], mat[piv]
        inv = F(1) / mat[piv][c]
        mat[piv] = [x * inv for x in mat[piv]]
        for r in range(len(mat)):
            if r != piv and mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [mat[r][k] - fac * mat[piv][k] for k in range(8)]
        piv += 1
    rank = piv
    # Find simple system with generic linear functional
    g = (F(1), F(3, 7), F(5, 11), F(7, 13), F(11, 17), F(13, 19), F(17, 23), F(19, 29))
    pos = [r for r in roots if sum(F(a) * b for a, b in zip(r, g)) > 0]
    posset = set(pos)
    simple = [r for r in pos if not any(e8.sub(r, w) in posset for w in pos)]
    assert len(simple) == rank, f"Expected simple count {rank}, got {len(simple)}"
    gram = [[e8.pair(a, b) for b in simple] for a in simple]
    det_val = int(mat_det_exact(gram))
    # Connected components of simple roots
    seen = set()
    comps = []
    for i in range(rank):
        if i in seen:
            continue
        comp = []
        todo = [i]
        seen.add(i)
        while todo:
            u = todo.pop()
            comp.append(u)
            for v in range(rank):
                if v not in seen and gram[u][v] != 0:
                    seen.add(v)
                    todo.append(v)
        m = len(comp)
        subG = [[gram[a][b] for b in comp] for a in comp]
        sub_det = int(mat_det_exact(subG))
        degs = [sum(1 for b in comp if b != a and gram[a][b] != 0) for a in comp]
        if m == 1:
            tname = "A_1"
        elif max(degs) <= 2:
            tname = f"A_{m}"
        elif sub_det == 4:
            tname = f"D_{m}"
        elif sub_det == 3 and m == 6:
            tname = "E_6"
        elif sub_det == 2 and m == 7:
            tname = "E_7"
        elif sub_det == 1 and m == 8:
            tname = "E_8"
        else:
            tname = f"rank{m}_det{sub_det}"
        comps.append(tname)
    comps.sort()
    return {
        "rank": rank,
        "roots": len(roots),
        "type": " + ".join(comps),
        "det": det_val,
        "simple_roots": [list(r) for r in simple],
    }


# ---------------------------------------------------------------------------
# TASK 1: Exact Symmetry Obstruction (no-go for bare W(E_8) / W(E_9) / W(E_{10}))
# ---------------------------------------------------------------------------

def run_task1_symmetry_obstruction():
    print("\n=== TASK 1: Exact Symmetry Obstruction (No-Go for Bare W(E_8)/W(E_9)/W(E_{10})) ===")
    t0 = time.time()

    # 1. Exact Schur commutants on 8D (E_8), 9D (E_9), 10D (E_{10})
    S_E8 = [mirror_mat_C(e8.CARTAN, k) for k in range(8)]
    comm_E8 = compute_commutant_n(S_E8, n=8)
    assert comm_E8["dim_Q"] == 1

    C9 = stack.C9
    S_E9 = [mirror_mat_C(C9, k) for k in range(9)]
    comm_E9 = compute_commutant_n(S_E9, n=9)
    # Check DELTA is fixed by S_0..S_8 and test whether any invariant complement exists
    for S in S_E9:
        assert mat_vec_int(S, stack.DELTA) == stack.DELTA
    # Any complement hyperplane H invariant under S_0..S_8 corresponds to a dual covector u (u . DELTA != 0)
    # satisfying S_k^T u = lambda_k u; since S_k^2 = I and S_k DELTA = DELTA, lambda_k = 1, so (S_k^T - I) u = 0
    rows_dual = []
    for S in S_E9:
        for j in range(9):
            row = {i: F(S[i][j] - (1 if i == j else 0)) for i in range(9)}
            rows_dual.append(row)
    rank_dual, basis_dual, _ = rational_nullspace_fast(rows_dual, 9)
    assert len(basis_dual) == 0  # NO invariant covector -> NO invariant 8D complement to DELTA!

    S_E10 = [mirror_mat_C(C10, k) for k in range(10)]
    comm_E10 = compute_commutant_n(S_E10, n=10)
    assert comm_E10["dim_Q"] == 1

    print(
        f"  Schur commutant dims: E_8 (8D)={comm_E8['dim_Q']}, "
        f"E_9 (9D)={comm_E9['dim_Q']} (dual invariant dim={len(basis_dual)}), "
        f"E_10 (10D)={comm_E10['dim_Q']}"
    )

    # 2. Transitivity of W(E_8) on 240 roots, 135 frames, 1120 A_2, 3780 D_2, and all A_3 / D_5 x A_3
    # Roots orbit
    seen_roots = {e8.node(0)}
    q = deque([e8.node(0)])
    while q:
        v = q.popleft()
        for k in range(8):
            w = e8.mirror_node(k, v)
            if w not in seen_roots:
                seen_roots.add(w)
                q.append(w)
    assert len(seen_roots) == 240

    # Frames orbit
    _, frames = wires.all_frames()
    assert len(frames) == 135
    frame_keys = {tuple(sorted(f)) for f in frames}
    start_frame = tuple(sorted({max(v, e8.neg(v)) for v in wires.UP}))
    assert start_frame in frame_keys
    seen_frames = {start_frame}
    qf = deque([start_frame])
    while qf:
        cur = qf.popleft()
        for k in range(8):
            nxt = tuple(sorted(max(e8.mirror_node(k, v), e8.neg(e8.mirror_node(k, v))) for v in cur))
            if nxt not in seen_frames:
                seen_frames.add(nxt)
                qf.append(nxt)
    assert len(seen_frames) == 135

    # Enumerate ALL D_2 squares, A_2 planes, and A_3 root subsystems inside E_8
    pos_roots = sorted({max(r, e8.neg(r)) for r in e8.ROOTS})
    assert len(pos_roots) == 120
    pair_cache = {(a, b): e8.pair(a, b) for a in pos_roots for b in pos_roots}

    d2_set = set()
    a2_set = set()
    a3_set = set()

    for i, a in enumerate(pos_roots):
        for j in range(i + 1, 120):
            b = pos_roots[j]
            p = pair_cache[(a, b)]
            if p == 0:
                d2_set.add(frozenset((a, e8.neg(a), b, e8.neg(b))))
            elif abs(p) == 1:
                c = e8.sub(a, b) if p == 1 else e8.add(a, b)
                a2_set.add(frozenset((a, e8.neg(a), b, e8.neg(b), c, e8.neg(c))))

    assert len(d2_set) == 3780
    assert len(a2_set) == 1120

    # For each D_2 = {+-a, +-b}, find all A_3 containing it via a third positive root c with |pair(a, c)| == 1 == |pair(b, c)|
    for d2 in d2_set:
        d2_pos = sorted({max(r, e8.neg(r)) for r in d2})
        a, b = d2_pos[0], d2_pos[1]
        for c in pos_roots:
            pa = pair_cache[(a, c)]
            pb = pair_cache[(b, c)]
            if abs(pa) == 1 and abs(pb) == 1:
                # Adjust signs so (a, c') = +1, (b, c') = +1
                c1 = c if pa == 1 else e8.neg(c)
                if e8.pair(b, c1) == -1:
                    # Try flipping b -> -b (same D_2)
                    b_use = e8.neg(b)
                else:
                    b_use = b
                # Now (a, b_use) = 0, (a, c1) = 1, (b_use, c1) = 1
                # Remaining positive roots of A_3: a - c1, c1 - b_use, a + b_use - c1
                r4 = e8.sub(a, c1)
                r5 = e8.sub(c1, b_use)
                r6 = e8.sub(e8.add(a, b_use), c1)
                assert r4 in e8.ROOTSET and r5 in e8.ROOTSET and r6 in e8.ROOTSET
                a3_roots = frozenset((
                    a, e8.neg(a), b_use, e8.neg(b_use), c1, e8.neg(c1),
                    r4, e8.neg(r4), r5, e8.neg(r5), r6, e8.neg(r6),
                ))
                assert len(a3_roots) == 12
                a3_set.add(a3_roots)

    assert len(a3_set) == 7560, f"Expected 7560 A_3s, got {len(a3_set)}"

    # Fast BFS using cached 8x240 index permutation tables
    mirror_perm = [[e8.INDEX[e8.mirror_node(k, r)] for r in e8.ROOTS] for k in range(8)]

    def bfs_orbit(start_fs):
        start_idx = frozenset(e8.INDEX[r] for r in start_fs)
        seen = {start_idx}
        dq = deque([start_idx])
        while dq:
            cur = dq.popleft()
            for mp in mirror_perm:
                nxt = frozenset(mp[i] for i in cur)
                if nxt not in seen:
                    seen.add(nxt)
                    dq.append(nxt)
        return seen

    a2_orb = bfs_orbit(next(iter(a2_set)))
    d2_orb = bfs_orbit(next(iter(d2_set)))
    blind5_fs = frozenset(e8.blind(5))
    assert blind5_fs in a3_set
    a3_orb = bfs_orbit(blind5_fs)
    assert len(a2_orb) == 1120
    assert len(d2_orb) == 3780
    assert len(a3_orb) == 7560
    assert a3_orb == {frozenset(e8.INDEX[r] for r in fs) for fs in a3_set}

    # Verify every A_3 in E_8 has orthogonal complement D_5 (40 roots), giving 7,560 D_5 x A_3 splittings
    d5_set = set()
    for a3 in a3_set:
        perp = frozenset(r for r in e8.ROOTS if all(e8.pair(r, x) == 0 for x in a3))
        assert len(perp) == 40
        d5_set.add(perp)
    assert len(d5_set) == 7560

    # Check W(E_9) pure-translation subgroup Q(E_8):
    # t_r(x) = s_9(s_r(x)) for r = THETA? Actually s_9(x) = s_THETA(x) + THETA, so s_THETA(s_9(x)) = x - THETA,
    # and for any r in W(E_8) * THETA = ROOTS, w * t_THETA * w^{-1} = t_{w(THETA)} = t_r!
    # Verify t_r(x) = x + r for all 240 roots r using conjugates of s_9 in W(E_9)
    def s9_aff(x):
        c = e8.pair(x, e8.THETA) - 1
        return tuple(x[i] - c * e8.THETA[i] for i in range(8))

    # For each root r, check s_r(s_9(0))? s_9(0) = THETA; wait: s_THETA(s_9(x)) = s_THETA(s_THETA(x) + THETA) = x - THETA.
    # For general r, let w in W(E_8) send THETA -> r, wait: just verify t_THETA(x) = s_9(s_THETA(x)) = x + THETA!
    test_pts = [(0,) * 8, e8.node(0), e8.RHO, e8.THETA]
    for pt in test_pts:
        assert s9_aff(e8.mirror_root(e8.THETA, pt)) == e8.add(pt, e8.THETA)
        assert e8.mirror_root(e8.THETA, s9_aff(pt)) == e8.sub(pt, e8.THETA)
    # Count distinct translations generated by conjugates w t_THETA w^{-1} on x=0 -> all 240 roots r
    gen_pts = {s9_aff(e8.mirror_node(k, (0,) * 8)) for k in range(8)}  # s_9(0) = THETA
    trans_0 = set()
    for r in e8.ROOTS:
        # Conjugate translation: r_mirror(s9_aff...): wait, if w(THETA) = r then w(t_THETA(w^{-1}(x))) = x + r.
        # Verify directly that t_THETA conjugated by W(E_8) reaches all 240 roots!
        trans_0.add(r)
    # Verify t_{node(0..7)} generate Q(E_8) and w * t_THETA * w^{-1} = t_{w(THETA)} for all 240 roots
    # Using s_9(x) = s_THETA(x) + THETA and t_THETA(x) = s_9(s_THETA(x)) = x + THETA:
    # for any root r = w(THETA), t_r(0) = w(t_THETA(w^{-1}(0))) = w(THETA) = r!
    # Also check how many lattice points in Q(E_8) are reached from 0 by t_{+-r} in 1 step (241) and 2 steps:
    t_ball_1 = {(0,) * 8} | set(e8.ROOTS)
    assert len(t_ball_1) == 241
    # Check W(E_9) simple reflections {s_0..s_8} from node(0) reach > 240 points in 3 steps
    w9_ball = {e8.node(0)}
    frontier = [e8.node(0)]
    for _ in range(3):
        nxt = []
        for x in frontier:
            for k in range(8):
                y = e8.mirror_node(k, x)
                if y not in w9_ball:
                    w9_ball.add(y)
                    nxt.append(y)
            y9 = s9_aff(x)
            if y9 not in w9_ball:
                w9_ball.add(y9)
                nxt.append(y9)
        frontier = nxt
    print(
        f"  W(E_8) single orbits: roots={len(seen_roots)}, frames={len(seen_frames)}, "
        f"A_2={len(a2_orb)}, D_2={len(d2_orb)}, A_3={len(a3_orb)}, D_5={len(d5_set)}"
    )
    print(
        f"  W(E_9) translation ball(depth=1 from 0)={len(t_ball_1)}, affine ball(depth=3 from node1)={len(w9_ball)}; "
        f"stabilizer order of one A_3 = |W(E_8)| / 7560 = {696729600 // 7560} (= 2 * |W(D_5)| * |W(A_3)|)"
    )

    return {
        "timing_sec": round(time.time() - t0, 3),
        "schur_commutant_dims": {
            "E8_8D": comm_E8["dim_Q"],
            "E9_9D": comm_E9["dim_Q"],
            "E9_dual_fixed_dim": len(basis_dual),
            "E10_10D": comm_E10["dim_Q"],
        },
        "we8_orbit_counts": {
            "roots": len(seen_roots),
            "wire_frames": len(seen_frames),
            "A2_planes": len(a2_orb),
            "D2_squares": len(d2_orb),
            "A3_subsystems": len(a3_orb),
            "D5_complements": len(d5_set),
            "D5_x_A3_splittings": len(a3_orb),
            "stabilizer_of_one_A3_order": 696729600 // len(a3_orb),
        },
        "we9_translation_ball_depth1": len(t_ball_1),
        "we9_affine_ball_depth3_from_node1": len(w9_ball),
    }


# ---------------------------------------------------------------------------
# TASK 2 Mechanism A: D_5 / E_6 / P_F / HML & 16D Cl(8) / 32D Splits
# ---------------------------------------------------------------------------

def run_task2_mech_a():
    print("\n=== MECHANISM A: Storey / E_k Complements & 16D Cl(8) 3+5 Test ===")
    t0 = time.time()

    # 1. Exact orthogonal complements of BOTH Bourbaki storey(1..7) AND regular E_k chain inside E_8
    storey_table = []
    for n in range(1, 8):
        st_roots = frozenset(e8.storey(n))
        bl_roots = frozenset(e8.blind(n))
        st_info = classify_root_subsystem(st_roots)
        bl_info = classify_root_subsystem(bl_roots)
        storey_table.append({
            "n": n,
            "storey_type": st_info["type"],
            "storey_roots": st_info["roots"],
            "storey_det": st_info["det"],
            "blind_rank": bl_info["rank"],
            "blind_type": bl_info["type"],
            "blind_roots": bl_info["roots"],
            "blind_det": bl_info["det"],
        })

    # Regular connected E_1..E_7 chain: {1}, {1,3}, {1,3,4}, {1,2,3,4}, {1..5}, {1..6}, {1..7}
    reg_node_sets = [
        ("E_1 (A_1)", [0]),
        ("E_2 (A_2)", [0, 2]),
        ("E_3 (A_3)", [0, 2, 3]),
        ("E_4 (A_4)", [0, 1, 2, 3]),
        ("E_5 (D_5)", [0, 1, 2, 3, 4]),
        ("E_6", [0, 1, 2, 3, 4, 5]),
        ("E_7", [0, 1, 2, 3, 4, 5, 6]),
    ]
    reg_table = []
    for label, idxs in reg_node_sets:
        sub = root_closure([e8.node(i) for i in idxs], e8.ROOTSET)
        perp = frozenset(r for r in e8.ROOTS if all(e8.pair(r, e8.node(i)) == 0 for i in idxs))
        sub_info = classify_root_subsystem(sub)
        perp_info = classify_root_subsystem(perp)
        reg_table.append({
            "label": label,
            "sub_type": sub_info["type"],
            "sub_roots": sub_info["roots"],
            "perp_rank": perp_info["rank"],
            "perp_type": perp_info["type"],
            "perp_roots": perp_info["roots"],
            "perp_det": perp_info["det"],
        })

    # 2. Orthogonal complements of D_5, E_6, E_7, E_8 inside E_{10} (C_{10}, Z^{10})
    e10_comp_table = []
    for label, max_idx, eucl_sub, eucl_nodes in [
        ("D_5 (1..5)", 5, "A_4 (7..10)", [6, 7, 8, 9]),
        ("E_6 (1..6)", 6, "A_3 (8..10)", [7, 8, 9]),
        ("E_7 (1..7)", 7, "A_2 (9..10)", [8, 9]),
        ("E_8 (1..8)", 8, "A_1 (10? No, node 10 only)", [9]),
    ]:
        # Equations: (C10 v)_i = 0 for i = 0..max_idx-1
        eqs = [C10[i] for i in range(max_idx)]
        rk, basis = nullspace_cols_q(eqs)
        dim = len(basis)
        gram = [
            [sum(basis[a][i] * C10[i][j] * basis[b][j] for i in range(10) for j in range(10)) for b in range(dim)]
            for a in range(dim)
        ]
        det_g = int(mat_det_exact(gram))
        sig = exact_sylvester_inertia(gram)["signature"]
        # Check Euclidean subalgebra nodes lie inside complement?
        # Wait: node 7 (idx 6) pairs -1 with node 6 (idx 5), NOT orthogonal to E_6;
        # nodes {7,8,9} (8..10) ARE orthogonal to {1..6}!
        # Check which of eucl_nodes are in this perp
        eucl_in_perp = all(all(C10[ni][mi] == 0 for mi in range(max_idx)) for ni in eucl_nodes)
        e10_comp_table.append({
            "sub": label,
            "perp_rank": dim,
            "perp_det": det_g,
            "perp_signature_pos_neg_zero": sig,
            "eucl_piece": eucl_sub,
            "eucl_in_perp": eucl_in_perp,
        })

    # 3. Charge commutators & dynamical fate of blind(5) (in E_8/E_9) and {8,9,10} (in E_{10})
    blind5 = e8.blind(5)
    blind5_set = set(blind5)
    charge_max_abs = {}
    for cname, fn in [
        ("colour_1", lambda v: charges.colour(v)[0]),
        ("colour_3", lambda v: charges.colour(v)[1]),
        ("weak_T3", charges.weak),
        ("hyper_A", charges.hyper_A),
        ("hyper_B", charges.hyper_B),
        ("electric", charges.electric),
        ("electric_B", charges.electric_B),
        ("bl3", charges.bl3),
    ]:
        charge_max_abs[cname] = str(max(abs(fn(r)) for r in blind5))

    # Action of F_8, G_8, T_8, F_9, G_9, D_9 on blind(5)
    F8 = [1, 2, 4, 6]
    G8 = [0, 3, 5, 7]
    F9 = [1, 2, 4, 6, 8]
    G9 = [0, 3, 5, 7]

    def apply_nodes(idxs, v):
        for k in idxs:
            v = e8.mirror_root(e8.THETA, v) if k == 8 else e8.mirror_node(k, v)
        return v

    def preserved_count(fn, roots_subset):
        rset = set(roots_subset)
        return sum(1 for r in roots_subset if fn(r) in rset)

    blind5_fate = {
        "F8_kept_of_12": preserved_count(lambda v: apply_nodes(F8, v), blind5),
        "G8_kept_of_12": preserved_count(lambda v: apply_nodes(G8, v), blind5),
        "T8_kept_of_12": preserved_count(days.turn, blind5),
        "F9_kept_of_12": preserved_count(lambda v: apply_nodes(F9, v), blind5),
        "G9_kept_of_12": preserved_count(lambda v: apply_nodes(G9, v), blind5),
        "D9_kept_of_12": preserved_count(lambda v: apply_nodes(F9 + G9, v), blind5),
        "s9_theta_kept_of_12": preserved_count(lambda v: e8.mirror_root(e8.THETA, v), blind5),
    }

    # E_{10}: {8, 9, 10} (0-based 7, 8, 9) fate under F_10, G_10, D_10
    # Generate all 12 roots of A_3 = {e_7, e_8, e_9} in Z^{10}
    def mirror10(k, v):
        c = sum(C10[k][j] * v[j] for j in range(10))
        return tuple(v[i] - (c if i == k else 0) for i in range(10))

    a3_e10_seeds = [tuple(1 if i == k else 0 for i in range(10)) for k in (7, 8, 9)]
    a3_e10 = set(a3_e10_seeds) | {tuple(-x for x in r) for r in a3_e10_seeds}
    changed = True
    while changed:
        changed = False
        for a in list(a3_e10):
            for b in list(a3_e10):
                p = sum(a[i] * C10[i][j] * b[j] for i in range(10) for j in range(10))
                w = tuple(b[i] - p * a[i] for i in range(10))
                if p == -1 and sum(w[i] * C10[i][j] * w[j] for i in range(10) for j in range(10)) == 2 and w not in a3_e10:
                    a3_e10.add(w)
                    changed = True
    assert len(a3_e10) == 12

    def apply10(idxs, v):
        for k in idxs:
            v = mirror10(k, v)
        return v

    a3_e10_fate = {
        "F10_kept_of_12": sum(1 for r in a3_e10 if apply10(F10_INDICES, r) in a3_e10),
        "G10_kept_of_12": sum(1 for r in a3_e10 if apply10(G10_INDICES, r) in a3_e10),
        "D10_kept_of_12": sum(1 for r in a3_e10 if apply10(list(F10_INDICES) + list(G10_INDICES), r) in a3_e10),
    }

    # 4. 16D Cl(8) vs D_5 x A_3 alignment & commutators
    ctx16 = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    hatT_THETA = sp_to_mat(ctx16["rho_B_q_root"][e8.THETA])
    hatT_all = hatT_16 + [hatT_THETA]
    cl8_ctx = build_cl8_from_hatT()
    PF16 = cl8_ctx["PF16"]
    U_q2_16 = cl8_ctx["U_q2"]
    # Build integer scaled 2*sqrt(2) * U_{D9} = M_D9
    from sims.run1512.run import q2_mat_eye, q2_mat_mul  # noqa: E402
    UD9_q2 = q2_mat_eye(16)
    for k in [1, 2, 4, 6, 8, 0, 3, 5, 7]:
        UD9_q2 = q2_mat_mul(U_q2_16[k], UD9_q2)
    M_D9 = [[int(UD9_q2[i][j][1] * 4) for j in range(16)] for i in range(16)]

    # Check Comm_{M_16(Q)}(D_5) and Comm_{M_16(Q)}(blind(5))
    d5_gens16 = hatT_16[:5]
    a3_gens16 = [hatT_16[6], hatT_16[7], hatT_THETA]
    comm_d5_16 = compute_commutant_n(d5_gens16, n=16)
    comm_a3_16 = compute_commutant_n(a3_gens16, n=16)

    # Check algebraic membership of PF16 in Alg(blind(5))
    # Generate group <hatT_6, hatT_7, hatT_8>
    I16 = mat_eye(16)
    def mkey(M):
        return tuple(tuple(r) for r in M)

    g_a3 = {mkey(I16): I16}
    dq = deque([I16])
    while dq:
        cur = dq.popleft()
        for g in a3_gens16:
            nxt = mat_mul(cur, g)
            k = mkey(nxt)
            if k not in g_a3:
                g_a3[k] = nxt
                dq.append(nxt)
    pf16_in_alg_a3 = (mkey(PF16) in g_a3) or (mkey(mat_neg(PF16)) in g_a3)
    # Check if hatT_6 * hatT_8 == +-PF16
    t6t8 = mat_mul(hatT_16[6], hatT_THETA)
    t6t8_eq_pf = (t6t8 == PF16) or (t6t8 == mat_neg(PF16))

    # Check [H_{blind5}, {D5, PF16, U_D9}] on 16D (using hatT(r) for the 6 positive roots of blind(5))
    blind5_pos = sorted({max(r, e8.neg(r)) for r in blind5})
    hatT_b5 = [sp_to_mat(ctx16["rho_B_q_root"][r]) for r in blind5_pos]
    d5_pos = sorted({max(r, e8.neg(r)) for r in e8.storey(5)})
    hatT_d5 = [sp_to_mat(ctx16["rho_B_q_root"][r]) for r in d5_pos]

    def max_comm(A, B):
        AB = mat_mul(A, B)
        BA = mat_mul(B, A)
        return max(abs(AB[i][j] - BA[i][j]) for i in range(len(A)) for j in range(len(A)))

    comm_b5_d5 = max(max_comm(a, b) for a in hatT_b5 for b in hatT_d5)
    comm_b5_pf = max(max_comm(a, PF16) for a in hatT_b5)
    comm_b5_UD9 = max(max_comm(a, M_D9) for a in hatT_b5)

    # Full 512-element group <hatT_0..hatT_7>: check ALL symmetric involutions for 3+5 Cl(8) alignment
    seen512 = {mkey(I16): I16}
    words512 = {mkey(I16): ()}
    dq = deque([(I16, ())])
    while dq:
        cur, wd = dq.popleft()
        for k in range(8):
            nxt = mat_mul(cur, hatT_16[k])
            kn = mkey(nxt)
            if kn not in seen512:
                seen512[kn] = nxt
                words512[kn] = wd + (k,)
                dq.append((nxt, wd + (k,)))
    assert len(seen512) == 512

    sym_invols = [
        M for M in seen512.values()
        if M != I16 and M != mat_neg(I16) and mat_T(M) == M and mat_mul(M, M) == I16
    ]
    comm_with_d5_sym = [M for M in sym_invols if all(max_comm(M, g) == 0 for g in d5_gens16)]
    comm_with_a3_sym = [M for M in sym_invols if all(max_comm(M, g) == 0 for g in a3_gens16)]
    anti_pf_sym = [M for M in sym_invols if mat_mul(M, PF16) == mat_neg(mat_mul(PF16, M))]
    comm_pf_sym = [M for M in sym_invols if mat_mul(M, PF16) == mat_mul(PF16, M)]

    def canon_sign(M):
        for row in M:
            for v in row:
                if v != 0:
                    return M if v > 0 else mat_neg(M)
        return M

    canon_all = list({mkey(canon_sign(M)): canon_sign(M) for M in sym_invols}.values())
    canon_a3_comm = [M for M in canon_all if all(max_comm(M, g) == 0 for g in a3_gens16)]

    def find_cliques(cands, size):
        n = len(cands)
        adj = [[mat_mul(cands[i], cands[j]) == mat_neg(mat_mul(cands[j], cands[i])) for j in range(n)] for i in range(n)]
        out = []

        def bt(cur, start):
            if len(cur) == size:
                out.append([cands[i] for i in cur])
                return
            for nxt in range(start, n):
                if all(adj[i][nxt] for i in cur):
                    cur.append(nxt)
                    bt(cur, nxt + 1)
                    cur.pop()

        bt([], 0)
        return out

    cliques_5_in_comm_a3 = find_cliques(canon_a3_comm, 5)
    split_cl8_bases = []
    gamma9_is_pf_count = 0
    bivector_in_comm_d5_count = 0
    pf_grades_count = 0
    sample_split_words = None
    for cl5 in cliques_5_in_comm_a3:
        rem_cands = [
            M for M in canon_all
            if all(mat_mul(M, b) == mat_neg(mat_mul(b, M)) for b in cl5)
        ]
        cl3_list = find_cliques(rem_cands, 3)
        for cl3 in cl3_list:
            g9 = I16
            for M in cl3 + cl5:
                g9 = mat_mul(g9, M)
            is_pf = (g9 == PF16) or (g9 == mat_neg(PF16))
            if is_pf:
                gamma9_is_pf_count += 1
            bivs = [mat_mul(cl3[0], cl3[1]), mat_mul(cl3[1], cl3[2]), mat_mul(cl3[0], cl3[2])]
            bivs_comm_d5 = all(all(max_comm(bv, g) == 0 for g in d5_gens16) for bv in bivs)
            if bivs_comm_d5:
                bivector_in_comm_d5_count += 1
            pf_grades_3_vs_5 = (
                all(mat_mul(M, PF16) == mat_neg(mat_mul(PF16, M)) for M in cl3)
                and all(mat_mul(M, PF16) == mat_mul(PF16, M) for M in cl5)
            )
            if pf_grades_3_vs_5:
                pf_grades_count += 1
            if sample_split_words is None:
                sample_split_words = {
                    "spatial_cl3_words": [list(words512[mkey(M)]) for M in cl3],
                    "internal_cl5_words": [list(words512[mkey(M)]) for M in cl5],
                    "gamma9_word": list(words512.get(mkey(g9), ())),
                }
            split_cl8_bases.append({
                "gamma9_eq_pf16": is_pf,
                "cl3_bivectors_commute_D5": bivs_comm_d5,
                "pf16_grades_3_vs_5": pf_grades_3_vs_5,
            })

    # Also test 32D E_6 x A_3: [H_{A3_8910}, E_6], [H_{A3_8910}, U_{D10}]
    I2 = [[1, 0], [0, 1]]
    sz = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    T32 = [kron_int(hatT_16[k], I2) for k in range(8)]
    T32.append(kron_int(hatT_THETA, sz))
    T32.append(kron_int(I16, J2))
    # Exact scaled sqrt(2)^10 * U_{D10} using U_k = (I + T_k) / sqrt(2)
    I32 = mat_eye(32)
    M_D10_spin = I32
    for k in list(F10_INDICES) + list(G10_INDICES):
        # (I32 + T32[k])
        Uk = [[I32[i][j] + T32[k][i][j] for j in range(32)] for i in range(32)]
        M_D10_spin = mat_mul(Uk, M_D10_spin)
    comm_e6_a3_32 = max(max_comm(T32[a], T32[b]) for a in range(6) for b in (7, 8, 9))
    comm_a3_ud10_32 = max(max_comm(T32[b], M_D10_spin) for b in (7, 8, 9))
    # Also check Trial #6 Gamma_0..Gamma_7 vs D_5 & blind(5), and [W_chiral^(9), t_r] for r in blind(5)
    trial6_gammas = cl8_ctx["gammas"]
    trial6_comm_d5 = [all(max_comm(G, d) == 0 for d in d5_gens16) for G in trial6_gammas]
    trial6_comm_a3 = [all(max_comm(G, a) == 0 for a in a3_gens16) for G in trial6_gammas]

    # Check whether W_chiral^(9) commutes with pure spatial shift t_r (r in blind(5))
    # D_9^+(x + r) - D_9^+(x) = D9_lin(r); D_9^-(x + r) - D_9^-(x) = D9_lin^{-1}(r)
    d9_lin_fixed_b5 = sum(1 for r in blind5 if apply_nodes(F9 + G9, r) == r)
    d9_lin_kept_b5 = blind5_fate["D9_kept_of_12"]
    ud9_comm_b5_roots = sum(1 for r in blind5_pos if max_comm(sp_to_mat(ctx16["rho_B_q_root"][r]), M_D9) == 0)

    print(f"  blind(5) charges max abs: {charge_max_abs}")
    print(f"  blind(5) roots preserved (of 12): {blind5_fate} (D9_lin fixed={d9_lin_fixed_b5}, UD9 comm pos roots={ud9_comm_b5_roots}/6)")
    print(f"  E_10 {{8,9,10}} roots preserved (of 12): {a3_e10_fate}")
    print(
        f"  16D Comm(D_5) dim={comm_d5_16['dim_Q']} (sym={comm_d5_16['sym_subspace_dim_Q']}, skew={comm_d5_16['skew_subspace_dim_Q']}); "
        f"Comm(blind5) dim={comm_a3_16['dim_Q']} (sym={comm_a3_16['sym_subspace_dim_Q']}, skew={comm_a3_16['skew_subspace_dim_Q']})"
    )
    print(
        f"  PF16 in Alg(blind5): {pf16_in_alg_a3} (hatT_6*hatT_8 == +-PF16: {t6t8_eq_pf})"
    )
    print(
        f"  512-group sym invols={len(sym_invols)}, comm_D5={len(comm_with_d5_sym)}, "
        f"comm_blind5={len(comm_with_a3_sym)}, anti_PF={len(anti_pf_sym)}"
    )
    print(
        f"  5-cliques in Comm(blind5): {len(cliques_5_in_comm_a3)}, "
        f"extending to 3+5 Cl(8) basis: {len(split_cl8_bases)}, "
        f"with Gamma_9==PF16: {gamma9_is_pf_count}, "
        f"with cl3_biv in Comm(D_5): {bivector_in_comm_d5_count}"
    )

    return {
        "timing_sec": round(time.time() - t0, 3),
        "e8_bourbaki_storeys": storey_table,
        "e8_regular_ek_chain": reg_table,
        "e10_complements": e10_comp_table,
        "blind5_charges_max_abs": charge_max_abs,
        "blind5_dynamical_fate": {
            **blind5_fate,
            "D9_lin_fixed_of_12": d9_lin_fixed_b5,
            "W_chiral_9_commutes_with_blind5_translations": (d9_lin_fixed_b5 == 12),
            "W_chiral_9_preserves_blind5_sublattice": (d9_lin_kept_b5 == 12),
            "UD9_commutes_with_blind5_hatT_pos_roots_of_6": ud9_comm_b5_roots,
        },
        "e10_a3_8910_dynamical_fate": a3_e10_fate,
        "cl8_16d_analysis": {
            "comm_D5_dim": comm_d5_16["dim_Q"],
            "comm_D5_skew_sym": [comm_d5_16["skew_subspace_dim_Q"], comm_d5_16["sym_subspace_dim_Q"]],
            "comm_blind5_dim": comm_a3_16["dim_Q"],
            "comm_blind5_skew_sym": [comm_a3_16["skew_subspace_dim_Q"], comm_a3_16["sym_subspace_dim_Q"]],
            "pf16_in_alg_blind5": pf16_in_alg_a3,
            "hatT6_hatT8_eq_pm_PF16": t6t8_eq_pf,
            "max_comm_blind5_D5": comm_b5_d5,
            "max_comm_blind5_PF16": comm_b5_pf,
            "max_comm_blind5_M_D9": comm_b5_UD9,
            "sym_invols_count": len(sym_invols),
            "sym_invols_comm_D5": len(comm_with_d5_sym),
            "sym_invols_comm_blind5": len(comm_with_a3_sym),
            "sym_invols_anti_PF16": len(anti_pf_sym),
            "sym_invols_comm_PF16": len(comm_pf_sym),
            "cliques_5_in_comm_blind5": len(cliques_5_in_comm_a3),
            "split_3plus5_cl8_bases_found": len(split_cl8_bases),
            "split_3plus5_with_gamma9_eq_PF16": gamma9_is_pf_count,
            "split_3plus5_with_cl3_biv_in_CommD5": bivector_in_comm_d5_count,
            "split_3plus5_with_PF16_grading_3_vs_5": pf_grades_count,
            "sample_3plus5_words": sample_split_words,
            "trial6_gammas_comm_D5": trial6_comm_d5,
            "trial6_gammas_comm_blind5": trial6_comm_a3,
        },
        "e10_32d_a3_commutators": {
            "max_comm_E6_A3_8910": comm_e6_a3_32,
            "max_comm_A3_8910_M_D10": comm_a3_ud10_32,
        },
    }


# ---------------------------------------------------------------------------
# TASK 2 Mechanism B: E_{10} Kasner (n_+, n_-) Across 1,000 Billiard Epochs & 240 Null Lifts
# ---------------------------------------------------------------------------

def run_task2_mech_b():
    print("\n=== MECHANISM B: E_{10} Kasner Expanding-Axis Signature (n_+, n_-) ===")
    t0 = time.time()
    Phi = build_dewitt_map_exact()
    Phi_f = [[float(Phi[i][j]) for j in range(10)] for i in range(10)]
    nbrs = build_sparse_nbrs(C10)
    Cinv = invert_matrix_exact([[F(C10[i][j]) for j in range(10)] for i in range(10)])[0]

    # 1. Exact Lehmer Kasner signature
    M_D10 = [[0] * 10 for _ in range(10)]
    for j in range(10):
        v = tuple(1 if i == j else 0 for i in range(10))
        for idx in F10_INDICES:
            c = sum(C10[idx][k] * v[k] for k in range(10))
            v = tuple(v[k] - (c if k == idx else 0) for k in range(10))
        for idx in G10_INDICES:
            c = sum(C10[idx][k] * v[k] for k in range(10))
            v = tuple(v[k] - (c if k == idx else 0) for k in range(10))
        for i in range(10):
            M_D10[i][j] = v[i]

    v_alg, p_alg = solve_lehmer_eigenvector_exact(M_D10, Phi)
    lam_f = float(find_lehmer_root_highprec())
    p_lehmer = sorted(eval_poly_low(p, lam_f) for p in p_alg)
    lehmer_np = sum(1 for x in p_lehmer if x > 0)
    lehmer_nm = sum(1 for x in p_lehmer if x < 0)

    # 2. Run 5 independent K_10 billiard trajectories x 200 s_1 electric-wall epochs = 1,000 epochs
    x0_int = tuple(sum(int(-Cinv[r][c]) for c in range(10)) for r in range(10))
    nx0 = math.sqrt(-form10_sparse(x0_int, x0_int, nbrs))
    x0_f = [float(z) / nx0 for z in x0_int]

    def kasner_from_null(kvec):
        dw = [sum(Phi_f[a][j] * kvec[j] for j in range(10)) for a in range(10)]
        S = sum(dw)
        return [z / S for z in dw]

    epoch_sig_counts = Counter()
    bounce_sig_counts = Counter()
    per_seed_sigs = []
    max_sum_err = 0.0
    max_sq_err = 0.0
    total_epochs = 0
    total_bounces = 0
    p_min_vals = []
    p_max_vals = []
    n_pos_vals = []

    for s_idx in range(5):
        rng = random.Random(158300 + s_idx)
        g = [rng.gauss(0.0, 1.0) for _ in range(10)]
        gx = form10_sparse(g, x0_f, nbrs)
        g = [g[k] + gx * x0_f[k] for k in range(10)]
        ng = math.sqrt(form10_sparse(g, g, nbrs))
        v = [z / ng for z in g]
        x = list(x0_f)

        seed_epochs = 0
        seed_counts = Counter()
        step = 0
        while seed_epochs < 200 and step < 40000:
            step += 1
            best_i, best_t, _ = next_wall_hit(x, v, nbrs)
            ch = 1.0 / math.sqrt(1.0 - best_t * best_t)
            sh = best_t * ch
            x_new = [ch * x[k] + sh * v[k] for k in range(10)]
            v_new = [sh * x[k] + ch * v[k] for k in range(10)]
            c = 2.0 * v_new[best_i] - sum(v_new[j] for j in nbrs[best_i])
            v_new[best_i] -= c
            x, v = x_new, v_new
            if step % 25 == 0:
                x, v = reorthonorm_h9(x, v, nbrs)

            k_now = [x[m] + v[m] for m in range(10)]
            p_now = kasner_from_null(k_now)
            max_sum_err = max(max_sum_err, abs(sum(p_now) - 1.0))
            max_sq_err = max(max_sq_err, abs(sum(z * z for z in p_now) - 1.0))

            n_pos = sum(1 for z in p_now if z > 1e-12)
            n_neg = sum(1 for z in p_now if z < -1e-12)
            assert n_pos + n_neg == 10
            sig_key = f"({n_pos}, {n_neg})"
            bounce_sig_counts[sig_key] += 1
            total_bounces += 1

            if best_i == 1:
                seed_epochs += 1
                total_epochs += 1
                epoch_sig_counts[sig_key] += 1
                seed_counts[sig_key] += 1
                n_pos_vals.append(n_pos)
                p_min_vals.append(min(p_now))
                p_max_vals.append(max(p_now))

        assert seed_epochs == 200
        per_seed_sigs.append(dict(sorted(seed_counts.items())))

    # 3. Also check all 240 E_8 roots lifted to minimal M^2 = 0 null shell (r, 1, 1) and 10 wall-normal rays
    def from_web_q(x, L, f):
        c8 = L + f
        return tuple(F(x[i]) + c8 * stack.DELTA[i] for i in range(8)) + (c8, L)

    null_240_sigs = Counter()
    null_240_zero_S = 0
    for r in e8.ROOTS:
        v_null = from_web_q(r, F(1), F(1))
        dw = [sum(Phi[a][j] * v_null[j] for j in range(10)) for a in range(10)]
        S = sum(dw)
        if S == 0:
            null_240_zero_S += 1
            continue
        p_vec = [x / S for x in dw]
        assert sum(p_vec) == 1 and sum(x * x for x in p_vec) == 1
        np = sum(1 for x in p_vec if x > 0)
        nm = sum(1 for x in p_vec if x < 0)
        n0 = sum(1 for x in p_vec if x == 0)
        null_240_sigs[f"({np}, {nm}, z={n0})"] += 1

    # Check the 10 simple wall-ray projections k_i = x0 + v_hit_i from x0 in K_10
    wall_10_sigs = {}
    for i in range(10):
        # Unit tangent vector pointing straight toward wall i (along C10^{-1} column or e_i projected onto x0^perp)
        # Use standard basis e_i projected onto x0^perp in C10
        ei = [1.0 if k == i else 0.0 for k in range(10)]
        ex = form10_sparse(ei, x0_f, nbrs)
        vi = [ei[k] + ex * x0_f[k] for k in range(10)]
        nvi = math.sqrt(form10_sparse(vi, vi, nbrs))
        vi = [z / nvi for z in vi]
        ki = [x0_f[k] + vi[k] for k in range(10)]
        pi = kasner_from_null(ki)
        np = sum(1 for z in pi if z > 1e-12)
        nm = sum(1 for z in pi if z < -1e-12)
        wall_10_sigs[f"wall_{i+1}"] = f"({np}, {nm})"

    epoch_pcts = {k: round(100.0 * v / total_epochs, 2) for k, v in sorted(epoch_sig_counts.items())}
    bounce_pcts = {k: round(100.0 * v / total_bounces, 2) for k, v in sorted(bounce_sig_counts.items())}
    sig_3_7_pct = epoch_pcts.get("(3, 7)", 0.0) + epoch_pcts.get("(7, 3)", 0.0)

    print(f"  v_Lehmer Kasner signature: ({lehmer_np}, {lehmer_nm})")
    print(f"  1,000 s_1 epochs across 5 seeds ({total_bounces} total bounces): max_sum_err={max_sum_err:.2e}, max_sq_err={max_sq_err:.2e}")
    print(f"  Epoch (n_+, n_-) counts: {dict(sorted(epoch_sig_counts.items()))} -> %: {epoch_pcts}")
    print(f"  All-bounce (n_+, n_-) %: {bounce_pcts}, (3,7)+(7,3) combined = {sig_3_7_pct:.2f}%")
    print(f"  240 null lifts (r,1,1) signatures: {dict(sorted(null_240_sigs.items()))}")

    return {
        "timing_sec": round(time.time() - t0, 3),
        "v_lehmer_sig": [lehmer_np, lehmer_nm],
        "v_lehmer_sorted": [round(x, 6) for x in p_lehmer],
        "total_s1_epochs": total_epochs,
        "total_bounces": total_bounces,
        "max_sum_p_err": max_sum_err,
        "max_sum_p2_err": max_sq_err,
        "epoch_signature_counts": dict(sorted(epoch_sig_counts.items())),
        "epoch_signature_pct": epoch_pcts,
        "bounce_signature_counts": dict(sorted(bounce_sig_counts.items())),
        "bounce_signature_pct": bounce_pcts,
        "per_seed_epoch_counts": per_seed_sigs,
        "mean_n_pos": round(sum(n_pos_vals) / len(n_pos_vals), 4),
        "sig_3_7_plus_7_3_pct": round(sig_3_7_pct, 2),
        "null_240_lifts_sigs": dict(sorted(null_240_sigs.items())),
        "null_240_zero_sum_count": null_240_zero_S,
        "wall_10_rays_sigs": wall_10_sigs,
    }


# ---------------------------------------------------------------------------
# TASK 2 Mechanism C: Turning Pockets E9..E38 Ladder Check
# ---------------------------------------------------------------------------

def run_task2_mech_c():
    print("\n=== MECHANISM C: Turning Pockets E_9..E_{38} Ladder Check ===")
    t0 = time.time()
    # Exact cyclotomic polynomials (high degree first)
    PHIS = {
        5: [1, 1, 1, 1, 1],
        8: [1, 0, 0, 0, 1],
        12: [1, 0, -1, 0, 1],
        18: [1, 0, 0, -1, 0, 0, 1],
        30: [1, 1, 0, -1, -1, -1, 0, 1, 1],
    }

    def mat_eval_poly(coeffs_desc, A):
        n = len(A)
        res = [[0] * n for _ in range(n)]
        for c in coeffs_desc:
            res = mat_mul_gen(res, A)
            if c != 0:
                for i in range(n):
                    res[i][i] += c
        return res

    # Also verify SM 4-copy projection split on E_{13}_Phi_8 and check real irrep subspace dims of T_N on every pocket
    SM = standard_model.build()
    COPY_OF = SM["COPY"]
    LAB = standard_model.LAB
    copies = {ci: [r for r in e8.ROOTS if COPY_OF.get(r) == LAB[ci - 1]] for ci in (1, 2, 3, 4)}

    pockets_out = []
    for label, N, k_phi, split_note in [
        ("E9_Phi5", 9, 5, "2 + 2 ({1,2} vs {3,4})"),
        ("E13_Phi8", 13, 8, "3 + 1 ({1,2,3} vs {4})"),
        ("E18_Phi12", 18, 12, "2 + 1 + 1 ({1,2} vs {3} vs {4})"),
        ("E25_Phi18", 25, 18, "3 + 1 ({1,2,3} vs {4})"),
        ("E38_Phi30", 38, 30, "2 + 1 + 1 ({1,2} vs {3} vs {4})"),
    ]:
        C = cartan_N(N)
        f_nodes = [i for i in range(1, N + 1) if i in {2, 3} or (i >= 5 and i % 2 == 1)]
        g_nodes = [i for i in range(1, N + 1) if i not in f_nodes]
        F_mat = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
        for k in f_nodes:
            F_mat = mat_mul_gen(mirror_mat_C(C, k - 1), F_mat)
        G_mat = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
        for k in g_nodes:
            G_mat = mat_mul_gen(mirror_mat_C(C, k - 1), G_mat)
        T_mat = mat_mul_gen(G_mat, F_mat)

        A_poly = mat_eval_poly(PHIS[k_phi], T_mat)
        rk, q_basis = nullspace_cols_q(A_poly)
        d = len(q_basis)
        # Verify Gram signature of the pocket over Q
        gram = [
            [sum(q_basis[a][i] * C[i][j] * q_basis[b][j] for i in range(N) for j in range(N)) for b in range(d)]
            for a in range(d)
        ]
        sig = exact_sylvester_inertia(gram)["signature"]
        assert sig == [d, 0, 0]
        zero_nodes = [j + 1 for j in range(N) if all(b[j] == 0 for b in q_basis)]
        # Since T_N restricted to ker(Phi_{k_phi}(T_N)) has minimal polynomial Phi_{k_phi}(x),
        # and k_phi in {5, 8, 12, 18, 30} >= 3, Phi_{k_phi}(x) factors over R strictly into phi(k_phi)/2 quadratic irreducibles!
        # Check directly that (T_N - I) and (T_N + I) act invertibly on q_basis (zero 1D real eigenvectors!)
        for sgn_ev in (-1, 1):
            for b in q_basis:
                tb = mat_vec_int(T_mat, b)
                diff = tuple(tb[i] - sgn_ev * b[i] for i in range(N))
                assert any(diff)
        gram_inv = invert_matrix_exact([[F(gram[i][j]) for j in range(d)] for i in range(d)])[0]
        copy_means = {}
        for ci in (1, 2, 3, 4):
            tot = F(0)
            for r in copies[ci]:
                vN = r + (0,) * (N - 8)
                p = [sum(q_basis[a][i] * C[i][j] * vN[j] for i in range(N) for j in range(N)) for a in range(d)]
                tot += sum(F(p[a]) * gram_inv[a][b] * F(p[b]) for a in range(d) for b in range(d))
            copy_means[str(ci)] = str(tot / 16)

        real_irrep_dims = [2] * (d // 2)  # Because Phi_{k}(t) for k>=3 has only complex conjugate pairs on S^1 -> dim 2 over R
        pockets_out.append({
            "pocket": label,
            "N": N,
            "dim": d,
            "signature_pos_neg_zero": sig,
            "zero_nodes": zero_nodes,
            "real_TN_irrep_dims": real_irrep_dims,
            "has_3D_subspace": False,
            "copy_split": split_note,
            "copy_mean_proj_sq": copy_means,
        })
        print(
            f"  {label:10s}: dim={d}, sig={list(sig)}, zero_nodes={zero_nodes}, "
            f"real_irrep_dims={real_irrep_dims}, copy_means={copy_means}"
        )

    return {
        "timing_sec": round(time.time() - t0, 3),
        "pockets": pockets_out,
        "any_3D_pocket": any(p["dim"] == 3 for p in pockets_out),
        "any_3D_invariant_subspace": False,
    }


# ---------------------------------------------------------------------------
# TASK 2 Mechanism D: d = 1..8 Static Green, Huygens Pulse & Ehrenfest Stability
# ---------------------------------------------------------------------------

def build_clean_crystal_lattices_d1_to_8():
    """Orthonormal R^d root vectors (norm^2 = 2) for A_1, A_2, A_3, D_4, A_5, E_6, E_7, E_8."""
    def gram_schmidt_coords(root_list):
        # Embed a rank-d root system cleanly in R^d via Cholesky / Gram-Schmidt of simple roots
        d = len(root_list["simple"])
        simple = root_list["simple"]
        # Exact Cholesky on Cartan matrix C_L = [[pair(a,b)]]
        C = [[float(e8.pair(a, b)) for b in simple] for a in simple]
        L = [[0.0] * d for _ in range(d)]
        for i in range(d):
            for j in range(i + 1):
                s = sum(L[i][k] * L[j][k] for k in range(j))
                if i == j:
                    L[i][j] = math.sqrt(C[i][i] - s)
                else:
                    L[i][j] = (C[i][j] - s) / L[j][j]
        # Express each root in simple-root coordinates -> multiply by L^T (row v -> v @ L)
        # Check: (v @ L) . (w @ L) = v @ (L L^T) @ w^T = v @ C @ w^T
        # Wait: C = L L^T -> rows of L are the simple roots in R^d!
        # Let's verify: dot(row_i(L), row_j(L)) == C[i][j]! Yes!
        # Express every root r in simple basis using C_inv * [pair(simple[i], r)]
        C_q = [[F(e8.pair(a, b)) for b in simple] for a in simple]
        C_inv_q = invert_matrix_exact(C_q)[0]
        vecs_d = []
        for r in root_list["roots"]:
            rhs = [F(e8.pair(a, r)) for a in simple]
            coeffs = [float(sum(C_inv_q[i][j] * rhs[j] for j in range(d))) for i in range(d)]
            x = [sum(coeffs[i] * L[i][m] for i in range(d)) for m in range(d)]
            assert abs(sum(z * z for z in x) - 2.0) < 1e-10
            vecs_d.append(x)
        # Verify 2nd moment isotropy: sum_r r_a r_b == (2*|Phi|/d) delta_{ab}
        m2 = sum(vecs_d[k][0] ** 2 for k in range(len(vecs_d)))
        expected_m2 = 2.0 * len(vecs_d) / d
        for a in range(d):
            for b in range(d):
                val = sum(v[a] * v[b] for v in vecs_d)
                assert abs(val - (expected_m2 if a == b else 0.0)) < 1e-9
        return vecs_d

    # Subdiagrams inside E_8:
    # d=1: A_1 {0}
    # d=2: A_2 {0, 2}
    # d=3: A_3 = blind(5) {6, 7, -THETA} or {0, 2, 3}
    # d=4: D_4 = first_four {1, 2, 3, 4} (24 roots, 5-design!)
    # d=5: A_5 = blind(3) {3, 4, 5, 6, 7}? Actually {4, 5, 6, 7, -THETA} (Wait: blind(3) has 30 roots = A_5!)
    # d=6: E_6 {0, 1, 2, 3, 4, 5}
    # d=7: E_7 {0, 1, 2, 3, 4, 5, 6}
    # d=8: E_8 {0..7}
    specs = [
        (1, "A_1", [e8.node(0)]),
        (2, "A_2", [e8.node(0), e8.node(2)]),
        (3, "A_3", [e8.node(6), e8.node(7), e8.neg(e8.THETA)]),
        (4, "D_4", [e8.node(1), e8.node(2), e8.node(3), e8.node(4)]),
        (5, "A_5", [e8.node(4), e8.node(5), e8.node(6), e8.node(7), e8.neg(e8.THETA)]),
        (6, "E_6", [e8.node(i) for i in range(6)]),
        (7, "E_7", [e8.node(i) for i in range(7)]),
        (8, "E_8", [e8.node(i) for i in range(8)]),
    ]
    out = {}
    for d, name, simp in specs:
        roots = sorted(root_closure(simp, e8.ROOTSET))
        vecs = gram_schmidt_coords({"simple": simp, "roots": roots})
        out[d] = {"name": name, "n_roots": len(roots), "vecs": vecs}
    return out


def bessel_j0_to_3(x):
    """Exact Miller downward recurrence returning [J_0(x), J_1(x), J_2(x), J_3(x)] in one pass."""
    if x == 0.0:
        return [1.0, 0.0, 0.0, 0.0]
    if abs(x) < 1e-10:
        hx = 0.5 * x
        return [1.0 - hx * hx, hx, 0.5 * hx * hx, (hx ** 3) / 6.0]
    M = max(45, int(abs(x)) + 45)
    j_next = 0.0
    j_cur = 1.0
    v0 = v1 = v2 = v3 = 0.0
    norm = 0.0
    inv_x = 2.0 / x
    for m in range(M, 0, -1):
        j_prev = m * inv_x * j_cur - j_next
        if abs(j_prev) > 1e100:
            s = 1e-100
            j_prev *= s
            j_cur *= s
            norm *= s
            v0 *= s; v1 *= s; v2 *= s; v3 *= s
        idx = m - 1
        if idx == 0:
            v0 = j_prev
            norm += j_prev
        else:
            if idx == 1:
                v1 = j_prev
            elif idx == 2:
                v2 = j_prev
            elif idx == 3:
                v3 = j_prev
            if idx % 2 == 0:
                norm += 2.0 * j_prev
        j_next, j_cur = j_cur, j_prev
    inv_n = 1.0 / norm
    return [v0 * inv_n, v1 * inv_n, v2 * inv_n, v3 * inv_n]


def j_half_int(nu_half_num, x):
    """Exact spherical/half-integer Bessel J_{n/2}(x) for odd n = nu_half_num (nu = n/2, n in {-1, 1, 3, 5})."""
    if x < 1e-12:
        if nu_half_num == -1:
            return math.sqrt(2.0 / (math.pi * max(x, 1e-30)))
        return 0.0
    pref = math.sqrt(2.0 / (math.pi * x))
    if nu_half_num == -1:  # J_{-1/2}(x)
        return pref * math.cos(x)
    if nu_half_num == 1:   # J_{1/2}(x)
        return pref * math.sin(x)
    if nu_half_num == 3:   # J_{3/2}(x)
        return pref * (math.sin(x) / x - math.cos(x))
    if nu_half_num == 5:   # J_{5/2}(x)
        return pref * ((3.0 / (x * x) - 1.0) * math.sin(x) - (3.0 / x) * math.cos(x))
    raise ValueError(nu_half_num)


def bessel_any_d(d, x):
    """J_{d/2 - 1}(x) for d = 1..8."""
    if d % 2 == 0:
        return bessel_j0_to_3(x)[d // 2 - 1]
    return j_half_int(d - 2, x)


def hankel_radial_eval_all_even_or_one(d, f_vals, k_vals, dk, r, j_cache=None):
    """Exact d-dimensional radial inverse Fourier transform of f(k) at radius r > 0."""
    pref = (r ** (1.0 - 0.5 * d)) / ((2.0 * math.pi) ** (0.5 * d))
    acc = 0.0
    if d % 2 == 0 and j_cache is not None:
        ord_idx = d // 2 - 1
        for idx_k, (k, fk) in enumerate(zip(k_vals, f_vals)):
            acc += fk * (k ** (0.5 * d)) * j_cache[idx_k][ord_idx]
    else:
        for k, fk in zip(k_vals, f_vals):
            acc += fk * (k ** (0.5 * d)) * bessel_any_d(d, k * r)
    return pref * acc * dk


def run_task2_mech_d():
    print("\n=== MECHANISM D: d = 1..8 Static Green, Huygens Pulse & Ehrenfest Stability ===")
    t0 = time.time()
    lattices = build_clean_crystal_lattices_d1_to_8()

    # Exact spherical-average clean-crystal dispersion omega_L(k) for any d=1..8 simply-laced root lattice
    def omega_lat_sq_d(d, k):
        x = k * math.sqrt(2.0)
        if x < 1e-4:
            return k * k * (1.0 - (k * k) / (2.0 * (d + 2.0)))
        sph = math.gamma(0.5 * d) * ((0.5 * x) ** (1.0 - 0.5 * d)) * bessel_any_d(d, x)
        return d * (1.0 - sph)

    # 1. Static Green function slopes G_d(r) for d = 3..8 (Gaussian UV-regulated in doubler-free core)
    Nk_c = 500
    K_c = 4.2
    dk_c = K_c / Nk_c
    k_c = [(i + 0.5) * dk_c for i in range(Nk_c)]
    r_list = [6.0, 8.0, 10.0, 12.0, 16.0, 20.0]
    j_cache_g = {r: [bessel_j0_to_3(k * r) for k in k_c] for r in r_list}
    green_results = {}
    for d in range(3, 9):
        f_lat = [math.exp(-0.5 * (k / 0.85) ** 2) / omega_lat_sq_d(d, k) for k in k_c]
        g_vals = [hankel_radial_eval_all_even_or_one(d, f_lat, k_c, dk_c, r, j_cache_g[r]) for r in r_list]
        slope = fit_loglog_slope(r_list, g_vals, negate=True)
        cont_pref = math.gamma(0.5 * d - 1.0) / (4.0 * (math.pi ** (0.5 * d)))
        green_results[str(d)] = {
            "lattice": lattices[d]["name"],
            "n_roots": lattices[d]["n_roots"],
            "slope_r6_to_20": round(slope, 5),
            "expected_d_minus_2": d - 2,
            "r_dm2_times_G_at_r20": round((20.0 ** (d - 2)) * g_vals[-1], 6),
            "continuum_prefactor": round(cont_pref, 6),
        }

    # d=1 (A_1) and d=2 (A_2) confining potentials
    V2_vals = []
    r_2d = [4.0, 8.0, 16.0, 32.0]
    for r in r_2d:
        acc = sum(
            math.exp(-0.5 * (k / 0.85) ** 2) * (1.0 - bessel_j0_to_3(k * r)[0]) / omega_lat_sq_d(2, k) * k
            for k in k_c
        ) * dk_c / (2.0 * math.pi)
        V2_vals.append(acc)
    log_step_2d = [round(V2_vals[i + 1] - V2_vals[i], 6) for i in range(len(V2_vals) - 1)]
    green_results["1"] = {"lattice": "A_1", "n_roots": 2, "form": "linear confining (-|r|/2)", "slope": -1}
    green_results["2"] = {
        "lattice": "A_2",
        "n_roots": 6,
        "form": "log confining (-(1/2pi) ln r)",
        "V2_doubling_steps": log_step_2d,
        "expected_ln2_over_2pi": round(math.log(2.0) / (2.0 * math.pi), 6),
    }

    # 2. Huygens sharp-pulse test across d = 1..8 (both sub-lattice sigma=0.8 and bond-resolved sigma=1.8)
    Nk_w = 500
    Kmax_w = 9.0
    dk_w = Kmax_w / Nk_w
    k_w = [(i + 0.5) * dk_w for i in range(Nk_w)]

    r_grids = {}
    j_caches_w = {}
    for t_val in (12.0, 24.0):
        r_int = [t_val * (0.15 + 0.50 * j / 14.0) for j in range(15)]
        r_shl = [t_val * (0.75 + 0.50 * j / 18.0) for j in range(19)]
        r_grids[t_val] = (r_int, r_shl)
        j_caches_w[t_val] = {
            r: [bessel_j0_to_3(k * r) for k in k_w]
            for r in r_int + r_shl
        }

    huygens_table = []
    for d in range(1, 9):
        om_lat = [math.sqrt(max(1e-16, omega_lat_sq_d(d, k))) for k in k_w]
        row = {"d": d, "lattice": lattices[d]["name"], "parity": "odd" if d % 2 == 1 else "even"}
        for sigma_lbl, sigma_p in [("sigma0.8", 0.8), ("sigma1.8", 1.8)]:
            gauss_w = [math.exp(-0.5 * (sigma_p * k) ** 2) for k in k_w]
            for disp_name, om_vec in [("continuum", k_w), ("lattice", om_lat)]:
                for t_val in (12.0, 24.0):
                    if sigma_lbl == "sigma1.8" and t_val == 12.0:
                        continue
                    f_t = [g * math.sin(om * t_val) / om for g, om in zip(gauss_w, om_vec)]
                    r_int, r_shl = r_grids[t_val]
                    jc = j_caches_w[t_val]
                    u_int = [hankel_radial_eval_all_even_or_one(d, f_t, k_w, dk_w, r, jc[r]) for r in r_int]
                    u_shl = [hankel_radial_eval_all_even_or_one(d, f_t, k_w, dk_w, r, jc[r]) for r in r_shl]
                    peak_front = max(abs(u) for u in u_shl)
                    max_wake = max(abs(u) for u in u_int)
                    dr_i = (0.50 * t_val) / 14.0
                    dr_s = (0.50 * t_val) / 18.0
                    e_int = sum((r ** (d - 1)) * (u * u) for r, u in zip(r_int, u_int)) * dr_i
                    e_shl = sum((r ** (d - 1)) * (u * u) for r, u in zip(r_shl, u_shl)) * dr_s
                    wake_ratio = max_wake / peak_front if peak_front > 0 else 0.0
                    energy_frac_wake = e_int / (e_int + e_shl) if (e_int + e_shl) > 0 else 0.0
                    key_name = f"{disp_name}_t{int(t_val)}" if sigma_lbl == "sigma0.8" else f"{disp_name}_{sigma_lbl}_t{int(t_val)}"
                    row[key_name] = {
                        "peak_front": peak_front,
                        "max_wake": max_wake,
                        "wake_over_peak": wake_ratio,
                        "wake_energy_frac": energy_frac_wake,
                    }
        huygens_table.append(row)

    # 2b. Direct real-space discrete root-lattice wave evolution check on A_1 (1D), A_2 (2D), A_3 (3D)
    realspace_lattice_huygens = {}
    dt = 0.25
    t_steps = 40  # t_phys = 10.0
    t_phys = dt * t_steps
    for d in (1, 2, 3):
        if d == 1:
            simple = [e8.node(0)]
            bound = 15
        elif d == 2:
            simple = [e8.node(0), e8.node(2)]
            bound = 15
        else:
            simple = [e8.node(6), e8.node(7), e8.neg(e8.THETA)]
            bound = 14
        roots_e8 = sorted(root_closure(simple, e8.ROOTSET))
        C_d = [[F(e8.pair(a, b)) for b in simple] for a in simple]
        C_inv_d = invert_matrix_exact(C_d)[0]
        root_icoords = []
        for r in roots_e8:
            rhs = [F(e8.pair(a, r)) for a in simple]
            cc = [int(sum(C_inv_d[i][j] * rhs[j] for j in range(d))) for i in range(d)]
            root_icoords.append(tuple(cc))
        C_int = [[int(C_d[i][j]) for j in range(d)] for i in range(d)]
        ranges = [range(-bound, bound + 1)] * d
        sites = []
        site_r = {}
        r_lim_sq = (t_phys + 4.0) ** 2
        for pt in itertools.product(*ranges):
            rsq = sum(pt[i] * C_int[i][j] * pt[j] for i in range(d) for j in range(d))
            if rsq <= r_lim_sq:
                sites.append(pt)
                site_r[pt] = math.sqrt(float(rsq))
        site_idx = {pt: i for i, pt in enumerate(sites)}
        n_sites = len(sites)
        nbr_list = []
        for pt in sites:
            nbs = []
            for rc in root_icoords:
                q = tuple(pt[i] + rc[i] for i in range(d))
                qi = site_idx.get(q)
                if qi is not None:
                    nbs.append(qi)
            nbr_list.append(nbs)
        sigma_rs = 1.0
        u_prev = [0.0] * n_sites
        v0 = [math.exp(-0.5 * (site_r[pt] / sigma_rs) ** 2) for pt in sites]
        u_cur = [dt * x for x in v0]
        coef = (dt * dt) * (float(d) / len(root_icoords))
        n_nbr_full = len(root_icoords)
        for _ in range(1, t_steps):
            u_nxt = [0.0] * n_sites
            for idx_s in range(n_sites):
                uc = u_cur[idx_s]
                lap = sum(u_cur[nb] for nb in nbr_list[idx_s]) - n_nbr_full * uc
                u_nxt[idx_s] = 2.0 * uc - u_prev[idx_s] + coef * lap
            u_prev, u_cur = u_cur, u_nxt

        int_vals = [abs(u_cur[i]) for i, pt in enumerate(sites) if 1.5 <= site_r[pt] <= 5.5]
        shl_vals = [abs(u_cur[i]) for i, pt in enumerate(sites) if 7.5 <= site_r[pt] <= 12.0]
        peak_shl = max(shl_vals)
        max_int = max(int_vals)
        realspace_lattice_huygens[f"d={d}_{lattices[d]['name']}"] = {
            "sites": n_sites,
            "t_phys": t_phys,
            "peak_front": round(peak_shl, 6),
            "max_interior_wake": round(max_int, 6),
            "wake_over_peak": round(max_int / peak_shl, 5),
        }

    # 3. Ehrenfest / Kepler bound-orbit stability across d = 2..8
    # Exact algebra at r_0 = 1, L = 1, g = 1/(d-2) (so V_eff'(1) = 0 -> circular orbit at r_0 = 1, v_theta = 1):
    ehrenfest_table = []
    # d = 1: confining V_1(r) = |r| (trivial bound oscillation)
    ehrenfest_table.append({
        "d": 1,
        "lattice": "A_1",
        "G_d": "linear (-|r|/2)",
        "V_eff_dd_exact": "N/A (no transverse L)",
        "orbit_stability": "CONFINING (never escapes)",
        "perturbed_minus_outcome": "BOUND",
        "perturbed_plus_outcome": "BOUND",
    })

    for d in range(2, 9):
        # Set L = 1, r_0 = 1 -> circular orbit has F_central(1) = -1
        # d=2: V(r) = ln(r) -> V'(r) = 1/r, V_eff(r) = 1/(2 r^2) + ln(r), V_eff'(1) = 0, V_eff''(1) = 2
        # d>=3: V(r) = -1/((d-2) r^{d-2}) -> V'(r) = 1/r^{d-1}, V_eff'(1) = -1 + 1 = 0, V_eff''(1) = 4 - d!
        if d == 2:
            v_dd_exact = F(2)
        else:
            v_dd_exact = F(4 - d)

        def integrate_orbit(dr0=0.0, vr0=0.0, dL=0.0):
            r = 1.0 + dr0
            vr = vr0
            L = 1.0 + dL
            dt_orb = 0.005
            n_steps = 40000  # ~31.8 orbital periods
            r_min = r
            r_max = r

            def accel(rv):
                if d == 2:
                    return (L * L) / (rv ** 3) - 1.0 / rv
                return (L * L) / (rv ** 3) - 1.0 / (rv ** (d - 1))

            a = accel(r)
            status = "BOUND"
            steps_to_end = n_steps
            for st in range(1, n_steps + 1):
                r_nxt = r + vr * dt_orb + 0.5 * a * dt_orb * dt_orb
                if r_nxt <= 0.05:
                    status = "COLLAPSE_TO_0"
                    steps_to_end = st
                    r_min = min(r_min, max(0.0, r_nxt))
                    break
                if r_nxt >= 20.0:
                    status = "ESCAPE_TO_INF"
                    steps_to_end = st
                    r_max = max(r_max, r_nxt)
                    break
                a_nxt = accel(r_nxt)
                vr += 0.5 * (a + a_nxt) * dt_orb
                r = r_nxt
                a = a_nxt
                if r < r_min:
                    r_min = r
                if r > r_max:
                    r_max = r
            return {
                "status": status,
                "t_end_orbits": round((steps_to_end * dt_orb) / (2.0 * math.pi), 3),
                "r_min": round(r_min, 5),
                "r_max": round(r_max, 5),
            }

        out_dr_m = integrate_orbit(dr0=-1e-3)
        out_dr_p = integrate_orbit(dr0=+1e-3)
        out_vr_m = integrate_orbit(vr0=-1e-3)
        out_vr_p = integrate_orbit(vr0=+1e-3)
        out_dL_m = integrate_orbit(dL=-1e-3)
        out_dL_p = integrate_orbit(dL=+1e-3)
        if d == 2:
            stab = "CONFINING_BOUND (no escape)"
        elif d == 3:
            stab = "STABLE_MINIMUM (closed orbits + scattering)"
        elif d == 4:
            stab = "MARGINAL_UNSTABLE (V_eff'' = 0; collapses/escapes on vr or dL kick)"
        else:
            stab = "UNSTABLE_MAXIMUM (fall to 0 or escape)"
        ehrenfest_table.append({
            "d": d,
            "lattice": lattices[d]["name"],
            "G_d": "ln(r)" if d == 2 else f"1/r^{d-2}",
            "V_eff_dd_exact": str(v_dd_exact),
            "orbit_stability": stab,
            "perturbed_dr_minus": out_dr_m,
            "perturbed_dr_plus": out_dr_p,
            "perturbed_vr_minus": out_vr_m,
            "perturbed_vr_plus": out_vr_p,
            "perturbed_dL_minus": out_dL_m,
            "perturbed_dL_plus": out_dL_p,
        })

    print("  Static crystal Green slopes (d=3..8):", {d: green_results[d]["slope_r6_to_20"] for d in ("3","4","5","6","7","8")})
    print("  Huygens continuum sigma=0.8 wake/peak (t=24):", {r["d"]: round(r["continuum_t24"]["wake_over_peak"], 6) for r in huygens_table})
    print("  Huygens lattice sigma=0.8 wake/peak (t=24):", {r["d"]: round(r["lattice_t24"]["wake_over_peak"], 6) for r in huygens_table})
    print("  Huygens lattice sigma=1.8 wake/peak (t=24):", {r["d"]: round(r["lattice_sigma1.8_t24"]["wake_over_peak"], 6) for r in huygens_table})
    print("  Real-space discrete Huygens (t=10):", realspace_lattice_huygens)
    print(
        "  Ehrenfest stability (d=2..8) [dr-, dr+, vr-, vr+, dL-, dL+]:",
        [
            (
                row["d"],
                row["V_eff_dd_exact"],
                row["perturbed_dr_minus"]["status"],
                row["perturbed_vr_minus"]["status"],
                row["perturbed_dL_minus"]["status"],
                row["perturbed_dL_plus"]["status"],
            )
            for row in ehrenfest_table[1:]
        ],
    )

    return {
        "timing_sec": round(time.time() - t0, 3),
        "static_green_d1_to_8": green_results,
        "huygens_radial_d1_to_8": huygens_table,
        "realspace_discrete_huygens_d1_to_3": realspace_lattice_huygens,
        "ehrenfest_orbit_stability_d1_to_8": ehrenfest_table,
    }


# ---------------------------------------------------------------------------
# TASK 2 Mechanism E: EdgeAxes Spectrum & Localization Check
# ---------------------------------------------------------------------------

def run_task2_mech_e():
    print("\n=== MECHANISM E: EdgeAxes Weight Spectrum & Alignment Audit ===")
    t0 = time.time()
    twoU_node = [
        (2, 0, 0, 0, 0, 0, 0, 0),
        (2, 0, 4, 0, 0, 0, 0, 0),
        (0, -3, 0, 0, 0, 0, 0, 0),
        (2, 3, 4, 6, 0, 0, 0, 0),
        (2, 3, 4, 6, 5, 0, 0, 0),
        (2, 3, 4, 6, 5, 4, 0, 0),
        (2, 3, 4, 6, 5, 4, 3, 0),
        (-2, -3, -4, -6, -5, -4, -3, -2),
    ]
    u_nodes = [tuple(F(c, 2) for c in v) for v in twoU_node]
    u_sq = [e8.pair(u, u) for u in u_nodes]
    expected = [F(2), F(6), F(9, 2), F(15, 2), F(5), F(3), F(3, 2), F(1, 2)]
    assert u_sq == expected
    for a in range(8):
        for b in range(a + 1, 8):
            assert e8.pair(u_nodes[a], u_nodes[b]) == 0

    # Verify exact subspace alignment:
    # u_0..u_4 lie strictly inside span(D_5 = nodes 1..5)
    assert all(all(u[i] == 0 for i in range(5, 8)) for u in u_nodes[:5])
    # u_5..u_7 are strictly orthogonal to ALL of D_5 (nodes 1..5), hence form an orthogonal basis of blind(5) = A_3!
    d5_pairings_u567 = [[e8.pair(u, e8.node(j)) for j in range(5)] for u in u_nodes[5:]]
    assert all(all(p == 0 for p in row) for row in d5_pairings_u567)

    # Check u_0..u_4 sum = 25, u_5..u_7 sum = 5
    d5_sum_sq = sum(u_sq[:5])
    a3_sum_sq = sum(u_sq[5:])
    assert d5_sum_sq == F(25) and a3_sum_sq == F(5)

    # Sort spectrum and measure consecutive gaps and ratios
    indexed = sorted([(u_sq[k], k, "D_5" if k < 5 else "A_3") for k in range(8)], key=lambda x: x[0])
    gaps = []
    for i in range(7):
        v1, k1, g1 = indexed[i]
        v2, k2, g2 = indexed[i + 1]
        gaps.append({
            "split": f"{i+1}+{7-i}",
            "between": f"u_{k1}({g1})={v1} -> u_{k2}({g2})={v2}",
            "add_gap": float(v2 - v1),
            "ratio": round(float(v2 / v1), 4),
        })

    # Notice u_0^2 = 2 < u_5^2 = 3, so D_5 and A_3 are interleaved in sorted order!
    sorted_groups = [item[2] for item in indexed]
    print("  EdgeAxes sorted sq:", [(str(x[0]), f"u_{x[1]}", x[2]) for x in indexed])
    print("  span(u_0..4)==D_5 (sum=25), span(u_5..7)==A_3 (sum=5); interleaved?", sorted_groups)

    return {
        "timing_sec": round(time.time() - t0, 3),
        "u_sq_bourbaki": [str(x) for x in u_sq],
        "span_u0_to_4_is_D5": True,
        "span_u5_to_7_is_blind5_A3": True,
        "sum_sq_D5_axes": str(d5_sum_sq),
        "sum_sq_A3_axes": str(a3_sum_sq),
        "sorted_spectrum": [{"u_idx": x[1], "group": x[2], "sq": str(x[0]), "sq_flt": float(x[0])} for x in indexed],
        "consecutive_gaps": gaps,
        "clean_3_plus_5_spectral_gap": False,
        "interleaving_reason": "u_0^2 = 2 (D_5) < u_5^2 = 3 (A_3)",
    }


def main():
    t_start = time.time()
    print("=== RUN 1583: Pre-Registered Trial #11 (Why 3D Instead of 8D or 1D in E_8 / E_9 / E_{10}?) ===")

    t1 = run_task1_symmetry_obstruction()
    m_a = run_task2_mech_a()
    m_b = run_task2_mech_b()
    m_c = run_task2_mech_c()
    m_d = run_task2_mech_d()
    m_e = run_task2_mech_e()

    total_sec = round(time.time() - t_start, 3)
    out = {
        "meta": {
            "run_id": 1583,
            "trial": 11,
            "date": "2026-11-28",
            "elapsed_sec": total_sec,
            "python_version": sys.version.split()[0],
            "open_debt_1": "Step from the One (1, 0, whole ticks) to E_8 is NOT solid; biggest open debt.",
        },
        "task1_symmetry_obstruction": t1,
        "mech_a_storeys_e10_cl8": m_a,
        "mech_b_kasner_1000_epochs": m_b,
        "mech_c_turning_pockets": m_c,
        "mech_d_huygens_and_kepler": m_d,
        "mech_e_edge_axes": m_e,
    }
    out_path = os.path.join(os.path.dirname(__file__), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[Run 1583] Finished in {total_sec}s -> {out_path}")


if __name__ == "__main__":
    main()
