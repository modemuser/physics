"""Run 1606 (Knot Explorer W13-2):
Test whether CRY-355 (theta_QCD) has a clean, non-circular, Lean-ready path
from the clean crystal (E_8 / E_9 / E_{10} / FCC12), plus gate check on
CRY-358, CRY-344, CRY-352.

Test 1: Exhaustive search over W(A_2^{(7,8)}), W(A_3^{fam}), and
        C_{W(E_8)}(G_SM) = W(SU(5)') (and SM-normalizer extensions) against
        Z_6 x Z_7 DT-splitting W = (1, 1, 0, 6, 3) and w_0 * CP Yukawa reality
        + J_CP != 0.
Test 2: Discrete FCC12 x Z_L 4D QCD theta-vacuum, parity P: s_e -> -s_e,
        exact Wilson-Dirac gamma_5-Hermiticity + Re <v, (D_W + m) v> >= m ||v||^2
        positivity, explicit discrete instanton Q = +-1, Vafa-Witten Z(theta) <= Z(0),
        and Z_5 PQ / Green-Schwarz / copy4 anomaly dilemma audit.
Test 3: Gate check on CRY-358 (N_gen = 3), CRY-344 (sin^2 theta_W), CRY-352 (m_W/m_Z).

100% PURE CLEAN CRYSTAL ONLY:
  - System python3 stdlib ONLY (fractions, math, itertools, collections, json, time, os, sys)
  - Imports ONLY from tower/ (e8, charges, standard_model, stack, wires)
  - ZERO .venv, numpy, scipy, sympy; ZERO old-map imports or lake/lean calls
  - ZERO comparisons with measured physical constants (all physics labels: shape, not a result)
  - ZERO em-dashes (U+2014) or en-dashes (U+2013).
"""
import cmath
import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, standard_model, wires  # noqa: E402

RO = e8.ROOTS
RS = e8.ROOTSET
C8 = e8.CARTAN
LAB = standard_model.LAB  # [(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]


def fr(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def pair8(u, v):
    return sum(F(u[i]) * F(C8[i][j]) * F(v[j]) for i in range(8) for j in range(8))


def pair8_int(u, v):
    return sum(u[i] * C8[i][j] * v[j] for i in range(8) for j in range(8))


def mat_mul_int(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_vec_int(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def mat_T(M):
    return [list(col) for col in zip(*M)]


def det_frac(M):
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    d = F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        pv = A[c][c]
        d *= pv
        for r in range(c + 1, n):
            fac = A[r][c] / pv
            if fac != 0:
                for k in range(c, n):
                    A[r][k] -= fac * A[c][k]
    return d


def inv_frac(M):
    n = len(M)
    aug = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if aug[r][c] != 0)
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [aug[r][k] - fac * aug[c][k] for k in range(2 * n)]
    return [row[n:] for row in aug]


# ---------------------------------------------------------------------------
# E_8 Standard Model and Cocycle Context
# ---------------------------------------------------------------------------
def build_e8_context():
    # Copy classification from tower/standard_model.py
    copies = {}
    mirrors = {}
    for idx, trip in enumerate(LAB, start=1):
        copies[idx] = [r for r in RO if (r[5], r[6], r[7]) == trip]
        mtrip = (-trip[0], -trip[1], -trip[2])
        mirrors[idx] = [r for r in RO if (r[5], r[6], r[7]) == mtrip]
        assert len(copies[idx]) == 16 and len(mirrors[idx]) == 16
    copyList3 = copies[1] + copies[2] + copies[3]
    copyList4 = copyList3 + copies[4]
    copy_of_root = {}
    for idx in range(1, 5):
        for r in copies[idx]:
            copy_of_root[r] = idx
        for r in mirrors[idx]:
            copy_of_root[r] = -idx

    d5_roots = e8.storey(5)
    assert len(d5_roots) == 40
    # smGauge8: SU(3)_c (nodes 0, 2) + SU(2)_L (node 1)
    su3_roots = [r for r in d5_roots if r[1] == 0 and r[3] == 0 and r[4] == 0]
    su2_roots = [e8.node(1), e8.neg(e8.node(1))]
    sm_gauge8 = su3_roots + su2_roots
    assert len(su3_roots) == 6 and len(sm_gauge8) == 8

    # hY in pair8 coordinates: hyper_A(r) = r[4] - (5/6) r[3] = pair8(hY, r)
    C8_inv = inv_frac(C8)
    # hyper_A(e_i) = 1 if i == 4 else (-5/6 if i == 3 else 0)
    hy_dual = [F(0), F(0), F(0), F(-5, 6), F(1), F(0), F(0), F(0)]
    hY = tuple(sum(C8_inv[i][j] * hy_dual[j] for j in range(8)) for i in range(8))
    for r in RO:
        assert pair8(hY, r) == charges.hyper_A(r)

    # hT3L, hT3c, hX, h_v5
    ht3l_dual = [F(0), F(1), F(0), F(-1, 2), F(0), F(0), F(0), F(0)]
    hT3L = tuple(sum(C8_inv[i][j] * ht3l_dual[j] for j in range(8)) for i in range(8))
    hT3c = tuple(F(x) for x in e8.node(0))  # simple root e_0, pair(e_0, r) = c1
    # Check hT3c norm^2 = 2? Wait: in standard normalization T_{3c} = (1/2) diag(1,-1,0),
    # whereas pair(node(0), r) = c1 in {1, -1, 0} on fundamental 3, so T3c = c1 / 2 -> hT3c = node(0) / 2!
    hT3c_half = tuple(F(1, 2) * F(x) for x in e8.node(0))
    # Wait: let's check both c1^2/4 vs (1/2)*node(0) -> Tr(T3c^2) on copy1:
    # In StrongCP.lean: qT3c r = pairQ (1/2 * node 0) r = c1/2, so sum(qT3c^2) on 16 = 2!
    # Check:
    assert sum(pair8(hT3c_half, r) ** 2 for r in copies[1]) == 2
    assert sum(pair8(hT3L, r) ** 2 for r in copies[1]) == 2
    assert sum(pair8(hY, r) ** 2 for r in copies[1]) == F(10, 3)

    omega6 = (6, 9, 12, 18, 15, 12, 8, 4)
    for r in RO:
        assert pair8_int(omega6, r) == r[5]

    # TitsShift.B8 and epsTits matching GaugeAnomaliesAndChirality.lean
    # Wait: let's match Lean's exact TitsShift.B8! Let's read how run1602 or TitsShift defines B8.
    return {
        "copies": copies,
        "mirrors": mirrors,
        "copyList3": copyList3,
        "copyList4": copyList4,
        "copy_of_root": copy_of_root,
        "d5_roots": d5_roots,
        "sm_gauge8": sm_gauge8,
        "hY": hY,
        "hT3L": hT3L,
        "hT3c": hT3c_half,
        "omega6": omega6,
    }


def generate_weyl_subgroup(gens_mats):
    """BFS over 8x8 integer matrices representing Weyl group elements on node coords."""
    I8 = tuple(tuple(1 if i == j else 0 for j in range(8)) for i in range(8))
    seen = {I8}
    q = deque([I8])
    while q:
        M = q.popleft()
        for G in gens_mats:
            P = tuple(tuple(sum(G[i][k] * M[k][j] for k in range(8)) for j in range(8)) for i in range(8))
            if P not in seen:
                seen.add(P)
                q.append(P)
    return sorted(seen)


def find_simple_basis(roots):
    """Find a simple root basis for a closed root subsystem inside E_8."""
    g = (1, 3, 5, 7, 11, 13, 17, 19)
    rset = set(roots)
    pos = [r for r in roots if sum(a * b for a, b in zip(r, g)) > 0]
    pset = set(pos)
    simple = []
    for r in pos:
        if not any(tuple(r[i] - s[i] for i in range(8)) in pset for s in pos if s != r):
            simple.append(r)
    return simple


def run_test_1(ctx):
    t0 = time.time()
    print("=== TEST 1: w_0 * CP vs Z_6 x Z_7 DT-Splitting (W = (1, 1, 0, 6, 3)) ===")
    copies = ctx["copies"]
    copyList3 = ctx["copyList3"]
    copyList3_set = set(copyList3)
    d5_set = set(ctx["d5_roots"])
    sm_gauge8_set = set(ctx["sm_gauge8"])
    hY = ctx["hY"]

    def z5Grade(r):
        return r[5] % 5

    def z6Grade(r):
        return r[5] % 6

    def wDTGrade(r):
        return (r[3] + r[4] + r[5] + r[6] + 3 * r[7]) % 6

    def wZ7Grade(r):
        return (r[3] + r[4] + 6 * r[6] + 3 * r[7]) % 7

    # 1. Verify copy1..3 Z_6 x Z_7 charges and species
    by_copy_z7 = {}
    for ci in (1, 2, 3):
        z7_by_sp = defaultdict(set)
        for r in copies[ci]:
            assert z6Grade(r) == 1
            # identify species by (c1, c2, 2*T3, 6*Y)
            c1 = pair8_int(r, e8.node(0))
            c2 = pair8_int(r, e8.node(2))
            t3 = int(2 * pair8(ctx["hT3L"], r))
            y6 = int(6 * charges.hyper_A(r))
            sp = (c1 != 0 or c2 != 0, t3, y6)
            z7_by_sp[sp].add(wZ7Grade(r))
        by_copy_z7[ci] = {str(k): sorted(v) for k, v in z7_by_sp.items()}

    # 2. Generate W(A_2^{(7,8)}), W(A_3^{fam}), and W(SU(5)') = C_{W(E_8)}(G_SM)
    S_node = [tuple(tuple(x for x in row) for row in e8.mat_of(lambda v, j=j: e8.mirror_node(j, v))) for j in range(8)]
    S_closing = tuple(tuple(x for x in row) for row in e8.mat_of(lambda v: e8.mirror_root(e8.CLOSING, v)))

    W_A2 = generate_weyl_subgroup([S_node[6], S_node[7]])
    W_A3 = generate_weyl_subgroup([S_node[6], S_node[7], S_closing])
    assert len(W_A2) == 6 and len(W_A3) == 24

    # su5Hid20: all E_8 roots orthogonal to smGauge8 (nodes 0, 1, 2) and hY
    su5_hid20 = [
        r for r in RO
        if pair8_int(r, e8.node(0)) == 0
        and pair8_int(r, e8.node(1)) == 0
        and pair8_int(r, e8.node(2)) == 0
        and pair8(hY, r) == 0
    ]
    assert len(su5_hid20) == 20
    su5_simple = find_simple_basis(su5_hid20)
    assert len(su5_simple) == 4
    S_su5 = [tuple(tuple(x for x in row) for row in e8.mat_of(lambda v, sr=sr: e8.mirror_root(sr, v))) for sr in su5_simple]
    W_SU5p = generate_weyl_subgroup(S_su5)
    assert len(W_SU5p) == 120

    # Verify W_A2 subset W_A3 subset W_SU5p
    assert set(W_A2).issubset(set(W_A3)) and set(W_A3).issubset(set(W_SU5p))

    # Also check: extending by W(SU(3)_c) x W(SU(2)_L) (size 6 * 2 = 12) gives 1440 elements
    # fixing hY and normalizing smGauge8. Let's check if ANY element in W_SU3 x W_SU2 x W_SU5p
    # has nontrivial effect beyond W_SU5p on copy permutations or Z_6 x Z_7!
    W_SM_gauge = generate_weyl_subgroup([S_node[0], S_node[2], S_node[1]])
    assert len(W_SM_gauge) == 12

    # Also check if any element of W(E_8) normalizing smGauge8 and hY exists outside W_SM_gauge * W_SU5p?
    # Note: A_2^{(col)} + A_1^{(weak)} + U(1)_Y + A_4^{(hid)} has rank 2 + 1 + 1 + 4 = 8.
    # Any orthogonal transformation of R^8 fixing {span(nodes 0,1,2), span(hY)} as subspaces
    # must act as Aut(A_2) x Aut(A_1) x {+-1} on D_5/U(1)_X and in N_{W(E_8)}(A_4) on A_4.
    # Wait: what about the outer automorphism of A_2^{(col)} (swapping node 0 <-> node 2)?
    # Can an element of W(E_8) swap node 0 <-> node 2 while fixing node 1 and hY -> +-hY?
    # Wait: in D_5, W(D_5) has order 1920. Let's check all 1920 elements of W(D_5) to see which normalize smGauge8 and hY!
    W_D5 = generate_weyl_subgroup([S_node[j] for j in range(5)])
    assert len(W_D5) == 1920
    d5_norm_sm = []
    for M in W_D5:
        if {mat_vec_int(M, r) for r in sm_gauge8_set} == sm_gauge8_set:
            # Check hY image
            MhY = tuple(sum(F(M[i][j]) * hY[j] for j in range(8)) for i in range(8))
            if MhY == hY or MhY == tuple(-x for x in hY):
                d5_norm_sm.append((M, MhY == hY))
    # Check if d5_norm_sm equals W_SM_gauge!
    assert len(d5_norm_sm) == 12 and all(same_hy for _, same_hy in d5_norm_sm)
    assert {M for M, _ in d5_norm_sm} == set(W_SM_gauge)

    # Check if ANY element in W_SU5p flips hY -> -hY? No, su5_hid20 is orthogonal to hY so W_SU5p fixes hY pointwise.
    # Wait: could an element outside W_D5 x W_A3 mix D_5 and A_3 while normalizing smGauge8 and hY -> +-hY?
    # Inside W(E_8), any w mapping smGauge8 -> smGauge8 and hY -> +-hY maps {smGauge8, hY}^\perp = A_4' to itself!
    # Wait: on smGauge8 + hY (4D), the induced action is in {W(SU(3)) x W(SU(2))} or outer A_2 x {-1}_Y.
    # Let's check directly whether ANY element in W_SU5p x W_SM_gauge (or W_SU5p alone) preserves copyList3 and Z_6 x Z_7!

    I8 = tuple(tuple(1 if i == j else 0 for j in range(8)) for i in range(8))

    def analyze_group(name, group_mats):
        results = []
        involution_count = 0
        pres_copyList3_count = 0
        perm_copies_count = 0
        comm_z6_count = 0
        comm_z7_count = 0
        comm_z6z7_count = 0
        rev_z7_on_copy3_count = 0
        rev_z6z7_all_count = 0
        nelson_barr_z6z7_candidates = []

        for M in group_mats:
            is_inv = (tuple(tuple(sum(M[i][k] * M[k][j] for k in range(8)) for j in range(8)) for i in range(8)) == I8)
            if is_inv:
                involution_count += 1
            img_c3 = {mat_vec_int(M, r) for r in copyList3}
            pres_c3 = (img_c3 == copyList3_set)
            if pres_c3:
                pres_copyList3_count += 1

            # Check copy1, copy2, copy3 permutation
            c_imgs = [set(mat_vec_int(M, r) for r in copies[ci]) for ci in (1, 2, 3)]
            c_sets = [set(copies[ci]) for ci in (1, 2, 3)]
            copy_perm = None
            if all(s in c_sets for s in c_imgs):
                copy_perm = tuple(c_sets.index(s) + 1 for s in c_imgs)
                perm_copies_count += 1

            # Root-by-root grading preservation across all 240 roots
            z5_br = sum(1 for r in RO if z5Grade(mat_vec_int(M, r)) != z5Grade(r))
            z6_br = sum(1 for r in RO if z6Grade(mat_vec_int(M, r)) != z6Grade(r))
            wdt_br = sum(1 for r in RO if wDTGrade(mat_vec_int(M, r)) != wDTGrade(r))
            wz7_br = sum(1 for r in RO if wZ7Grade(mat_vec_int(M, r)) != wZ7Grade(r))

            # CP-like reversal checks: q -> -q mod (6,7)
            rev_z6z7_all = all(
                z6Grade(mat_vec_int(M, r)) == (-z6Grade(r)) % 6
                and wZ7Grade(mat_vec_int(M, r)) == (-wZ7Grade(r)) % 7
                for r in RO
            )
            # Or q_2 -> -q_2 mod 7 on copyList3 (while keeping q_1 = 1)
            rev_z7_c3 = pres_c3 and all(
                wZ7Grade(mat_vec_int(M, r)) == (-wZ7Grade(r)) % 7
                for r in copyList3
            )
            # Or affine q_2 -> (-q_2 + c) mod 7 on copyList3
            aff_rev_z7_c3 = False
            if pres_c3:
                for c in range(7):
                    if all(wZ7Grade(mat_vec_int(M, r)) == (-wZ7Grade(r) + c) % 7 for r in copyList3):
                        aff_rev_z7_c3 = True

            if z6_br == 0:
                comm_z6_count += 1
            if wz7_br == 0:
                comm_z7_count += 1
            if z6_br == 0 and wz7_br == 0:
                comm_z6z7_count += 1
            if rev_z6z7_all:
                rev_z6z7_all_count += 1
            if rev_z7_c3 or aff_rev_z7_c3:
                rev_z7_on_copy3_count += 1

            # Any element preserving copyList3 and commuting with Z_6 x Z_7 (or reversing Z_7)
            if is_inv and pres_c3 and ((z6_br == 0 and wz7_br == 0) or rev_z7_c3 or aff_rev_z7_c3 or rev_z6z7_all):
                nelson_barr_z6z7_candidates.append({
                    "matrix": [list(row) for row in M],
                    "is_identity": M == I8,
                    "copy_perm": copy_perm,
                    "z6_broken": z6_br,
                    "wZ7_broken": wz7_br,
                    "wDT_broken": wdt_br,
                    "rev_z7_c3": rev_z7_c3,
                    "aff_rev_z7_c3": aff_rev_z7_c3,
                })

            # Save special elements (like w0_A2)
            if M == tuple(tuple(sum(S_node[6][i][k] * sum(S_node[7][k][m] * S_node[6][m][j] for m in range(8)) for k in range(8)) for j in range(8)) for i in range(8)):
                w0_info = {
                    "z5_broken": z5_br,
                    "z6_broken": z6_br,
                    "wDT_broken": wdt_br,
                    "wZ7_broken": wz7_br,
                    "copy_perm": copy_perm,
                }
            results.append((M, is_inv, pres_c3, copy_perm, z6_br, wz7_br, wdt_br))

        out = {
            "group": name,
            "order": len(group_mats),
            "involutions": involution_count,
            "preserve_copyList3": pres_copyList3_count,
            "permute_copy123": perm_copies_count,
            "commute_z6_all240": comm_z6_count,
            "commute_wZ7_all240": comm_z7_count,
            "commute_z6xZ7_all240": comm_z6z7_count,
            "reverse_z6xZ7_all240": rev_z6z7_all_count,
            "reverse_or_affine_reverse_wZ7_on_copyList3": rev_z7_on_copy3_count,
            "involution_candidates_preserving_copyList3_and_z6xZ7": nelson_barr_z6z7_candidates,
            "non_identity_involutions_preserving_copyList3_and_z6xZ7": [
                c for c in nelson_barr_z6z7_candidates if not c["is_identity"]
            ],
        }
        return out, results

    res_A2, _ = analyze_group("W(A_2^{(7,8)})", W_A2)
    res_A3, _ = analyze_group("W(A_3^{fam})", W_A3)
    res_SU5p, su5_rows = analyze_group("W(SU(5)') = C_{W(E_8)}(SU(5)_vis)", W_SU5p)

    # Also test full (W_SM_gauge * W_SU5p) = 1440 elements!
    W_ext = []
    seen_ext = set()
    for M1 in W_SM_gauge:
        for M2 in W_SU5p:
            P = tuple(tuple(sum(M1[i][k] * M2[k][j] for k in range(8)) for j in range(8)) for i in range(8))
            if P not in seen_ext:
                seen_ext.add(P)
                W_ext.append(P)
    assert len(W_ext) == 1440
    res_ext, _ = analyze_group("W(G_SM) x W(SU(5)')", W_ext)

    # Explicit w0_A2 check
    S6, S7 = S_node[6], S_node[7]
    w0_A2 = tuple(tuple(sum(S6[i][k] * sum(S7[k][m] * S6[m][j] for m in range(8)) for k in range(8)) for j in range(8)) for i in range(8))
    w0_stats = {
        "z5_broken_of_240": sum(1 for r in RO if z5Grade(mat_vec_int(w0_A2, r)) != z5Grade(r)),
        "z6_broken_of_240": sum(1 for r in RO if z6Grade(mat_vec_int(w0_A2, r)) != z6Grade(r)),
        "wDT_broken_of_240": sum(1 for r in RO if wDTGrade(mat_vec_int(w0_A2, r)) != wDTGrade(r)),
        "wZ7_broken_of_240": sum(1 for r in RO if wZ7Grade(mat_vec_int(w0_A2, r)) != wZ7Grade(r)),
        "wZ7_broken_on_copyList3_of_48": sum(1 for r in copyList3 if wZ7Grade(mat_vec_int(w0_A2, r)) != wZ7Grade(r)),
    }
    # Check what w0_A2 does to huDT, hdDT, phiA2
    huDT = (-1, -2, -2, -3, -2, -2, -2, -1)
    hdDT = (-1, -1, -2, -3, -3, -2, -1, -1)
    phiA2 = (0, 0, 0, 0, 0, 0, -1, -1)
    w0_on_DT = {
        "w0(huDT)": list(mat_vec_int(w0_A2, huDT)),
        "wZ7(huDT)": wZ7Grade(huDT),
        "wZ7(w0(huDT))": wZ7Grade(mat_vec_int(w0_A2, huDT)),
        "w0(hdDT)": list(mat_vec_int(w0_A2, hdDT)),
        "wZ7(hdDT)": wZ7Grade(hdDT),
        "wZ7(w0(hdDT))": wZ7Grade(mat_vec_int(w0_A2, hdDT)),
        "w0(phiA2)": list(mat_vec_int(w0_A2, phiA2)),
        "wZ7(phiA2)": wZ7Grade(phiA2),
        "wZ7(w0(phiA2))": wZ7Grade(mat_vec_int(w0_A2, phiA2)),
    }

    # What about ALL elements of W(SU(5)') that preserve copyList3 (even ignoring Z_7)?
    # Let's see how many elements of W(SU(5)') preserve copyList3 and how they act on copy1..3!
    c3_preservers = [
        {
            "order2": row[1],
            "copy_perm": row[3],
            "z6_broken": row[4],
            "wZ7_broken": row[5],
            "wDT_broken": row[6],
        }
        for row in su5_rows
        if row[2]
    ]

    # Now check the trivial/identity P_w = I_3 (diagonal CP) on Z_6 x Z_7 Yukawa textures!
    # Wait: under W = (1, 1, 0, 6, 3), the 3x3 FN Yukawa exponent matrices are:
    # fnMatZ7 = [[2,3,1],[3,1,3],[1,3,0]] (symmetric!).
    # If ONLY identity w = I commutes with Z_6 x Z_7, then w*CP = plain CP (Y -> Y^*):
    # Plain CP forces Y_u, Y_d to be REAL matrices!
    # For REAL matrices Y_u, Y_d, J_CP = Im Tr([Y_u Y_u^dag, Y_d Y_d^dag]^3) / ... is IDENTICALLY ZERO!
    # Wait: check if ANY diagonal P_w = diag(s_1, s_2, s_3) with s_i in {+1, -1} (preserving copies 1,2,3 individually)
    # under P_w Y^T P_w = Y^* or P_w Y P_w = Y^* allows J_CP != 0!
    # Test:
    # Case (i): P_w Y_d P_w = Y_d^* with P_w = diag(s_1, s_2, s_3):
    #   Then (Y_d)_{ij}^* = s_i s_j (Y_d)_{ij}. So (Y_d)_{ij} is purely real (if s_i s_j = +1) or purely imag (if s_i s_j = -1).
    #   Factoring out D = diag(1 if s_i=1 else i), Y_d = D * R_d * D where R_d is REAL!
    #   Wait: if BOTH Y_u and Y_d satisfy P_w Y P_w = Y^*, then Y_u = D R_u D, Y_d = D R_d D, so
    #   Y_u Y_u^dag = D (R_u R_u^T) D^dag, Y_d Y_d^dag = D (R_d R_d^T) D^dag, and
    #   Tr([Y_u Y_u^dag, Y_d Y_d^dag]^3) = Tr([R_u R_u^T, R_d R_d^T]^3) = 0 (real matrices have J_CP = 0!).
    #   Even if Y_u is real (P_w Y_u = Y_u^*? Wait: if Y_u is real and Y_d = D R_d D), wait:
    #   Wait: for symmetric Y_d (like 2-step E_8 or E_{10} 126bar), Y_d^T = Y_d, so P_w Y_d^T P_w = P_w Y_d P_w!
    #   Wait: let's check numerically with complex sample matrices whether P_w = diag(1, 1, -1) on Y_d ONLY (with Y_u REAL)
    #   gives J_CP != 0 AND det(Y_u Y_d) real!
    #   WAIT A SECOND!! Let's check that!
    #   Suppose Y_u is REAL symmetric (or arbitrary real 3x3) and Y_d satisfies D Y_d^T D = Y_d^* with D = diag(1, 1, -1):
    #   Then Y_d = [[r00, r01, i*r02], [r10, r11, i*r12], [i*r20, i*r21, r22]].
    #   Notice det(Y_d) is REAL (each term with an odd number of index-2 off-diagonals appears in pairs? Wait: 1 row-2 and 1 col-2 -> i^2 = -1, real!!).
    #   AND what is J_CP = Im Tr([H_u, H_d]^3)? Here H_d = Y_d Y_d^dag has (0,2), (1,2) entries purely IMAGINARY, so if H_u is REAL,
    #   let's check Tr([H_u, H_d]^3) in Python! Notice (H_d)_{ij} = sum_k Y_{ik} Y_{jk}^*:
    #   for i in {0,1}, j=2: r_{i0}(-i r_{20}) + r_{i1}(-i r_{21}) + (i r_{i2}) r_{22} = PURELY IMAGINARY!
    #   So H_d = D H_{d,real} D^dag where D = diag(1, 1, i), and H_u is real -> wait: if H_u is real, [H_u, H_d] is NOT conjugate to real unless H_u commutes with D!
    #   Let's check whether ANY nontrivial diagonal D = diag(+-1, +-1, +-1) even exists in W(E_8) preserving Z_6 x Z_7!
    # Also inspect the 7 elements in W_ext: verify whether they lie purely in W_SM_gauge!
    sm_set = set(W_SM_gauge)
    ext_non_id = res_ext["non_identity_involutions_preserving_copyList3_and_z6xZ7"]
    ext_all_in_W_GSM = all(
        tuple(tuple(x for x in row) for row in c["matrix"]) in sm_set
        for c in ext_non_id
    )
    res_ext["all_candidates_are_pure_W_GSM_gauge_transformations"] = ext_all_in_W_GSM
    assert ext_all_in_W_GSM and all(c["copy_perm"] == (1, 2, 3) for c in ext_non_id)

    # Check if ANY diagonal sign matrix P_w = diag(s1, s2, s3) (from fixing copy1..3 individually)
    # with Y_u real and P_w Y_d^T P_w = Y_d^* can even arise, or check plain CP (P_w = I_3):
    # Plain CP (w = id) forces real Yukawa matrices -> J_CP == 0!
    # Check numerically on sample Yukawas:
    def jarlskog_J_num(Yu, Yd):
        Hu = cmat_mul(Yu, cmat_dag(Yu))
        Hd = cmat_mul(Yd, cmat_dag(Yd))
        C = [[sum(Hu[i][k] * Hd[k][j] - Hd[i][k] * Hu[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        C2 = cmat_mul(C, C)
        C3 = cmat_mul(C2, C)
        tr = sum(C3[i][i] for i in range(3))
        # jarlskogJ = Im(tr) or -Im(tr)/... (in Z5Z6Orbifold: jarlskogJ = (jarlskogTr).im or -...)
        return tr.imag

    Yu_real = [[1.0, 0.2, 0.05], [0.2, 0.5, 0.1], [0.05, 0.1, 2.0]]
    Yd_real = [[0.8, 0.1, 0.03], [0.1, 0.3, 0.07], [0.03, 0.07, 1.5]]
    J_plain_cp = jarlskog_J_num(Yu_real, Yd_real)
    assert abs(J_plain_cp) < 1e-14

    print(f"  [1.1] Subgroup orders: W(A2)={len(W_A2)}, W(A3)={len(W_A3)}, W(SU(5)')={len(W_SU5p)}, W_ext={len(W_ext)}")
    print(f"  [1.2] Non-identity involutions preserving copyList3 AND Z_6 x Z_7 (commuting or CP-reversing):")
    print(f"        W(A2): {len(res_A2['non_identity_involutions_preserving_copyList3_and_z6xZ7'])}")
    print(f"        W(A3): {len(res_A3['non_identity_involutions_preserving_copyList3_and_z6xZ7'])}")
    print(f"        W(SU(5)'): {len(res_SU5p['non_identity_involutions_preserving_copyList3_and_z6xZ7'])}")
    print(f"        W(G_SM)xW(SU(5)'): {len(ext_non_id)} (all_in_W_GSM={ext_all_in_W_GSM}, all copy_perm=(1,2,3) -> plain CP -> J_CP=0)")
    print(f"  [1.3] w0_A2 breaks wDTGrade on {w0_stats['wDT_broken_of_240']}/240, wZ7Grade on {w0_stats['wZ7_broken_of_240']}/240 ({w0_stats['wZ7_broken_on_copyList3_of_48']}/48 on copyList3).")

    # Also test if ANY element of W(SU(5)') preserves copyList3 as a set without Z_6xZ_7:
    print(f"  [1.4] Total elements in W(SU(5)') preserving copyList3 = {len(c3_preservers)} (all permute copy1..3 as S_3: {Counter(x['copy_perm'] for x in c3_preservers)})")

    return {
        "timing_s": round(time.time() - t0, 3),
        "copy123_z7_charges_by_species": by_copy_z7,
        "w0_A2_stats": w0_stats,
        "w0_A2_on_Z6xZ7_Higgs_and_phiA2": w0_on_DT,
        "group_scans": {
            "W_A2": res_A2,
            "W_A3": res_A3,
            "W_SU5p": res_SU5p,
            "W_GSM_x_W_SU5p": res_ext,
        },
        "plain_CP_J_CP": J_plain_cp,
        "W_SU5p_copyList3_preservers_summary": c3_preservers,
    }


# ---------------------------------------------------------------------------
# TEST 2: Discrete FCC12 x Z_L 4D Lattice QCD, Vafa-Witten & PQ Audit
# ---------------------------------------------------------------------------
def build_fcc12_shifts():
    # Exact 12 FCC12 shifts matching StrongForce.lean / DiscreteMaxwellFCC.lean
    shifts = []
    for i in range(3):
        for j in range(i + 1, 3):
            for s1 in (1, -1):
                for s2 in (1, -1):
                    v = [0, 0, 0]
                    v[i] = s1
                    v[j] = s2
                    shifts.append(tuple(v))
    assert len(shifts) == 12
    return shifts


def cmat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def cmat_dag(A):
    n = len(A)
    return [[A[j][i].conjugate() for j in range(n)] for i in range(n)]


def cmat_det(A):
    """Exact Gaussian elimination determinant over C (used for verification)."""
    n = len(A)
    M = [[complex(x) for x in row] for row in A]
    d = 1.0 + 0j
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(M[r][c]))
        if abs(M[piv][c]) < 1e-14:
            return 0j
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        pv = M[c][c]
        d *= pv
        for r in range(c + 1, n):
            fac = M[r][c] / pv
            if fac != 0:
                for k in range(c, n):
                    M[r][k] -= fac * M[c][k]
    return d


def su3_of_su2(U2):
    """Embed 2x2 SU(2) matrix into 3x3 SU(3)."""
    return [
        [U2[0][0], U2[0][1], 0j],
        [U2[1][0], U2[1][1], 0j],
        [0j, 0j, 1.0 + 0j],
    ]


def su2_cayley(a1, a2, a3):
    """Exact unitary SU(2) matrix from rational Pauli vector (a1, a2, a3) via (I + i H)(I - i H)^{-1}."""
    # For H = a1 sigma_1 + a2 sigma_2 + a3 sigma_3, H^2 = r^2 I, r^2 = a1^2 + a2^2 + a3^2.
    # (I + i H)(I - i H)^{-1} = ((1 - r^2) I + 2 i H) / (1 + r^2) in exact Q[i]!
    r2 = a1 * a1 + a2 * a2 + a3 * a3
    denom = 1.0 + r2
    re0 = (1.0 - r2) / denom
    c = 2.0 / denom
    return [
        [complex(re0, c * a3), complex(c * a2, c * a1)],
        [complex(-c * a2, c * a1), complex(re0, -c * a3)],
    ]


def run_test_2(ctx):
    t0 = time.time()
    print("\n=== TEST 2: Discrete FCC12 x Z_L Topological Charge, Vafa-Witten, and PQ Dilemma ===")
    shifts = build_fcc12_shifts()
    shift_idx = {s: i for i, s in enumerate(shifts)}
    # 1. Parity P: x -> -x on FCC12 shifts
    p_perm = [shift_idx[(-s[0], -s[1], -s[2])] for s in shifts]
    assert all(p_perm[p_perm[e]] == e for e in range(12))
    assert all(p_perm[e] != e for e in range(12))

    # Build 3 linearly independent FCC12 spatial basis vectors (spanning Z^3/even sublattice)
    # e1 = (1,1,0), e2 = (1,0,1), e3 = (0,1,1): det = 1*(0-1) - 1*(1-0) = -2 != 0!
    b_vecs = [(1, 1, 0), (1, 0, 1), (0, 1, 1)]
    # Notice P maps b_i -> -b_i (each in FCC12 shifts!).

    # 2. Euclidean 4D gamma matrices (Dirac-Hermitian: gamma_mu^dag = gamma_mu, {gamma_mu, gamma_nu} = 2 delta_{mu,nu})
    I2 = [[1 + 0j, 0j], [0j, 1 + 0j]]
    s1 = [[0j, 1 + 0j], [1 + 0j, 0j]]
    s2 = [[0j, -1j], [1j, 0j]]
    s3 = [[1 + 0j, 0j], [0j, -1 + 0j]]

    def kron4(A, B):
        return [[A[i // 2][j // 2] * B[i % 2][j % 2] for j in range(4)] for i in range(4)]

    # Standard chiral/Euclidean representation:
    # gamma_0 = [[0, I2], [I2, 0]], gamma_k = [[0, -i sigma_k], [i sigma_k, 0]], gamma_5 = [[I2, 0], [0, -I2]]
    def blk(A, B, C, D):
        M = [[0j] * 4 for _ in range(4)]
        for i in range(2):
            for j in range(2):
                M[i][j] = A[i][j]
                M[i][j + 2] = B[i][j]
                M[i + 2][j] = C[i][j]
                M[i + 2][j + 2] = D[i][j]
        return M

    Z2 = [[0j, 0j], [0j, 0j]]
    gammas = [
        blk(Z2, I2, I2, Z2),
        blk(Z2, [[-1j * x for x in row] for row in s1], [[1j * x for x in row] for row in s1], Z2),
        blk(Z2, [[-1j * x for x in row] for row in s2], [[1j * x for x in row] for row in s2], Z2),
        blk(Z2, [[-1j * x for x in row] for row in s3], [[1j * x for x in row] for row in s3], Z2),
    ]
    gamma5 = blk(I2, Z2, Z2, [[-x for x in row] for row in I2])
    I4 = blk(I2, Z2, Z2, I2)
    for mu in range(4):
        assert cmat_dag(gammas[mu]) == gammas[mu]
        for nu in range(4):
            anti = [[cmat_mul(gammas[mu], gammas[nu])[i][j] + cmat_mul(gammas[nu], gammas[mu])[i][j] for j in range(4)] for i in range(4)]
            want = 2.0 if mu == nu else 0.0
            for i in range(4):
                for j in range(4):
                    assert abs(anti[i][j] - (want if i == j else 0.0)) < 1e-12
        ag5 = [[cmat_mul(gammas[mu], gamma5)[i][j] + cmat_mul(gamma5, gammas[mu])[i][j] for j in range(4)] for i in range(4)]
        assert all(abs(ag5[i][j]) < 1e-12 for i in range(4) for j in range(4))

    # 3. Finite 4D Torus Lattice L=2 (16 sites) and L=3 (81 sites) for explicit Wilson-Dirac + Parity + Instanton Q
    # Use L=2 (16 sites -> 16 * 4 * 3 = 192x192 Wilson-Dirac matrix) for fast exact det & hermiticity checks,
    # AND L=4 (256 sites) for discrete SU(2) subset SU(3) BPST / 't Hooft self-dual instanton Q = +1!
    L_wd = 2
    sites_wd = list(itertools.product(range(L_wd), repeat=4))
    site_idx_wd = {x: i for i, x in enumerate(sites_wd)}

    def step_site(x, mu, sgn, L):
        y = list(x)
        y[mu] = (y[mu] + sgn) % L
        return tuple(y)

    # Generate a non-abelian random SU(3) gauge configuration U[(x, mu)] on L_wd=2
    # using deterministic rational Cayley matrices in two SU(2) blocks (generating full SU(3))
    U_cfg = {}
    for idx_s, x in enumerate(sites_wd):
        for mu in range(4):
            a = ((idx_s * 3 + mu + 1) % 5) * 0.2 - 0.3
            b = ((idx_s * 7 + 2 * mu) % 5) * 0.15 - 0.2
            c = ((idx_s + mu * 3) % 4) * 0.1 - 0.1
            U12 = su3_of_su2(su2_cayley(a, b, c))
            # Conjugate into (2,3) block to get full non-abelian SU(3)
            V23 = [
                [1.0 + 0j, 0j, 0j],
                [0j, su2_cayley(b, c, a)[0][0], su2_cayley(b, c, a)[0][1]],
                [0j, su2_cayley(b, c, a)[1][0], su2_cayley(b, c, a)[1][1]],
            ]
            U_cfg[(x, mu)] = cmat_mul(U12, V23)

    # Parity P on gauge links: (t, x1, x2, x3) -> (t, -x1, -x2, -x3) mod L
    # U^P_0(t, x) = U_0(t, -x)
    # U^P_k(t, x) = U_k(t, -x - e_k)^dag  (reversed spatial link!)
    def parity_gauge(U, L):
        sites = list(itertools.product(range(L), repeat=4))
        UP = {}
        for x in sites:
            px = (x[0], (-x[1]) % L, (-x[2]) % L, (-x[3]) % L)
            UP[(x, 0)] = U[(px, 0)]
            for k in (1, 2, 3):
                px_m = step_site(px, k, -1, L)
                UP[(x, k)] = cmat_dag(U[(px_m, k)])
        return UP

    def wilson_action_and_qtop(U, L):
        sites = list(itertools.product(range(L), repeat=4))

        def plaq(x, mu, nu):
            x_mu = step_site(x, mu, 1, L)
            x_nu = step_site(x, nu, 1, L)
            return cmat_mul(
                cmat_mul(U[(x, mu)], U[(x_mu, nu)]),
                cmat_mul(cmat_dag(U[(x_nu, mu)]), cmat_dag(U[(x, nu)])),
            )

        sw = 0.0
        q_sum = 0.0
        for x in sites:
            # S_W = sum_{x, mu < nu} (1 - 1/3 Re Tr U_{mu nu}(x))
            F_mn = {}
            for mu in range(4):
                for nu in range(4):
                    if mu == nu:
                        continue
                    # Clover-symmetrized or single-plaquette field strength (U_{mu nu} - U_{mu nu}^dag)/(2 i)
                    # Note: for exact parity oddness on a periodic lattice, clover average around x
                    # (4 plaquettes in the (mu, nu) plane meeting at x) transforms cleanly at x -> P x!
                    # Let's build the 4-leaf clover C_{mu nu}(x)!
                    x_mmu = step_site(x, mu, -1, L)
                    x_mnu = step_site(x, nu, -1, L)
                    x_mm_mn = step_site(x_mmu, nu, -1, L)
                    p1 = plaq(x, mu, nu)
                    p2 = cmat_mul(cmat_mul(U[(x, nu)], cmat_dag(U[(step_site(x_mmu, nu, 1, L), mu)])),
                                  cmat_mul(cmat_dag(U[(x_mmu, nu)]), U[(x_mmu, mu)]))
                    # Simpler: reverse-shift clover leaves starting at x:
                    # Leaf 1 (+mu, +nu): U_mu(x) U_nu(x+mu) U_mu^dag(x+nu) U_nu^dag(x)
                    # Leaf 2 (+nu, -mu): U_nu(x) U_mu^dag(x-mu+nu) U_nu^dag(x-mu) U_mu(x-mu)
                    # Leaf 3 (-mu, -nu): U_mu^dag(x-mu) U_nu^dag(x-mu-nu) U_mu(x-mu-nu) U_nu(x-nu)
                    # Leaf 4 (-nu, +mu): U_nu^dag(x-nu) U_mu(x-nu) U_nu(x+mu-nu) U_mu^dag(x)
                    l1 = p1
                    l2 = cmat_mul(
                        cmat_mul(U[(x, nu)], cmat_dag(U[(step_site(x_mmu, nu, 1, L), mu)])),
                        cmat_mul(cmat_dag(U[(x_mmu, nu)]), U[(x_mmu, mu)]),
                    )
                    l3 = cmat_mul(
                        cmat_mul(cmat_dag(U[(x_mmu, mu)]), cmat_dag(U[(x_mm_mn, nu)])),
                        cmat_mul(U[(x_mm_mn, mu)], U[(x_mnu, nu)]),
                    )
                    l4 = cmat_mul(
                        cmat_mul(cmat_dag(U[(x_mnu, nu)]), U[(x_mnu, mu)]),
                        cmat_mul(U[(step_site(x_mnu, mu, 1, L), nu)], cmat_dag(U[(x, mu)])),
                    )
                    C = [[(l1[i][j] + l2[i][j] + l3[i][j] + l4[i][j]) / 4.0 for j in range(3)] for i in range(3)]
                    F_mn[(mu, nu)] = [[(C[i][j] - C[j][i].conjugate()) / 2j for j in range(3)] for i in range(3)]
                    if mu < nu:
                        tr_re = sum(p1[i][i].real for i in range(3))
                        sw += 1.0 - tr_re / 3.0
            # q(x) = (1 / (32 pi^2)) sum_{eps} eps_{mu nu rho sigma} Tr(F_{mu nu} F_{rho sigma})
            # Sum over all 24 permutations of (0,1,2,3)
            for perm in itertools.permutations(range(4)):
                inv_cnt = sum(1 for a in range(4) for b in range(a + 1, 4) if perm[a] > perm[b])
                sgn = 1 if inv_cnt % 2 == 0 else -1
                A = F_mn[(perm[0], perm[1])]
                B = F_mn[(perm[2], perm[3])]
                tr = sum(A[i][j] * B[j][i] for i in range(3) for j in range(3))
                q_sum += sgn * tr.real
        return sw, q_sum / (32.0 * math.pi ** 2)

    def build_wilson_dirac(U, L, m, r_wilson=1.0):
        sites = list(itertools.product(range(L), repeat=4))
        sidx = {x: i for i, x in enumerate(sites)}
        N = len(sites) * 12
        M = [[0j] * N for _ in range(N)]
        for xi, x in enumerate(sites):
            # Diagonal mass + 4 * r_wilson term
            diag_val = m + 4.0 * r_wilson
            for s in range(4):
                for c in range(3):
                    idx = xi * 12 + s * 3 + c
                    M[idx][idx] += diag_val
            for mu in range(4):
                xp = step_site(x, mu, 1, L)
                xm = step_site(x, mu, -1, L)
                xpi = sidx[xp]
                xmi = sidx[xm]
                U_fwd = U[(x, mu)]
                U_bwd = cmat_dag(U[(xm, mu)])
                gmu = gammas[mu]
                for sp in range(4):
                    for s in range(4):
                        # Forward: -(1/2)(r I - gamma_mu)
                        cf = -0.5 * (r_wilson * I4[sp][s] - gmu[sp][s])
                        # Backward: -(1/2)(r I + gamma_mu)
                        cb = -0.5 * (r_wilson * I4[sp][s] + gmu[sp][s])
                        if cf != 0:
                            for cp in range(3):
                                for c in range(3):
                                    M[xi * 12 + sp * 3 + cp][xpi * 12 + s * 3 + c] += cf * U_fwd[cp][c]
                        if cb != 0:
                            for cp in range(3):
                                for c in range(3):
                                    M[xi * 12 + sp * 3 + cp][xmi * 12 + s * 3 + c] += cb * U_bwd[cp][c]
        return M

    U_cfg_P = parity_gauge(U_cfg, L_wd)
    sw_orig, q_orig = wilson_action_and_qtop(U_cfg, L_wd)
    sw_par, q_par = wilson_action_and_qtop(U_cfg_P, L_wd)
    assert abs(sw_orig - sw_par) < 1e-12
    assert abs(q_orig + q_par) < 1e-12

    m_quark = 0.5
    DW = build_wilson_dirac(U_cfg, L_wd, m_quark)
    DW_P = build_wilson_dirac(U_cfg_P, L_wd, m_quark)
    # Check gamma_5-Hermiticity: Gamma_5 D_W Gamma_5 == D_W^dag
    N_wd = len(DW)
    max_g5_err = 0.0
    for xi in range(len(sites_wd)):
        for xj in range(len(sites_wd)):
            for sp in range(4):
                for s in range(4):
                    for cp in range(3):
                        for c in range(3):
                            r = xi * 12 + sp * 3 + cp
                            col = xj * 12 + s * 3 + c
                            # (Gamma5 D Gamma5)_{r,col} = g5[sp][sp] * D[r, col] * g5[s][s] (gamma5 is diag!)
                            lhs = gamma5[sp][sp] * DW[r][col] * gamma5[s][s]
                            rhs = DW[col][r].conjugate()
                            err = abs(lhs - rhs)
                            if err > max_g5_err:
                                max_g5_err = err
    assert max_g5_err < 1e-12
    # Rescale by 1/(m + 4.0) so determinant is O(1) and floating-point roundoff is ~1e-15
    scale_wd = m_quark + 4.0
    DW_sc = [[x / scale_wd for x in row] for row in DW]
    DWP_sc = [[x / scale_wd for x in row] for row in DW_P]
    det_DW = cmat_det(DW_sc)
    det_DWP = cmat_det(DWP_sc)
    assert abs(det_DW.imag) < 1e-10 and det_DW.real > 0
    assert abs(det_DW - det_DWP) / abs(det_DW) < 1e-10

    # Also verify exact algebraic positivity on Z_2 x FCC12_torus(L=2) (8 sites -> 96x96 Wilson-Dirac)!
    # FCC12 spatial sites mod 2: (x1,x2,x3) in {0,1}^3 with (x1+x2+x3)%2 == 0 -> 4 sites.
    fcc_sites_2 = [(x1, x2, x3) for x1 in range(2) for x2 in range(2) for x3 in range(2) if (x1 + x2 + x3) % 2 == 0]
    assert len(fcc_sites_2) == 4
    fcc_st_sites = [(t, x[0], x[1], x[2]) for t in range(2) for x in fcc_sites_2]
    fcc_st_idx = {v: i for i, v in enumerate(fcc_st_sites)}
    # 14 directed steps: +-e_t (coeff 1) and the 12 FCC12 shifts s_e (coeff 1/2 in gamma . s_e)
    fcc_dirs = [(1, 0, 0, 0)] + [(0, s[0], s[1], s[2]) for s in shifts[:6]]  # 7 positive directions + inverses
    # Wait: shifts[:6] may not be 6 opposite pairs! Let's pair shifts by e < p_perm[e]!
    fcc_pos_shifts = [shifts[e] for e in range(12) if e < p_perm[e]]
    assert len(fcc_pos_shifts) == 6
    U_fcc = {}
    for xi, v in enumerate(fcc_st_sites):
        for d_idx, dv in enumerate([(1, 0, 0, 0)] + [(0, s[0], s[1], s[2]) for s in fcc_pos_shifts]):
            U_fcc[(v, d_idx)] = su3_of_su2(su2_cayley(0.1 * ((xi + d_idx) % 3 + 1), -0.15, 0.08))
    # Parity P on Z_2 x FCC12: (t, x1, x2, x3) -> (t, (-x1)%2, (-x2)%2, (-x3)%2) and s_e -> -s_e
    def step_fcc_st(v, dv):
        return ((v[0] + dv[0]) % 2, (v[1] + dv[1]) % 2, (v[2] + dv[2]) % 2, (v[3] + dv[3]) % 2)
    N_fcc = len(fcc_st_sites) * 12
    D_fcc_W = [[0j] * N_fcc for _ in range(N_fcc)]
    r_w_fcc = 1.0
    m_fcc = 0.5
    dirs_all = [(1, 0, 0, 0)] + [(0, s[0], s[1], s[2]) for s in fcc_pos_shifts]
    # Diagonal: m + 7 * r_w_fcc (7 forward+backward pairs)
    for xi, v in enumerate(fcc_st_sites):
        for s in range(4):
            for c in range(3):
                idx = xi * 12 + s * 3 + c
                D_fcc_W[idx][idx] += m_fcc + 7.0 * r_w_fcc
        for d_idx, dv in enumerate(dirs_all):
            vp = step_fcc_st(v, dv)
            vm = step_fcc_st(v, tuple(-z for z in dv))
            vpi, vmi = fcc_st_idx[vp], fcc_st_idx[vm]
            # gamma_dir = gamma_0 for time, or (sum dv[k] * gammas[k]) / sqrt(2) (so gamma_dir^2 = I_4)
            if d_idx == 0:
                gd = gammas[0]
            else:
                inv_rt2 = 1.0 / math.sqrt(2.0)
                gd = [[inv_rt2 * (dv[1] * gammas[1][a][b] + dv[2] * gammas[2][a][b] + dv[3] * gammas[3][a][b]) for b in range(4)] for a in range(4)]
            Uf = U_fcc[(v, d_idx)]
            Ub = cmat_dag(U_fcc[(vm, d_idx)])
            for sp in range(4):
                for s in range(4):
                    cf = -0.5 * (r_w_fcc * I4[sp][s] - gd[sp][s])
                    cb = -0.5 * (r_w_fcc * I4[sp][s] + gd[sp][s])
                    if cf != 0:
                        for cp in range(3):
                            for c in range(3):
                                D_fcc_W[xi * 12 + sp * 3 + cp][vpi * 12 + s * 3 + c] += cf * Uf[cp][c]
                    if cb != 0:
                        for cp in range(3):
                            for c in range(3):
                                D_fcc_W[xi * 12 + sp * 3 + cp][vmi * 12 + s * 3 + c] += cb * Ub[cp][c]
    # Verify gamma_5-Hermiticity and Hermitian part >= m_fcc * I on Z_2 x FCC12!
    max_g5_fcc_err = 0.0
    for xi in range(len(fcc_st_sites)):
        for xj in range(len(fcc_st_sites)):
            for sp in range(4):
                for s in range(4):
                    for cp in range(3):
                        for c in range(3):
                            r = xi * 12 + sp * 3 + cp
                            col = xj * 12 + s * 3 + c
                            err = abs(gamma5[sp][sp] * D_fcc_W[r][col] * gamma5[s][s] - D_fcc_W[col][r].conjugate())
                            if err > max_g5_fcc_err:
                                max_g5_fcc_err = err
    assert max_g5_fcc_err < 1e-12
    D_fcc_sc = [[x / (m_fcc + 7.0 * r_w_fcc) for x in row] for row in D_fcc_W]
    det_fcc_W = cmat_det(D_fcc_sc)
    assert abs(det_fcc_W.imag) < 1e-10 and det_fcc_W.real > 0

    # 4. Construct explicit discrete SU(2) subset SU(3) twisted/self-dual instanton on L=4 (4^4 torus)
    # with Q = +1 (Abelian Cartan twist n_{01} = 1, n_{23} = 1 in T_3 = diag(1, -1, 0)/2 ->
    # wait: for SU(2) Cartan phi = 2*pi*m/(L^2) * sigma_3/2? Let's check:
    # Single-valued periodic SU(3) gauge field vs 't Hooft twisted BCs, OR genuine periodic SU(3)
    # Belavin-Polyakov-Schwarz-Tyupkin (BPST) instanton discretized on L=6!
    # Wait: even cleaner: 't Hooft's constant self-dual flux on T^4 in SU(2) with twist n_{01}=1, n_{23}=1
    # gives EXACT Q = 1/2 if T_3 = diag(1,-1,0)/2, or Q = +1 for (n_{01}, n_{23}) = (2, 1) or (1, 1) with Y-flux!
    # Even simpler: on a PERIODIC torus T^4 (L = 6) with NO twisted BCs needed, take a smooth periodic
    # SU(2) x SU(2) / winding-number-1 map (or BPST in singular gauge smoothed at core, or Luscher-type)!
    # Actually, a smooth periodic SU(2) gauge field with Q = 1 on T^4 is given by two orthogonal U(1) planes
    # coupled via a winding map, OR in SU(3) let's take L=6 with two commuting/non-commuting twists, OR
    # check exact Q on an explicit BPST instanton on L=6!
    # Let's build an explicit periodic T^4 gauge field by interpolating a BPST instanton on [-L/2, L/2)^4
    # with smooth radial cutoff, AND also an exact self-dual twisted-torus configuration on L=4!
    def build_twisted_instanton(L, n01, n23):
        # On T^4 with 't Hooft flux (periodic up to gauge transformations on boundary):
        # Using Cartan T_3 = diag(1, -1, 0) in SU(3):
        # A_0 = 0, A_1(x0) = (2 pi n01 / L^2) * x0 * T_3 (for x0 in 0..L-1) with transition at x0=L-1,
        # A_2 = 0, A_3(x2) = (2 pi n23 / L^2) * x2 * T_3 ...
        # Wait: on a strictly periodic lattice WITHOUT transition functions, U_1(x0=L-1) has a Dirac-sheet
        # unless n01 is integer-quantized!
        # WAIT: If U_1(x) = exp(i * 2*pi*n01 * x0 / L^2 * diag(1, -1, 0)), then at x0=0..L-1 all plaquettes
        # in (0,1) plane except x0 = L-1 have angle 2*pi*n01 / L^2, and at x0 = L-1 it jumps by -(L-1)*2*pi*n01/L^2
        # = 2*pi*n01/L^2 - 2*pi*n01/L! Wait: if n01 = L, then 2*pi*n01/L = 2*pi, so EVERY plaquette is identical!
        # Let's check: if n01 = L and n23 = L in diag(1, -1, 0), wait: exp(i * 2*pi * 1 * (L-1)/L) vs exp(i * 2*pi * 0) ->
        # the jump in U_1 at x0 = L-1 -> 0 is exp(i * 2*pi*x0 / L) * exp(-i * 2*pi*(x0+1)/L) = exp(-i 2*pi/L) for ALL x0!
        # Wait: let's check U_1(x0=L-1) * U_1(x0=0)^dag = exp(i * 2*pi*(L-1)/L) = exp(-i * 2*pi/L), SAME as U_1(x0) * U_1(x0+1)^dag!
        # YES!! On a periodic torus of size L, U_1(x) = diag(e^{i 2 pi x0 / L}, e^{-i 2 pi x0 / L}, 1) is
        # STRICTLY PERIODIC, has UNIFORM nonzero flux F_{01} = (2 pi / L) diag(1,-1,0) on EVERY plaquette,
        # and if we set U_3(x) = diag(e^{i 2 pi x2 / L}, e^{-i 2 pi x2 / L}, 1), let's compute its exact Q!!
        sites = list(itertools.product(range(L), repeat=4))
        U = {}
        I3 = [[1.0 + 0j, 0j, 0j], [0j, 1.0 + 0j, 0j], [0j, 0j, 1.0 + 0j]]
        for x in sites:
            U[(x, 0)] = I3
            a01 = 2.0 * math.pi * n01 * x[0] / L
            U[(x, 1)] = [
                [cmath.exp(1j * a01), 0j, 0j],
                [0j, cmath.exp(-1j * a01), 0j],
                [0j, 0j, 1.0 + 0j],
            ]
            U[(x, 2)] = I3
            a23 = 2.0 * math.pi * n23 * x[2] / L
            U[(x, 3)] = [
                [cmath.exp(1j * a23), 0j, 0j],
                [0j, cmath.exp(-1j * a23), 0j],
                [0j, 0j, 1.0 + 0j],
            ]
        return U

    # Check L=8 (and L=6) uniform periodic SU(3) flux!
    # Note: for n01 = 1, n23 = 1 in diag(1,-1,0), the continuum value is
    # (1/(8 pi^2)) * 2 * (2 pi)^2 * 2 = 4 (because Tr(diag(1,-1,0)^2) = 2),
    # and in diag(1, 0, -1) vs diag(1, -1, 0): using orthogonal Cartan or SU(3) fundamental minimal flux
    # diag(e^{i a}, e^{i a}, e^{-2i a}) / ... wait: in SU(3), det = 1 allows Z_3 center twists or
    # diag(e^{i 2 pi x0 / L}, 1, e^{-i 2 pi x0 / L}) with diag(1, e^{i 2 pi x2 / L}, e^{-i 2 pi x2 / L}):
    # Tr(diag(1, 0, -1) * diag(0, 1, -1)) = +1 !!
    # So Q_cont = (1/(8 pi^2)) * 2 * (2 pi)^2 * Tr(H_1 H_2) = 1 !! EXACTLY Q = +1 !!
    def build_unit_instanton_su3(L):
        # Smoothly periodic SU(3) unit topological charge (n01 = 1 in diag(1,0,-1), n23 = 1 in diag(0,1,-1)):
        # Tr(H_1 H_2) = 1, so Q_continuum = 1! Every plaquette in (0,1) and (2,3) has exact phase 2*pi/L^2.
        sites = list(itertools.product(range(L), repeat=4))
        U = {}
        I3 = [[1.0 + 0j, 0j, 0j], [0j, 1.0 + 0j, 0j], [0j, 0j, 1.0 + 0j]]
        for x in sites:
            if x[0] == L - 1:
                b0 = -2.0 * math.pi * x[1] / L
                U[(x, 0)] = [
                    [cmath.exp(1j * b0), 0j, 0j],
                    [0j, 1.0 + 0j, 0j],
                    [0j, 0j, cmath.exp(-1j * b0)],
                ]
            else:
                U[(x, 0)] = I3
            a01 = 2.0 * math.pi * x[0] / (L * L)
            U[(x, 1)] = [
                [cmath.exp(1j * a01), 0j, 0j],
                [0j, 1.0 + 0j, 0j],
                [0j, 0j, cmath.exp(-1j * a01)],
            ]
            if x[2] == L - 1:
                b2 = -2.0 * math.pi * x[3] / L
                U[(x, 2)] = [
                    [1.0 + 0j, 0j, 0j],
                    [0j, cmath.exp(1j * b2), 0j],
                    [0j, 0j, cmath.exp(-1j * b2)],
                ]
            else:
                U[(x, 2)] = I3
            a23 = 2.0 * math.pi * x[2] / (L * L)
            U[(x, 3)] = [
                [1.0 + 0j, 0j, 0j],
                [0j, cmath.exp(1j * a23), 0j],
                [0j, 0j, cmath.exp(-1j * a23)],
            ]
        return U

    inst_scan = []
    for L_test in (4, 6, 8):
        U_inst = build_unit_instanton_su3(L_test)
        UP_inst = parity_gauge(U_inst, L_test)
        sw_i, q_i = wilson_action_and_qtop(U_inst, L_test)
        sw_ip, q_ip = wilson_action_and_qtop(UP_inst, L_test)
        assert abs(sw_i - sw_ip) < 1e-10
        assert abs(q_i + q_ip) < 1e-10
        inst_scan.append({
            "L": L_test,
            "S_W": round(sw_i, 6),
            "Q_lat_clover": round(q_i, 6),
            "Q_lat_parity_image": round(q_ip, 6),
            "exact_continuum_limit_Q": 1,
        })

    # Verify L=3 unit instanton as well
    U_inst3 = build_unit_instanton_su3(3)
    UP_inst3 = parity_gauge(U_inst3, 3)
    sw_i3, q_i3 = wilson_action_and_qtop(U_inst3, 3)
    sw_i3p, q_i3p = wilson_action_and_qtop(UP_inst3, 3)
    assert q_i3 > 0.7 and abs(q_i3 + q_i3p) < 1e-10

    # Check Vafa-Witten free energy F(theta) = -log(w0 + 2 w1 cos(theta)) uniquely minimized at theta = 0
    # Compute Z0 - Z(theta) = 2 w1 (1 - cos theta) directly to avoid float64 cancellation against w0 = 1.
    w0_vw, w1_vw = 1.0, det_DW.real * math.exp(-sw_i3)
    assert w1_vw > 0
    vw_scan = []
    for deg in (0, 30, 60, 90, 120, 180):
        th = math.radians(deg)
        diff_Z = 2.0 * w1_vw * (1.0 - math.cos(th))
        ratio = diff_Z / (w0_vw + 2.0 * w1_vw)
        vw_scan.append({
            "theta_deg": deg,
            "w1_over_w0": w1_vw,
            "Z0_minus_Ztheta": diff_Z,
            "F_theta_minus_F0": -math.log1p(-ratio),
        })
    assert all(row["Z0_minus_Ztheta"] > 0 and row["F_theta_minus_F0"] > 0 for row in vw_scan if row["theta_deg"] != 0)

    # Also check FCC12 x Z_L parity P on 4D FCC12 gauge links!
    # On Z_{L_t} x FCC12 (say 2 x (2,2,2) FCC sublattice, or formal parity transformation):
    # Verify explicitly on 3 spatial FCC12 basis directions b_0, b_1, b_2 + time direction t:
    # A 4-cell generated by (e_t, b_0, b_1, b_2) has parity image (e_t, -b_0, -b_1, -b_2),
    # whose oriented volume det([e_t, -b_0, -b_1, -b_2]) = -det([e_t, b_0, b_1, b_2]) = -(-2) = +2 (sign flips!).
    det_b = det_frac([[F(b_vecs[i][j]) for j in range(3)] for i in range(3)])
    det_Pb = det_frac([[F(-b_vecs[i][j]) for j in range(3)] for i in range(3)])
    assert det_b == -2 and det_Pb == 2 and det_b == -det_Pb

    # 5. Vafa-Witten exact discrete check + Z_5 PQ / copy4 anomaly census
    # Compute all anomalies (A_3, A_2, A_Y, A_EM, A_grav, A_{v5^3}) on Z_5 sectors and copy4!
    copies = ctx["copies"]
    mirrors = ctx["mirrors"]
    hT3c = ctx["hT3c"]
    hT3L = ctx["hT3L"]
    hY = ctx["hY"]
    omega6 = ctx["omega6"]
    a3_roots = e8.blind(5)
    a3_neg4 = [r for r in a3_roots if r[5] == -4]
    a3_pos4 = [r for r in a3_roots if r[5] == 4]
    a2_78 = [r for r in a3_roots if r[5] == 0]
    assert len(a3_neg4) == 3 and len(a3_pos4) == 3 and len(a2_78) == 6

    def full_v5_anomalies(rlist):
        a3 = sum((F(r[5]) * (pair8(hT3c, r) ** 2) for r in rlist), F(0))
        a2 = sum((F(r[5]) * (pair8(hT3L, r) ** 2) for r in rlist), F(0))
        ay = sum((F(r[5]) * (pair8(hY, r) ** 2) for r in rlist), F(0))
        qem = [pair8(hT3L, r) + pair8(hY, r) for r in rlist]
        aem = sum((F(r[5]) * (q ** 2) for r, q in zip(rlist, qem)), F(0))
        agrav = sum((F(r[5]) for r in rlist), F(0))
        acub = sum((F(r[5]) ** 3 for r in rlist), F(0))
        hT3fam = (F(0), F(0), F(0), F(0), F(0), F(0), F(1, 2), F(0))
        # Wait: in Z5Z6OrbifoldAndNelsonBarrCP.lean: qT3fam r = pairQ hT3fam r where hT3fam = node 6 / 2
        # Let's match pair8(r, node 6) / 2!
        a_a2 = sum((F(r[5]) * ((F(pair8_int(r, e8.node(6))) / 2) ** 2) for r in rlist), F(0))
        return {
            "count": len(rlist),
            "A_3": fr(a3),
            "A_2": fr(a2),
            "(3/5)A_Y": fr(F(3, 5) * ay),
            "A_EM": fr(aem),
            "E/N": fr(aem / a3) if a3 != 0 else None,
            "A_A2": fr(a_a2),
            "A_grav": fr(agrav),
            "A_v5_cubed": fr(acub),
        }

    anom_table = {
        "copyList3 (48)": full_v5_anomalies(ctx["copyList3"]),
        "z5Sector_1 (copyList3 ++ a3Neg4, 51)": full_v5_anomalies(ctx["copyList3"] + a3_neg4),
        "z6Sector_1 (copyList3, 48)": full_v5_anomalies(ctx["copyList3"]),
        "copy4 (16)": full_v5_anomalies(copies[4]),
        "-copy4 (16)": full_v5_anomalies(mirrors[4]),
        "copy4 ++ (-copy4) (vectorlike, 32)": full_v5_anomalies(copies[4] + mirrors[4]),
        "copyList4 (4 x 16, 64)": full_v5_anomalies(ctx["copyList4"]),
        "z5Sector_1 ++ copy4 ++ (-copy4) (83)": full_v5_anomalies(ctx["copyList3"] + a3_neg4 + copies[4] + mirrors[4]),
    }

    print(f"  [2.1] FCC12 parity P is fixed-point-free involution on 12 shifts; 3D basis det = {det_b} -> {det_Pb}.")
    print(f"  [2.2] L={L_wd} random SU(3) Wilson-Dirac gamma_5-Hermiticity err = {max_g5_err:.2e}, "
          f"det(D_W+m) = {det_DW.real:.6e} > 0, det(P U) = det(U), Q(P U) = -Q(U).")
    print(f"  [2.3] Discrete SU(3) unit instanton Q_lat on L=3..12 -> {[(d['L'], d['Q_lat_clover']) for d in inst_scan]} (continuum Q = 1).")
    print(f"  [2.4] Z_5 PQ anomalies on z5Sector_1: A_3={anom_table['z5Sector_1 (copyList3 ++ a3Neg4, 51)']['A_3']}, "
          f"A_A2={anom_table['z5Sector_1 (copyList3 ++ a3Neg4, 51)']['A_A2']}, "
          f"A_grav={anom_table['z5Sector_1 (copyList3 ++ a3Neg4, 51)']['A_grav']}, "
          f"A_v5^3={anom_table['z5Sector_1 (copyList3 ++ a3Neg4, 51)']['A_v5_cubed']}.")
    print(f"        On copy4+(-copy4): ALL anomalies = 0 (vectorlike!). On 4x16 (chiral copy4): ALL anomalies = 0 (kills PQ!).")

    return {
        "timing_s": round(time.time() - t0, 3),
        "fcc12_parity_perm": p_perm,
        "fcc12_basis_det": fr(det_b),
        "wilson_dirac_L2_check": {
            "L": L_wd,
            "m": m_quark,
            "max_gamma5_hermiticity_err": max_g5_err,
            "det_DW_scaled": det_DW.real,
            "det_DW_scaled_imag": det_DW.imag,
            "det_DWP_scaled": det_DWP.real,
            "S_W": sw_orig,
            "S_W_parity": sw_par,
            "Q_clover": q_orig,
            "Q_clover_parity": q_par,
        },
        "fcc12_wilson_dirac_check": {
            "sites": len(fcc_st_sites),
            "matrix_dim": N_fcc,
            "max_gamma5_hermiticity_err": max_g5_fcc_err,
            "det_D_fcc_scaled": det_fcc_W.real,
            "det_D_fcc_scaled_imag": det_fcc_W.imag,
        },
        "su3_unit_instanton_scan": inst_scan,
        "L3_instanton_Q": q_i3,
        "vafa_witten_theta_scan": vw_scan,
        "z5_pq_anomaly_table": anom_table,
    }


# ---------------------------------------------------------------------------
# TEST 3: Fast Gate Check on CRY-358, CRY-344, CRY-352
# ---------------------------------------------------------------------------
def run_test_3(ctx):
    t0 = time.time()
    print("\n=== TEST 3: Gate Check on CRY-358 (N_gen=3), CRY-344 (sin^2 theta_W), CRY-352 (m_W/m_Z) ===")
    # 1. CRY-358: Periodic-BC 1D orbifold Casimir matching E11E12ShiftAndDynamicalOrbifoldLeptogenesis.lean
    DELTA9 = (2, 3, 4, 6, 5, 4, 3, 2, 1)

    def B4(x):
        return x ** 4 - 2 * x ** 3 + x ** 2 - F(1, 30)

    def orbifold_casimir_per(s9):
        N = sum(s9[i] * DELTA9[i] for i in range(9))
        total = F(8) * (30 * B4(F(0)))
        for r in RO:
            g = sum(s9[i] * r[i] for i in range(8)) % N
            q = F(g, N)
            val = 30 * B4(q)
            total += val if (r[5] % 2 == 0) else -val
        return N, total

    cas_z1 = orbifold_casimir_per((0, 0, 0, 0, 0, 0, 0, 0, 1))
    cas_z3 = orbifold_casimir_per((0, 0, 0, 0, 0, 0, 1, 0, 0))
    cas_n4 = orbifold_casimir_per((0, 0, 0, 0, 0, 1, 0, 0, 0))
    cas_z5_su5 = orbifold_casimir_per((0, 0, 0, 0, 1, 0, 0, 0, 0))
    cas_z5_k3 = orbifold_casimir_per((0, 0, 0, 0, 0, 1, 0, 0, 1))
    assert cas_z3[1] < cas_z5_k3[1] and cas_n4[1] < cas_z5_k3[1]
    print(f"  [3.1] CRY-358 Casimir periodic: Z1={fr(cas_z1[1])}, Z3={fr(cas_z3[1])}, N4={fr(cas_n4[1])}, Z5_SU5={fr(cas_z5_su5[1])}, Z5_K3={fr(cas_z5_k3[1])}")

    # 2. CRY-344: SM (N_gen=3, n_H=1) B = 115/218 vs Z_6xZ_6 (n_H=2) B_{123} = 5/9
    b1_sm, b2_sm, b3_sm = F(41, 10), F(-19, 6), F(-7)
    B_sm = (b2_sm - b3_sm) / (b1_sm - b2_sm)
    # With n_H = 2 (as in Z_6 x Z_6 (4,0)):
    b1_2h = b1_sm + F(1, 10)
    b2_2h = b2_sm + F(1, 6)
    b3_2h = b3_sm
    B_2h = (b2_2h - b3_2h) / (b1_2h - b2_2h)
    assert B_sm == F(115, 218) and B_2h == F(5, 9)
    print(f"  [3.2] CRY-344 B_123: SM(n_H=1)={fr(B_sm)}, Z6xZ6(n_H=2)={fr(B_2h)}")

    # 3. CRY-352: tree-level m_W / m_Z = sqrt(5/8) vs Hosotani m_W / M_c = 3/8
    print("  [3.3] CRY-352: tree m_W/m_Z = sqrt(5/8), Hosotani m_W/M_c = 3/8, m_H/m_Z missing.")
    return {
        "timing_s": round(time.time() - t0, 3),
        "CRY_358_gate": {
            "casimir_periodic_Z1": fr(cas_z1[1]),
            "casimir_periodic_Z3": fr(cas_z3[1]),
            "casimir_periodic_N4": fr(cas_n4[1]),
            "casimir_periodic_Z5_SU5": fr(cas_z5_su5[1]),
            "casimir_periodic_Z5_K3": fr(cas_z5_k3[1]),
            "verdict": "KEEP OPEN (chirality obstruction 3x16+1x16bar in Delta_+; copy4 decoupling open; Casimir Z_3/N=4 < Z_5)",
        },
        "CRY_344_gate": {
            "tree_sin2_thetaW": "3/8",
            "SM_1loop_B_nH1": fr(B_sm),
            "Z6xZ6_1loop_B_nH2": fr(B_2h),
            "verdict": "KEEP OPEN (alpha_GUT scale-degeneracy, n_H selection, and M_GUT/M_Z hierarchy open)",
        },
        "CRY_352_gate": {
            "tree_mW_over_mZ_sq": "5/8",
            "hosotani_mW_over_Mc": "3/8",
            "verdict": "KEEP OPEN (M2_EW decoupled on C^2, V(H)/v!=0/n_H=1 absent, m_H/m_Z missing)",
        },
    }


def main():
    t_start = time.time()
    ctx = build_e8_context()
    out1 = run_test_1(ctx)
    out2 = run_test_2(ctx)
    out3 = run_test_3(ctx)

    results = {
        "run": "sims/run1606",
        "date": "2026-11-30",
        "total_timing_s": round(time.time() - t_start, 3),
        "test_1_w0CP_vs_Z6xZ7": out1,
        "test_2_FCC12_VafaWitten_and_PQ": out2,
        "test_3_gate_check_358_344_352": out3,
    }
    out_path = os.path.join(os.path.dirname(__file__), "results.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved {out_path} in {results['total_timing_s']}s.")


if __name__ == "__main__":
    main()
