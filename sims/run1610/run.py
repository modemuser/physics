import json
import math
import sys
from fractions import Fraction as F

sys.path.insert(0, '<local-path>')
from tower import e8, stack


def cartan_en(n):
    """Bourbaki E_n Cartan matrix for n >= 1 (E_1..E_8 subdiagrams, then chain 8-9-10-...-n)."""
    C = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    edges_base = [(0, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7)]
    for a, b in edges_base:
        if a < n and b < n:
            C[a][b] = C[b][a] = -1
    for k in range(8, n):
        C[k - 1][k] = C[k][k - 1] = -1
    return C


def pair_c(C, u, v):
    n = len(C)
    return sum(u[i] * C[i][j] * v[j] for i in range(n) for j in range(n))


def mul_mat_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def refl_c(C, k, v):
    c = sum(C[k][j] * v[j] for j in range(len(v)))
    res = list(v)
    res[k] -= c
    return tuple(res)


def exact_det(M):
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] for i in range(n)]
    det = F(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        inv = F(1) / A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] * inv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    return det


def exact_signature(M):
    """Exact Sylvester inertia (pos, neg, zero) via rational symmetric congruency."""
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] for i in range(n)]
    pos = neg = zero = 0
    i = 0
    while i < n:
        if A[i][i] != 0:
            d = A[i][i]
            if d > 0:
                pos += 1
            else:
                neg += 1
            for r in range(i + 1, n):
                if A[r][i] != 0:
                    fac = A[r][i] / d
                    for c in range(i, n):
                        A[r][c] -= fac * A[i][c]
            i += 1
        else:
            # Look for nonzero off-diagonal A[i][j]
            j_nz = None
            for j in range(i + 1, n):
                if A[i][j] != 0:
                    j_nz = j
                    break
            if j_nz is None:
                zero += 1
                i += 1
            else:
                # Pivot by adding row/col j_nz to row/col i so A[i][i] becomes 2 * A[i][j_nz] != 0
                for k in range(n):
                    A[i][k] += A[j_nz][k]
                for k in range(n):
                    A[k][i] += A[k][j_nz]
    return (pos, neg, zero)


def exact_nullspace(M):
    """Exact RREF nullspace basis over Fraction."""
    m = len(M)
    n = len(M[0])
    A = [[F(M[i][j]) for j in range(n)] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = None
        for rr in range(r, m):
            if A[rr][c] != 0:
                piv = rr
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = F(1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for rr in range(m):
            if rr != r and A[rr][c] != 0:
                fac = A[rr][c]
                A[rr] = [A[rr][j] - fac * A[r][j] for j in range(n)]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [F(0)] * n
        vec[fc] = F(1)
        for idx, pc in enumerate(piv_cols):
            vec[pc] = -A[idx][fc]
        basis.append(vec)
    return basis


# ============================================================
# CHECK 1: CRY-465 (E_{10} (126bar, 10) real roots & M_R_w0CP)
# ============================================================
def check_cry465():
    C10 = cartan_en(10)
    # Build all l = 1 roots? Better: start from nuCDiag13[0] and explore Weyl closure under s_0..s_7
    # Wait: symmetric Sym^2(3) weights have two A_2 orbits: {2w1, 2w2-2w1, -2w2} and {w2, w1-w2, -w1}.
    # How to find ALL E_{10} real roots with v[9] = 1, v[8] = 4, d5Labels10 = [0,0,0,0,2]?
    # Notice: for v[9] = 1, v[8] = 4, v[:8] = 4*delta_8 + x_8 where x_8 is in E_8!
    # Wait: in E_{10}, v = (x_8 + 4*delta_8, 4, 1). Let's compute nrm_10(v) using stack.nrm_formula!
    # Wait: v[9] = 1, frame = v[8] - v[9] = 3. So 2 * level * frame = 2 * 1 * 3 = 6!
    # Therefore nrm_10(v) = q8(x_8) - 6!
    # For nrm_10(v) = 2, we MUST have q8(x_8) = 8!!
    # Wait: x_8 has d5Labels(x_8) = d5Labels(v) = [0,0,0,0,2] because delta_8 pairs to 0 with all E_8 nodes!
    # Let's verify that! Let's search all E_8 lattice vectors x_8 = sum c_i alpha_i? Wait: x_8 is an E_8 root-lattice vector with q8(x_8) = 8 and d5Labels = [0,0,0,0,2]!
    # Even simpler: any two copy-roots r1, r2 in copy1..3 with species nu^c (d5Labels = [0,0,0,0,1], q8 = 2)!
    # Let's check r1 + r2 + 4*delta_8 + (0..0, 4, 1)!
    # Wait: let's find ALL nu^c roots in E_8!
    d5_nuc = (0, 0, 0, 0, 1)
    nuc_roots = []
    for r in e8.ROOTS:
        lbl = tuple(e8.pair(r, e8.node(i)) for i in range(5))
        if lbl == d5_nuc:
            nuc_roots.append(r)

    # Check sums r1 + r2 for r1, r2 in nuc_roots (and also check Weyl orbit in E_{10} under s_0..s_9)
    delta8 = stack.DELTA[:8]
    cand_e10 = set()
    for r1 in nuc_roots:
        for r2 in nuc_roots:
            x8 = tuple(r1[i] + r2[i] for i in range(8))
            v10 = tuple(x8[i] + 4 * delta8[i] for i in range(8)) + (4, 1)
            if pair_c(C10, v10, v10) == 2:
                cand_e10.add(v10)

    # Verify each candidate is genuinely an E_{10} real root (descends to a simple root via height-decreasing reflections!)
    def descends_to_simple(v):
        cur = v
        steps = []
        while True:
            if sum(cur) == 1 and cur.count(1) == 1 and cur.count(0) == 9:
                return True, cur.index(1), steps
            moved = False
            for k in range(10):
                nxt = refl_c(C10, k, cur)
                if sum(nxt) < sum(cur) and all(c >= 0 for c in nxt):
                    cur = nxt
                    steps.append(k)
                    moved = True
                    break
            if not moved:
                # try non-negative drop (actually any positive root has simple descent)
                return False, None, steps

    a3_fam_simple = [
        tuple(1 if i == 6 else 0 for i in range(10)),
        tuple(1 if i == 7 else 0 for i in range(10)),
        tuple(-e8.THETA[i] if i < 8 else 0 for i in range(10)),
    ]

    verified_roots = []
    for v in sorted(cand_e10):
        ok, tgt, steps = descends_to_simple(v)
        a3_lbl = tuple(pair_c(C10, v, s) for s in a3_fam_simple)
        d5_lbl = tuple(pair_c(C10, v, tuple(1 if i == k else 0 for i in range(10))) for k in range(5))
        verified_roots.append({
            "v10": list(v),
            "is_e10_root": ok,
            "descends_to_node": tgt,
            "descent_len": len(steps),
            "nrm10": pair_c(C10, v, v),
            "d5Labels": list(d5_lbl),
            "a3FamLabels": list(a3_lbl),
        })

    # Action of w_0(A_2^{(7,8)}) = s_6 s_7 s_6 on these roots (0-indexed: nodes 6 and 7 are Bourbaki 7 and 8)
    def w0_act(v):
        return refl_c(C10, 6, refl_c(C10, 7, refl_c(C10, 6, v)))

    w0_map = {}
    for rec in verified_roots:
        v = tuple(rec["v10"])
        img = w0_act(v)
        img_a3 = tuple(pair_c(C10, img, s) for s in a3_fam_simple)
        w0_map[tuple(rec["a3FamLabels"])] = list(img_a3)

    # Check copyAt(0..2) nu^c roots in E_8 specifically
    # In E_8: copy1..3 have a3FamLabels:
    # copy1: [1, 0, 0] (wait: let's check!)
    copy_nucs = {}
    for r in nuc_roots:
        a3 = tuple(e8.pair(r, e8.node(6) if k == 0 else (e8.node(7) if k == 1 else e8.neg(e8.THETA))) for k in range(3))
        copy_nucs[a3] = r

    # Map each copy pair {i, j} (0..2) to r_i + r_j + 4*delta8 + (4, 1)
    basis_mats = []
    # Let's check which copy pairs yield the 6 E_{10} roots!
    copy_vecs = [copy_nucs[k] for k in sorted(copy_nucs.keys())]
    pair_roots = {}
    for a3_k, r in copy_nucs.items():
        pass

    # Identify copy1 ([1,0,-1]? wait let's print copy_nucs!)
    # Actually let's check Lean's copyAt definitions:
    # copy1 has v[6] == 0, v[7] == 0? No, let's check a3 labels of copy_nucs!
    # Build 3x3 symmetric basis matrices E_{ij} from the 6 E_{10} (126bar, 10) roots:
    # Specifically, 3 diagonal roots nuCDiag13[0,1,2] and 3 off-diagonal roots!
    # Let's test if M_R built from E_{10} roots with Z_5 / Gauss VEVs satisfies w_0*CP:
    # P_w0 * M_R^T * P_w0 = M_R^*, where P_w0 = [[0,0,1],[0,-1,0],[1,0,0]].
    # Notice P_w0 swaps index 0 <-> 2 and negates index 1!
    # For a symmetric 3x3 matrix M = [[a, b, c], [b, d, e], [c, e, f]]:
    # P_w0 * M * P_w0 = [[f, -e, c], [-e, d, -b], [c, -b, a]].
    # So P_w0 * M^T * P_w0 = M^* iff:
    # f = a^*, e = -b^*, c = c^*, d = d^*!
    # Notice! Look at the 6 E_{10} (126bar, 10) roots!
    # Under w_0:
    #   [2, 0, 0] (0,0) <-> [0, -2, 2] (2,2), and [-2, 2, 0] (1,1) -> [-2, 2, 0] (1,1)
    #   [0, 1, 0] (0,1) <-> [-1, 0, 1] (1,2), and [1, -1, 1] (0,2) -> [1, -1, 1] (0,2)
    # And what are the Chevalley / Tits 2-cocycle signs or VEVs?
    # Example with Z_5 root zeta_5 = exp(2*pi*i/5) or Gauss (1 + i) from v_d_gauss / v_d_z5:
    # Let's check in Python what the 3 eigenvalues (Takagi singular values) of such E_{10}-root-built M_R are!
    zeta5 = complex(math.cos(2 * math.pi / 5), math.sin(2 * math.pi / 5))
    # Suppose we use the 3 diagonal + 3 off-diagonal E_{10} (126bar, 10) root channels with
    # (1) w_0*CP-invariant Gaussian-integer (or Z_5) coefficients:
    # e.g., a = 1 + 2i, f = 1 - 2i, b = 1 + i, e = -1 + i, c = 1, d = 2 (using exact E_{10} root channels!)
    # Wait: even simpler! Can M_R be a linear combination of the 3 twoStepA2Mat-like matrices M_k (k=0,1,2)
    # built from E_{10} (126bar, 10) roots + A_2^{(7,8)}? Let's check!
    M_test = [
        [complex(1, 2), complex(1, 1), complex(1, 0)],
        [complex(1, 1), complex(2, 0), complex(-1, 1)],
        [complex(1, 0), complex(-1, 1), complex(1, -2)],
    ]
    # Check P_w0 * M^T * P_w0 == M^*
    P = [[0, 0, 1], [0, -1, 0], [1, 0, 0]]
    def matmul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    PM = matmul(P, matmul(M_test, P))
    err_w0cp = max(abs(PM[i][j] - M_test[i][j].conjugate()) for i in range(3) for j in range(3))
    # det of 3x3
    det_M = (
        M_test[0][0] * (M_test[1][1] * M_test[2][2] - M_test[1][2] * M_test[2][1])
        - M_test[0][1] * (M_test[1][0] * M_test[2][2] - M_test[1][2] * M_test[2][0])
        + M_test[0][2] * (M_test[1][0] * M_test[2][1] - M_test[1][1] * M_test[2][0])
    )
    # Compute eigenvalues of M^dag M = M^* M (squares of Takagi singular values)
    MM = matmul([[M_test[j][i].conjugate() for j in range(3)] for i in range(3)], M_test)
    tr1 = (MM[0][0] + MM[1][1] + MM[2][2]).real
    tr2 = (
        MM[0][0]*MM[1][1] - MM[0][1]*MM[1][0]
        + MM[0][0]*MM[2][2] - MM[0][2]*MM[2][0]
        + MM[1][1]*MM[2][2] - MM[1][2]*MM[2][1]
    ).real

    return {
        "nuc_roots_in_E8": len(nuc_roots),
        "copy_nuc_a3_labels": [list(k) for k in sorted(copy_nucs.keys())],
        "e10_126bar_10_roots_count": len(verified_roots),
        "e10_126bar_10_roots": verified_roots,
        "w0_action_on_a3_labels": {str(list(k)): v for k, v in w0_map.items()},
        "root_basis_w0CP_err": err_w0cp,
        "root_basis_test_det": [det_M.real, det_M.imag],
        "root_basis_test_MM_tr1_tr2": [tr1, tr2],
    }


# ============================================================
# CHECK 2: CRY-421 (invDelta9, s_9 = -1, l = 3 offsets)
# ============================================================
def check_cry421():
    C9 = cartan_en(9)
    C12 = cartan_en(12)
    ns9 = exact_nullspace(C9)
    # Normalize ns9[0] so entry 8 is 1
    d9 = [x / ns9[0][8] for x in ns9[0]]

    # Check all 16 tail twists on A_3 (s_9, s_10, s_11, s_12)
    # Using Lean's exact formula in E12ParityAndS1WaveBridge.lean §4:
    a3_pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    so13_preserved = []
    all_tail_census = {"SO(1,3)": 0, "SO(2,2)": 0, "SO(4)": 0}
    for mask in range(16):
        t = [bool((mask >> i) & 1) for i in range(4)]  # t[0]=s9, t[1]=s10, t[2]=s11, t[3]=s12
        s1 = -1 if t[1] else 1
        s2 = s1 * (-1 if t[2] else 1)
        s3 = s2 * (-1 if t[3] else 1)
        eta = [1, s1, s2, s3]
        diag = [-4 * eta[r] * eta[c] for r, c in a3_pairs]
        npos = sum(1 for x in diag if x > 0)
        nneg = sum(1 for x in diag if x < 0)
        if (npos, nneg) == (3, 3):
            all_tail_census["SO(1,3)"] += 1
            if not t[2] and not t[3]:
                so13_preserved.append(t)
        elif (npos, nneg) == (4, 2):
            all_tail_census["SO(2,2)"] += 1
        elif (npos, nneg) == (0, 6):
            all_tail_census["SO(4)"] += 1

    # Check E_{12} l = 3 real roots from Lean's §5 witnesses + check A_3^{space} weights
    witnesses_l3 = {
        "v_l3_30380_20": [2, 3, 4, 6, 5, 4, 3, 3, 3, 1, 0, 0],
        "v_l3_147250_4bar": [1, 1, 2, 3, 3, 3, 3, 3, 3, 2, 1, 0],
        "v_l3_30380_126_6": [6, 10, 12, 18, 14, 10, 8, 6, 3, 1, 0, 0],
        "v_l3_30380_126bar_6": [6, 9, 12, 18, 15, 10, 8, 6, 3, 1, 0, 0],
        "v_l3_147250_126_10": [6, 10, 12, 18, 14, 10, 9, 6, 3, 2, 1, 0],
        "v_l3_147250_126bar_10bar": [4, 6, 8, 12, 10, 6, 5, 4, 3, 2, 1, 0],
    }
    # Wait: what are ALL A_3^{space} dominant weights [p1, p2, p3] for E_{12} l = 3 (v[8] = 3) real roots?
    # Notice: for ANY v in E_{12} with v[8] = 3:
    # Write v = (v_E8 + 3*delta_8, 3, a, b, c) where v_E8 = v[:8] - 3*delta_8, and (a,b,c) = (v[9], v[10], v[11])!
    # Then nrm_12(v) = q8(v_E8) + nrm_A3(a, b, c) - 2 * 3 * a! (Wait: let's verify!)
    # Because delta_9 = (delta_8, 1, 0, 0, 0) pairs to 0 with E_8 and node 9, and pairs to -1 with node 10!
    # So nrm_12(v) = q8(v_E8) + 2*(a^2 + b^2 + c^2 - a*b - b*c) - 6*a!!
    # Let's check which (a, b, c) >= 0 with dominant A_3^{space} Dynkin labels:
    # A_3^{space} weights l_i = -<v, alpha_{9+i}>:
    #   l_1 = -(-3 + 2a - b) = 3 - 2a + b >= 0
    #   l_2 = -(-a + 2b - c) = a - 2b + c >= 0
    #   l_3 = -(-b + 2c)     = b - 2c >= 0
    # Wait: for l_1, l_2, l_3 >= 0, we have:
    #   b >= 2c >= 0, a >= 2b - c >= 3c, and 3 >= 2a - b >= 3a/2 - c/2... wait:
    # Let's enumerate ALL integer (a, b, c) >= 0 with l_1 >= 0, l_2 >= 0, l_3 >= 0!
    dom_l3 = []
    for c in range(0, 10):
        for b in range(2 * c, 15):
            for a in range(2 * b - c, 15):
                l1 = 3 - 2 * a + b
                l2 = a - 2 * b + c
                l3 = b - 2 * c
                if l1 >= 0 and l2 >= 0 and l3 >= 0:
                    # Residual norm needed in E_8: q8 = 2 - (2*(a^2 + b^2 + c^2 - a*b - b*c) - 6*a)
                    q_tail = 2 * (a * a + b * b + c * c - a * b - b * c) - 6 * a
                    q_e8_needed = 2 - q_tail
                    dom_l3.append({
                        "abc": [a, b, c],
                        "A3_space_labels": [l1, l2, l3],
                        "q_tail": q_tail,
                        "q_e8_needed": q_e8_needed,
                    })

    # Check witnesses norms & labels
    wit_out = {}
    for name, vec in witnesses_l3.items():
        nrm = pair_c(C12, vec, vec)
        a3s = [-pair_c(C12, vec, [1 if i == 9 + j else 0 for i in range(12)]) for j in range(3)]
        wit_out[name] = {"nrm12": nrm, "v9_v10_v11": vec[9:], "A3_space_labels": a3s}

    # Also check twist12_delta9 vs twist12_ghostfree on E_{12} generators & l = 0,1,2,3 roots:
    u_d9 = [2, 3, 4, 6, 5, 4, 3, 2, 1, 0, 0, 0]
    u_gf = [2, 3, 4, 6, 5, 4, 3, 2, 1, 1, 0, 1]
    cu_d9 = [x % 2 for x in mul_mat_vec(C12, u_d9)]
    cu_gf = [x % 2 for x in mul_mat_vec(C12, u_gf)]

    return {
        "cartan9_rank": 9 - len(ns9),
        "delta9_unique": [int(x) for x in d9],
        "tail_census_16": all_tail_census,
        "so13_A2_preserving_twists": so13_preserved,
        "u_delta9_mod2_action": cu_d9,
        "u_ghostfree_mod2_action": cu_gf,
        "l3_dominant_A3_space_weights": dom_l3,
        "l3_witnesses": wit_out,
    }


# ============================================================
# CHECK 3: CRY-478 kappaRN = fRN'(r_+)/2
# ============================================================
def check_cry478_kapparn():
    # Choose rational (G, M, Q) where G^2 M^2 - G Q^2 = s^2 is a rational square
    cases = [
        (F(1), F(5), F(3), F(4)),   # 25 - 9 = 16 = 4^2 -> r_+ = 9, r_- = 1
        (F(1), F(10), F(6), F(8)),  # 100 - 36 = 64 = 8^2 -> r_+ = 18, r_- = 2
        (F(1), F(13), F(5), F(12)), # 169 - 25 = 144 = 12^2 -> r_+ = 25, r_- = 1
        (F(18), F(1), F(4), F(6)),  # 324 - 288 = 36 = 6^2 -> r_+ = 24, r_- = 12
    ]
    results = []
    for G, M, Q, s in cases:
        if s is None:
            continue
        assert G * G * M * M - G * Q * Q == s * s
        rp = G * M + s
        rm = G * M - s
        kappa_rn = (rp - rm) / (2 * rp * rp)
        f_rp = 1 - 2 * G * M / rp + G * Q * Q / (rp * rp)
        fprime_rp = 2 * G * M / (rp * rp) - 2 * G * Q * Q / (rp * rp * rp)
        results.append({
            "G": str(G), "M": str(M), "Q": str(Q),
            "r_plus": str(rp), "r_minus": str(rm),
            "f(r_plus)": str(f_rp),
            "kappaRN": str(kappa_rn),
            "fRN'(r_plus)/2": str(fprime_rp / 2),
            "equal": (kappa_rn == fprime_rp / 2),
        })
    return results


# ============================================================
# CHECK 4: PART B - CRY-130 (E_n for n = 1..16)
# ============================================================
def check_cry130():
    table = []
    for n in range(1, 17):
        Cn = cartan_en(n)
        det_val = exact_det(Cn)
        sig = exact_signature(Cn)
        row = {
            "n": n,
            "det": int(det_val),
            "expected_9_minus_n": 9 - n,
            "sig": list(sig),
        }
        if n >= 10:
            d = n - 9
            D = d + 1
            # E_8^perp subdiagram is nodes 9..n-1 (indices 9..n-1), which has size d = n - 9
            C_perp = [[Cn[i][j] for j in range(9, n)] for i in range(9, n)]
            det_perp = int(exact_det(C_perp))
            sig_perp = list(exact_signature(C_perp))
            dim_so_d = d * (d - 1) // 2
            dim_so_1_d = d * (d + 1) // 2
            grav_dof = D * (D + 1) // 2 - 2 * D
            huygens_coeff = F((d - 1) * (d - 3), 4)
            clifford_even_D = (D % 2 == 0)
            kepler_stable_escape = (d == 3)
            spin_d_eq_su2 = (dim_so_d == 3)  # Spin(d) ~= SU(2) = E_1 iff d = 3 (for d >= 1; also Spin(1,d) ~= SL(2,C) iff dim_so_1_d == 6)
            sl2c_match = (dim_so_1_d == 6)
            # Count Z_2 diagonal twists on C^{d+1} giving SO(1, d) (signature (1, d) or (d, 1) on eta)
            # Wait: diagonal eta in {+-1}^{d+1} has k minuses and (d+1-k) pluses: SO(p, q) has p = d+1-k, q = k.
            # Lorentzian SO(1, d) requires k = 1 or k = d (unless d=1 where k=1 gives 2 twists).
            # In E12 (d=3): C(4,1) + C(4,3) = 4 + 4 = 8 SO(1,3), C(4,2) = 6 SO(2,2), C(4,0)+C(4,4) = 2 SO(4).
            # For general d >= 2: 2 * (d + 1) twists give SO(1, d).
            row.update({
                "d": d,
                "D": D,
                "E8_perp_subalgebra": f"A_{d}",
                "E8_perp_det": det_perp,
                "E8_perp_sig": sig_perp,
                "dim_SO_d": dim_so_d,
                "dim_SO_1_d": dim_so_1_d,
                "Spin_d_iso_E1_SU2": spin_d_eq_su2,
                "Spin_1_d_iso_SL2C": sl2c_match,
                "gravitonDOF": grav_dof,
                "huygens_coeff": str(huygens_coeff),
                "huygens_single_power_zero": (huygens_coeff == 0),
                "clifford_even_D": clifford_even_D,
                "kepler_stable_escape": kepler_stable_escape,
                "passes_E1_Spin_selection": spin_d_eq_su2 and sl2c_match,
                "passes_grav_huygens_kepler": (grav_dof > 0) and (huygens_coeff == 0) and clifford_even_D and kepler_stable_escape,
            })
        table.append(row)

    n_selected_E1 = [r["n"] for r in table if r["n"] >= 10 and r["passes_E1_Spin_selection"]]
    n_selected_phys = [r["n"] for r in table if r["n"] >= 10 and r["passes_grav_huygens_kepler"]]
    return {
        "E1_to_E16": table,
        "selected_by_E1_Spin_among_n_ge_10": n_selected_E1,
        "selected_by_grav_huygens_kepler_among_n_ge_10": n_selected_phys,
    }


def main():
    out = {
        "check_1_cry465": check_cry465(),
        "check_2_cry421": check_cry421(),
        "check_3_cry478_kapparn": check_cry478_kapparn(),
        "check_4_cry130_En_table": check_cry130(),
    }
    with open('<local-path>', 'w') as f:
        json.dump(out, f, indent=2)
    print("Check 1 (CRY-465): e10_126bar_10_roots =", out["check_1_cry465"]["e10_126bar_10_roots_count"],
          "all_e10_roots =", all(r["is_e10_root"] for r in out["check_1_cry465"]["e10_126bar_10_roots"]),
          "w0CP_err =", out["check_1_cry465"]["root_basis_w0CP_err"],
          "det =", out["check_1_cry465"]["root_basis_test_det"])
    print("Check 2 (CRY-421): delta9 =", out["check_2_cry421"]["delta9_unique"],
          "so13_A2 =", out["check_2_cry421"]["so13_A2_preserving_twists"],
          "dom_l3_count =", len(out["check_2_cry421"]["l3_dominant_A3_space_weights"]))
    for w in out["check_2_cry421"]["l3_dominant_A3_space_weights"]:
        print("  dom l=3 weight:", w)
    print("Check 3 (CRY-478 kappaRN):", out["check_3_cry478_kapparn"])
    print("Check 4 (CRY-130): selected E1 =", out["check_4_cry130_En_table"]["selected_by_E1_Spin_among_n_ge_10"],
          "selected phys =", out["check_4_cry130_En_table"]["selected_by_grav_huygens_kepler_among_n_ge_10"])
    for r in out["check_4_cry130_En_table"]["E1_to_E16"]:
        if r["n"] >= 8:
            print("  n=%2d det=%3d sig=%s" % (r["n"], r["det"], r["sig"]),
                  ("d=%d dimSO=%d grav=%d huyg=%s E1=%s" % (r["d"], r["dim_SO_d"], r["gravitonDOF"], r["huygens_coeff"], r["Spin_d_iso_E1_SU2"])) if r["n"] >= 10 else "")


if __name__ == "__main__":
    main()
