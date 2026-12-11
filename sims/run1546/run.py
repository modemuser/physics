"""Run 1546 (Wave 14A):
1. Solve the CRY-332 (run 1543) D_{matter}(k)^2 4-fold degeneracy mystery:
   - Test weight functions f(k.r) (sin, cos, linear, sq, cube, exp, sin+0.3sin2x, random)
   - Expand B(k)^dagger B(k) and M(k) in the 64 3-qubit Paulis (D_{5,0}, D_{5,1}, A_3)
   - Analyze exact E_8 root-pair cancellations r_1 +- r_2 = r_3 +- r_4 and fixed-J tests
   - Expose the exact structural mechanism!
2. Topology of 3D A_3 chiral nodal lines (D_{A3}(k)) and Nielsen-Ninomiya check:
   - Exact zero loci of f_+(k) and f_-(k) in [0, 2*pi)^3 and primitive FCC BZ
   - Exact Berry phase / winding number of every nodal line
   - Perturbations (eps_0*I, M*P_F, storey-5 A1/B1/A2/B2, A_3 shift delta -> Weyl points + Chern/Jacobian sum,
     and P_F-breaking matter roots i*hatT(r_matter))

Clean crystal only: tower/ and sims/run1512, run1519, run1523, run1526, run1543.
Pure Python 3.9 stdlib only (no numpy/scipy).
"""
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, sixteen
from sims.run1512.run import (
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    q2_mat_from_int,
    q2_nullspace_dim,
    sp_mul,
    sp_to_mat,
)
from sims.run1519.run import (
    QC_I,
    QC_ONE,
    QC_ZERO,
    build_U1_to_U9,
    build_tensor_basis_D5_x_A3,
    qc_add,
    qc_is_zero,
    qc_mat_from_q2,
    qc_mul,
    qc_str,
    qc_sub,
)
from sims.run1523.run import qc_mat_mul
from sims.run1526.run import coset_to_int, pauli_expand_qc
from sims.run1543.run import cluster_eigs, jacobi_sym_eigs


def qc_to_complex(z):
    re = float(z[0]) + float(z[1]) * math.sqrt(2.0)
    im = float(z[2]) + float(z[3]) * math.sqrt(2.0)
    return complex(re, im)


def build_pauli_3q_table():
    """Exact 8x8 3-qubit Pauli matrices in Q(sqrt(2), i) and float/complex."""
    QC_NEG_ONE = (F(-1), F(0), F(0), F(0))
    QC_NEG_I = (F(0), F(0), F(-1), F(0))
    P1 = {
        "I": [[QC_ONE, QC_ZERO], [QC_ZERO, QC_ONE]],
        "X": [[QC_ZERO, QC_ONE], [QC_ONE, QC_ZERO]],
        "Y": [[QC_ZERO, QC_NEG_I], [QC_I, QC_ZERO]],
        "Z": [[QC_ONE, QC_ZERO], [QC_ZERO, QC_NEG_ONE]],
    }
    P3_qc = {}
    P3_c = {}
    for l1, l2, l3 in itertools.product("IXYZ", repeat=3):
        lbl = l1 + l2 + l3
        A, B, C = P1[l1], P1[l2], P1[l3]
        M = [[QC_ZERO] * 8 for _ in range(8)]
        Mc = [[0j] * 8 for _ in range(8)]
        for r1 in range(2):
            for c1 in range(2):
                for r2 in range(2):
                    for c2 in range(2):
                        for r3 in range(2):
                            for c3 in range(2):
                                v = qc_mul(A[r1][c1], qc_mul(B[r2][c2], C[r3][c3]))
                                rr = r1 * 4 + r2 * 2 + r3
                                cc = c1 * 4 + c2 * 2 + c3
                                M[rr][cc] = v
                                Mc[rr][cc] = qc_to_complex(v)
        P3_qc[lbl] = M
        P3_c[lbl] = Mc
    return P3_qc, P3_c


def pauli3_expand_complex(M8, P3_c):
    """Expand an 8x8 complex matrix in the 64 3-qubit Paulis: M8 = sum c_P P."""
    max_entry = max((abs(M8[i][j]) for i in range(8) for j in range(8)), default=0.0)
    thresh = 1e-11 * max(1.0, max_entry)
    coeffs = {}
    for lbl, P in P3_c.items():
        # Tr(P * M8) / 8 (since P is Hermitian P^dagger = P)
        tr = 0j
        for i in range(8):
            for j in range(8):
                tr += P[j][i] * M8[i][j]
        c = tr / 8.0
        if abs(c) > thresh:
            coeffs[lbl] = c
    return coeffs


def run_part1_kramers_mystery(ctx, P, PH, plus_idx, minus_idx, pauli_of_coset):
    rho_B_q_root = ctx["rho_B_q_root"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    c_PF = ctx["c_PF"]
    PF_int = sp_to_mat(rho_B_q_coset[c_PF])

    # Check plus_idx and minus_idx
    assert all(PF_int[i][i] == 1 for i in plus_idx)
    assert all(PF_int[i][i] == -1 for i in minus_idx)

    # 64 positive matter roots (r[5] odd)
    E8_pos_matter = [r for r in e8.ROOTS if e8.height(r) > 0 and r[5] % 2 != 0]
    assert len(E8_pos_matter) == 64

    # Check all 64 roots lie in distinct mod-2 cosets
    cosets_matter = [coset_to_int(tuple(x % 2 for x in r)) for r in E8_pos_matter]
    assert len(set(cosets_matter)) == 64

    # Extract real 8x8 blocks M_r (Basis B: plus_idx x minus_idx) and TB blocks B_r
    hatT_int = {r: sp_to_mat(rho_B_q_root[r]) for r in E8_pos_matter}
    M_real = {}
    for r in E8_pos_matter:
        T = hatT_int[r]
        assert mat_mul(T, PF_int) == mat_neg(mat_mul(PF_int, T))
        Mr = [[T[i][j] for j in minus_idx] for i in plus_idx]
        # Verify M_{-+} == -M_r^T and M_r^T M_r == I_8
        M_mp = [[T[i][j] for j in plus_idx] for i in minus_idx]
        assert M_mp == mat_neg(mat_T(Mr))
        assert mat_mul(mat_T(Mr), Mr) == mat_eye(8)
        M_real[r] = Mr

    # Exact 4q Pauli string for each matter root in Tensor Basis (P_F, D_{5,0}, D_{5,1}, A_3)
    def to_tb_int(M_int):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(q2_mat_from_int(M_int)), P))

    P3_qc, P3_c = build_pauli_3q_table()
    QC_NEG_I = qc_sub(QC_ZERO, QC_I)
    P1_MUL = {
        ("I", "I"): (QC_ONE, "I"), ("I", "X"): (QC_ONE, "X"), ("I", "Y"): (QC_ONE, "Y"), ("I", "Z"): (QC_ONE, "Z"),
        ("X", "I"): (QC_ONE, "X"), ("X", "X"): (QC_ONE, "I"), ("X", "Y"): (QC_I, "Z"), ("X", "Z"): (QC_NEG_I, "Y"),
        ("Y", "I"): (QC_ONE, "Y"), ("Y", "X"): (QC_NEG_I, "Z"), ("Y", "Y"): (QC_ONE, "I"), ("Y", "Z"): (QC_I, "X"),
        ("Z", "I"): (QC_ONE, "Z"), ("Z", "X"): (QC_I, "Y"), ("Z", "Y"): (QC_NEG_I, "X"), ("Z", "Z"): (QC_ONE, "I"),
    }

    def mul_3q_pauli(lbl1, lbl2):
        phase = QC_ONE
        out = []
        for a, b in zip(lbl1, lbl2):
            ph, p3 = P1_MUL[(a, b)]
            phase = qc_mul(phase, ph)
            out.append(p3)
        return "".join(out), phase

    B_tb_info = {}
    B_tb_c = {}
    pauli_4q_counts = Counter()
    for r in E8_pos_matter:
        T_tb = to_tb_int(hatT_int[r])
        p4 = pauli_expand_qc(T_tb, 4)
        assert len(p4) == 1
        lbl4, coef4 = next(iter(p4.items()))
        assert lbl4[0] in ("X", "Y")
        pauli_4q_counts[lbl4[0]] += 1
        # Top-right 8x8 block B_r = T_tb[:8, 8:]
        # If lbl4[0] == 'X', B_r = coef4 * P3; if lbl4[0] == 'Y', B_r = (-i * coef4) * P3
        b_coef = coef4 if lbl4[0] == "X" else qc_mul(QC_NEG_I, coef4)
        B_r_c = [[qc_to_complex(T_tb[i][8 + j]) for j in range(8)] for i in range(8)]
        # Verify against b_coef * P3
        b_coef_c = qc_to_complex(b_coef)
        P3_mat = P3_c[lbl4[1:]]
        max_err = max(abs(B_r_c[i][j] - b_coef_c * P3_mat[i][j]) for i in range(8) for j in range(8))
        assert max_err < 1e-12
        B_tb_info[r] = {
            "lbl4": lbl4,
            "p0": lbl4[0],
            "p3": lbl4[1:],
            "b_coef_qc": b_coef,
            "b_coef_c": b_coef_c,
        }
        B_tb_c[r] = B_r_c

    # 1. Test fixed J: does there exist nonzero real 8x8 J such that (J M_r)^T = -(J M_r) for all 64 r?
    # Equation: J M_r + M_r^T J^T = 0 (64 equations on 64 entries of J, using exact rationals)
    lin_rows = []
    for r in E8_pos_matter:
        Mr = M_real[r]
        for a in range(8):
            for b in range(a, 8):
                row = [0] * 64
                for t in range(8):
                    row[a * 8 + t] += Mr[t][b]
                    row[b * 8 + t] += Mr[t][a]
                if any(row):
                    lin_rows.append([(F(x), F(0)) for x in row])
    fixed_J_skew_dim = q2_nullspace_dim(lin_rows, 64)

    # Also test: does there exist nonzero real (U, V) such that U M_r + M_r^T V = 0 for all 64 r?
    lin_rows_uv = []
    for r in E8_pos_matter:
        Mr = M_real[r]
        for a in range(8):
            for b in range(8):
                row = [0] * 128
                for t in range(8):
                    row[a * 8 + t] += Mr[t][b]
                    row[64 + b * 8 + t] += Mr[t][a]
                if any(row):
                    lin_rows_uv.append([(F(x), F(0)) for x in row])
    fixed_UV_dim = q2_nullspace_dim(lin_rows_uv, 128)

    # 2. Test weight functions f(k.r) at two generic k vectors
    k1 = (0.37, 0.71, 1.13, 0.29, 0.83, 0.59, 0.41, 0.97)
    k2 = (0.61, 0.19, 0.43, 1.07, 0.53, 0.89, 0.23, 0.79)
    rng = random.Random(1546)
    rand_w = [rng.uniform(-1.5, 1.5) for _ in range(64)]

    def eval_weights(fn, k):
        return [fn(sum(k[j] * r[j] for j in range(8)), idx) for idx, r in enumerate(E8_pos_matter)]

    weight_tests = [
        ("sin", lambda x, idx: math.sin(x)),
        ("cos", lambda x, idx: math.cos(x)),
        ("linear", lambda x, idx: x),
        ("square", lambda x, idx: x * x),
        ("cube", lambda x, idx: x * x * x),
        ("exp", lambda x, idx: math.exp(0.25 * x)),
        ("sin_plus_03sin2", lambda x, idx: math.sin(x) + 0.3 * math.sin(2.0 * x)),
        ("random_64", lambda x, idx: rand_w[idx]),
    ]

    weight_results = {}
    for wname, wfn in weight_tests:
        for ktag, kvec in [("k1", k1), ("k2", k2)]:
            if wname == "random_64" and ktag == "k2":
                continue
            ws = eval_weights(wfn, kvec)
            # Build M = sum w_r M_r (real 8x8) and M^T M
            M8 = [[0.0] * 8 for _ in range(8)]
            B8 = [[0j] * 8 for _ in range(8)]
            for w, r in zip(ws, E8_pos_matter):
                Mr = M_real[r]
                Br = B_tb_c[r]
                for i in range(8):
                    for j in range(8):
                        M8[i][j] += w * Mr[i][j]
                        B8[i][j] += w * Br[i][j]
            MTM = [[sum(M8[t][i] * M8[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
            eigs = jacobi_sym_eigs(MTM)
            clust = cluster_eigs(eigs, tol=1e-6)
            # Build B^dagger B in TB and expand in 64 3q Paulis
            BDB = [[sum(B8[t][i].conjugate() * B8[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
            p3_exp = pauli3_expand_complex(BDB, P3_c)
            # Check M8 Pauli expansion? Wait: B8 itself in 3q Paulis
            b_p3_exp = pauli3_expand_complex(B8, P3_c)
            # Ensure imaginary parts of BDB Pauli coeffs are ~0 relative to scale
            max_im = max((abs(c.imag) for c in p3_exp.values()), default=0.0)
            max_re = max((abs(c.real) for c in p3_exp.values()), default=1.0)
            assert max_im < 1e-11 * max(1.0, max_re), f"{wname}: max_im={max_im}, max_re={max_re}"
            nonzero_paulis = sorted(p3_exp.keys())
            if ktag == "k1":
                weight_results[wname] = {
                    "eigs_clustered_k1": clust,
                    "mult_pattern_k1": [m for _, m in clust],
                    "BDB_nonzero_pauli_count_k1": len(nonzero_paulis),
                    "BDB_nonzero_paulis_k1": nonzero_paulis,
                    "BDB_pauli_coeffs_k1": {p: round(p3_exp[p].real, 8) for p in nonzero_paulis},
                    "B_nonzero_pauli_count_k1": len(b_p3_exp),
                }
            else:
                weight_results[wname]["eigs_clustered_k2"] = clust
                weight_results[wname]["mult_pattern_k2"] = [m for _, m in clust]
                weight_results[wname]["BDB_nonzero_pauli_count_k2"] = len(nonzero_paulis)

    # 3. EXACT SYMBOLIC EXPANSION of B(k)^dagger B(k) in the 64 3-qubit Paulis!
    # For each pair (r, s) with r != s (ordered r < s):
    # B_r^dagger B_s + B_s^dagger B_r = (b_r^* b_s + b_s^* b_r) * (P_r P_s) ?
    # Wait: let's compute exact matrix B_r^dagger B_s + B_s^dagger B_r in Q(sqrt(2), i)!
    # Since P_r and P_s are 3-qubit Paulis: P_r P_s = phase * P_3, and P_s P_r = +- P_r P_s!
    # So B_r^dagger B_s + B_s^dagger B_r = (b_r^* b_s * ph + b_s^* b_r * ph') * P_3 = real_coef * P_3!
    # Group all nonzero contributions by:
    #   (P_3, r - s) and (P_3, r + s)
    # Wait: sin(k.r) sin(k.s) = 1/2 [ cos(k.(r-s)) - cos(k.(r+s)) ]
    #       cos(k.r) cos(k.s) = 1/2 [ cos(k.(r-s)) + cos(k.(r+s)) ]
    by_pauli_diff = defaultdict(lambda: defaultdict(F))  # p3 -> (r-s) -> exact real coeff in sum_{r<s}
    by_pauli_sum = defaultdict(lambda: defaultdict(F))   # p3 -> (r+s) -> exact real coeff in sum_{r<s}
    pair_pauli_nonzeros = 0
    for idx1 in range(64):
        r = E8_pos_matter[idx1]
        inf1 = B_tb_info[r]
        c1_conj = (inf1["b_coef_qc"][0], inf1["b_coef_qc"][1], -inf1["b_coef_qc"][2], -inf1["b_coef_qc"][3])
        for idx2 in range(idx1 + 1, 64):
            s = E8_pos_matter[idx2]
            inf2 = B_tb_info[s]
            c2_conj = (inf2["b_coef_qc"][0], inf2["b_coef_qc"][1], -inf2["b_coef_qc"][2], -inf2["b_coef_qc"][3])

            p_rs, ph_rs = mul_3q_pauli(inf1["p3"], inf2["p3"])
            p_sr, ph_sr = mul_3q_pauli(inf2["p3"], inf1["p3"])
            assert p_rs == p_sr
            term1 = qc_mul(qc_mul(c1_conj, inf2["b_coef_qc"]), ph_rs)
            term2 = qc_mul(qc_mul(c2_conj, inf1["b_coef_qc"]), ph_sr)
            tot = qc_add(term1, term2)
            assert tot[1] == 0 and tot[2] == 0 and tot[3] == 0  # must be pure rational!
            coef = tot[0]
            if coef != 0:
                pair_pauli_nonzeros += 1
                diff_v = tuple(r[k] - s[k] for k in range(8))
                # cos(-k.d) == cos(k.d), normalize sign so first nonzero entry is > 0
                for x in diff_v:
                    if x != 0:
                        if x < 0:
                            diff_v = tuple(-y for y in diff_v)
                        break
                sum_v = tuple(r[k] + s[k] for k in range(8))
                by_pauli_diff[p_rs][diff_v] += coef
                by_pauli_sum[p_rs][sum_v] += coef

    # Now filter out exact cancellations (coeff == 0)!
    surviving_diff = {}
    surviving_sum = {}
    for p3 in sorted(set(by_pauli_diff.keys()) | set(by_pauli_sum.keys())):
        nz_d = {v: c for v, c in by_pauli_diff[p3].items() if c != 0}
        nz_s = {v: c for v, c in by_pauli_sum[p3].items() if c != 0}
        if nz_d:
            surviving_diff[p3] = {str(list(v)): int(c) if c.denominator == 1 else str(c) for v, c in sorted(nz_d.items())}
        if nz_s:
            surviving_sum[p3] = {str(list(v)): int(c) if c.denominator == 1 else str(c) for v, c in sorted(nz_s.items())}

    # 4. Also check B(k)^dagger B(k) in Basis B directly or Tensor Basis:
    # WAIT: Look at which 3-qubit Paulis survive in BDB_sin(k)!
    # Let's check the algebra generated by the surviving Paulis and their commutant!
    surviving_paulis_sin = sorted(set(surviving_diff.keys()) | set(surviving_sum.keys()))
    surviving_paulis_cos = surviving_paulis_sin  # since both use diff and sum!
    # Wait: does any Pauli survive in BDB_sin ONLY (diff - sum) or BDB_cos ONLY (diff + sum)?
    # Check each Pauli:
    sin_paulis_exact = []
    cos_paulis_exact = []
    for p3 in surviving_paulis_sin:
        # In sin(k.r)sin(k.s): coeff of cos(k.v) is (1/2) * (diff[v] - sum[v])
        all_v = set(by_pauli_diff[p3].keys()) | set(by_pauli_sum[p3].keys())
        has_sin = any(by_pauli_diff[p3].get(v, F(0)) - by_pauli_sum[p3].get(v, F(0)) != 0 for v in all_v)
        has_cos = any(by_pauli_diff[p3].get(v, F(0)) + by_pauli_sum[p3].get(v, F(0)) != 0 for v in all_v)
        if has_sin:
            sin_paulis_exact.append(p3)
        if has_cos:
            cos_paulis_exact.append(p3)

    # Check which Paulis commute with ALL surviving Paulis of BDB_sin(k), and check algebra!
    def paulis_commute(a, b):
        # Number of positions where both are != 'I' and a[i] != b[i]
        anti = sum(1 for x, y in zip(a, b) if x != "I" and y != "I" and x != y)
        return (anti % 2) == 0

    # Check if surviving Paulis of BDB_sin(k) are ALL symmetric / antisymmetric, or span a Lie/Jordan/Clifford space!
    # Wait: in 3 qubits, how many Y's does each surviving Pauli have?
    y_parity_sin = Counter(p.count("Y") % 2 for p in sin_paulis_exact)
    y_counts_sin = Counter(p.count("Y") for p in sin_paulis_exact)
    # Wait: check commutant of {BDB_sin(k)} in 8x8 complex AND 8x8 real matrices!
    # Check which of the 64 3-qubit Paulis commute with all sin_paulis_exact
    commuting_p3_sin = [p for p in sorted(P3_c.keys()) if all(paulis_commute(p, q) for q in sin_paulis_exact)]

    # Check the REAL span dimension of {MTM_sin(k) : k in R^8} inside Sym_8(R) (dim 36)
    # Also check real commutant of {MTM_sin(k)} using 20 random k's!
    sample_MTMs_sin = []
    sample_Ms_sin = []
    for seed_i in range(45):
        r_gen = random.Random(9000 + seed_i)
        kv = [r_gen.uniform(-2.0, 2.0) for _ in range(8)]
        M8 = [[0.0] * 8 for _ in range(8)]
        for r in E8_pos_matter:
            w = math.sin(sum(kv[j] * r[j] for j in range(8)))
            Mr = M_real[r]
            for i in range(8):
                for j in range(8):
                    M8[i][j] += w * Mr[i][j]
        MTM = [[sum(M8[t][i] * M8[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
        sample_MTMs_sin.append(MTM)
        sample_Ms_sin.append(M8)

    # Rank of {MTM_sin(k)} in R^64 (symmetric 8x8 has max dim 36) via Gaussian elimination on floats
    def float_rank(vecs, tol=1e-8):
        rows = [list(v) for v in vecs]
        m = len(rows)
        if m == 0:
            return 0
        n = len(rows[0])
        r = 0
        for c in range(n):
            if r >= m:
                break
            piv = max(range(r, m), key=lambda i: abs(rows[i][c]))
            if abs(rows[piv][c]) < tol:
                continue
            rows[r], rows[piv] = rows[piv], rows[r]
            pv = rows[r][c]
            for i in range(r + 1, m):
                f = rows[i][c] / pv
                if abs(f) > 1e-15:
                    for j in range(c, n):
                        rows[i][j] -= f * rows[r][j]
            r += 1
        return r

    mtm_vecs = [[M[i][j] for i in range(8) for j in range(i, 8)] for M in sample_MTMs_sin]
    mtm_span_dim = float_rank(mtm_vecs)

    # Check if BDB_sin(k) has eigenvalues ALWAYS in pairs because of a k-dependent operator or because of the surviving Paulis!
    # Wait: let's check if ANY random linear combination of ONLY the surviving sin_paulis_exact gives 4 doublets!
    rng_sub = random.Random(15462)
    rand_surviving_BDB = [[0j] * 8 for _ in range(8)]
    for p in sin_paulis_exact:
        c = rng_sub.uniform(-1.0, 1.0)
        Pmat = P3_c[p]
        for i in range(8):
            for j in range(8):
                rand_surviving_BDB[i][j] += c * Pmat[i][j]
    # Convert Hermitian 8x8 to 16x16 real symmetric [[Re, -Im], [Im, Re]] to check its eigenvalues
    def herm8_eigs(H8):
        S16 = [[0.0] * 16 for _ in range(16)]
        for i in range(8):
            for j in range(8):
                S16[i][j] = H8[i][j].real
                S16[8 + i][8 + j] = H8[i][j].real
                S16[i][8 + j] = -H8[i][j].imag
                S16[8 + i][j] = H8[i][j].imag
        eigs16 = jacobi_sym_eigs(S16)
        return [0.5 * (eigs16[2 * k] + eigs16[2 * k + 1]) for k in range(8)]

    rand_surviving_eigs = cluster_eigs(herm8_eigs(rand_surviving_BDB), tol=1e-6)

    # Check also: what is the 16-dim / 6-dim / 10-dim Pauli structure?
    # Let's check what happens to B(k)^dagger B(k) when we take sqrt or trace or characteristic polynomial,
    # AND check the exact anticommutation graph / Lie closure of sin_paulis_exact!
    # Wait: let's compute the Lie algebra (under commutator [P, Q]/(2i)) and Jordan/associative algebra generated by sin_paulis_exact!
    sin_paulis_non_I = [p for p in sin_paulis_exact if p != "III"]
    alg_closure = {"III"} | set(sin_paulis_non_I)
    changed = True
    while changed:
        changed = False
        cur_list = sorted(alg_closure)
        for a in cur_list:
            for b in cur_list:
                ab, _ = mul_3q_pauli(a, b)
                if ab not in alg_closure:
                    alg_closure.add(ab)
                    changed = True

    # Check if there is a fixed J in the 64 3-qubit Paulis that satisfies J * P^T * J = P (or J * P^* * J = P) for all P in sin_paulis_exact!
    # Note: for a Hermitian 8x8 matrix H, an antiunitary T = U K (U unitary, U^T = -U so T^2 = -I!) commutes with H iff U H^* U^\dagger = H, i.e., U P^* U^\dagger = P for all P in H!
    # Wait: for a 3-qubit Pauli P, P^* = (-1)^{count('Y')} P!
    # So U P^* U^\dagger = P  <==>  U P U^\dagger = (-1)^{count('Y')} P!
    # WAIT A SECOND!
    # Let's check for EVERY 3-qubit Pauli Q (out of 64) whether Q is skew-symmetric (Q^T = -Q, i.e. Q.count('Y') is ODD!) AND Q P Q = (-1)^{P.count('Y')} P for all P in sin_paulis_exact!
    kramers_pauli_U = []
    for q in sorted(P3_c.keys()):
        if q.count("Y") % 2 == 1:  # skew-symmetric U -> T = U K has T^2 = U U^* = U (-U) = -I! (since Y^* = -Y, X^*=X, Z^*=Z, wait: Q real/imag: Y is pure imag! Wait: if count(Y)==1 or 3, Q is pure IMAGINARY and skew-symmetric, so Q^* = -Q, thus Q Q^* = -Q^2 = -I!! Wait: (Q K)^2 = Q Q^* = -I iff Q has ODD number of Y's!)
            ok = True
            for p in sin_paulis_exact:
                sign_conj = -1 if (p.count("Y") % 2 == 1) else 1
                sign_comm = 1 if paulis_commute(q, p) else -1
                if sign_comm != sign_conj:
                    ok = False
                    break
            if ok:
                kramers_pauli_U.append(q)

    # WAIT: What about in REAL BASIS B?! Does T = U K in Tensor Basis correspond to an ORTHOGONAL matrix in Basis B?!
    # Wait: in Basis B, M_r is REAL, so M(k)^T M(k) is REAL!
    # If there is an orthogonal skew-symmetric matrix J_B in Basis B commuting with M(k)^T M(k) for all k, that would give a 2-dim real commutant!
    # WAIT: Why did run 1543 say Commutant_R({BTB(k)}) = {c I_8}?!
    # Let's check Commutant_C({BTB(k)}) AND Commutant_R({MTM(k)}) directly on our 25 sample matrices!
    # Wait: if U K commutes with H_TB(k) for a FIXED U in Tensor Basis, let's transform U K back to Basis B!
    # If P_minus is the 8x8 unitary change of basis from Basis B (minus_idx) to Tensor Basis (V_-), then:
    # H_TB = P_minus^\dagger (M^T M) P_minus.
    # For T_TB = U K_TB to commute with H_TB: U H_TB^* U^\dagger = H_TB.
    # Since M^T M is REAL in Basis B: H_TB^* = P_minus^T (M^T M) P_minus^* = (P_minus^T P_minus) H_TB (P_minus^\dagger P_minus^*).
    # So U (P_minus^T P_minus) commutes with H_TB? Wait: let's check BOTH!
    # Specifically, let's compute the exact dimension of:
    #   1) Commutant_R({MTM_sin(k)}) in M_8(R)
    #   2) Commutant_C({MTM_sin(k)}) in M_8(C)
    #   3) Real-linear commutant of {MTM_sin(k)} with antiunitaries (i.e. X M^T M = M^T M X? No, real symmetric matrices are real, so ANY antiunitary T = V K_B commuting with real M^T M means V (M^T M) V^\dagger = M^T M, which means V is in the unitary commutant of {M^T M}!).
    # WAIT A SECOND!
    # Read that again!!
    # If M^T M is REAL, then (M^T M)^* = M^T M!
    # Therefore, if an antiunitary T = U K commutes with H_TB = P_minus^\dagger (M^T M) P_minus,
    # then in Basis B, T becomes (P_minus U P_minus^T) K_B!
    # Let W = P_minus U P_minus^T (8 x 8 unitary!).
    # Then W K_B commutes with real M^T M <==> W (M^T M) W^\dagger = M^T M <==> W commutes with M^T M!!
    # Which means if W is NOT +-I_8 (e.g. W is skew-symmetric so W^T = -W, or W = i * S?), wait:
    # If W is COMPLEX (e.g. W = i * I_8? No, (i I_8) K_B has (i K_B)^2 = i (-i) = +I_8, NOT -I_8! Wait: for W K_B to have (W K_B)^2 = W W^* = -I_8 and commute with REAL M^T M, W MUST be unitary with W W^* = -I_8, i.e., W^T = -W, a skew-symmetric unitary!).
    # AND if W = A + i B commutes with real M^T M, then BOTH A and B commute with real M^T M!!
    # Wait: if A = 0 and B is real skew-symmetric (so W = i B, with B^T = B? No, (i B)^T = -(i B) => B^T = -B? Wait: (i B)(i B)^* = (i B)(-i B) = B^2! If B is real skew-symmetric, B^2 = -I_8, so (i B)(i B)^* = -I_8, wait: (i B)^T = -i B, YES! And then B commutes with M^T M!!).
    # So if ANY antiunitary T = U K commutes with BDB_sin(k) for ALL k, then Commutant_R({MTM_sin(k)}) MUST have dimension >= 2!!
    # Let's check Commutant_R({MTM_sin(k)}) AND check whether kramers_pauli_U is empty or nonempty!

    # Compute exact dimension of Commutant_R({MTM_sin(k)}) from our 25 sample MTMs!
    # Wait: A X = X A for 8x8 real X (64 vars):
    comm_rows = []
    for M in sample_MTMs_sin[:10]:
        for i in range(8):
            for j in range(8):
                row = [0.0] * 64
                for t in range(8):
                    row[i * 8 + t] += M[t][j]
                    row[t * 8 + j] -= M[i][t]
                if max(abs(x) for x in row) > 1e-12:
                    comm_rows.append(row)
    comm_rank = float_rank(comm_rows, tol=1e-7)
    comm_R_dim = 64 - comm_rank

    # 5. EXACT THEOREM VERIFICATION:
    # 5a. Root-sum buckets w = r + s (r < s in matter^+): verify EVERY bucket sums to 0 in M_r^T M_s + M_s^T M_r!
    sum_buckets = defaultdict(list)
    for idx1 in range(64):
        r = E8_pos_matter[idx1]
        for idx2 in range(idx1 + 1, 64):
            s = E8_pos_matter[idx2]
            w = tuple(r[m] + s[m] for m in range(8))
            sum_buckets[w].append((r, s))

    bucket_size_dist = Counter(len(v) for v in sum_buckets.values())
    nonzero_pair_buckets = 0
    for w, pairs in sum_buckets.items():
        acc = [[0] * 8 for _ in range(8)]
        has_nz_pair = False
        for r, s in pairs:
            MrT_Ms = mat_mul(mat_T(M_real[r]), M_real[s])
            MsT_Mr = mat_mul(mat_T(M_real[s]), M_real[r])
            sym_rs = [[MrT_Ms[i][j] + MsT_Mr[i][j] for j in range(8)] for i in range(8)]
            if any(sym_rs[i][j] != 0 for i in range(8) for j in range(8)):
                has_nz_pair = True
            for i in range(8):
                for j in range(8):
                    acc[i][j] += sym_rs[i][j]
        assert all(acc[i][j] == 0 for i in range(8) for j in range(8)), f"Bucket {w} did not cancel!"
        if has_nz_pair:
            nonzero_pair_buckets += 1

    # Also verify transpose-product M_r M_s^T + M_s M_r^T sums to 0 for every w = r + s!
    for w, pairs in sum_buckets.items():
        acc2 = [[0] * 8 for _ in range(8)]
        for r, s in pairs:
            Mr_MsT = mat_mul(M_real[r], mat_T(M_real[s]))
            Ms_MrT = mat_mul(M_real[s], mat_T(M_real[r]))
            for i in range(8):
                for j in range(8):
                    acc2[i][j] += Mr_MsT[i][j] + Ms_MrT[i][j]
        assert all(acc2[i][j] == 0 for i in range(8) for j in range(8))

    # 5b. Exact integer check of M_0 = sum_{r in matter^+} M_r: M_0^T M_0 = 64 I_8 and M_0 M_0^T = 64 I_8!
    M0 = [[sum(M_real[r][i][j] for r in E8_pos_matter) for j in range(8)] for i in range(8)]
    I8_64 = [[64 if i == j else 0 for j in range(8)] for i in range(8)]
    assert mat_mul(mat_T(M0), M0) == I8_64
    assert mat_mul(M0, mat_T(M0)) == I8_64

    # 5c. Verify U_0^T M_lin(k) = c(k) I_8 + A_1(k) where U_0 = M_0 / 8 and A_1(k) is skew-symmetric!
    M_lin = [[sum(sum(k1[m] * r[m] for m in range(8)) * M_real[r][i][j] for r in E8_pos_matter) for j in range(8)] for i in range(8)]
    U0_T_Mlin = [[sum((M0[t][i] / 8.0) * M_lin[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
    c_lin = sum(sum(k1[m] * r[m] for m in range(8)) for r in E8_pos_matter) / 8.0
    A1 = [[U0_T_Mlin[i][j] - (c_lin if i == j else 0.0) for j in range(8)] for i in range(8)]
    a1_skew_err = max(abs(A1[i][j] + A1[j][i]) for i in range(8) for j in range(8))
    assert a1_skew_err < 1e-12
    # Check M_lin^T M_lin == c_lin^2 I_8 - A1^2
    MlinT_Mlin = [[sum(M_lin[t][i] * M_lin[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
    A1_sq = [[sum(A1[i][t] * A1[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
    lin_recon_err = max(abs(MlinT_Mlin[i][j] - ((c_lin * c_lin if i == j else 0.0) - A1_sq[i][j])) for i in range(8) for j in range(8))
    assert lin_recon_err < 1e-10

    # 5d. Verify Z(k) = C(k) + i S(k) in O(8, C) up to sqrt(alpha(k)) and X + X^2 = -A(k)^2!
    import cmath
    z_checks = {}
    for ktag, kvec in [("k1", k1), ("k2", k2)]:
        Ck = [[0.0] * 8 for _ in range(8)]
        Sk = [[0.0] * 8 for _ in range(8)]
        alpha_k = 0j
        for r in E8_pos_matter:
            kr = sum(kvec[m] * r[m] for m in range(8))
            ck, sk = math.cos(kr), math.sin(kr)
            alpha_k += cmath.exp(2j * kr)
            Mr = M_real[r]
            for i in range(8):
                for j in range(8):
                    Ck[i][j] += ck * Mr[i][j]
                    Sk[i][j] += sk * Mr[i][j]
        Zk = [[complex(Ck[i][j], Sk[i][j]) for j in range(8)] for i in range(8)]
        ZTZ = [[sum(Zk[t][i] * Zk[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
        ZZT = [[sum(Zk[i][t] * Zk[j][t] for t in range(8)) for j in range(8)] for i in range(8)]
        ztz_err = max(abs(ZTZ[i][j] - (alpha_k if i == j else 0j)) for i in range(8) for j in range(8))
        zzt_err = max(abs(ZZT[i][j] - (alpha_k if i == j else 0j)) for i in range(8) for j in range(8))
        assert ztz_err < 1e-12 and zzt_err < 1e-12

        inv_sqrt_alpha = 1.0 / cmath.sqrt(alpha_k)
        # W = inv_sqrt_alpha * Z = C' + i S'
        Cp = [[(inv_sqrt_alpha * Zk[i][j]).real for j in range(8)] for i in range(8)]
        Sp = [[(inv_sqrt_alpha * Zk[i][j]).imag for j in range(8)] for i in range(8)]
        # A = Cp^T Sp must be real skew-symmetric!
        Ak = [[sum(Cp[t][i] * Sp[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
        ak_skew_err = max(abs(Ak[i][j] + Ak[j][i]) for i in range(8) for j in range(8))
        assert ak_skew_err < 1e-12
        # X = Sp^T Sp, check X + X^2 == -A^2
        Xk = [[sum(Sp[t][i] * Sp[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
        X_sq = [[sum(Xk[i][t] * Xk[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
        negA_sq = [[sum(Ak[t][i] * Ak[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
        xx_err = max(abs(Xk[i][j] + X_sq[i][j] - negA_sq[i][j]) for i in range(8) for j in range(8))
        assert xx_err < 1e-12
        # Compare eigenvalues of X = Sp^T Sp against (-1 + sqrt(1 + 4 mu^2)) / 2
        # and eigenvalues of S^T S against |alpha| * (sin^2(phi) + (-1 + sqrt(1 + 4 mu^2)) / 2)
        sqrt_alpha = cmath.sqrt(alpha_k)
        sin_phi = (sqrt_alpha / math.sqrt(abs(alpha_k))).imag
        eigs_negA_sq = jacobi_sym_eigs(negA_sq)
        eigs_X_pred = sorted((-1.0 + math.sqrt(1.0 + 4.0 * max(0.0, mu2))) / 2.0 for mu2 in eigs_negA_sq)
        eigs_X_actual = jacobi_sym_eigs(Xk)
        x_eig_err = max(abs(a - b) for a, b in zip(eigs_X_pred, eigs_X_actual))
        assert x_eig_err < 1e-10
        eigs_STS_pred = sorted(abs(alpha_k) * (sin_phi * sin_phi + x) for x in eigs_X_pred)
        STS = [[sum(Sk[t][i] * Sk[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
        eigs_STS_actual = jacobi_sym_eigs(STS)
        eig_match_err = max(abs(a - b) for a, b in zip(eigs_STS_pred, eigs_STS_actual))
        assert eig_match_err < 1e-10
        z_checks[ktag] = {
            "abs_alpha": round(abs(alpha_k), 8),
            "sin_sq_phi": round(sin_phi * sin_phi, 8),
            "ztz_err": ztz_err,
            "zzt_err": zzt_err,
            "Ak_skew_err": ak_skew_err,
            "X_plus_X2_eq_negA2_err": xx_err,
            "X_eig_match_err": x_eig_err,
            "STS_eig_match_err": eig_match_err,
            "negA_sq_eigs_clustered": cluster_eigs(eigs_negA_sq, tol=1e-6),
        }

    # Also check why the 9 Paulis {IY, XX, ZY} x {X, Y, Z} are missing from surviving_paulis_sin!
    all_36_sym_paulis = set(weight_results["random_64"]["BDB_nonzero_paulis_k1"])
    missing_9_paulis = sorted(all_36_sym_paulis - set(sin_paulis_exact))

    return {
        "pauli_4q_P0_counts": dict(pauli_4q_counts),
        "fixed_J_skew_dim": fixed_J_skew_dim,
        "fixed_UV_dim": fixed_UV_dim,
        "weight_function_tests": weight_results,
        "pair_pauli_nonzero_before_grouping": pair_pauli_nonzeros,
        "surviving_paulis_sin": sin_paulis_exact,
        "surviving_paulis_cos": cos_paulis_exact,
        "surviving_paulis_sin_count": len(sin_paulis_exact),
        "missing_9_paulis_from_Sym8": missing_9_paulis,
        "surviving_paulis_Y_counts": {str(k): v for k, v in sorted(y_counts_sin.items())},
        "surviving_paulis_Y_parity": {str(k): v for k, v in sorted(y_parity_sin.items())},
        "commuting_3q_paulis_for_sin": commuting_p3_sin,
        "kramers_pauli_U_for_sin": kramers_pauli_U,
        "alg_closure_of_surviving_sin_size": len(alg_closure),
        "rand_surviving_pauli_combo_eigs": rand_surviving_eigs,
        "MTM_sin_real_span_dim": mtm_span_dim,
        "Commutant_R_dim_of_MTM_sin": comm_R_dim,
        "exact_theorem_verification": {
            "total_distinct_root_sums_w": len(sum_buckets),
            "sum_bucket_pair_count_dist": {str(k): v for k, v in sorted(bucket_size_dist.items())},
            "nonzero_pair_sum_buckets_all_canceled_to_zero": nonzero_pair_buckets,
            "M0_transpose_M0_eq_64_I8": True,
            "linear_c_of_k1": round(c_lin, 8),
            "linear_A1_skew_err": a1_skew_err,
            "linear_MlinT_Mlin_eq_c2I_minus_A1sq_err": lin_recon_err,
            "complex_O8_theorem_checks": z_checks,
        },
        "surviving_diff_terms_count": {p: len(v) for p, v in surviving_diff.items()},
        "surviving_sum_terms_count": {p: len(v) for p, v in surviving_sum.items()},
        "surviving_diff_sample": {p: dict(list(v.items())[:4]) for p, v in list(surviving_diff.items())[:6]},
        "surviving_sum_sample": {p: dict(list(v.items())[:4]) for p, v in list(surviving_sum.items())[:6]},
    }


# ===========================================================================
# PART 2: 3D A_3 Chiral Nodal Topology & Nielsen-Ninomiya Check
# ===========================================================================
def run_part2_a3_nodal_topology(ctx, P, PH, plus_idx, minus_idx):
    PI = math.pi
    rho_B_q_root = ctx["rho_B_q_root"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    c_PF = ctx["c_PF"]

    def d_plus(k):
        kx, ky, kz = k
        return (
            -2.0 * math.cos(kx) * math.sin(kz),
            2.0 * math.sin(kx) * math.cos(ky),
            2.0 * math.cos(ky) * math.sin(kz),
        )

    def d_minus(k):
        kx, ky, kz = k
        return (
            2.0 * math.sin(kx) * math.cos(kz),
            -2.0 * math.cos(kx) * math.sin(ky),
            -2.0 * math.sin(ky) * math.cos(kz),
        )

    # 1. Exact analytical zero loci in [0, 2*pi)^3:
    # 12 lines for V_+:
    #   4 along ky: (0/pi, t, 0/pi)
    #   4 along kx: (t, pi/2 or 3pi/2, 0/pi)
    #   4 along kz: (pi/2 or 3pi/2, pi/2 or 3pi/2, t)
    lines_plus = []
    for kx in (0.0, PI):
        for kz in (0.0, PI):
            lines_plus.append({
                "axis": "ky",
                "fixed": {"kx": round(kx, 6), "kz": round(kz, 6)},
                "fn": lambda t, x=kx, z=kz: (x, t, z),
                "tangent": (0.0, 1.0, 0.0),
                "n1": (1.0, 0.0, 0.0),
                "n2": (0.0, 0.0, 1.0),
            })
    for ky in (0.5 * PI, 1.5 * PI):
        for kz in (0.0, PI):
            lines_plus.append({
                "axis": "kx",
                "fixed": {"ky": round(ky, 6), "kz": round(kz, 6)},
                "fn": lambda t, y=ky, z=kz: (t, y, z),
                "tangent": (1.0, 0.0, 0.0),
                "n1": (0.0, 1.0, 0.0),
                "n2": (0.0, 0.0, 1.0),
            })
    for kx in (0.5 * PI, 1.5 * PI):
        for ky in (0.5 * PI, 1.5 * PI):
            lines_plus.append({
                "axis": "kz",
                "fixed": {"kx": round(kx, 6), "ky": round(ky, 6)},
                "fn": lambda t, x=kx, y=ky: (x, y, t),
                "tangent": (0.0, 0.0, 1.0),
                "n1": (1.0, 0.0, 0.0),
                "n2": (0.0, 1.0, 0.0),
            })

    # Verify f_+(k) == 0 along every one of the 12 lines (at 20 points each)
    for ln in lines_plus:
        for j in range(20):
            t = 2.0 * PI * j / 20.0
            d = d_plus(ln["fn"](t))
            assert sum(v * v for v in d) < 1e-26

    # Verify d_minus(k) == d_plus(k - (pi/2, pi/2, pi/2)) identically
    rng_n = random.Random(15463)
    max_shift_diff = 0.0
    for _ in range(100):
        kr = (rng_n.uniform(0, 2 * PI), rng_n.uniform(0, 2 * PI), rng_n.uniform(0, 2 * PI))
        dm = d_minus(kr)
        dp_sh = d_plus((kr[0] - 0.5 * PI, kr[1] - 0.5 * PI, kr[2] - 0.5 * PI))
        max_shift_diff = max(max_shift_diff, max(abs(a - b) for a, b in zip(dm, dp_sh)))
    assert max_shift_diff < 1e-13

    # Verify completeness on 32x32x32 grid in [0, 2*pi)^3:
    # A grid point (ix, iy, iz) (multiples of pi/16) is on one of the 12 lines iff:
    #   (ix in {0,16} and iz in {0,16}) or (iy in {8,24} and iz in {0,16}) or (ix in {8,24} and iy in {8,24})
    grid32_zeros_plus = 0
    grid32_zeros_minus = 0
    for ix in range(32):
        for iy in range(32):
            for iz in range(32):
                k = (ix * PI / 16.0, iy * PI / 16.0, iz * PI / 16.0)
                fp = sum(v * v for v in d_plus(k))
                fm = sum(v * v for v in d_minus(k))
                on_analytic_plus = (
                    (ix in (0, 16) and iz in (0, 16))
                    or (iy in (8, 24) and iz in (0, 16))
                    or (ix in (8, 24) and iy in (8, 24))
                )
                assert (fp < 1e-12) == on_analytic_plus
                if fp < 1e-12:
                    grid32_zeros_plus += 1
                if fm < 1e-12:
                    grid32_zeros_minus += 1

    # Crossings on V_+: 8 ky-kx crossings + 8 kx-kz crossings = 16
    crossings_plus = []
    for kx in (0.0, PI):
        for ky in (0.5 * PI, 1.5 * PI):
            for kz in (0.0, PI):
                crossings_plus.append({"type": "ky_kx", "k": [round(kx, 6), round(ky, 6), round(kz, 6)]})
    for kx in (0.5 * PI, 1.5 * PI):
        for ky in (0.5 * PI, 1.5 * PI):
            for kz in (0.0, PI):
                crossings_plus.append({"type": "kx_kz", "k": [round(kx, 6), round(ky, 6), round(kz, 6)]})
    assert len(crossings_plus) == 16

    # Primitive FCC BZ: [0, 2*pi)^3 / <(pi, pi, pi)>
    # Under k -> k + (pi, pi, pi):
    #   (0, t, 0) <-> (pi, t+pi, pi) -> pairs the 4 ky-lines into 2!
    #   (0, t, pi) <-> (pi, t+pi, 0)
    #   (t, pi/2, 0) <-> (t+pi, 3pi/2, pi) -> pairs the 4 kx-lines into 2!
    #   (pi/2, pi/2, t) <-> (3pi/2, 3pi/2, t+pi) -> pairs the 4 kz-lines into 2!
    # So 6 nodal lines and 8 crossings in primitive FCC BZ!

    # 2. Exact Berry phase & 2D winding around EVERY nodal line (V_+ and V_-)
    def eigvec_lower_2x2(d):
        """Lower-energy (-||d||) normalized eigenvector of d . sigma."""
        dx, dy, dz = d
        r = math.sqrt(dx * dx + dy * dy + dz * dz)
        assert r > 1e-12
        # (d . sigma) v = -r v
        # v = (dx - i dy, -(r + dz)) or ((r - dz), -(dx + i dy))
        if dz >= 0:
            v0 = complex(dx, -dy)
            v1 = complex(-(r + dz), 0.0)
        else:
            v0 = complex(r - dz, 0.0)
            v1 = complex(-dx, -dy)
        nrm = math.sqrt(abs(v0) ** 2 + abs(v1) ** 2)
        return (v0 / nrm, v1 / nrm)

    def berry_and_winding_loop(d_fn, center, n1, n2, eps=0.02, N=200):
        vecs = []
        d_list = []
        for j in range(N):
            th = 2.0 * PI * j / N
            c, s = math.cos(th), math.sin(th)
            k = tuple(center[m] + eps * (c * n1[m] + s * n2[m]) for m in range(3))
            d = d_fn(k)
            d_list.append(d)
            vecs.append(eigvec_lower_2x2(d))
        # Discrete Berry phase: -Im log prod <u_j | u_{j+1}>
        prod_c = 1.0 + 0j
        for j in range(N):
            u = vecs[j]
            v = vecs[(j + 1) % N]
            ov = u[0].conjugate() * v[0] + u[1].conjugate() * v[1]
            prod_c *= ov / abs(ov)
        gamma_B = -math.atan2(prod_c.imag, prod_c.real)
        # Orthonormalize plane spanned by d(theta=0) and d(theta=pi/2) to compute 2D winding
        u0 = d_list[0]
        u1 = d_list[N // 4]
        n_u0 = math.sqrt(sum(x * x for x in u0))
        e1 = tuple(x / n_u0 for x in u0)
        dot01 = sum(a * b for a, b in zip(e1, u1))
        u1_perp = tuple(b - dot01 * a for a, b in zip(e1, u1))
        n_u1 = math.sqrt(sum(x * x for x in u1_perp))
        e2 = tuple(x / n_u1 for x in u1_perp)
        total_ang = 0.0
        prev_ang = math.atan2(sum(a * b for a, b in zip(d_list[0], e2)), sum(a * b for a, b in zip(d_list[0], e1)))
        for j in range(1, N + 1):
            dj = d_list[j % N]
            ang = math.atan2(sum(a * b for a, b in zip(dj, e2)), sum(a * b for a, b in zip(dj, e1)))
            da = ang - prev_ang
            while da > PI:
                da -= 2.0 * PI
            while da < -PI:
                da += 2.0 * PI
            total_ang += da
            prev_ang = ang
        winding = round(total_ang / (2.0 * PI))
        return round(gamma_B, 8), winding

    berry_plus = []
    for idx, ln in enumerate(lines_plus):
        # Test at two t values on opposite sides of pi/2 (e.g. t=0.37 and t=1.9)
        t_vals = [0.37, 1.9]
        res_t = []
        for tv in t_vals:
            ctr = ln["fn"](tv)
            gb, wd = berry_and_winding_loop(d_plus, ctr, ln["n1"], ln["n2"])
            # Cross-check with eps=0.005
            gb2, wd2 = berry_and_winding_loop(d_plus, ctr, ln["n1"], ln["n2"], eps=0.005, N=200)
            assert abs(abs(gb) - PI) < 1e-4 and abs(abs(gb2) - PI) < 1e-4
            assert abs(wd) == 1 and wd == wd2
            res_t.append({"t": tv, "gamma_B": gb, "winding": wd})
        berry_plus.append({
            "line_idx": idx,
            "axis": ln["axis"],
            "fixed": ln["fixed"],
            "samples": res_t,
        })

    # Same for V_- (shifted by +(pi/2, pi/2, pi/2))
    berry_minus = []
    for idx, ln in enumerate(lines_plus):
        res_t = []
        for tv in [0.37, 1.9]:
            c_p = ln["fn"](tv)
            ctr = tuple((c_p[m] + 0.5 * PI) % (2.0 * PI) for m in range(3))
            gb, wd = berry_and_winding_loop(d_minus, ctr, ln["n1"], ln["n2"])
            assert abs(abs(gb) - PI) < 1e-4 and abs(wd) == 1
            res_t.append({"t": tv, "gamma_B": gb, "winding": wd})
        berry_minus.append({
            "line_idx": idx,
            "axis": ln["axis"],
            "samples": res_t,
        })

    # 3. Perturbations & Nielsen-Ninomiya check!
    # 3a. Storey-5 mass-pairing roots A1, B1, A2, B2 in Tensor Basis
    def to_tb_int(M_int):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(q2_mat_from_int(M_int)), P))

    mass_roots = {"A1": sixteen.A1, "B1": sixteen.B1, "A2": sixteen.A2, "B2": sixteen.B2}
    mass_root_paulis = {}
    A3_simple = [e8.node(6), e8.node(7), e8.neg(e8.THETA)]
    for nm, mr in mass_roots.items():
        T_mr = sp_to_mat(rho_B_q_root[mr])
        p4 = pauli_expand_qc(to_tb_int(T_mr), 4)
        lbl4, coef4 = next(iter(p4.items()))
        orth_a3 = all(e8.pair(mr, a) == 0 for a in A3_simple)
        mass_root_paulis[nm] = {
            "root": list(mr),
            "orthogonal_to_A3": orth_a3,
            "pauli_4q": lbl4,
            "coef": qc_str(coef4),
            "A3_factor": lbl4[3],
        }

    # 3b. Perturbing d_+(k) with generic A_3 vector delta = (dx0, dy0, dz0):
    # Solve d_+(k) + delta = 0 in [0, 2*pi)^3!
    # Equations:
    #   (1) -2 cos(kx) sin(kz) + dx0 = 0  =>  cos(kx) = dx0 / (2 sin(kz))
    #   (2)  2 sin(kx) cos(ky) + dy0 = 0
    #   (3)  2 cos(ky) sin(kz) + dz0 = 0  =>  cos(ky) = -dz0 / (2 sin(kz))
    # Quadratic in u^2 = sin^2(kz): 4 dy0^2 u^4 - 4 dz0^2 u^2 + dx0^2 dz0^2 = 0
    def solve_weyl_for_delta(delta_vec):
        dx0, dy0, dz0 = delta_vec
        A_q = 4.0 * dy0 * dy0
        B_q = -4.0 * dz0 * dz0
        C_q = dx0 * dx0 * dz0 * dz0
        disc_q = B_q * B_q - 4.0 * A_q * C_q
        u2_roots = []
        if disc_q >= 0.0:
            u2_roots = [(-B_q - math.sqrt(disc_q)) / (2.0 * A_q), (-B_q + math.sqrt(disc_q)) / (2.0 * A_q)]
        weyl_pts = []
        for u2 in u2_roots:
            if 0.0 < u2 < 1.0:
                u_pos = math.sqrt(u2)
                for u in (u_pos, -u_pos):
                    kz_base = math.asin(u)
                    kz_cands = [(kz_base) % (2.0 * PI), (PI - kz_base) % (2.0 * PI)]
                    for kz in kz_cands:
                        cx = dx0 / (2.0 * u)
                        cy = -dz0 / (2.0 * u)
                        if abs(cx) <= 1.0 and abs(cy) <= 1.0:
                            kx_base = math.acos(cx)
                            ky_base = math.acos(cy)
                            for kx in (kx_base, 2.0 * PI - kx_base):
                                for ky in (ky_base, 2.0 * PI - ky_base):
                                    val = d_plus((kx, ky, kz))
                                    err = math.sqrt((val[0] + dx0) ** 2 + (val[1] + dy0) ** 2 + (val[2] + dz0) ** 2)
                                    if err < 1e-10:
                                        J = [
                                            [2.0 * math.sin(kx) * math.sin(kz), 0.0, -2.0 * math.cos(kx) * math.cos(kz)],
                                            [2.0 * math.cos(kx) * math.cos(ky), -2.0 * math.sin(kx) * math.sin(ky), 0.0],
                                            [0.0, -2.0 * math.sin(ky) * math.sin(kz), 2.0 * math.cos(ky) * math.cos(kz)],
                                        ]
                                        detJ = (
                                            J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1])
                                            - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
                                            + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0])
                                        )
                                        chi = 1 if detJ > 0 else -1
                                        weyl_pts.append({
                                            "k": [round(kx, 8), round(ky, 8), round(kz, 8)],
                                            "detJ": round(detJ, 8),
                                            "chirality": chi,
                                            "_k_raw": (kx, ky, kz),
                                        })
        for i in range(len(weyl_pts)):
            for j in range(i + 1, len(weyl_pts)):
                dist = math.sqrt(sum((a - b) ** 2 for a, b in zip(weyl_pts[i]["_k_raw"], weyl_pts[j]["_k_raw"])))
                assert dist > 1e-4

        def sphere_chern_number(d_fn, center, eps=0.01, N_th=24, N_ph=24):
            u_grid = [[None] * N_ph for _ in range(N_th + 1)]
            for i in range(N_th + 1):
                th = PI * i / N_th
                for j in range(N_ph):
                    ph = 2.0 * PI * j / N_ph
                    kx = center[0] + eps * math.sin(th) * math.cos(ph)
                    ky = center[1] + eps * math.sin(th) * math.sin(ph)
                    kz = center[2] + eps * math.cos(th)
                    d = d_fn((kx, ky, kz))
                    u_grid[i][j] = eigvec_lower_2x2((d[0] + dx0, d[1] + dy0, d[2] + dz0))

            def ov(a, b):
                z = a[0].conjugate() * b[0] + a[1].conjugate() * b[1]
                return z / abs(z) if abs(z) > 1e-15 else 1.0 + 0j

            total_flux = 0.0
            for i in range(N_th):
                for j in range(N_ph):
                    jn = (j + 1) % N_ph
                    w = (
                        ov(u_grid[i][j], u_grid[i + 1][j])
                        * ov(u_grid[i + 1][j], u_grid[i + 1][jn])
                        * ov(u_grid[i + 1][jn], u_grid[i][jn])
                        * ov(u_grid[i][jn], u_grid[i][j])
                    )
                    total_flux += math.atan2(w.imag, w.real)
            return round(total_flux / (2.0 * PI))

        chern_samples = []
        for wp in weyl_pts[:4]:
            ch = sphere_chern_number(d_plus, wp["_k_raw"])
            assert ch == -wp["chirality"] or ch == wp["chirality"]
            chern_samples.append({"k": wp["k"], "detJ_chi": wp["chirality"], "sphere_chern_lower_band": ch})

        fcc_unique = []
        for wp in weyl_pts:
            kx, ky, kz = wp["_k_raw"]
            k_sh = ((kx + PI) % (2.0 * PI), (ky + PI) % (2.0 * PI), (kz + PI) % (2.0 * PI))
            k_canon = min((round(kx, 6), round(ky, 6), round(kz, 6)), (round(k_sh[0], 6), round(k_sh[1], 6), round(k_sh[2], 6)))
            if not any(u["canon"] == k_canon for u in fcc_unique):
                fcc_unique.append({"canon": k_canon, "chirality": wp["chirality"]})

        chi_sum_torus = sum(wp["chirality"] for wp in weyl_pts)
        chi_sum_fcc = sum(u["chirality"] for u in fcc_unique)
        assert chi_sum_torus == 0 and chi_sum_fcc == 0

        # Check min ||d_+(k) + delta|| on 32x32x32 grid
        min_norm = 1e9
        for ix in range(32):
            for iy in range(32):
                for iz in range(32):
                    d = d_plus((ix * PI / 16.0, iy * PI / 16.0, iz * PI / 16.0))
                    nrm = math.sqrt((d[0] + dx0) ** 2 + (d[1] + dy0) ** 2 + (d[2] + dz0) ** 2)
                    if nrm < min_norm:
                        min_norm = nrm

        return {
            "delta": list(delta_vec),
            "weyl_points_in_2pi_torus_count": len(weyl_pts),
            "weyl_points_in_primitive_FCC_BZ_count": len(fcc_unique),
            "chi_sum_2pi_torus": chi_sum_torus,
            "chi_sum_primitive_FCC_BZ": chi_sum_fcc,
            "grid32_min_gap": round(min_norm, 6),
            "sample_weyl_points": [{k: v for k, v in wp.items() if k != "_k_raw"} for wp in weyl_pts],
            "chern_flux_cross_checks": chern_samples,
        }

    weyl_gapped_res = solve_weyl_for_delta((0.17, 0.23, 0.31))
    weyl_semimetal_res = solve_weyl_for_delta((0.17, 0.45, 0.23))

    # 3c. Also test P_F-breaking matter perturbations D_{A3}(k) + m * (i * hatT(r_matter))!
    # Pick two matter roots: sixteen.ELECTRON and another matter root with different A_3 Pauli
    E8_pos_matter = [r for r in e8.ROOTS if e8.height(r) > 0 and r[5] % 2 != 0]
    A3_pos_simple_b = [e8.node(6), e8.node(7), e8.neg(e8.THETA)]
    A3_pos_coeffs = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1)]
    def a3_to_fcc(c1, c2, c3):
        return (c2, c1 - c2 + c3, -c1 + c3)
    A3_pos = []
    for c1, c2, c3 in A3_pos_coeffs:
        r = tuple(c1 * A3_pos_simple_b[0][m] + c2 * A3_pos_simple_b[1][m] + c3 * A3_pos_simple_b[2][m] for m in range(8))
        A3_pos.append((a3_to_fcc(c1, c2, c3), sp_to_mat(rho_B_q_root[r])))

    # Categorize matter roots by their A_3 Pauli factor in Tensor Basis
    matter_by_a3_pauli = {}
    for mr in E8_pos_matter:
        T_mr = sp_to_mat(rho_B_q_root[mr])
        p4 = pauli_expand_qc(to_tb_int(T_mr), 4)
        lbl4, _ = next(iter(p4.items()))
        if lbl4[3] not in matter_by_a3_pauli:
            matter_by_a3_pauli[lbl4[3]] = (mr, lbl4, T_mr)

    matter_pert_results = {}
    m_pert = 0.25
    # Test on 16x16x16 grid AND specifically along X->W (pi, t, 0) and L-line (pi/2, pi/2, t)
    for a3_lbl, (mr, lbl4, T_mr) in sorted(matter_by_a3_pauli.items()):
        def min_eig_D_pert(k):
            # D_pert = i * (M_{A3}(k) + m_pert * T_mr) -> D_pert^2 = -(M_{A3}(k) + m_pert * T_mr)^2
            M16 = [[m_pert * T_mr[i][j] for j in range(16)] for i in range(16)]
            for fcc, Tr in A3_pos:
                s = math.sin(k[0] * fcc[0] + k[1] * fcc[1] + k[2] * fcc[2])
                for i in range(16):
                    for j in range(16):
                        M16[i][j] += s * Tr[i][j]
            # Wait: let's check D_pert^2 = M16^T M16
            Dsq = [[sum(M16[t][i] * M16[t][j] for t in range(16)) for j in range(16)] for i in range(16)]
            eigs = jacobi_sym_eigs(Dsq, tol=1e-10, max_rotations=15000)
            return math.sqrt(max(0.0, eigs[0])), math.sqrt(max(0.0, eigs[-1]))

        min_on_grid = 1e9
        zero_locs_grid = []
        # Test at X, W, L, and sample points along lines
        test_pts = [
            ("Gamma", (0.0, 0.0, 0.0)),
            ("X", (PI, 0.0, 0.0)),
            ("XW_mid", (PI, 0.25 * PI, 0.0)),
            ("W", (PI, 0.5 * PI, 0.0)),
            ("L", (0.5 * PI, 0.5 * PI, 0.5 * PI)),
            ("L_shifted", (0.5 * PI, 0.5 * PI, 0.2)),
            ("W_minus", (0.5 * PI, 0.0, 0.5 * PI)),
        ]
        pt_gaps = {}
        for nm, kp in test_pts:
            e_min, e_max = min_eig_D_pert(kp)
            pt_gaps[nm] = round(e_min, 6)
            min_on_grid = min(min_on_grid, e_min)
        # Check whether (pi, t, 0) stays gapless or gets gapped
        xw_vals = [min_eig_D_pert((PI, 2.0 * PI * j / 16.0, 0.0))[0] for j in range(16)]
        # Also check 8x8x8 coarse grid for min gap
        grid8_min = 1e9
        for ix in range(8):
            for iy in range(8):
                for iz in range(8):
                    em, _ = min_eig_D_pert((ix * PI / 4.0, iy * PI / 4.0, iz * PI / 4.0))
                    if em < grid8_min:
                        grid8_min = em
        matter_pert_results[f"A3_factor_{a3_lbl}"] = {
            "sample_matter_root": list(mr),
            "pauli_4q": lbl4,
            "m_pert": m_pert,
            "pt_min_abs_E": pt_gaps,
            "XW_line_min_max_gap": [round(min(xw_vals), 6), round(max(xw_vals), 6)],
            "grid8_min_gap": round(grid8_min, 6),
        }

    return {
        "V_plus_nodal_lines_count": len(lines_plus),
        "V_plus_crossings_count": len(crossings_plus),
        "V_plus_grid32_zero_count": grid32_zeros_plus,
        "V_minus_grid32_zero_count": grid32_zeros_minus,
        "d_minus_equals_shifted_d_plus_max_err": max_shift_diff,
        "primitive_FCC_BZ_nodal_lines_per_chirality": 6,
        "primitive_FCC_BZ_crossings_per_chirality": 8,
        "berry_phase_all_12_Vplus_lines": berry_plus,
        "berry_phase_all_12_Vminus_lines": berry_minus,
        "storey5_mass_roots_4q_paulis": mass_root_paulis,
        "A3_delta_shift_gapped_phase": weyl_gapped_res,
        "A3_delta_shift_weyl_phase": weyl_semimetal_res,
        "PF_breaking_matter_perturbations": matter_pert_results,
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)

    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)
    P, PH, plus_idx, minus_idx = build_tensor_basis_D5_x_A3(ctx, U_exact)

    cosets = ctx["cosets"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    coset_sp = {coset_to_int(c): rho_B_q_coset[c] for c in cosets}
    coset_mats_q2 = {ci: q2_mat_from_int(sp_to_mat(sp)) for ci, sp in coset_sp.items()}

    sp_to_coset_sgn = {}
    for ci, sp in coset_sp.items():
        sp_to_coset_sgn[sp] = (1, ci)
        sp_to_coset_sgn[(sp[0], tuple(-x for x in sp[1]))] = (-1, ci)

    mul_eta = [[0] * 256 for _ in range(256)]
    for c1 in range(256):
        sp1 = coset_sp[c1]
        for c2 in range(256):
            sp_prod = sp_mul(sp1, coset_sp[c2])
            sgn, c3 = sp_to_coset_sgn[sp_prod]
            mul_eta[c1][c2] = sgn

    QC_NEG_I = qc_sub(QC_ZERO, QC_I)
    P1_MUL = {
        ("I", "I"): (QC_ONE, "I"), ("I", "X"): (QC_ONE, "X"), ("I", "Y"): (QC_ONE, "Y"), ("I", "Z"): (QC_ONE, "Z"),
        ("X", "I"): (QC_ONE, "X"), ("X", "X"): (QC_ONE, "I"), ("X", "Y"): (QC_I, "Z"), ("X", "Z"): (QC_NEG_I, "Y"),
        ("Y", "I"): (QC_ONE, "Y"), ("Y", "X"): (QC_NEG_I, "Z"), ("Y", "Y"): (QC_ONE, "I"), ("Y", "Z"): (QC_I, "X"),
        ("Z", "I"): (QC_ONE, "Z"), ("Z", "X"): (QC_I, "Y"), ("Z", "Y"): (QC_NEG_I, "X"), ("Z", "Z"): (QC_ONE, "I"),
    }

    def mul_4q_pauli(lbl1, c1, lbl2, c2):
        phase = qc_mul(c1, c2)
        out = []
        for a, b in zip(lbl1, lbl2):
            ph, p3 = P1_MUL[(a, b)]
            phase = qc_mul(phase, ph)
            out.append(p3)
        return "".join(out), phase

    def to_tb(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    pauli_of_coset = {0: ("IIII", "1", QC_ONE)}
    for bit in range(8):
        ci = 1 << bit
        p4 = pauli_expand_qc(to_tb(coset_mats_q2[ci]), 4)
        lbl, coef = next(iter(p4.items()))
        pauli_of_coset[ci] = (lbl, qc_str(coef), coef)
    for ci in range(1, 256):
        if ci not in pauli_of_coset:
            low = (ci & -ci).bit_length() - 1
            rest = ci ^ (1 << low)
            lbl1, _, c1 = pauli_of_coset[1 << low]
            lbl2, _, c2 = pauli_of_coset[rest]
            lbl3, c3 = mul_4q_pauli(lbl1, c1, lbl2, c2)
            if mul_eta[1 << low][rest] == -1:
                c3 = qc_sub(QC_ZERO, c3)
            pauli_of_coset[ci] = (lbl3, qc_str(c3), c3)

    print(f"[t={time.time()-t0:.2f}s] Setup complete", flush=True)
    p1 = run_part1_kramers_mystery(ctx, P, PH, plus_idx, minus_idx, pauli_of_coset)
    print(f"[t={time.time()-t0:.2f}s] Part 1 complete", flush=True)
    p2 = run_part2_a3_nodal_topology(ctx, P, PH, plus_idx, minus_idx)
    elapsed = round(time.time() - t0, 3)

    results = {
        "runtime_seconds": elapsed,
        "part1_kramers_degeneracy_mechanism": p1,
        "part2_a3_nodal_topology": p2,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"\n=== RUN 1546 COMPLETE ({elapsed:.3f}s) ===")
    print("PART 1: D_matter^2 4-fold degeneracy mechanism:")
    print("  pauli_4q_P0_counts:", p1["pauli_4q_P0_counts"])
    print("  fixed_J_skew_dim:", p1["fixed_J_skew_dim"], "fixed_UV_dim:", p1["fixed_UV_dim"])
    print("  Weight function tests:")
    for wn, wv in p1["weight_function_tests"].items():
        print(f"    {wn:16s}: mult={wv['mult_pattern_k1']} BDB_paulis={wv['BDB_nonzero_pauli_count_k1']} B_paulis={wv['B_nonzero_pauli_count_k1']}")
    print("  pair_pauli_nonzero_before_grouping:", p1["pair_pauli_nonzero_before_grouping"])
    print("  surviving_paulis_sin (", p1["surviving_paulis_sin_count"], "):", p1["surviving_paulis_sin"])
    print("  surviving_paulis_Y_counts:", p1["surviving_paulis_Y_counts"])
    print("  commuting_3q_paulis_for_sin:", p1["commuting_3q_paulis_for_sin"])
    print("  kramers_pauli_U_for_sin:", p1["kramers_pauli_U_for_sin"])
    print("  alg_closure_of_surviving_sin_size:", p1["alg_closure_of_surviving_sin_size"])
    print("  rand_surviving_pauli_combo_eigs:", p1["rand_surviving_pauli_combo_eigs"])
    print("  MTM_sin_real_span_dim:", p1["MTM_sin_real_span_dim"], "Commutant_R_dim:", p1["Commutant_R_dim_of_MTM_sin"])
    print("  missing_9_paulis_from_Sym8:", p1["missing_9_paulis_from_Sym8"])
    print("  exact_theorem_verification:", p1["exact_theorem_verification"])

    print("\nPART 2: 3D A_3 Nodal Topology:")
    print("  V+ lines:", p2["V_plus_nodal_lines_count"], "crossings:", p2["V_plus_crossings_count"],
          "grid32 zeros (V+, V-):", p2["V_plus_grid32_zero_count"], p2["V_minus_grid32_zero_count"])
    print("  Berry phases V+ (first 3 lines):", [(b["axis"], b["samples"]) for b in p2["berry_phase_all_12_Vplus_lines"][:3]])
    print("  Storey-5 mass roots 4q Paulis:", p2["storey5_mass_roots_4q_paulis"])
    print("  A_3 delta gapped phase:", {k: v for k, v in p2["A3_delta_shift_gapped_phase"].items() if k != "sample_weyl_points"})
    print("  A_3 delta Weyl phase:", {k: v for k, v in p2["A3_delta_shift_weyl_phase"].items() if k != "sample_weyl_points"})
    print("  PF-breaking matter perturbations:", p2["PF_breaking_matter_perturbations"])


if __name__ == "__main__":
    main()
