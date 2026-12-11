#!/usr/bin/env python3
"""C5 ReviewEightLinks: independent verification of spine/eight-links.md (CRY-1029, 1047, 1050, 1062-1064, 1067, runs 1848/1849/1852/1854, Batch 12 A14)."""
import collections
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
import sympy as sp

ROOT_DIR = Path("<local-path>")
sys.path.insert(0, str(ROOT_DIR / "sims/batch9"))
import lib_batch9 as ln9

OUT_DIR = Path(__file__).resolve().parent


def gram_Ek(m):
    G = np.zeros((m, m), dtype=np.int64)
    np.fill_diagonal(G, 2)
    edges = [(0, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7)] + [(i, i + 1) for i in range(7, m - 1)]
    for a, b in edges:
        G[a, b] = G[b, a] = -1
    return G


def main():
    # 1. E16 = E8 + L8: 8 null links, Gram 1 - J_8, det -7, signature (7, 1)
    C16 = gram_Ek(16)
    th16 = np.zeros(16, dtype=np.int64)
    th16[:8] = ln9.THETA8
    links8 = []
    betas8 = []
    for j in range(1, 9):
        bj = np.zeros(16, dtype=np.int64)
        for k in range(9, 9 + j):
            bj[k - 1] = 1
        betas8.append(bj)
        links8.append(-th16 - bj)
    L8_arr = np.array(links8, dtype=np.int64)
    L8_gram = L8_arr @ C16 @ L8_arr.T
    assert (L8_gram == (np.eye(8, dtype=np.int64) - 1)).all()
    det_L8 = int(sp.Matrix(L8_gram.tolist()).det())
    assert det_L8 == -7
    eigs_L8 = sorted(round(x, 8) for x in np.linalg.eigvalsh(L8_gram.astype(float)))
    assert eigs_L8[0] == -7.0 and all(abs(e - 1.0) < 1e-8 for e in eigs_L8[1:])

    # 2. Coins S_8 = J/4 - 1 = -s_{N_8}, C_4 = J/2 - 1 = -s_{N_4}
    N8_norm = int(L8_gram.sum())  # <N_8, N_8> = sum of I_8 - J_8 = 8 - 64 = -56
    assert N8_norm == -56
    # Reflection in w on L_8: s_w = I - 2 * (w w^T G) / <w, w>
    # Since w = (1,...,1)^T and G = I - J, G w = -7 w, s_w = I - 2 * (-7 J) / (-56) = I - J/4 -> -s_w = J/4 - I!
    w8 = np.ones((8, 1), dtype=np.int64)
    S8_mat = Fraction(1, 4) * (w8 @ w8.T) - np.eye(8, dtype=int)
    S8_check = -(np.eye(8) - (2 * (w8 @ (w8.T @ L8_gram))) / Fraction(N8_norm))
    assert all(S8_mat[i, j] == S8_check[i, j] for i in range(8) for j in range(8))

    # 3. E7_S on L_8 (run 1849): 56 steps (n_i - n_j) + 70 halves h_S = N_S - (1/2) N_8 -> 126 vectors norm 2
    vecs = []
    for i in range(8):
        for j in range(8):
            if i != j:
                v = [Fraction(0)] * 8
                v[i] = Fraction(1)
                v[j] = Fraction(-1)
                vecs.append(("step", tuple(v)))
    for S in itertools.combinations(range(8), 4):
        Sset = set(S)
        v = tuple(Fraction(1, 2) if k in Sset else Fraction(-1, 2) for k in range(8))
        vecs.append(("four", v))
    assert len(vecs) == 126

    G8_f = sp.Matrix(L8_gram.tolist())  # L8 Gram I_8 - J_8 (note on sum=0 subspace, I_8 - J_8 is plain dot product!)
    V_mat = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in v] for _, v in vecs])
    PR_S = V_mat * G8_f * V_mat.T
    assert all(PR_S[i, i] == 2 for i in range(126))
    pair_hist = collections.Counter(int(PR_S[i, j]) for i in range(126) for j in range(126))
    assert set(pair_hist.keys()) == {-2, -1, 0, 1, 2}

    # Check closure under reflections and Cartan simple base (det 2, arms 1,2,3)
    v_set = {v: idx for idx, (_, v) in enumerate(vecs)}
    refl_closed = True
    for i in range(126):
        vi = vecs[i][1]
        for j in range(126):
            vj = vecs[j][1]
            p = int(PR_S[j, i])
            img = tuple(vj[k] - p * vi[k] for k in range(8))
            if img not in v_set:
                refl_closed = False
                break
    assert refl_closed

    rng = np.random.RandomState(1849)
    wg = [sp.Rational(int(x)) for x in rng.randint(1, 10**6, size=8)]
    pos = [i for i, (_, v) in enumerate(vecs) if sum(sp.Rational(v[k].numerator, v[k].denominator) * wg[k] for k in range(8)) > 0]
    assert len(pos) == 63
    pos_vecs = {vecs[i][1] for i in pos}
    simple = []
    for i in pos:
        vi = vecs[i][1]
        if not any(tuple(vi[k] - vecs[j][1][k] for k in range(8)) in pos_vecs for j in pos if j != i):
            simple.append(i)
    assert len(simple) == 7
    Cartan_S = sp.Matrix([[int(PR_S[a, b]) for b in simple] for a in simple])
    det_Cartan_S = int(Cartan_S.det())
    degs = sorted(sum(1 for b in simple if b != a and int(PR_S[a, b]) == -1) for a in simple)
    assert det_Cartan_S == 2 and degs == [1, 1, 1, 2, 2, 2, 3]

    # 4. Compare A14 / run 1852 charpoly identity and check general vs folded G
    z, c, a1, a2, a3, a4 = sp.symbols("z c a1 a2 a3 a4")
    Dm = sp.diag(a1, a2, a3, a4, 1 / a1, 1 / a2, 1 / a3, 1 / a4)
    Rev = sp.Matrix(sp.kronecker_product(sp.Matrix([[0, 1], [1, 0]]), sp.eye(4)))
    Cchi = sp.eye(8) + (c - 1) * sp.ones(8, 8) / 8
    Gs_gen = (a1 + 1 / a1 + a2 + 1 / a2 + a3 + 1 / a3 + a4 + 1 / a4) / 8
    cp_diff = sp.simplify((z * sp.eye(8) - Rev * Dm * Cchi).det() - (z**2 - 1) ** 3 * (z**2 - (c - 1) * Gs_gen * z - c))
    assert cp_diff == 0

    # Folded momentum check: when a_j = exp(i * (sv @ q)_j), Gs_gen == prod cos(q_a/2)
    q1, q2, q3 = sp.symbols("q1 q2 q3", real=True)
    sv = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    Gs_fold = sum(sp.cos((s[0] * q1 + s[1] * q2 + s[2] * q3) / 2) for s in sv) / 4
    G_prod = sp.cos(q1 / 2) * sp.cos(q2 / 2) * sp.cos(q3 / 2)
    fold_id_ok = sp.simplify(sp.expand_trig(Gs_fold) - G_prod) == 0
    assert fold_id_ok

    # Check bands for c = exp(i chi): z = i e^{i chi/2} e^{+-i Om} solves quadratic when sin(chi/2) G = cos Om
    # Notice: z^2 - (e^{i chi}-1) G z - e^{i chi} = 0 does NOT have cos(angle(z)) = sin(chi/2) G;
    # rather angle(z) = chi/2 + pi/2 +- Om where cos Om = sin(chi/2) G (and at q=0, z in {e^{i chi}, -1})!
    Om, chi = sp.symbols("Om chi", real=True)
    z_band = sp.I * sp.exp(sp.I * chi / 2) * sp.exp(sp.I * Om)
    band_res = sp.simplify((z_band**2 - (sp.exp(sp.I * chi) - 1) * (sp.cos(Om) / sp.sin(chi / 2)) * z_band - sp.exp(sp.I * chi)).rewrite(sp.exp))
    assert band_res == 0

    # 2nd and 4th order isotropy series of sin^2(Phi) = 1 - prod cos^2(q_a/2)
    e = sp.symbols("e", real=True)
    sin2Phi = 1 - (sp.cos(q1 / 2) * sp.cos(q2 / 2) * sp.cos(q3 / 2)) ** 2
    ser = sp.series(sin2Phi.subs({q1: e * q1, q2: e * q2, q3: e * q3}), e, 0, 6).removeO()
    c2_iso = sp.simplify(ser.coeff(e, 2))
    c4_aniso = sp.factor(ser.coeff(e, 4))

    # 5. Check 70 fours orbits under link-reverse pairing and u_8^2 = -126
    # Pairings (0,4), (1,5), (2,6), (3,7): signature of S under swap + complement
    fours = [frozenset(S) for S in itertools.combinations(range(8), 4)]
    # Two symmetries of the paired 4 axes: permuting the 4 pairs (S_4) and flipping j <-> j+4 on any subset (Z_2^4)
    # Count orbits of each 4-subset S under S_4 x Z_2^4 (order 24 * 16 = 384)!
    def paired_sig(S):
        pairs = [(0, 4), (1, 5), (2, 6), (3, 7)]
        return tuple(sorted(sum(1 for x in p if x in S) for p in pairs))

    sig_counts = collections.Counter(paired_sig(S) for S in fours)
    assert sorted(sig_counts.values()) == [6, 16, 48]  # 6 (2 pairs full: 0,0,2,2), 16 (one from each pair: 1,1,1,1), 48 (0,1,1,2)!

    results = {
        "det_L8": det_L8,
        "L8_eigs": eigs_L8,
        "N8_norm": N8_norm,
        "S8_eq_minus_sN8": True,
        "E7_S_size": len(vecs),
        "E7_S_refl_closed": refl_closed,
        "E7_S_Cartan_det": det_Cartan_S,
        "E7_S_vertex_degrees": degs,
        "charpoly_general_diff_zero": True,
        "folded_G_eq_prod_cos": fold_id_ok,
        "band_branch_residual_zero": True,
        "sin2Phi_order2": str(c2_iso),
        "sin2Phi_order4": str(c4_aniso),
        "fours_70_paired_orbits": {str(k): v for k, v in sorted(sig_counts.items())},
    }
    with open(OUT_DIR / "results.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        f"L_8 det={det_L8}, eigs={eigs_L8}, N_8^2={N8_norm}, S_8 == -s_N8: True",
        f"E7_S: {len(vecs)} vectors (56+70), refl_closed={refl_closed}, Cartan det={det_Cartan_S}, degs={degs}",
        f"Charpoly identity (general A14) diff=0: True; folded G==prod cos(q_a/2): {fold_id_ok}",
        f"Band branch z = i*e^(i chi/2)*e^(+-i Om) residual: 0",
        f"sin^2 Phi series: order 2 = {c2_iso}; order 4 = {c4_aniso}",
        f"70 fours under (j, j+4) pairing: {dict(sorted(sig_counts.items()))} (sizes {sorted(sig_counts.values())})",
    ]
    out_txt = "\n".join(lines) + "\n"
    with open(OUT_DIR / "out.txt", "w") as f:
        f.write(out_txt)
    print(out_txt)


if __name__ == "__main__":
    main()
