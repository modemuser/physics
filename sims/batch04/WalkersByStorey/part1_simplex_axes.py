"""Part 1: Simplex geometry & orthogonal balanced splits (axes) for E_{9+d}, d = 1..8."""
import json
from itertools import combinations
import numpy as np
import sympy as sp


def cartan_E(n: int) -> sp.Matrix:
    """Bourbaki-ordered E_n Cartan matrix (0..7 = E8, 8..n-1 = tail)."""
    # E8 edges in Bourbaki numbering (0-indexed):
    # 0-2, 1-3, 2-3, 3-4, 4-5, 5-6, 6-7
    G = sp.eye(n) * 2
    edges = [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
    for i in range(7, n - 1):
        edges.append((i, i + 1))
    for i, j in edges:
        G[i, j] = -1
        G[j, i] = -1
    return G


def null_links(d: int) -> list[sp.Matrix]:
    """d+1 forward null vectors n_0..n_d in Z^{9+d} orthogonal to E8."""
    n = 9 + d
    theta = [2, 3, 4, 6, 5, 4, 3, 2]
    links = []
    for j in range(d + 1):
        vec = list(theta) + [1] * (j + 1) + [0] * (d - j)
        assert len(vec) == n
        links.append(sp.Matrix(vec))
    return links


def hadamard_8_fano():
    """Return 8x8 Walsh-Hadamard matrix indexed by F_2^3 = 0..7 (0 = identity 1, 1..7 = e_1..e_7)."""
    H = np.zeros((8, 8), dtype=int)
    for a in range(8):
        for j in range(8):
            # parity of bitwise AND
            H[a, j] = (-1) ** (bin(a & j).count("1"))
    return H


def main():
    results = {"storeys": {}, "d7_fano_splits": {}, "obstruction_splits": {}}

    for d in range(1, 9):
        n = 9 + d
        q = d + 1
        G = cartan_E(n)
        links = null_links(d)

        # Verify E8 orthogonality
        for j, nj in enumerate(links):
            gv = G * nj
            for k in range(8):
                assert gv[k] == 0, f"d={d}, j={j}, k={k} not orthogonal to E8"

        # Gram matrix of links
        gram = sp.Matrix(q, q, lambda i, j: (links[i].T * G * links[j])[0, 0])
        expected_gram = sp.eye(q) - sp.ones(q, q)
        assert gram == expected_gram
        det_gram = int(gram.det())
        assert det_gram == -d

        # Time vector w = sum n_j
        w = sum(links, sp.zeros(n, 1))
        w_sq = int((w.T * G * w)[0, 0])
        assert w_sq == -d * (d + 1)

        # Space projections s_j = n_j - w / (d + 1)
        s_vecs = [nj - sp.Rational(1, q) * w for nj in links]
        for sj in s_vecs:
            assert (sj.T * G * w)[0, 0] == 0

        space_gram = sp.Matrix(q, q, lambda i, j: (s_vecs[i].T * G * s_vecs[j])[0, 0])
        for i in range(q):
            for j in range(q):
                if i == j:
                    assert space_gram[i, j] == sp.Rational(d, q)
                else:
                    assert space_gram[i, j] == sp.Rational(-1, q)

        # Verify completeness sum_j s_j (x) s_j = I_d on space subspace (simple roots alpha_{9}..alpha_{8+d})
        # Simple roots of A_d inside M_d: e_{9+a} = n_{a+1} - n_a = s_{a+1} - s_a
        # Orthonormal basis of space subspace via Gram-Schmidt on s_0 - s_1, ...
        # Equivalent check: for any v in span{s_0..s_d}, sum_j (v . s_j) s_j == v !
        for i in range(q):
            reconstructed = sum((space_gram[i, j] * s_vecs[j] for j in range(q)), sp.zeros(n, 1))
            assert reconstructed == s_vecs[i]

        # Check eigenvalues of G (signature (n-1, 1) -> complement has signature (d, 1))
        eigs_G = np.linalg.eigvalsh(np.array(G.tolist(), dtype=float))
        n_neg = int(np.sum(eigs_G < -1e-9))
        n_pos = int(np.sum(eigs_G > 1e-9))
        assert n_neg == 1 and n_pos == n - 1

        results["storeys"][str(d)] = {
            "E_n": n,
            "q_forward_links": q,
            "total_links": 2 * q,
            "det_link_gram": det_gram,
            "w_sq": w_sq,
            "space_norm_sq": str(sp.Rational(d, q)),
            "space_offdiag": str(sp.Rational(-1, q)),
            "cos_simplex_angle": str(sp.Rational(-1, d)),
            "cartan_signature": [n_pos, n_neg],
            "completeness_sum_sj_outer_sj_eq_Id": True,
        }

    # Check balanced (q/2, q/2) splits and mutual orthogonality for d = 1..8
    for d in range(1, 9):
        q = d + 1
        G = cartan_E(9 + d)
        links = null_links(d)
        w = sum(links, sp.zeros(9 + d, 1))
        s_vecs = [nj - sp.Rational(1, q) * w for nj in links]

        if q % 2 == 1:
            results["obstruction_splits"][str(d)] = {
                "q": q,
                "balanced_split_exists": False,
                "reason": "q = d + 1 is odd, so no balanced (q/2, q/2) partition exists",
            }
            continue

        half = q // 2
        # Enumerate balanced sign vectors u in {+1, -1}^q with u[0] = +1 and sum(u) = 0
        splits = []
        for pos_idx in combinations(range(1, q), half - 1):
            u = [-1] * q
            u[0] = 1
            for idx in pos_idx:
                u[idx] = 1
            splits.append(u)

        # Pairwise inner products in the 1 - J metric (x_a = sum u_{a,j} s_j = sum u_{a,j} n_j)
        # Note x_a . x_b = u_a^T (1 - J) u_b = u_a . u_b since sum(u_a) = sum(u_b) = 0
        ip_set = set()
        orth_pairs = 0
        for i in range(len(splits)):
            for j in range(i + 1, len(splits)):
                ip = sum(splits[i][k] * splits[j][k] for k in range(q))
                ip_set.add(ip)
                if ip == 0:
                    orth_pairs += 1

        results["obstruction_splits"][str(d)] = {
            "q": q,
            "balanced_split_exists": True,
            "num_balanced_splits": len(splits),
            "pairwise_inner_products": sorted(ip_set),
            "num_orthogonal_pairs": orth_pairs,
        }

    # Explicit d = 7 Walsh / Fano (4, 4) splits on {1, e_1..e_7}
    # Use standard octonion XOR multiplication: e_a * e_b = +- e_{a^b}
    # Specifically, take standard Fano lines matching XOR in F_2^3\{0}:
    # (1,2,3), (1,4,5), (1,6,7), (2,4,6), (2,7,5), (3,4,7), (3,5,6)
    fano_lines = [
        (1, 2, 3),
        (1, 4, 5),
        (1, 6, 7),
        (2, 4, 6),
        (2, 7, 5),
        (3, 4, 7),
        (3, 5, 6),
    ]
    H8 = hadamard_8_fano()
    G16 = cartan_E(16)
    links16 = null_links(7)
    w16 = sum(links16, sp.zeros(16, 1))
    s16 = [nj - sp.Rational(1, 8) * w16 for nj in links16]

    axis_vecs = []
    split_descriptions = []
    for a in range(1, 8):
        u = [int(H8[a, j]) for j in range(8)]
        assert sum(u) == 0
        xa = sum((u[j] * s16[j] for j in range(8)), sp.zeros(16, 1))
        # Also verify xa == sum u[j] n_j
        xa_n = sum((u[j] * links16[j] for j in range(8)), sp.zeros(16, 1))
        assert xa == xa_n
        axis_vecs.append(xa)
        pos_group = [j for j in range(8) if u[j] == 1]
        neg_group = [j for j in range(8) if u[j] == -1]
        split_descriptions.append({"axis": a, "pos_4": pos_group, "neg_4": neg_group, "u": u})

    axis_gram = sp.Matrix(7, 7, lambda i, j: (axis_vecs[i].T * G16 * axis_vecs[j])[0, 0])
    assert axis_gram == 8 * sp.eye(7)

    # Verify inverse formula s_j = (1/8) sum_{a=1}^7 u_{a,j} x_a
    for j in range(8):
        rec = sp.Rational(1, 8) * sum((int(H8[a, j]) * axis_vecs[a - 1] for a in range(1, 8)), sp.zeros(16, 1))
        assert rec == s16[j]

    # Note: in F_2^3, for each a in 1..7, pos_group = {j : <a, j> = 0} is a 2-plane in F_2^3,
    # whose nonzero elements form a Fano line! Verify each pos_group\{0} is a Fano line (dual Fano)!
    fano_sets = [frozenset(line) for line in fano_lines]
    dual_lines = []
    for desc in split_descriptions:
        nonzero_pos = frozenset(idx for idx in desc["pos_4"] if idx != 0)
        assert nonzero_pos in fano_sets
        dual_lines.append(sorted(nonzero_pos))

    results["d7_fano_splits"] = {
        "axis_gram_diagonal": 8,
        "mutually_orthogonal": True,
        "equal_length_sq": 8,
        "unit_orthonormal_norm": "1/sqrt(8) * x_a, so |s_j|^2 = 7 * (1/8) = 7/8",
        "splits": split_descriptions,
        "dual_fano_lines_on_pos4": dual_lines,
        "note": "Each Walsh axis u_a puts 1 and the 3 units of a Fano line (a quaternion subalgebra!) on +1, and the complementary 4 units on -1.",
    }

    with open("sims/batch4/WalkersByStorey/simplex_results.json", "w") as f:
        json.dump(results, f, indent=2)
    print("Part 1 OK: simplex_results.json written.")
    print("Storeys d=1..8 dets:", {d: v["det_link_gram"] for d, v in results["storeys"].items()})
    print("Split orthogonality check:", results["obstruction_splits"])
    print("d=7 Fano/Walsh Gram == 8 * I_7:", True)


if __name__ == "__main__":
    main()
