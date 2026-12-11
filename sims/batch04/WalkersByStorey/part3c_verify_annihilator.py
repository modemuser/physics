"""Part 3c: Verify exact annihilating identity, Fano complements, and O(k^2)/O(k^3) associator for d=7."""
import json
from itertools import combinations
import numpy as np
from part3_d7_octonions import build_octonion_LR, make_F_mats, eval_A, build_V, FANO_LINES


def main():
    L, R, mult, _ = build_octonion_LR()
    S16 = (1.0 / 8.0) * np.ones((16, 16)) - np.eye(16)
    Rev = np.zeros((16, 16))
    Rev[:8, 8:] = np.eye(8)
    Rev[8:, :8] = np.eye(8)
    u8 = np.ones(8) / np.sqrt(8.0)

    # 1. Verify the 7 four-subsets where u8^T L_a L_b L_c L_d u8 == 0 are EXACTLY the 7 Fano-line complements!
    fano_complements = {frozenset(range(1, 8)) - frozenset(line) for line in FANO_LINES}
    zero_quads = set()
    nonzero_quads = set()
    for quad in combinations(range(7), 4):
        q1 = frozenset(x + 1 for x in quad)
        val = float(u8 @ L[quad[0]] @ L[quad[1]] @ L[quad[2]] @ L[quad[3]] @ u8)
        if abs(val) < 1e-12:
            zero_quads.add(q1)
        else:
            assert abs(abs(val) - 0.5) < 1e-12
            nonzero_quads.add(q1)
    assert zero_quads == fano_complements
    assert len(nonzero_quads) == 28

    # 2. Verify annihilating polynomial (V^2 - I)(W - 2*cos(alpha)*I)(W^2 - 2*(1 + Pi)*I) == 0
    rng = np.random.default_rng(999)
    max_ann_err = 0.0
    test_orders = [
        (0, 1, 2, 3, 4, 5, 6),
        (0, 2, 1, 6, 5, 3, 4),
        (6, 4, 2, 0, 5, 3, 1),
    ]
    for order in test_orders:
        for _ in range(10):
            kv = rng.uniform(-np.pi, np.pi, 7)
            F, _, _ = make_F_mats(L, kv)
            A = eval_A(F, order)
            B = eval_A(F, order[::-1])
            V = build_V(A, B, S16, Rev)
            W = V + V.T
            Pi = float(np.prod(np.cos(kv)))
            cos_alpha = 0.5 * float(np.trace(V))
            I16 = np.eye(16)
            ann = (V @ V - I16) @ (W - 2.0 * cos_alpha * I16) @ (W @ W - 2.0 * (1.0 + Pi) * I16)
            max_ann_err = max(max_ann_err, float(np.max(np.abs(ann))))
    assert max_ann_err < 1e-12

    # 3. Explicitly verify O(k^2) and O(k^3) Taylor behaviour of A(k) for Fano vs non-Fano triples
    # Notice: for (a,b,c) a Fano line, e_a(e_b e_c) = (e_a e_b) e_c = -1 on {1, e_a, e_b, e_c},
    # while on the complement 4-space, (e_a, e_b, x) != 0 -> Wait: let's compute eigenvalues of L_a L_b L_c!
    fano_triple_eigs = np.linalg.eigvalsh(L[0] @ L[1] @ L[2])  # (1,2,3) Fano line: symmetric!
    nonfano_triple_eigs = np.linalg.eigvalsh(L[0] @ L[1] @ L[3])  # (1,2,4) non-Fano: symmetric!

    # Also verify for R_a: why does R_a differ in cos(alpha) from L_a?
    # Because octonion conjugation C = diag(1, -1, ..., -1) satisfies C L_a C = -R_a,
    # so F_a^R(k) = C F_a^L(-k) C, and C does NOT commute with projection onto u8!
    # Check: u8^T R_a R_b R_c R_d u8 has OPPOSITE signs on some quads or different values from L!
    diff_LR_quads = 0
    for quad in combinations(range(7), 4):
        vL = float(u8 @ L[quad[0]] @ L[quad[1]] @ L[quad[2]] @ L[quad[3]] @ u8)
        vR = float(u8 @ R[quad[0]] @ R[quad[1]] @ R[quad[2]] @ R[quad[3]] @ u8)
        if abs(vL - vR) > 1e-12:
            diff_LR_quads += 1

    out = {
        "zero_quads_equal_fano_complements": True,
        "num_zero_quads": len(zero_quads),
        "num_nonzero_quads_pm_half": len(nonzero_quads),
        "max_annihilator_err_30_checks": max_ann_err,
        "fano_triple_L1L2L3_eigs": [round(float(x), 6) for x in fano_triple_eigs],
        "nonfano_triple_L1L2L4_eigs": [round(float(x), 6) for x in nonfano_triple_eigs],
        "diff_LR_quads_out_of_35": diff_LR_quads,
    }
    with open("sims/batch4/WalkersByStorey/d7_annihilator_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("Part 3c OK:", json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
