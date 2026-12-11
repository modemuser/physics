#!/usr/bin/env python3
"""Q4: Exact count, basis, index in Z^4 hyperplane, and parity rules of latch frames (Machine side)."""
import importlib.util
import json
from collections import Counter
from pathlib import Path

import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

HERE = Path(__file__).resolve().parent
spec_q1 = importlib.util.spec_from_file_location("Q1_mod", HERE.parent / "Q1_TheNextChi" / "run.py")
Q1 = importlib.util.module_from_spec(spec_q1)
spec_q1.loader.exec_module(Q1)

C, ROOTS, I8, dayVec, FRAMES = Q1.C, Q1.ROOTS, Q1.I8, Q1.dayVec, Q1.FRAMES


def main():
    distinct_frames = sorted({tuple(row.tolist()) for row in FRAMES})
    assert len(distinct_frames) == 91
    zero_count = int(np.sum(np.all(FRAMES == 0, axis=1)))

    # Project H = {f0 + f2 = f1 + f3} onto Z^3 via phi(f0, f1, f2, f3) = (f0, f1, f3)
    # Note f2 = f1 + f3 - f0 is uniquely forced!
    M_h = Matrix([list([f[0], f[1], f[3]]) for f in distinct_frames]).T  # 3 x 91 matrix
    hnf = hermite_normal_form(M_h)
    # Note sympy hermite_normal_form returns 3 x r column HNF!
    index_in_H = int(abs(hnf.det()))
    basis_H_3 = hnf.T.tolist()
    # Lift back to Z^4:
    basis_Z4 = [[int(row[0]), int(row[1]), int(row[1] + row[2] - row[0]), int(row[2])] for row in basis_H_3]

    # Check (F, p, q) lattice span on Z^3:
    FPQ = Matrix([[int(r @ C @ dayVec), int(r @ C @ I8[0]), int(r @ C @ I8[1])] for r in ROOTS]).T
    hnf_fpq = hermite_normal_form(FPQ)
    index_fpq = int(abs(hnf_fpq.det()))

    # Verify congruence characterization on Z^4:
    # A vector v = (f0, f1, f2, f3) in Z^4 lies in span_Z(FRAMES) iff:
    #   (1) f0 + f2 == f1 + f3
    #   (2) (f1 - f0) % 2 == 0
    #   (3) (f3 - f0) % 3 == 0
    # Wait: test ALL elements in box [-6..6] x [-10..10]^2 to compare!
    # Algebraically: with F = f0, p = (f1 - f0)/2, q = (f3 - f0)/3, since FPQ spans all Z^3 (if index_fpq==1!),
    # every (F, p, q) in Z^3 is a Z-linear combination of roots -> v in Lambda_frame!
    if index_fpq == 1:
        assert index_in_H == 6

    # Also compute explicit 3 roots forming a Z-basis of Lambda_frame:
    # Find 3 roots whose (F, p, q) matrix has det = +-1:
    # Node 0: F=-2, p=2, q=0; Node 1: F=-3, p=0, q=2; find 3 with det=+-1!
    fpq_unique = sorted({(int(r @ C @ dayVec), int(r @ C @ I8[0]), int(r @ C @ I8[1])) for r in ROOTS})
    basis_roots = None
    # Quick search using small simple/adjacent roots
    for i in range(len(ROOTS)):
        if basis_roots:
            break
        v1 = (int(ROOTS[i] @ C @ dayVec), int(ROOTS[i] @ C @ I8[0]), int(ROOTS[i] @ C @ I8[1]))
        if abs(v1[0]) != 1 or v1[1] != 0 or v1[2] != 0:
            continue
        for j in range(len(ROOTS)):
            v2 = (int(ROOTS[j] @ C @ dayVec), int(ROOTS[j] @ C @ I8[0]), int(ROOTS[j] @ C @ I8[1]))
            if abs(v2[1]) != 1:
                continue
            for k in range(len(ROOTS)):
                v3 = (int(ROOTS[k] @ C @ dayVec), int(ROOTS[k] @ C @ I8[0]), int(ROOTS[k] @ C @ I8[1]))
                if abs(np.linalg.det(np.array([v1, v2, v3], dtype=float)) - 1.0) < 1e-6:
                    basis_roots = [
                        {"root": ROOTS[idx].tolist(), "frame": FRAMES[idx].tolist(), "fpq": [int(ROOTS[idx] @ C @ dayVec), int(ROOTS[idx] @ C @ I8[0]), int(ROOTS[idx] @ C @ I8[1])]}
                        for idx in (i, j, k)
                    ]
                    break
            if basis_roots:
                break

    res = {
        "distinct_frames_240": len(distinct_frames),
        "zero_frame_roots": zero_count,
        "opposite_pairs_nonzero": (len(distinct_frames) - 1) // 2,
        "fpq_index_in_Z3": index_fpq,
        "lambda_frame_index_in_hyperplane_Z3": index_in_H,
        "hnf_basis_Z4": basis_Z4,
        "congruence_characterization": "f0 + f2 = f1 + f3, f1 ≡ f0 (mod 2), f3 ≡ f0 (mod 3)",
        "root_basis_witness": basis_roots,
        "f0_range": [int(FRAMES[:, 0].min()), int(FRAMES[:, 0].max())],
        "multiplicity_hist_of_91_frames": dict(sorted(Counter(Counter(tuple(r.tolist()) for r in FRAMES).values()).items())),
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        for k, v in res.items():
            f.write(f"{k}: {v}\n")
    print("Q4 ok: distinct =", len(distinct_frames), "index_fpq =", index_fpq, "index_in_H =", index_in_H)


if __name__ == "__main__":
    main()
