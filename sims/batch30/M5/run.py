import sys
sys.dont_write_bytecode = True

import os
import sympy as sp

ROOT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
sys.path.insert(0, ROOT_DIR)

from physics.e8 import ROOTS, inner
from physics.labels import tick_frame_label

E_FK = [
    [1, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 0],
    [0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 1],
]

def fk_dot(a, b):
    return sum(a[i] * E_FK[i][j] * b[j] for i in range(8) for j in range(8))

def eps(a, b):
    return 1 if fk_dot(a, b) % 2 == 0 else -1

def sgm(r):
    return eps(r, tuple(-x for x in r))

def add_v(a, b):
    return tuple(a[i] + b[i] for i in range(8))

def neg_v(a):
    return tuple(-x for x in a)

PAIR_ORDER = [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
MOVER_ORDER = [(j, k) for j in range(5) for k in range(5) if j != k]

# Exact ordering from Batch29.TheNeutralTable matching {4,X} entrywise!
BATCH29_EDGES = {
    (2, 36): -1, (3, 32): -1, (5, 37): 1, (6, 33): 1, (7, 38): -1, (8, 34): -1,
    (12, 23): -1, (13, 22): -1, (15, 27): 1, (16, 26): 1, (17, 31): -1, (18, 30): -1,
    (22, 13): 1, (23, 12): 1, (26, 16): -1, (27, 15): -1, (30, 18): 1, (31, 17): 1,
    (32, 3): 1, (33, 6): -1, (34, 8): 1, (36, 2): 1, (37, 5): -1, (38, 7): 1,
}


def build_cert(name, A_int):
    """Given 40x40 sympy integer Matrix A_int of rank r, find exact integer rank factorization
    via pivot submatrix S = A[rows, cols]:
      d = det(S) != 0,
      adj = d * S^-1 (integer r x r),
      adj * S = d * I_r,
      d * A_int = A_int[:, cols] * (adj * A_int[rows, :])
    Wait: even cleaner! Store integer lists rows, cols (length r) and integer matrix adj (r x r)!
    Then Lean checks:
      1) adj * (A.submatrix rows cols) = d • 1_r (proves r <= rank A)
      2) (d : Q) • A = (U : Matrix 40 r Q) * (V : Matrix r 40 Q) where U = A.submatrix id cols,
         V = adj * A.submatrix rows id (proves rank A <= r because d != 0)!
    """
    rref_M, pivots = A_int.rref()
    cols = list(pivots)
    rk = len(cols)
    # Pivot rows via transpose RREF
    _, r_pivots = A_int[:, cols].T.rref()
    rows = list(r_pivots)
    assert len(rows) == rk
    S = A_int.extract(rows, cols)
    d = int(S.det())
    assert d != 0
    adj = S.adjugate()
    # Check adj * S == d * I_r
    assert adj * S == d * sp.eye(rk)
    U = A_int[:, cols]
    V = adj * A_int[rows, :]
    assert d * A_int == U * V
    ker = A_int.nullspace()
    # Convert kernel vectors to primitive integers
    ker_int = []
    for v in ker:
        denoms = [sp.fraction(x)[1] for x in v]
        lcm = sp.ilcm(*denoms)
        ker_int.append([int(x * lcm) for x in v])
    return {
        "name": name, "rank": rk, "rows": rows, "cols": cols,
        "d": d, "adj": [[int(adj[i, j]) for j in range(rk)] for i in range(rk)],
        "ker": ker_int,
    }


def main():
    labs = {r: tick_frame_label(r) for r in ROOTS}
    l0_by_pair = {labs[r].generation[1]: r for r, l in labs.items() if l.kind == "L" and l.charge == 0}
    lbar0_by_pair = {labs[r].generation[1]: r for r, l in labs.items() if l.kind == "Lbar" and l.charge == 0}
    mov_by_pair = {(labs[r].generation[1], labs[r].generation[2]): r for r, l in labs.items() if l.kind == "nu^c/singlet"}

    L0_list = [l0_by_pair[p] for p in PAIR_ORDER]
    Lbar0_list = [lbar0_by_pair[p] for p in PAIR_ORDER]
    # Note: in M5 probe earlier:
    # row 2 (L0 (0,3)) -> r(0,4); in BATCH29 row 2 -> col 36!
    # Notice Batch29's indices 20..29 are (-r(p,q)?? or +r(p,q))!
    # Wait: in Batch29, let's check both form(NEU, NEUC) and form(NEU, NEU):
    # First reorder movers to test exact Batch29 match:
    # Look at Batch29 edges for L0 and Lbar0:
    # 2 -> 36, 3 -> 32, 5 -> 37, 6 -> 33, 7 -> 38, 8 -> 34
    # 12 -> 23, 13 -> 22, 15 -> 27, 16 -> 26, 17 -> 31, 18 -> 30
    # So movers 20..29 have M[10..19, 20..29] and movers 30..39 have M[0..9, 30..39]!
    # Specifically, if rows = cols = L0_list + Lbar0_list + movers20,
    # earlier probe had:
    #   row 2 (L0 14) -> ('r', 0, 4) with -1 (Batch29 has col 36 with -1!)
    #   row 3 (L0 1X) -> ('r', 0, 3) with -1 (Batch29 has col 32 with -1!)
    #   row 5 (L0 24) -> ('r', 1, 4) with +1 (Batch29 has col 37 with +1!)
    #   row 6 (L0 2X) -> ('r', 1, 3) with +1 (Batch29 has col 33 with +1!)
    #   row 7 (L0 34) -> ('r', 2, 4) with -1 (Batch29 has col 38 with -1!)
    #   row 8 (L0 3X) -> ('r', 2, 3) with -1 (Batch29 has col 34 with -1!)
    #   row 12 (Lbar 14) -> ('r', 4, 0) with -1 (Batch29 has col 23 with -1!)
    #   row 13 (Lbar 1X) -> ('r', 3, 0) with -1 (Batch29 has col 22 with -1!)
    #   row 15 (Lbar 24) -> ('r', 4, 1) with +1 (Batch29 has col 27 with +1!)
    #   row 16 (Lbar 2X) -> ('r', 3, 1) with +1 (Batch29 has col 26 with +1!)
    #   row 17 (Lbar 34) -> ('r', 4, 2) with -1 (Batch29 has col 31 with -1!)
    #   row 18 (Lbar 3X) -> ('r', 3, 2) with -1 (Batch29 has col 30 with -1!)
    # Look at the 20..29 indices used: 22:(3,0), 23:(4,0), 26:(3,1), 27:(4,1), 30:(3,2), 31:(4,2), 32:(0,3), 33:(1,3), 34:(2,3), 36:(0,4), 37:(1,4), 38:(2,4)!
    # THAT'S LITERALLY `[(j, k) for k in range(5) for j in range(5) if j != k]` (col-major `(j, k)` ordered by `k` first, then `j`!)!!
    # Check:
    # k=0: j=1,2,3,4 -> indices 20:(1,0), 21:(2,0), 22:(3,0), 23:(4,0)!
    # k=1: j=0,2,3,4 -> 24:(0,1), 25:(2,1), 26:(3,1), 27:(4,1)!
    # k=2: j=0,1,3,4 -> 28:(0,2), 29:(1,2), 30:(3,2), 31:(4,2)!
    # k=3: j=0,1,2,4 -> 32:(0,3), 33:(1,3), 34:(2,3), 35:(4,3)!
    # k=4: j=0,1,2,3 -> 36:(0,4), 37:(1,4), 38:(2,4), 39:(3,4)!
    # MIND BLOWN!! Every single index 20..39 matches that exact order!
    movers_exact = [mov_by_pair[(j, k)] for k in range(5) for j in range(5) if j != k]
    states40 = L0_list + Lbar0_list + movers_exact

    def form_40(weights):
        A = sp.zeros(40, 40)
        phi = {}
        for k, w in enumerate(weights):
            if w != 0:
                phi[Lbar0_list[k]] = w
                phi[L0_list[k]] = w  # -sgm * w = +w
        for i, a in enumerate(states40):
            for j, b in enumerate(states40):
                if inner(a, b) == -1:
                    r = neg_v(add_v(a, b))
                    if r in phi:
                        A[i, j] = eps(a, b) * sgm(r) * phi[r]
        return A

    # 1. Verify exact entrywise equality to BATCH29_MAT!
    A_4X = form_40([0]*9 + [1])
    batch29_exact = sp.zeros(40, 40)
    for (i, j), v in BATCH29_EDGES.items():
        batch29_exact[i, j] = v
    matches_batch29 = (A_4X == batch29_exact)

    # 2. The 5 rank cases from CRY-1731!
    cases = [
        ("one_4X", [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
        ("tri_12_13_23", [1, 2, 0, 0, 3, 0, 0, 0, 0, 0]),
        ("tri_12_13_23_plus_4X", [1, 2, 0, 0, 3, 0, 0, 0, 0, 5]),
        ("two_disj_12_34", [2, 0, 0, 0, 0, 0, 0, 5, 0, 0]),
        ("all_ten_primes", [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]),
    ]

    certs = []
    out_lines = [f"matches_batch29_entrywise={matches_batch29}"]
    for cname, weights in cases:
        A = form_40(weights)
        c = build_cert(cname, A)
        certs.append(c)
        # Check L0 projection dimension AND full L0+Lbar0 projection!
        ker_M = sp.Matrix(c["ker"]).T if c["ker"] else sp.zeros(40, 0)
        L0_proj_rk = ker_M[:10, :].rank() if ker_M.cols else 0
        Lb0_proj_rk = ker_M[10:20, :].rank() if ker_M.cols else 0
        pure_L0_ker = sp.Matrix([[A[i, j] for i in range(10)] for j in range(40)]).nullspace()
        out_lines.append(
            f"case={cname}: rank={c['rank']}, null={len(c['ker'])}, "
            f"L0_proj_rk={L0_proj_rk}, Lb0_proj_rk={Lb0_proj_rk}, pure_L0_null={len(pure_L0_ker)}, "
            f"detS={c['d']}"
        )

    out_path = os.path.join(os.path.dirname(__file__), "out.txt")
    with open(out_path, "w") as f:
        f.write("\n".join(out_lines) + "\n")
    # Save JSON certs for generating Lean cleanly
    import json
    with open(os.path.join(os.path.dirname(__file__), "certs.json"), "w") as f:
        json.dump({
            "states40": [list(r) for r in states40],
            "L0": [list(r) for r in L0_list],
            "Lbar0": [list(r) for r in Lbar0_list],
            "certs": certs,
            "cases": cases,
        }, f)
    print("\n".join(out_lines))


if __name__ == "__main__":
    main()
