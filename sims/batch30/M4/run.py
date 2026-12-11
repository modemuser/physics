import sys
sys.dont_write_bytecode = True

import os
from collections import deque
import numpy as np

ROOT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
sys.path.insert(0, ROOT_DIR)

from physics.e8 import CARTAN, I8, ROOTS, inner, reflection
from physics.labels import tick_frame_label

CHI_FIVE = [
    (-1, -1, -2, -3, -2, -1, 0, 0),
    (0, -1, -1, -2, -1, 0, 0, 0),
    (0, 0, 0, -1, 0, 0, 0, 0),
    (-1, -2, -3, -5, -4, -3, -2, -1),
    (-1, -2, -2, -4, -3, -2, -1, 0),
]

W_MAT = np.array([
    [0, -1, -2, 1, 1, 0, 0, 0],
    [0, -3, -2, 2, 1, 0, 0, 0],
    [1, -3, -4, 3, 1, 0, 0, 0],
    [0, -5, -5, 5, 1, 0, 0, 0],
    [0, -4, -4, 4, 0, 1, 0, 0],
    [0, -3, -3, 3, 0, 0, 1, 0],
    [0, -2, -2, 2, 0, 0, 0, 1],
    [0, -1, -1, 1, 0, 0, 0, 0],
], dtype=np.int64)


def main():
    labs = {r: tick_frame_label(r) for r in ROOTS}
    gluons = [r for r, l in labs.items() if l.kind == "gluon"]
    ws = [r for r, l in labs.items() if l.kind == "W"]
    ecs = [r for r, l in labs.items() if l.kind == "e^c"]
    movers = [r for r, l in labs.items() if l.kind == "nu^c/singlet"]

    assert set(ecs) == set(CHI_FIVE), f"e^c mismatch: {ecs}"
    # Extract 10 positive mover roots chiFive[j] - chiFive[k] for j < k
    diffs = []
    for j in range(5):
        for k in range(j + 1, 5):
            d = tuple(CHI_FIVE[j][c] - CHI_FIVE[k][c] for c in range(8))
            assert inner(d, d) == 2
            assert d in ROOTS
            assert labs[d].kind == "nu^c/singlet"
            diffs.append((j, k, d))

    # Orthogonality with gluons and W
    gluon_orth = all(inner(d, g) == 0 for _, _, d in diffs for g in gluons)
    w_orth = all(inner(d, w) == 0 for _, _, d in diffs for w in ws)

    # Reflections for the 4 adjacent transpositions (0,1), (1,2), (2,3), (3,4)
    adj_roots = [tuple(CHI_FIVE[k][c] - CHI_FIVE[k + 1][c] for c in range(8)) for k in range(4)]
    adj_mats = [reflection(m) for m in adj_roots]
    all_mover_mats = [reflection(d) for _, _, d in diffs]

    # BFS over adj_mats
    def key(M):
        return tuple(int(x) for x in M.flatten())

    seen = {key(I8): (I8.copy(), ())}
    q = deque([key(I8)])
    while q:
        k = q.popleft()
        M, w = seen[k]
        for i, G in enumerate(adj_mats):
            M2 = G @ M
            k2 = key(M2)
            if k2 not in seen:
                seen[k2] = (M2, w + (i,))
                q.append(k2)

    # Check closed under all 10 mover reflections
    all10_closed = all(key(G @ M) in seen for M, _ in seen.values() for G in all_mover_mats)

    # Permutations on CHI_FIVE
    chi_map = {CHI_FIVE[i]: i for i in range(5)}
    perms = set()
    for M, _ in seen.values():
        p = tuple(chi_map[tuple(int(x) for x in (M @ np.array(CHI_FIVE[i], dtype=np.int64)))] for i in range(5))
        perms.add(p)

    # W^6 check
    W6 = np.linalg.matrix_power(W_MAT, 6)
    kW6 = key(W6)
    w6_in = kW6 in seen
    w6_word = seen[kW6][1] if w6_in else None
    w6_perm = tuple(chi_map[tuple(int(x) for x in (W6 @ np.array(CHI_FIVE[i], dtype=np.int64)))] for i in range(5))

    out_path = os.path.join(os.path.dirname(__file__), "out.txt")
    with open(out_path, "w") as f:
        f.write(f"gluons={len(gluons)}, W={len(ws)}, eC={len(ecs)}, movers={len(movers)}\n")
        f.write(f"all_10_diffs_in_movers={len(diffs) == 10 and len(movers) == 20}\n")
        f.write(f"gluon_orth={gluon_orth}, w_orth={w_orth}\n")
        f.write(f"adj_group_order={len(seen)}, all10_closed={all10_closed}\n")
        f.write(f"distinct_S5_perms={len(perms)}\n")
        f.write(f"W6_in_group={w6_in}, W6_word={w6_word}, W6_perm={w6_perm}\n")
        f.write(f"max_word_len={max(len(w) for _, w in seen.values())}\n")
        f.write("gluons:\n")
        for g in sorted(gluons):
            f.write(f"  {list(g)}\n")
        f.write("W_roots:\n")
        for w_ in sorted(ws):
            f.write(f"  {list(w_)}\n")
        f.write("words:\n")
        words_sorted = sorted((w for _, w in seen.values()), key=lambda x: (len(x), x))
        for w in words_sorted:
            f.write(f"  {list(w)}\n")

    print(open(out_path).read().splitlines()[:8])


if __name__ == "__main__":
    main()
