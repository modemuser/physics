"""C4: Three as the ring of three (W^10 and colour-blind order-3 elements)."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import numpy as np
import sympy as sp
from collections import Counter, defaultdict
from common import (
    ROOTS, INDEX, CARTAN, THETA, BVEC, W_STD, TL, OL, GN_MAT, OLD,
    PN, CHI_LIST, PAIRS, L0, LB0, MOV, act, neg, inner, inv_mat_int
)

def orbits_on(M, items):
    seen = set()
    orbs = []
    for x in items:
        if x in seen:
            continue
        orb = []
        cur = x
        while cur not in seen:
            seen.add(cur)
            orb.append(cur)
            cur = act(M, cur)
        orbs.append(orb)
    return orbs

def main():
    print("=== C4: W^10 AND COLOUR-BLIND ORDER-3 OBJECTS ===")
    M_sp = sp.Matrix(W_STD.tolist())
    cp = sp.factor(M_sp.charpoly().as_expr())
    print(f"W_STD charpoly: {cp}")
    W10 = np.linalg.matrix_power(W_STD, 10)
    print("Order of W_STD:", [k for k in range(1, 35) if np.array_equal(np.linalg.matrix_power(W_STD, k), np.eye(8, dtype=np.int64))])
    print("Order of W10:", [k for k in range(1, 10) if np.array_equal(np.linalg.matrix_power(W10, k), np.eye(8, dtype=np.int64))])

    print("\n1. W10 on the 5 chi / 5 places / BVEC:")
    print(f"  W_STD(BVEC) == BVEC? {act(W_STD, BVEC) == BVEC}")
    print(f"  W10(BVEC) == BVEC? {act(W10, BVEC) == BVEC}")
    for i, c in enumerate(CHI_LIST):
        print(f"  chi_{PN[i]} -> chi fixed? {act(W10, c) == c}")

    print("\n2. W10 on all 240 roots (orbits & by TL kind):")
    orbs = orbits_on(W10, ROOTS)
    sz_cnt = Counter(len(o) for o in orbs)
    print(f"  Orbit sizes on 240 roots: {dict(sz_cnt)} (fixed={sz_cnt[1]}, 3-cycles={sz_cnt[3]})")

    for k in ["e^c", "u^c", "nu^c/singlet", "d^c", "L", "Q", "X", "W", "gluon"]:
        ks = [r for r in ROOTS if TL[r].kind == k]
        k_orbs = orbits_on(W10, ks)
        k_sz = Counter(len(o) for o in k_orbs)
        # Also check if W10 stays inside TL kind k!
        preserves_kind = all(TL[act(W10, r)].kind == k for r in ks)
        # Check if colour-blind (maps same place? check if places preserved!)
        preserves_place = all(
            (TL[act(W10, r)].generation is not None and (lambda a,b: a == b)(
                sorted(TL[r].generation[1]) if TL[r].generation[0]=="2" else TL[r].generation[1],
                sorted(TL[act(W10, r)].generation[1]) if TL[act(W10, r)].generation[0]=="2" else TL[act(W10, r)].generation[1]
            ))
            for r in ks if TL[r].generation is not None and TL[act(W10, r)].generation is not None
        )
        print(f"  TL {k:13s} ({len(ks):2d}): preserves_kind={preserves_kind}, preserves_place={preserves_place}, orbit_sizes={dict(k_sz)}")

    print("\n3. W10 on the 10 neutral doublet roots L0 (and Lbar0):")
    l0_set = set(L0.values())
    for p in PAIRS:
        r = L0[p]
        im = act(W10, r)
        print(f"  L0{p}: TL_img=({TL[im].kind}, gen={TL[im].generation}), in_L0={im in l0_set}")

    print("\n4. W10 on the 4 null links of E12:")
    print("  W_STD lives in GL(8,Z) on E8; lifting trivially to E12 = E8 (+) U4 fixes all 4 null links n_1..n_4.")
    print("  (Wait: on E9/E12, node 9 adds a delta shift? On E8 roots + delta links, W10 on E8 acts as I on the 4 links.)")

    print("\n5. Compare with colour-blind order-3 elements in E8 (P3_tl and W7^4):")
    E_SIMPLE = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]
    def refl_mat(root):
        from common import sub, inner
        cols = [sub(E_SIMPLE[k], tuple(inner(E_SIMPLE[k], root)*x for x in root)) for k in range(8)]
        return np.array(cols, dtype=np.int64).T
    GN_INV = inv_mat_int(GN_MAT)
    P3_tl = GN_INV @ refl_mat(E_SIMPLE[6]) @ refl_mat(E_SIMPLE[7]) @ GN_MAT
    W7 = np.array([
        [0, -1, 0, 1, -1, 0, 0, 2],
        [0, -2, 1, 1, -1, 0, 0, 2],
        [1, -2, 0, 2, -2, 0, 0, 3],
        [0, -3, 1, 3, -3, 0, 0, 4],
        [0, -2, 1, 2, -3, 1, 0, 3],
        [0, -1, 1, 1, -2, 0, 1, 2],
        [0, 0, 1, 0, -1, 0, 0, 2],
        [0, 0, 0, 0, 0, 0, 0, 1]
    ], dtype=np.int64)
    W7_4 = np.linalg.matrix_power(W7, 4)

    for name, M in [("W10", W10), ("P3_tl", P3_tl), ("W7^4", W7_4)]:
        orbs_m = orbits_on(M, ROOTS)
        sz_m = Counter(len(o) for o in orbs_m)
        # Does it commute with colour (ckey preserved on coloured roots)?
        from common import ckey
        c_blind = all(ckey(act(M, r)) == ckey(r) for r in ROOTS if TL[r].kind in ("Q","u^c","d^c","X"))
        y_pres = all(TL[act(M, r)].Y == TL[r].Y and TL[act(M, r)].T3 == TL[r].T3 for r in ROOTS)
        print(f"  {name:6s}: 240_orbits={dict(sz_m)}, Y_T3_preserved={y_pres}, colour_key_preserved={c_blind}")

if __name__ == "__main__":
    main()
