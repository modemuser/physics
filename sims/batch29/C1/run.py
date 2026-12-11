"""C1: Five minus two, in full. Exact integer/Fraction arithmetic."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import itertools
import numpy as np
from collections import Counter, defaultdict
from common import (
    ROOTS, INDEX, CARTAN, THETA, ZERO, W_STD, BVEC, TL, OL, GN_MAT, OLD,
    PN, IDX, CHI_LIST, CHI, MOV, PAIRS, L0, LB0,
    add, sub, places, cls, act, neg, inner, inv_mat_int,
)

E_SIMPLE = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]

def refl_mat(root):
    cols = []
    for k in range(8):
        ek = E_SIMPLE[k]
        img = sub(ek, tuple(inner(ek, root) * x for x in root))
        cols.append(img)
    # act(M, v) uses M @ v, so column k is M @ e_k
    return np.array(cols, dtype=np.int64).T

def act_tup(M, v):
    return act(M, v)

def group_generate(gens):
    I = np.eye(8, dtype=np.int64)
    seen = {tuple(I.flatten()): I}
    queue = [I]
    while queue:
        cur = queue.pop()
        for g in gens:
            nxt = cur @ g
            key = tuple(nxt.flatten())
            if key not in seen:
                seen[key] = nxt
                queue.append(nxt)
    return list(seen.values())

def mat_order(M):
    cur = np.eye(8, dtype=np.int64)
    for k in range(1, 61):
        cur = cur @ M
        if np.array_equal(cur, np.eye(8, dtype=np.int64)):
            return k
    return None

def mat_perm_on_chi(M):
    """If M maps CHI_LIST onto CHI_LIST (or +-CHI_LIST), describe it."""
    imgs = [act(M, c) for c in CHI_LIST]
    if all(im in CHI_LIST for im in imgs):
        perm = tuple(PN[CHI_LIST.index(im)] for im in imgs)
        return ("exact_chi_perm", perm)
    if all(neg(im) in CHI_LIST for im in imgs):
        perm = tuple("-" + PN[CHI_LIST.index(neg(im))] for im in imgs)
        return ("neg_chi_perm", perm)
    # Check if places (mod +-1 on all ten-objects) or mixed kinds
    kinds = Counter(TL[im].kind for im in imgs)
    return ("breaks_chi", tuple((PN[i], TL[imgs[i]].kind, places(imgs[i])) for i in range(5)))

def selector_pair_status(M, name):
    status, detail = mat_perm_on_chi(M)
    # Also check action on the 10 pairs via L0 (or pairs of places if perm)
    l0_list = [L0[p] for p in PAIRS]
    l0_imgs = [act(M, r) for r in l0_list]
    l0_fixed = [PAIRS[i] for i in range(10) if l0_imgs[i] == l0_list[i]]
    l0_neg_fixed = [PAIRS[i] for i in range(10) if l0_imgs[i] == neg(l0_list[i])]
    # Check if M induces a permutation on places regardless of sign/kind on e^c:
    # Actually check if every root of a given ten-place p maps to a single target place
    ten_kinds = {"Q", "u^c", "e^c", "Qbar", "ubar", "ebar"}
    place_map_works = True
    p_map = {}
    for p_name in PN:
        targets = set()
        for r in ROOTS:
            if TL[r].kind in ten_kinds and places(r) == (p_name,):
                im = act(M, r)
                if TL[im].kind in ten_kinds:
                    targets.add(places(im)[0])
                else:
                    place_map_works = False
        if len(targets) != 1:
            place_map_works = False
        else:
            p_map[p_name] = next(iter(targets))

    if status == "exact_chi_perm":
        perm = detail
        fixed_places = [PN[i] for i in range(5) if perm[i] == PN[i]]
        fixed_pairs = [p for p in PAIRS if set(p) == {perm[IDX[p[0]]], perm[IDX[p[1]]]}]
        preserved_mover = [p for p in PAIRS if act(M, MOV[p]) in (MOV[p], MOV[(p[1], p[0])])]
        print(f"Selector {name} (order {mat_order(M)}): CHI_PERM {perm}, fixed_places={fixed_places}, preserved_pairs={fixed_pairs}, L0_fixed={l0_fixed}, L0_neg={l0_neg_fixed}, ten_place_map={place_map_works}")
    else:
        print(f"Selector {name} (order {mat_order(M)}): {status} -> {detail}; L0_fixed={l0_fixed}, L0_neg={l0_neg_fixed}, ten_place_map={place_map_works}")

def main():
    print("=== C1: FIVE MINUS TWO, IN FULL ===")
    print("Node check for A_3 = <s_7, s_8, s_0> (0-indexed 6, 7, THETA):")
    a3_roots = [E_SIMPLE[6], E_SIMPLE[7], neg(THETA)]
    for i in range(3):
        print(" ", i, a3_roots[i], [inner(a3_roots[i], a3_roots[j]) for j in range(3)])

    print("\n1. Exhaustive table of the 10 pairs p = (i, j) of {1,2,3,4,X}:")
    for p in PAIRS:
        three = tuple(x for x in PN if x not in p)
        # Leftover tens: 2 places (each has Q, u^c, e^c & bars -> 2*15*2? wait: 10 roots per place * 2 places = 20 ten-roots, +bars -> 40? Let's count exact!)
        ten_in_three = [r for r in ROOTS if TL[r].kind in ("Q","u^c","e^c") and places(r)[0] in three]
        ten_left = [r for r in ROOTS if TL[r].kind in ("Q","u^c","e^c") and places(r)[0] in p]
        fb_in_three = [p2 for p2 in PAIRS if set(p2).issubset(three)]
        fb_on_p = [p2 for p2 in PAIRS if p2 == p]
        fb_cross = [p2 for p2 in PAIRS if len(set(p2) & set(p)) == 1]
        fivebar_in_three = [r for r in ROOTS if TL[r].kind in ("d^c","L") and set(places(r)).issubset(three)]
        fivebar_left = [r for r in ROOTS if TL[r].kind in ("d^c","L") and places(r) not in fb_in_three]
        m_fwd = MOV[p]
        m_rev = MOV[(p[1], p[0])]
        # Verify orthogonality with all 90 matter roots in the three (45 + 45 bars)
        matter_in_three = [r for r in ROOTS if cls(r) == "matter" and set(places(r)).issubset(three)]
        ortho_cnt = sum(1 for r in matter_in_three if inner(r, m_fwd) == 0)
        # Verify mover pairs every leftover state (ten_left + fivebar_left + bars)
        leftover_matter = [r for r in ROOTS if cls(r) == "matter" and not set(places(r)).issubset(three)]
        paired = 0
        for r in leftover_matter:
            inns = {inner(r, m_fwd), inner(r, m_rev)}
            if -1 in inns or 1 in inns:
                # check partner in leftover_matter
                partners = [s for s in (add(r, m_fwd), sub(r, m_fwd)) if s in INDEX]
                if any(s in leftover_matter for s in partners):
                    paired += 1
        unpaired = [r for r in leftover_matter if not any(s in leftover_matter for s in (add(r, m_fwd), sub(r, m_fwd)) if s in INDEX)]
        unpaired_kinds = Counter((TL[r].kind, places(r)) for r in unpaired)
        print(f"  pair {p}: three={three} | ten_three={len(ten_in_three)}(+bars={2*len(ten_in_three)}), ten_left={len(ten_left)}({p}) | "
              f"fb_three={fb_in_three}({len(fivebar_in_three)}), fb_left=on_p({fb_on_p})+cross({len(fb_cross)})({len(fivebar_left)}) | "
              f"mover={p[0]}>{p[1]} ortho_with_three={ortho_cnt}/{len(matter_in_three)}, leftover_paired={paired}/{len(leftover_matter)}, unpaired={dict(unpaired_kinds)}")

    print("\n2. Selectors:")
    selector_pair_status(W_STD, "Tick W (STANDARD_ORDER)")
    selector_pair_status(np.linalg.matrix_power(W_STD, 10), "W^10")

    s7 = refl_mat(a3_roots[0])
    s8 = refl_mat(a3_roots[1])
    s0 = refl_mat(a3_roots[2])
    P3_raw = s7 @ s8
    GN_INV = inv_mat_int(GN_MAT)
    P3_tl = GN_INV @ P3_raw @ GN_MAT

    selector_pair_status(P3_raw, "P3_raw (s7*s8)")
    selector_pair_status(P3_raw @ P3_raw, "P3_raw^2")
    selector_pair_status(P3_tl, "P3_tl (gN^-1 s7*s8 gN)")
    selector_pair_status(P3_tl @ P3_tl, "P3_tl^2")

    # All 6 turns of four in W(A3)
    W_A3 = group_generate([s7, s8, s0])
    print(f"  |W(A3)| = {len(W_A3)}")
    c4_list = [g for g in W_A3 if mat_order(g) == 4]
    print(f"  Number of order-4 elements in W(A3): {len(c4_list)}")
    for idx, c4 in enumerate(c4_list):
        selector_pair_status(c4, f"C4_raw[{idx}]")
        selector_pair_status(GN_INV @ c4 @ GN_MAT, f"C4_tl[{idx}]")

    # Batch 16 W7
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
    assert round(np.linalg.det(W7)) == 1
    assert all(act(W7, r) in INDEX for r in ROOTS)
    W7_4 = np.linalg.matrix_power(W7, 4)
    selector_pair_status(W7, "W7 (Batch 16)")
    selector_pair_status(W7_4, "W7^4 (Batch 16 order-3)")
    print(f"  Matrix equality check: P3_tl == W7^4 ? {np.array_equal(P3_tl, W7_4)}, P3_tl^2 == W7^4 ? {np.array_equal(P3_tl @ P3_tl, W7_4)}")
    selector_pair_status(GN_INV @ W7 @ GN_MAT, "gN^-1 W7 gN")
    selector_pair_status(GN_INV @ W7_4 @ GN_MAT, "gN^-1 W7^4 gN")

    # Also test standard Bourbaki E7 Coxeter turns: nodes 0..6 (since node 7 is fixed by W7!)
    print("  Checking simple roots fixed/flipped by W7:")
    for k in range(8):
        im = act(W7, E_SIMPLE[k])
        print(f"    s_{k+1} ({E_SIMPLE[k]}) -> {im}")
    # Check Bourbaki E7 product s0*s1*...*s6
    E7_std = np.eye(8, dtype=np.int64)
    for k in range(7):
        E7_std = E7_std @ refl_mat(E_SIMPLE[k])
    selector_pair_status(E7_std, "E7_std (s1..s7)")
    selector_pair_status(np.linalg.matrix_power(E7_std, 6), "E7_std^6 (order 3)")
    selector_pair_status(GN_INV @ E7_std @ GN_MAT, "gN^-1 E7_std gN")

if __name__ == "__main__":
    main()
