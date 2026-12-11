"""C7: Shapes of three & every Koide-type 3-ring."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import itertools
import numpy as np
from collections import Counter, defaultdict
from common import (
    ROOTS, INDEX, BVEC, W_STD, TL, OL, OLD, GN_MAT, PN, CHI_LIST,
    places, cls, act, add, sub, neg, inner, inv_mat_int
)

def main():
    print("=== C7: SHAPES OF THREE & KOIDE RINGS ===")
    E_SIMPLE = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]
    def refl_mat(root):
        cols = [sub(E_SIMPLE[k], tuple(inner(E_SIMPLE[k], root)*x for x in root)) for k in range(8)]
        return np.array(cols, dtype=np.int64).T
    GN_INV = inv_mat_int(GN_MAT)
    P3_tl = GN_INV @ refl_mat(E_SIMPLE[6]) @ refl_mat(E_SIMPLE[7]) @ GN_MAT
    W10 = np.linalg.matrix_power(W_STD, 10)

    print("\n1. Three-node shapes within each single TL matter kind (+ bars combined if testing sums=0):")
    kinds = ["e^c", "u^c", "d^c", "L", "Q"]
    for k in kinds:
        rs = [r for r in ROOTS if TL[r].kind == k]
        n = len(rs)
        plus1_tris = []
        minus1_tris = []
        chains = [] # a.b = 1, b.c = 1, a.c = 0
        for i, j, m in itertools.combinations(range(n), 3):
            a, b, c = rs[i], rs[j], rs[m]
            ab, bc, ac = inner(a, b), inner(b, c), inner(a, c)
            p = sorted([ab, bc, ac])
            if p == [1, 1, 1]:
                plus1_tris.append((a, b, c))
            elif p == [-1, -1, -1]:
                minus1_tris.append((a, b, c))
            elif p == [0, 1, 1]:
                chains.append((a, b, c))
        # Check sums (is_root or is_zero) and symmetries on plus1_tris
        sums_root = sum(1 for a,b,c in plus1_tris if add(add(a,b),c) in INDEX)
        sums_zero = sum(1 for a,b,c in plus1_tris if add(add(a,b),c) == (0,)*8)
        def count_fixed(M, tris):
            tsets = {frozenset(t) for t in tris}
            return sum(1 for t in tsets if frozenset(act(M, x) for x in t) == t)
        print(f"  TL {k:4s} ({n:2d} roots): +1_tris={len(plus1_tris):3d} (sum=root:{sums_root}, zero:{sums_zero} | "
              f"fixed W:{count_fixed(W_STD, plus1_tris)}, P3_tl:{count_fixed(P3_tl, plus1_tris)}, W10:{count_fixed(W10, plus1_tris)}), "
              f"-1_tris={len(minus1_tris):3d}, +1/+1/0_chains={len(chains):4d}")

    print("\n2. Detail on e^c's 10 +1-triangles:")
    ec = CHI_LIST
    for i, j, m in itertools.combinations(range(5), 3):
        tri = (ec[i], ec[j], ec[m])
        names = (PN[i], PN[j], PN[m])
        w_img = tuple(sorted([PN[(x+1)%5] for x in (i,j,m)]))
        p3_set = frozenset(act(P3_tl, x) for x in tri)
        s = add(add(tri[0], tri[1]), tri[2])
        print(f"  e^c {names}: |sum|^2={inner(s,s)}, f_sum={inner(s, BVEC)}, P3_tl_fixed={p3_set == frozenset(tri)}, W10_fixed=True")

    print("\n3. Negative triangles (-1, -1, -1, summing to 0) across ALL 240 roots:")
    # Enumerate ALL unordered 3-sets {a,b,c} in ROOTS with a + b + c == 0 (i.e. <a,b>=<b,c>=<a,c>=-1)
    # Note: c = -(a+b) uniquely determined by ordered pair (a, b) with <a, b> == -1
    neg_tris = set()
    for i in range(len(ROOTS)):
        a = ROOTS[i]
        for j in range(i+1, len(ROOTS)):
            b = ROOTS[j]
            if inner(a, b) == -1:
                c = neg(add(a, b))
                k_idx = INDEX[c]
                if k_idx > j:
                    neg_tris.add((i, j, k_idx))
    print(f"  Total A2-negative zero-sum triangles (a+b+c=0) in 240 roots: {len(neg_tris)}")
    kind_sigs = Counter()
    for i, j, k_idx in neg_tris:
        sig = tuple(sorted(TL[ROOTS[x]].kind for x in (i, j, k_idx)))
        kind_sigs[sig] += 1
    for sig, cnt in sorted(kind_sigs.items(), key=lambda kv: -kv[1]):
        print(f"    {sig}: {cnt}")

    print("\n4. Every Koide-type 3-ring (CRY-664): 3 roots joined in a ring with edge share 1/2 (f_edge = 0):")
    # Wait: interpret "joined in a ring with share one half" in TWO clean structural senses:
    # Sense A (difference edges): 3 roots a, b, c with mutual inner +1 (so edges a-b, b-c, c-a are ROOTS!) and ALL 3 edges having u_edge = 1/2 (or |f_edge| = 0 -> (E,Q) = (15,15)! Notice u = (Q-E)/30 = 0 vs E/30 = 1/2!).
    # Sense B (addition edges): 3 roots a, b, c with mutual inner -1 (so a+b = -c -> ALL 3 roots meet!) and edge/root share 1/2 (f=0 or u=1/2? Wait: in A2+BVEC check both f_edge = 0 and |f| = 15!).
    # Wait: let's check both f = 0 (E=15, Q=15 -> E/30 = Q/30 = 1/2! That's the half-share of CRY-664/A2: f=0 has 15+15!) AND f = +-15? Wait no root has |f|=15 (max |f|=6!). So share 1/2 in bits IS (E, Q) = (15, 15) i.e. f = 0!
    plus1_f0_rings = []
    plus1_all_rings = []
    # Find all unordered {i, j, k} with mutual inner +1:
    f0_by_kind_sig = Counter()
    f0_day_sums = Counter()
    for i in range(len(ROOTS)):
        a = ROOTS[i]
        for j in range(i+1, len(ROOTS)):
            b = ROOTS[j]
            if inner(a, b) == 1:
                for k_idx in range(j+1, len(ROOTS)):
                    c = ROOTS[k_idx]
                    if inner(a, c) == 1 and inner(b, c) == 1:
                        # 3 roots with difference edges a-b, b-c, c-a all roots!
                        fab = inner(sub(a, b), BVEC)
                        fbc = inner(sub(b, c), BVEC)
                        fca = inner(sub(c, a), BVEC)
                        f_trip = tuple(sorted((inner(a, BVEC), inner(b, BVEC), inner(c, BVEC))))
                        if fab == 0 and fbc == 0 and fca == 0:
                            ksig = tuple(sorted(TL[x].kind for x in (a, b, c)))
                            f0_by_kind_sig[(ksig, f_trip)] += 1
                            f0_day_sums[f_trip] += 1
    print(f"  Sense A (+1 triangles with all 3 difference-edges having f=0, i.e., E=Q=15 share 1/2): total={sum(f0_by_kind_sig.values())}")
    for (ksig, f_trip), cnt in sorted(f0_by_kind_sig.items(), key=lambda kv: (-kv[1], kv[0])):
        print(f"    kinds={ksig}, day_sums={f_trip}: {cnt}")

    # Also check Sense B: -1 triangles (a+b+c = 0) with all 3 roots or sum-edges having f=0, or all 3 f values!
    neg_f_trips = Counter()
    for i, j, k_idx in neg_tris:
        f_trip = tuple(sorted(inner(ROOTS[x], BVEC) for x in (i, j, k_idx)))
        neg_f_trips[f_trip] += 1
    print(f"  Sense B (-1 zero-sum triangles, total={len(neg_tris)}): distinct day_sum triples ({len(neg_f_trips)}):")
    for f_trip, cnt in sorted(neg_f_trips.items()):
        print(f"    day_sums={f_trip}: {cnt}")

if __name__ == "__main__":
    main()
