"""C2: The older labels' three and a fourth against the five places."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from collections import Counter, defaultdict
from common import ROOTS, TL, OL, GN_MAT, OLD, PN, PAIRS, places, cls, act, inv_mat_int

def main():
    print("=== C2: OLDER LABELS (via gN) VS TICK'S-FRAME PLACES ===")
    ten_kinds = ["Q", "u^c", "e^c", "Qbar", "ubar(u)", "ebar"]
    five_kinds = ["d^c", "L", "dbar", "Lbar"]
    other_kinds = ["nu^c/singlet", "X", "W", "gluon"]

    print("\n1. Ten-type kinds (places 1..X -> OLD copy):")
    for k in ten_kinds:
        by_place = defaultdict(Counter)
        for r in ROOTS:
            if TL[r].kind == k:
                p = places(r)[0]
                old_lbl = OLD[r]
                by_place[p][(old_lbl.generation, old_lbl.kind)] += 1
        print(f"  TL kind {k:5s}:")
        for p in PN:
            print(f"    place {p}: {dict(by_place[p])}")

    print("\n2. Five-bar kinds (10 pairs -> OLD copy):")
    for k in five_kinds:
        by_pair = defaultdict(Counter)
        for r in ROOTS:
            if TL[r].kind == k:
                p = places(r)
                old_lbl = OLD[r]
                by_pair[p][(old_lbl.generation, old_lbl.kind)] += 1
        print(f"  TL kind {k:5s}:")
        for p in PAIRS:
            print(f"    pair {p}: {dict(by_pair[p])}")

    print("\n3. Other TL kinds (nu^c/singlet movers, X, W, gluon):")
    for k in other_kinds:
        cnt = Counter((OLD[r].generation, OLD[r].kind) for r in ROOTS if TL[r].kind == k)
        print(f"  TL kind {k:13s}: {dict(cnt)}")

    print("\n4. Inverse view: each OL copy (1,2,3,4,None) broken down by (TL kind, TL places):")
    for gen in [1, 2, 3, 4, None]:
        print(f"  OLD generation = {gen}:")
        by_tl = defaultdict(Counter)
        for r in ROOTS:
            if OLD[r].generation == gen:
                by_tl[TL[r].kind][places(r)] += 1
        for tk in sorted(by_tl.keys()):
            print(f"    TL {tk:13s}: {dict(by_tl[tk])}")

    print("\n5. Action of P3_tl = gN^-1 (s7 s8) gN on OLD copies vs TL places:")
    # Verify s7*s8 moves OLD copies 1->2->3->1 (or 1->3->2->1) and fixes 4
    E_SIMPLE = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]
    def refl_mat(root):
        import numpy as np
        from common import sub, inner
        cols = [sub(E_SIMPLE[k], tuple(inner(E_SIMPLE[k], root)*x for x in root)) for k in range(8)]
        return np.array(cols, dtype=np.int64).T
    s7 = refl_mat(E_SIMPLE[6])
    s8 = refl_mat(E_SIMPLE[7])
    GN_INV = inv_mat_int(GN_MAT)
    P3_tl = GN_INV @ s7 @ s8 @ GN_MAT

    for k in ["Q", "u^c", "e^c", "d^c", "L"]:
        moves = Counter()
        for r in ROOTS:
            if TL[r].kind == k:
                im = act(P3_tl, r)
                moves[(places(r), TL[im].kind, places(im))] += 1
        print(f"  P3_tl on TL {k:4s}:")
        for key, cnt in sorted(moves.items()):
            print(f"    {key[0]} -> ({key[1]}, {key[2]}) x{cnt}")

if __name__ == "__main__":
    main()
