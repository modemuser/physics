"""C6: Three sevens, two sevens (extensions of the 5 chi to 6, 7, 8)."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import itertools
from collections import Counter, defaultdict
from common import ROOTS, INDEX, TL, OL, OLD, PN, CHI_LIST, places, inner, add, sub

def main():
    print("=== C6: THREE SEVENS, TWO SEVENS ===")
    plus1_all = [r for r in ROOTS if all(inner(r, c) == 1 for c in CHI_LIST)]
    print(f"Roots with <r, chi_i> = +1 for all 5 chi: {len(plus1_all)}")
    for idx, r in enumerate(plus1_all):
        print(f"  [{idx}] TL=({TL[r].kind}, gen={TL[r].generation}, places={places(r)}, Q={TL[r].charge}, T3={TL[r].T3}) | "
              f"OLD=({OLD[r].kind}, gen={OLD[r].generation}) | rawOL=({OL[r].kind}, gen={OL[r].generation})")

    print("\n1. Pairwise inner products among the +1-to-all roots:")
    G = [[inner(plus1_all[i], plus1_all[j]) for j in range(len(plus1_all))] for i in range(len(plus1_all))]
    for i, row in enumerate(G):
        print(f"  [{i}]: {row}")

    print("\n2. All k=6 extensions containing CHI_LIST:")
    sixes = [tuple(CHI_LIST) + (r,) for r in plus1_all]
    print(f"  Total 6-sets: {len(sixes)}")
    for i, S6 in enumerate(sixes):
        perp6 = [r for r in ROOTS if all(inner(r, x) == 0 for x in S6)]
        cand7 = [j for j in range(len(plus1_all)) if j != i and G[i][j] == 1]
        print(f"  Six[{i}] (+ {TL[plus1_all[i]].kind} {places(plus1_all[i])}): perp_count={len(perp6)} ({Counter(TL[r].kind for r in perp6)}), "
              f"valid 7th candidates={cand7} (count={len(cand7)})")

    print("\n3. All k=7 extensions containing CHI_LIST:")
    sevens = []
    for i, j in itertools.combinations(range(len(plus1_all)), 2):
        if G[i][j] == 1:
            S7 = tuple(CHI_LIST) + (plus1_all[i], plus1_all[j])
            perp7 = [r for r in ROOTS if all(inner(r, x) == 0 for x in S7)]
            all1_7 = [r for r in ROOTS if all(inner(r, x) == 1 for x in S7)]
            orb = "138240_orb (0 perp, 1 ext->8)" if len(perp7) == 0 else "69120_orb (2 perp A1, 0 ext->8)"
            sevens.append((i, j, S7, perp7, all1_7, orb))
            print(f"  Seven({i},{j}): [{TL[plus1_all[i]].kind}{places(plus1_all[i])} + {TL[plus1_all[j]].kind}{places(plus1_all[j])}] "
                  f"| perp={len(perp7)} ({[(TL[r].kind, places(r)) for r in perp7]}) | all1={len(all1_7)} | {orb}")
    print(f"  Total 7-sets containing CHI_LIST: {len(sevens)}, orbit counts: {Counter(x[5] for x in sevens)}")

    print("\n4. All k=8 extensions containing CHI_LIST:")
    eights = []
    for i, j, k in itertools.combinations(range(len(plus1_all)), 3):
        if G[i][j] == 1 and G[i][k] == 1 and G[j][k] == 1:
            S8 = tuple(CHI_LIST) + (plus1_all[i], plus1_all[j], plus1_all[k])
            perp8 = [r for r in ROOTS if all(inner(r, x) == 0 for x in S8)]
            eights.append((i, j, k, S8, perp8))
            print(f"  Eight({i},{j},{k}): {[f'{TL[plus1_all[x]].kind}{places(plus1_all[x])}' for x in (i,j,k)]} "
                  f"| OLD={[(OLD[plus1_all[x]].kind,OLD[plus1_all[x]].generation) for x in (i,j,k)]} | perp={len(perp8)}")
    print(f"  Total 8-sets containing CHI_LIST: {len(eights)}")

    print("\n5. Sum of the 6 added roots / sums of the two 8-extensions:")
    for idx, (i, j, k, S8, _) in enumerate(eights):
        added = [plus1_all[x] for x in (i, j, k)]
        s3 = added[0]
        s3 = add(add(added[0], added[1]), added[2])
        print(f"  Eight[{idx}] added triple sum norm^2={inner(s3, s3)}")

if __name__ == "__main__":
    main()
