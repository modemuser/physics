"""C5: Three as the pairings of four & row of seven in tick's labels."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
from common import (
    ROOTS, INDEX, BVEC, TL, OL, GN_MAT, OLD, PN, CHI_LIST, CHI, PAIRS, L0, MOV,
    places, cls, act, add, sub, neg, inner, inner_q, inv_mat_int
)
from physics import spacetime

PAIRINGS = [
    ("12|34", ((0, 1), (2, 3))),
    ("13|24", ((0, 2), (1, 3))),
    ("14|23", ((0, 3), (1, 2))),
]

def main():
    print("=== C5: PAIRINGS OF FOUR & ROW OF SEVEN ===")
    print("spacetime link_gram(12):", spacetime.link_gram(12))
    print("spacetime complement_gram(12):", spacetime.complement_gram(12))

    print("\n1. Three pairings applied to 4 copies (1,2,3,4) of each matter kind (OLD and OL):")
    for label_name, LMAP in [("OLD (via gN)", OLD), ("raw OL", OL)]:
        print(f"\n  -- {label_name} --")
        for k in ["e^c", "nu^c", "d^c", "e", "nu", "u^c", "u", "d"]:
            by_copy = defaultdict(list)
            for r in ROOTS:
                lbl = LMAP[r]
                if lbl.kind == k and lbl.generation in (1, 2, 3, 4):
                    by_copy[lbl.generation].append(r)
            fs_by_copy = {g: sorted(set(inner(r, BVEC) for r in rs)) for g, rs in sorted(by_copy.items())}
            print(f"    kind {k:6s}: f(copy 1..4) = {fs_by_copy}")
            if not all(g in by_copy for g in (1, 2, 3, 4)):
                continue
            roots_4 = [by_copy[g] for g in (1, 2, 3, 4)]
            if all(len(x) == 1 for x in roots_4):
                rs4 = [x[0] for x in roots_4]
                fs4 = [inner(r, BVEC) for r in rs4]
                G_e8 = [[inner(rs4[i], rs4[j]) for j in range(4)] for i in range(4)]
                print(f"      single-slot fs={fs4}, E8 off_diag={sorted(set(G_e8[i][j] for i in range(4) for j in range(i+1,4)))}")
                for pname, cycs in PAIRINGS:
                    (a, b), (c, d) = cycs
                    pair_link_m2_sum = (2 * fs4[a] * fs4[b]) + (2 * fs4[c] * fs4[d])
                    pair_e8_sq = inner(add(rs4[a], rs4[b]), add(rs4[a], rs4[b])) + inner(add(rs4[c], rs4[d]), add(rs4[c], rs4[d]))
                    pair_e12 = pair_e8_sq - pair_link_m2_sum
                    print(f"      pairing {pname}: 2(f_a f_b + f_c f_d)={pair_link_m2_sum}, E8_pair_sum={pair_e8_sq}, E12_pair={pair_e12}")
            else:
                from common import ckey
                if label_name.startswith("OLD"):
                    cvals = sorted(set(ckey(r) for r in roots_4[0]))
                    r4 = [next(r for r in roots_4[g] if ckey(r) == cvals[0]) for g in range(4)]
                else:
                    r0 = roots_4[0][0]
                    r4 = [r0] + [max(roots_4[g], key=lambda r: inner(r0, r)) for g in range(1, 4)]
                fs4 = [inner(r, BVEC) for r in r4]
                G_e8 = [[inner(r4[i], r4[j]) for j in range(4)] for i in range(4)]
                print(f"      rep fs={fs4}, off_diag_E8={sorted(set(G_e8[i][j] for i in range(4) for j in range(i+1,4)))}")
                for pname, cycs in PAIRINGS:
                    (a, b), (c, d) = cycs
                    pair_link = 2 * fs4[a] * fs4[b] + 2 * fs4[c] * fs4[d]
                    pair_e8_sq = inner(add(r4[a], r4[b]), add(r4[a], r4[b])) + inner(add(r4[c], r4[d]), add(r4[c], r4[d]))
                    print(f"        pairing {pname}: 2(f_a f_b + f_c f_d)={pair_link}, E8_pair_sum={pair_e8_sq}, E12_pair={pair_e8_sq - pair_link}")

    print("\n2. Reconstruct CRY-852 / CRY-853 tau_1..tau_4 and 12 neutral Higgs in OLD and TL:")
    # Find all roots in OL with kind containing "Higgs" or neutral non-matter in A_3 / D_5
    ol_kinds = Counter((OL[r].kind, OL[r].generation) for r in ROOTS)
    print("  All OL (kind, gen) pairs:", sorted((str(k), g, c) for (k, g), c in ol_kinds.items()))
    # In CRY-853, the 12 neutral Higgs-shaped roots are +-(tau_j + tau_k). Check OL neutral roots outside 4x16!
    # Look for roots with T3 = +-1/2, Y = +-1/2, generation = None (or Higgs-like)
    ol_neutral_higgs = [r for r in ROOTS if OL[r].generation is None and OL[r].charge == 0 and abs(OL[r].T3) == Fr(1, 2)]
    print(f"  OL neutral T3=+-1/2 gen=None roots: count={len(ol_neutral_higgs)}, kinds={Counter(OL[r].kind for r in ol_neutral_higgs)}")
    GN_INV = inv_mat_int(GN_MAT)
    print("  Mapping those 12 roots into TL via gN^-1:")
    for r in ol_neutral_higgs:
        r_tl = act(GN_INV, r)
        print(f"    OL({OL[r].kind}, T3={OL[r].T3}, Y={OL[r].Y}) -> TL({TL[r_tl].kind}, places={places(r_tl)}, f={inner(r_tl, BVEC)})")

    # Also find the exact orthonormal basis tau_1..tau_4 in OL!
    # Note: the 12 roots split into 6 positive-sum pairs tau_j + tau_k and 6 negatives.
    # For OL copy j (j=1..4), an e^c_j or nu^c_j has <tau_j, r> = ? Wait: in CRY-853, tau_j + tau_k is a root.
    # Let's group the 12 roots into +-(tau_j + tau_k) by finding 4 vectors tau_1..tau_4 in Q^8!
    # Specifically, look at 6 positive roots with same sign of some linear functional, or test cliques of inner product +1 (since <tau_i+tau_j, tau_i+tau_k> = +1, <tau_i+tau_j, tau_k+tau_l> = 0!).
    # Indeed! Among {tau_j + tau_k : j < k}, two roots share a copy iff inner = +1, disjoint iff inner = 0, NEVER -1 or -2!
    for idx_seed, r_seed in enumerate(ol_neutral_higgs):
        # All roots in ol_neutral_higgs with inner >= 0 with r_seed? Wait: 6 of {tau_j+tau_k} have mutual inner in {0, 1, 2}.
        clique = [r_seed]
        for cand in ol_neutral_higgs:
            if cand != r_seed and all(inner(cand, c) in (0, 1) for c in clique):
                clique.append(cand)
        if len(clique) == 6:
            break
    print(f"  Found 6-clique of {{tau_j + tau_k}} of size {len(clique)} (using seed {idx_seed}):")
    # Find the unique disjoint complement pairs (<a, b> == 0) in the 6-clique -> 3 pairs of disjoint indices
    # Actually 4 objects have 6 pairs -> graph of +1 edges is octahedral graph K_{2,2,2} (3 disjoint pairs: {12,34}, {13,24}, {14,23})!
    # Let's take any triangle of pairwise +1 sharing one index, or sum of 3 mutually +1 meeting at tau_1:
    # A triangle in K_{2,2,2} has either type {12, 13, 23} (no 4th overlaps all 3) or {12, 13, 14} (wait: in {12,13,14}, every pair shares 1! Wait: in {12,13,23}, sum is 2(t1+t2+t3), while in {12,13,14} the 3 others {23,24,34} don't meet all 3, wait: {23} meets {12,13} at +1 and {14} at 0!).
    # Better: pick r12, r13, r23 (a triangle whose 3 roots each have a disjoint partner, wait all 6 do; specifically for {12, 13, 23}, NONE of the other 3 has inner +1 with only 2? Wait: 14 meets 12 and 13 at +1 and 23 at 0 -> total 2! Same! What distinguishes {12,13,14} (star) from {12,13,23} (triangle)? The sum (t1+t2)+(t1+t3)+(t2+t3) has norm^2 = 2+2+2 + 2(1+1+1) = 12, while star 3t1+t2+t3+t4 has norm^2 = 9+1+1+1 = 12 too! Wait: tau_j = ((tau_j+tau_k) + (tau_j+tau_l) - (tau_k+tau_l))/2 has norm^2 = 1!)
    tris = []
    for a in range(6):
        for b in range(a+1, 6):
            for c in range(b+1, 6):
                if inner(clique[a], clique[b]) == 1 and inner(clique[b], clique[c]) == 1 and inner(clique[a], clique[c]) == 1:
                    tris.append((a, b, c))
    # There are 8 triangles in K_{2,2,2}: 4 stars (at tau_1..tau_4) and 4 faces (missing one tau).
    # Wait: for a STAR {12,13,14}, the 3 excluded roots {23,24,34} ALSO form a triangle (a face!), and tau_1 = (sum(star) - ...)? No: tau_1+tau_2+tau_3+tau_4 = (r12 + r34) = (r13 + r24) = (r14 + r23)!
    # So tau_1 = (r12 + r13 - r23)/2 works for ANY triangle {12,13,23} ONLY IF (r12+r13-r23)/2 has norm^2 = 1 AND pairings with OL copy 1..4 distinguish stars from faces!
    # Wait: let's check both possibilities for each triangle (u+v-w)/2!
    taus = []
    for (a, b, c) in tris:
        for (x, y, z) in [(a, b, c), (a, c, b), (b, c, a)]:
            t_cand = tuple(Fr(clique[x][k] + clique[y][k] - clique[z][k], 2) for k in range(8))
            if all(inner_q(t_cand, tuple(Fr(m) for m in cl)) in (Fr(0), Fr(1)) for cl in clique):
                if t_cand not in taus:
                    taus.append(t_cand)
    print(f"  Candidate orthonormal tau vectors found: {len(taus)} (4 true tau_j and 4 dual)")
    for ti, t in enumerate(taus):
        by_gen = defaultdict(set)
        for r in ROOTS:
            if OL[r].generation in (1, 2, 3, 4):
                by_gen[OL[r].generation].add(inner_q(t, tuple(Fr(x) for x in r)))
        t_tl = tuple(sum(Fr(int(GN_INV[i, j])) * t[j] for j in range(8)) for i in range(8))
        chi_inners = [inner_q(t_tl, tuple(Fr(x) for x in c)) for c in CHI_LIST]
        b_inner = inner_q(t_tl, tuple(Fr(x) for x in BVEC))
        print(f"    tau[{ti}] (norm^2={inner_q(t,t)}): OL gen pairings={dict((g, sorted(str(x) for x in s)) for g,s in sorted(by_gen.items()))}")
        print(f"      in TL (gN^-1): <tau_tl, chi_1..X> = {[str(x) for x in chi_inners]}, <tau_tl, BVEC> = {b_inner}")

if __name__ == "__main__":
    main()
