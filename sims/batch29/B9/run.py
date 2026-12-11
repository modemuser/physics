"""B9: E10 and E11 on the way (2-link and 3-link bodies vs 4-link bodies)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

import itertools
from collections import defaultdict
from common import ROOTS, TL, OLD, OL, BVEC, GN_MAT, inv_mat_int, places
from physics import tick, spacetime
from physics.e8 import act, inner

print("=== B9: E10 (2 links) and E11 (3 links) vs E12 (4 links) ===")
# Verify link grams at E10, E11, E12: m^2(f_1..f_k) = T^2 - sum f_i^2
for n in (10, 11, 12):
    L = spacetime.null_links(n)
    G = spacetime.link_gram(n)
    k = n - 8
    for i in range(k):
        for j in range(k):
            assert G[i][j] == (0 if i == j else -1)

def m2_k(fs):
    T = sum(fs)
    return T * T - sum(f * f for f in fs)

# 1. Raw OL kinds:
#    - 2 links: (a) 2-subsets of the 4-frame {F, F+1, F+2, F+3}, (b) latch pairs (alpha, s1 alpha), (alpha, s2 alpha)
#    - 3 links: (a) turn of three orbits (s7 s8), (b) 3-subsets of the 4-frame
#    - 4 links: full C4 4-frame
P3 = tick.turn_of_three()
S1 = tick.S[1]
S2 = tick.S[2]

print("\n-- 1. Raw OL matter kinds on 2, 3, and 4 links --")
for ok in ["e", "e^c", "nu", "nu^c", "u", "u^c", "d", "d^c"]:
    rs = [r for r in ROOTS if OL[r].kind == ok]
    by_col = defaultdict(list)
    for r in rs:
        by_col[OL[r].colour].append(r)
    for col, col_rs in sorted(by_col.items()):
        # Group by copy 1..4
        by_gen = {OL[r].generation: r for r in col_rs}
        r1 = by_gen[1]
        fr4 = [inner(x, BVEC) for x in tick.generations(r1)]
        m2_4 = m2_k(fr4)
        m2_3_subs = sorted(set(m2_k(sub3) for sub3 in itertools.combinations(fr4, 3)))
        m2_2_subs = sorted(set(m2_k(sub2) for sub2 in itertools.combinations(fr4, 2)))
        # Turn of three orbits on each copy:
        m2_t3 = {}
        for g in (1, 2, 3, 4):
            rg = by_gen[g]
            orb3 = [rg, act(P3, rg), act(P3 @ P3, rg)]
            m2_t3[g] = m2_k([inner(x, BVEC) for x in orb3])
        # Latch 2-frames:
        m2_l1 = sorted(set(m2_k([inner(by_gen[g], BVEC), inner(act(S1, by_gen[g]), BVEC)]) for g in (1, 2, 3, 4)))
        print(f"  OL {ok:4s} col={str(col):8s}: 2link_sub={m2_2_subs} latch2={m2_l1} | "
              f"3link_sub={m2_3_subs} T3(1..4)={m2_t3} | 4link={m2_4}")

print("\n-- 2. TL kinds under gN^-1 (C4 / P3) gN: k = 2, 3, 4 links --")
gN_inv = inv_mat_int(GN_MAT)
P3_tick = gN_inv @ P3 @ GN_MAT
for tk in ["e^c", "u^c", "d^c", "L", "Q", "X", "W", "gluon"]:
    r0 = next(r for r in ROOTS if TL[r].kind == tk)
    f = inner(r0, BVEC)
    # Under gN^-1 C4 gN all 4 day sums equal f; under gN^-1 P3 gN all 3 equal f!
    orb3 = [r0, act(P3_tick, r0), act(P3_tick @ P3_tick, r0)]
    f3 = [inner(x, BVEC) for x in orb3]
    assert f3 == [f, f, f]
    print(f"  TL {tk:8s} (f={f:2d}): 2-link={2*f*f:3d}, 3-link={6*f*f:3d}, 4-link={12*f*f:3d}  (ratios 1 : 3 : 6)")

print("\n-- 3. Direct P3 = s7 s8 on TL kinds (without gN) --")
for tk in ["e^c", "u^c", "d^c", "L", "Q"]:
    vals_by_p = defaultdict(set)
    for r in ROOTS:
        if TL[r].kind == tk:
            orb3 = [r, act(P3, r), act(P3 @ P3, r)]
            vals_by_p[places(r)].add(m2_k([inner(x, BVEC) for x in orb3]))
    print(f"  Direct P3 on TL {tk:4s}: {dict(sorted(vals_by_p.items()))}")
