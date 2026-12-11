"""B4: Left and right as one body (e_L + e_R + joining root h, in TL and OL)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from fractions import Fraction as Fr
from collections import defaultdict
from common import ROOTS, TL, OL, BVEC, L0, LB0, places, sub
from physics import tick, frame
from physics.e8 import inner

print("=== B4: Left and right as one body ===")
ROOT_SET = set(ROOTS)

# First: TL joining triples a_L + b_R + h = 0
triples = []
for h in list(L0.values()) + list(LB0.values()):
    for a in ROOTS:
        b = sub((0,) * 8, tuple(x + y for x, y in zip(a, h)))
        if b not in ROOT_SET:
            continue
        ka, kb = TL[a].kind, TL[b].kind
        if ka == "L" and kb == "e^c" and TL[h].kind == "L":
            triples.append(("e", a, b, h))
        elif ka == "Q" and kb == "d^c" and TL[h].kind == "L":
            triples.append(("d", a, b, h))
        elif ka == "Q" and kb == "u^c" and TL[h].kind == "Lbar":
            triples.append(("u", a, b, h))

print("\n-- 1. TL joined triples (a_L, b_R, h): v(a_L), v(b_R), v(a_L)+v(b_R)=-v(h), averaged, and single-link --")
for ch in ("e", "d", "u"):
    sub_t = [t for t in triples if t[0] == ch]
    print(f"\nChannel {ch}:")
    vals_h4X = []
    all_avg_LR = set()
    all_aligned_LR = set()
    all_single_link = set()
    for _, a, b, h in sub_t:
        frL = frame.frame(a)
        frR = frame.frame(b)
        frH = frame.frame(h)
        m2L = -frame.interval(frL)
        m2R = -frame.interval(frR)
        m2H = -frame.interval(frH)
        # Aligned sum v(a_L) + v(b_R) == -v(h), so m^2 == m2H!
        fr_al = tuple(frL[i] + frR[i] for i in range(4))
        assert fr_al == tuple(-x for x in frH)
        # Averaged over 4 relative cyclic shifts (CRY-1520)
        avg_LR = -frame.averaged([frL, frR])
        avg_LRH = -frame.averaged([frL, frR, frH])
        # Single-link placements: (f_L, f_R, f_h, 0) and (f_L, f_R, f_L, f_R)
        fL, fR, fh = inner(a, BVEC), inner(b, BVEC), inner(h, BVEC)
        m2_3link = -frame.interval((fL, fR, fh, 0))
        m2_alt = -frame.interval((fL, fR, fL, fR))
        all_avg_LR.add(avg_LR)
        all_aligned_LR.add(m2H)
        all_single_link.add((m2_3link, m2_alt))
        if places(h) == ("4", "X"):
            vals_h4X.append((places(a), places(b), m2L, m2R, m2H, avg_LR, avg_LRH, m2_3link, m2_alt))
    print(f"  Distinct m^2(aligned L+R = -h): {sorted(all_aligned_LR)}")
    print(f"  Distinct m^2(averaged L+R):     {sorted(all_avg_LR)}")
    print(f"  Single-link (3-link, alt):      {sorted(all_single_link)}")
    for row in sorted(set(vals_h4X)):
        print(f"    h={{4,X}} L={row[0]} R={row[1]}: m2_L={row[2]:3d} m2_R={row[3]:3d} m2_aligned(=m2_h)={row[4]:3d} "
              f"avg(L,R)={str(row[5]):6s} avg(L,R,h)={str(row[6]):6s} 1link3={row[7]} 1link_alt={row[8]}")

print("\n-- 2. Raw OL left + right of same copy (CRY-1631: m^2(e_L)=238, m^2(e_R)=142) --")
for gen in (1, 2, 3, 4):
    for (kL, kR, name) in [("e", "e^c", "e"), ("u", "u^c", "u"), ("d", "d^c", "d")]:
        ls = [r for r in ROOTS if OL[r].kind == kL and OL[r].generation == gen]
        rs = [r for r in ROOTS if OL[r].kind == kR and OL[r].generation == gen]
        # Pair same colour (for quarks, wait: u^c is colour-antitriplet so pair opposite/matching)
        m2s = set()
        for a in ls:
            for b in rs:
                frL, frR = frame.frame(a), frame.frame(b)
                avg_same = -frame.averaged([frL, frR])
                avg_opp = -frame.averaged([frL, tuple(-x for x in frR)])
                m2s.add((-frame.interval(frL), -frame.interval(frR), avg_same, avg_opp))
        if gen == 1 or len(m2s) > 1:
            print(f"  OL {name} gen={gen}: (m2_L, m2_R, avg(L+R), avg(L-R)) = {sorted(m2s)}")
