"""B6: A place's shares from roots (u from summed bits vs summed counts for 4-frame bodies and 16-state generations)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from fractions import Fraction as Fr
from collections import defaultdict
from common import ROOTS, TL, OLD, OL, BVEC, DAY, PN, GN_MAT, inv_mat_int, places
from physics import tick
from physics.e8 import act, inner

print("=== B6: A place's shares from roots ===")
BITS = {r: tick.bits(r) for r in ROOTS}
CNTS = {r: tick.counts(r) for r in ROOTS}

def shares_rules(roots_list):
    # Rule A: summed counts (mean of classes)
    E_sum = sum(CNTS[r][0] for r in roots_list)
    Q_sum = sum(CNTS[r][1] for r in roots_list)
    u_counts = Fr(Q_sum - E_sum, Q_sum + E_sum)
    # Rule B: summed bits G_t = sum g_t
    G = [sum(BITS[r][t] for r in roots_list) for t in range(DAY)]
    E_bits = sum(1 for x in G if x == 0)
    Q_bits = DAY - E_bits
    u_bits = Fr(Q_bits - E_bits, DAY)
    return u_counts, (E_sum, Q_sum), u_bits, (E_bits, Q_bits)

print("\n-- 1. Bodies of 4 frames (OL C4 orbits by kind, and TL under gN^{-1} C4 gN) --")
C4 = tick.turn_of_four()
gN_inv = inv_mat_int(GN_MAT)
C4_tick = gN_inv @ C4 @ GN_MAT

print("[Raw OL under C4]")
for ok in ["e", "e^c", "nu", "nu^c", "u", "u^c", "d", "d^c"]:
    rs = [r for r in ROOTS if OL[r].kind == ok and OL[r].generation == 1]
    for r0 in rs:
        orb = list(tick.generations(r0))
        uc, c_eq, ub, b_eq = shares_rules(orb)
        print(f"  OL {ok:4s} col={str(OL[r0].colour):8s}: u_counts={str(uc):7s} {c_eq}, u_bits={str(ub):7s} {b_eq}")

print("\n[Tick-frame TL under gN^-1 C4 gN (one orbit per kind, or 4-place {1,2,3,4})]")
for tk in ["e^c", "u^c", "d^c", "L", "Q", "X", "W", "gluon"]:
    rs = [r for r in ROOTS if TL[r].kind == tk]
    # Show all distinct (u_counts, u_bits) over gN^-1 C4 gN orbits
    seen = set()
    for r0 in rs:
        cur = r0
        orb = []
        for _ in range(4):
            orb.append(cur)
            cur = act(C4_tick, cur)
        uc, _, ub, _ = shares_rules(orb)
        seen.add((uc, ub))
    print(f"  TL {tk:8s}: (u_counts, u_bits) = {sorted(seen)}")

print("\n-- 2. A generation's 16 together: OL copies 1..4 --")
for gen in (1, 2, 3, 4):
    g16 = [r for r in ROOTS if OL[r].generation == gen]
    uc, c_eq, ub, b_eq = shares_rules(g16)
    print(f"  OL copy {gen}: u_counts={str(uc):8s} ({float(uc):+.6f}) {c_eq}, u_bits={str(ub):7s} ({float(ub):+.6f}) {b_eq}")

print("\n-- 3. Tick's-frame generations (1, 2, 3 under {4,X} Higgs, plus 5 places) --")
# Generation k in {1, 2, 3} has ten at {k}, five-bar on {1,2,3}\{k}
for k in ("1", "2", "3"):
    pair = tuple(sorted(p for p in ("1", "2", "3") if p != k))
    ten_k = [r for r in ROOTS if TL[r].kind in ("Q", "u^c", "e^c") and places(r) == (k,)]
    fbar_k = [r for r in ROOTS if TL[r].kind in ("d^c", "L") and places(r) == pair]
    g15 = ten_k + fbar_k
    assert len(ten_k) == 10 and len(fbar_k) == 5 and len(g15) == 15
    uc10, _, ub10, _ = shares_rules(ten_k)
    uc5, _, ub5, _ = shares_rules(fbar_k)
    uc15, c15, ub15, b15 = shares_rules(g15)
    # Also add 16th state = mover k -> 4 (or k -> X)
    m_k4 = [r for r in ROOTS if TL[r].kind == "nu^c/singlet" and places(r) == (k, "4")]
    uc16, c16, ub16, b16 = shares_rules(g15 + m_k4)
    print(f"  TL gen k={k} (ten@{k} + 5bar@{pair}): "
          f"ten(u_c={uc10}, u_b={ub10}) | 5bar(u_c={uc5}, u_b={ub5}) | "
          f"15(u_c={uc15}, u_b={ub15} {b15}) | 15+N{k}>4(u_c={uc16}, u_b={ub16} {b16})")

print("\n-- 4. Each of the 5 places (10-multiplet at {p}) --")
for p in PN:
    ten_p = [r for r in ROOTS if TL[r].kind in ("Q", "u^c", "e^c") and places(r) == (p,)]
    uc, ceq, ub, beq = shares_rules(ten_p)
    print(f"  TL place {p} (10 roots): u_counts={uc} {ceq}, u_bits={ub} {beq}")

print("\n-- 5. All 16 via gN (OLD copies 1..4) --")
for gen in (1, 2, 3, 4):
    g16 = [r for r in ROOTS if OLD[r].generation == gen]
    uc, ceq, ub, beq = shares_rules(g16)
    print(f"  OLD (gN) copy {gen}: u_counts={uc} {ceq}, u_bits={ub} {beq}")
