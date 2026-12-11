"""B8: Mass as what bends the count (gravitational flux M_count <-> sum(Q-E) vs inertial m^2 of B1)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from fractions import Fraction as Fr
from collections import defaultdict
from common import ROOTS, TL, OLD, OL, BVEC, DAY, GN_MAT, inv_mat_int, places
from physics import tick, frame
from physics.e8 import act, inner

print("=== B8: Mass as what bends the count (CRY-1700 flux vs B1 m^2) ===")
CNTS = {r: tick.counts(r) for r in ROOTS}

print("\n-- 1. Flux per root: Q - E (= 2*pi*M_count in CRY-1700 count units) vs B1 m^2 --")
gN_inv = inv_mat_int(GN_MAT)
C4_tick = gN_inv @ tick.turn_of_four() @ GN_MAT

print("[TL kinds: single root Q-E, and 4-frame body under gN^-1 C4 gN]")
for tk in ["W", "gluon", "Q", "L", "X", "d^c", "u^c", "nu^c/singlet", "e^c"]:
    rs = [r for r in ROOTS if TL[r].kind == tk]
    qe_vals = sorted(set(CNTS[r][1] - CNTS[r][0] for r in rs))
    assert len(qe_vals) == 1
    qe = qe_vals[0]
    # 4-frame under gN^-1 C4 gN:
    r0 = rs[0]
    cur = r0
    orb = []
    for _ in range(4):
        orb.append(cur)
        cur = act(C4_tick, cur)
    M_4 = sum(CNTS[x][1] - CNTS[x][0] for x in orb)
    m2_4 = -frame.interval([inner(x, BVEC) for x in orb])
    print(f"  TL {tk:14s}: (Q-E)_root={qe:4d}  M_4=sum(Q-E)={M_4:4d}  B1_m2(gN^-1 C4 gN)={m2_4:4d}")

print("\n[Raw OL kinds: 4-frame body under standard C4]")
for ok in ["e", "e^c", "nu", "nu^c", "u", "u^c", "d", "d^c"]:
    rs = [r for r in ROOTS if OL[r].kind == ok and OL[r].generation == 1]
    for r0 in rs:
        orb = list(tick.generations(r0))
        M_4 = sum(CNTS[x][1] - CNTS[x][0] for x in orb)
        m2_4 = -frame.interval(frame.frame(r0))
        print(f"  OL {ok:4s} col={str(OL[r0].colour):8s}: per_copy_QE={[CNTS[x][1]-CNTS[x][0] for x in orb]}  "
              f"M_4={M_4:4d}  B1_m2={m2_4:4d}  ratio M_4/sqrt(|m2|)={(M_4/(abs(m2_4)**0.5)) if m2_4!=0 else None:.4f}")

print("\n-- 2. Generation's 16: M_16 = sum(Q-E) --")
for gen in (1, 2, 3, 4):
    g16 = [r for r in ROOTS if OL[r].generation == gen]
    M_16 = sum(CNTS[r][1] - CNTS[r][0] for r in g16)
    print(f"  OL copy {gen}: sum(Q - E) = {M_16}")
for gen in (1, 2, 3, 4):
    g16 = [r for r in ROOTS if OLD[r].generation == gen]
    M_16 = sum(CNTS[r][1] - CNTS[r][0] for r in g16)
    print(f"  OLD (gN) copy {gen}: sum(Q - E) = {M_16}")
for k in ("1", "2", "3"):
    pair = tuple(sorted(p for p in ("1", "2", "3") if p != k))
    g15 = [r for r in ROOTS if (TL[r].kind in ("Q","u^c","e^c") and places(r)==(k,)) or (TL[r].kind in ("d^c","L") and places(r)==pair)]
    M_15 = sum(CNTS[r][1] - CNTS[r][0] for r in g15)
    print(f"  TL gen {k} (15 roots): sum(Q - E) = {M_15} (with mover +N{k}>4: {M_15 - 6})")

print("\n-- Equivalence verdict --")
print("  Inertial m^2 (B1) and gravitational flux M_count = sum(Q - E) are UNRELATED (opposite signs on e^c, u^c, d^c; L has M_count = 0 while m^2 = 108 or 238; W has M_count = +120 while m^2 = 0).")
