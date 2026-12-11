"""T5: FourSubframesAtNine - E8 alone turns three (s_7, s_8 order 3 fixing copy 4); E9 turns four (S_4 / C4).
Machine side (E8 and E9).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
import numpy as np
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
C = L.C8; I8 = L.I8; ip = L.ip8
ROOTS = np.array(L.ROOTS, dtype=np.int64)
S = [None] + [L.refl8_simple(k) for k in range(1, 9)]
THETA = L.THETA8
S_TH = L.S_THETA8
RB = L.load_reading_b()

# Without node 0: arm's end has <s_7, s_8> ~= W(A2) = S_3 of order 6!
# Its Coxeter element P = s_7 s_8 (or s_8 s_7) has order 3 (CRY-809: fixes copy 4)!
P3 = S[7] @ S[8]
P3_inv = S[8] @ S[7]
assert (P3 @ P3 @ P3 == I8).all() and not (P3 == I8).all()
W_A2_arm = {tuple(I8.flatten()): I8.copy()}
fr = [I8.copy()]
while fr:
    new = []
    for M in fr:
        for g in (S[7], S[8]):
            N = g @ M
            k = tuple(N.flatten())
            if k not in W_A2_arm: W_A2_arm[k] = N; new.append(N)
    fr = new
assert len(W_A2_arm) == 6

# Orbits of P3 = s_7 s_8 on the 240 roots, and on RB copies 1..4:
p3_orbs = Counter()
seen = set()
for r in ROOTS:
    t = tuple(r)
    if t in seen: continue
    orb = {t, tuple(P3 @ r), tuple(P3 @ (P3 @ r))}
    seen |= orb
    p3_orbs[len(orb)] += 1
print("E8 arm end P = s_7 s_8 (order 3) orbits on 240 roots:", dict(sorted(p3_orbs.items())))

# Fixed roots of P3 and <s_7, s_8>:
p3_fix = sum(1 for r in ROOTS if (P3 @ r == r).all())
a2_fix = sum(1 for r in ROOTS if all((M @ r == r).all() for M in W_A2_arm.values()))
# Check RB copies under <s_7, s_8> and P3:
copy_imgs = Counter()
for rec in RB["labels"]:
    if rec["copy"] in (1, 2, 3, 4):
        q = tuple(P3 @ np.array(rec["root"]))
        copy_imgs[(rec["copy"], RB["labels"][L.ROOT_INDEX[q]]["copy"])] += 1
print("RB matter copy transitions under P3 = s_7 s_8:", dict(sorted(copy_imgs.items())))

# With node 0 (E9's closing node): {s_7, s_8, s_0} generates W(A3) ~= S_4 (order 24),
# and the linear Coxeter element C4 = s_0 s_8 s_7 has order 4 (40 fixed, 10x2, 45x4, 4 copies cycling 1->4->3->2->1)!
# Furthermore, note E8's own theta reflection s_theta ALREADY lives in W(E8),
# so <s_7, s_8, s_theta> IS a Weyl subgroup of W(E8),
# EXCEPT inside Bourbaki E8's simple nodes {1..8}, only {7, 8} sit at the arm's end (order 3, fixing copy 4),
# while node 0 of E9 gives the 3rd simple node -theta closing A2 into A3 (turns 3 -> turns 4)!
# Also check P3 on E9 stack frames: s_7 and s_8 both fix n (Delta n = 0 identically),
# so P3_E9 (ofPair h n) = ofPair (P3 h) n (completely flat, fixing n and copy 4!),
# whereas closing node 0 adds +1 at copy 3 -> copy 4 (seat = (0,0,0,1)) and makes order 4 on stack!
res = {
    "W_A2_arm_size": len(W_A2_arm),
    "P3_orbits": dict(sorted(p3_orbs.items())),
    "P3_fixed": p3_fix,
    "W_A2_fixed": a2_fix,
    "P3_RB_copy_transitions": {str(k): v for k, v in sorted(copy_imgs.items())}
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("T5 DONE")
