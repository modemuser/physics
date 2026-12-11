"""P5: ReadingA - the joint's A3 in Reading A, why F = 6Y is constant on the ring of five,
and whether any A3/square in W(E8) acts on Reading A like C4 does in Reading B.
Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L

RA = L.load_reading_a()
ROOTS = np.array(L.ROOTS, dtype=np.int64)
C = L.C8
I8 = L.I8
ip = L.ip8
W = L.W_MAT
b_A = RA["b"] # (-3,-6,-8,-15,-10,-6,-3,-1) = -dayVec
dayVec = -b_A
THETA = L.THETA8
S_TH = L.S_THETA8
S = [None] + [L.refl8_simple(k) for k in range(1, 9)]
C4 = S_TH @ S[8] @ S[7]

# 1. Where does the joint A3 sit relative to Reading A's still-5 and turning-5?
a3_roots = {tuple(I8[6]), tuple(I8[7]), tuple(-THETA)}
fr = list(a3_roots)
while fr:
    new = []
    for r in fr:
        for g in (S[7], S[8], S_TH):
            q = tuple(g @ np.array(r))
            if q not in a3_roots: a3_roots.add(q); new.append(q)
    fr = new

print("1. Joint A3 roots (12) in Reading A labels:")
a3_kinds = Counter()
for r in sorted(a3_roots):
    idx = L.ROOT_INDEX[r]
    rec = RA["labels"][idx]
    # Check projection onto still-5 (y) and turning-5 (yp)
    a3_kinds[(rec["kind"], str(rec["Y"]), str(rec["T3"]), str(rec["Q"]), tuple(str(x) for x in rec["y"]), tuple(str(x) for x in rec["yp"]))] += 1
    print(f"  root={list(r)} kind={rec['kind']:14s} Y={str(rec['Y']):5s} T3={str(rec['T3']):4s} Q={str(rec['Q']):5s} y={[str(x) for x in rec['y']]} yp={[str(x) for x in rec['yp']]}")

# Check pairing of {a7, a8, -theta} with still-5 and turning-5
print("\nPairing of {a7, a8, -theta} with Reading A still-5 (c_still) and turning-5 (c_turn):")
for name, vec in [("a7", I8[6]), ("a8", I8[7]), ("-theta", -THETA)]:
    ys = [str(ip(vec, c)) for c in RA["c_still"]]
    yps = [str(ip(vec, c)) for c in RA["c_turn"]]
    print(f"  {name:7s}: y={ys}, yp={yps}")

# 2. Verify F_A = <alpha, b_A> = 6 Y'_A (and forward daySum = -6 Y'_A) on all 240 roots,
#    so F is constant across the 5 places of the ring of five!
for rec in RA["labels"]:
    r = rec["root"]
    assert ip(r, b_A) == 6 * rec["Y"]
    assert ip(r, dayVec) == -6 * rec["Y"]
print("\n2. Proven: b_A = 6 * Yv_A, so F_A(r) = 6 * Y'_A(r) on ALL 240 roots!")
print("   Since Y'_A depends only on kind (Q, u^c, d^c, L, e^c, nu^c), F is strictly constant over the 5 places!")

# Check R_3 on Reading A's 5 places (tens: Q, u^c, e^c; fives: d^c, L)
# R_3(r) = <r, dayVec> - (mu_3 . (p_1, p_2, p_3))
C3_inv = np.linalg.inv(C[:3, :3].astype(float))
c_std = [ip(I8[k], dayVec) for k in range(3)]
# Exact: mu_3 = [-2, -3/2, -2]
for kind in ("Q", "u^c", "e^c"):
    by_place = {}
    for rec in RA["labels"]:
        if rec["kind"] == kind:
            r = np.array(rec["root"], dtype=np.int64)
            p1, p2, p3 = ip(r, I8[0]), ip(r, I8[1]), ip(r, I8[2])
            R3 = Fraction(ip(r, dayVec)) - (-2*p1 - Fraction(3,2)*p2 - 2*p3)
            by_place.setdefault(rec["tl"][1], set()).add(str(R3))
    print(f"  Reading A {kind:4s} R_3 by place 0..4:", {k: sorted(v) for k, v in sorted(by_place.items())})

# 3. Is there an A3 / order-4 square on Reading A's turning-5?
# The turning-5 roots are c'_a - c'_b (20 roots of A4)!
# Take any 4 of the 5 turning places, say {0, 1, 2, 3}: simple roots c'_0 - c'_1, c'_1 - c'_2, c'_2 - c'_3!
# Let's construct these 3 roots explicitly in Z^8 and check:
# - Cartan matrix is A3!
# - Their Weyl group S4 fixes all 5 still-5 vectors c_0..c_4 (hence fixes Y'_A, T3'_A, colour, Q'_A, kind!)
# - Their Coxeter element T4_A = s_{c'2-c'3} s_{c'1-c'2} s_{c'0-c'1} has order 4, cycles places 0->3->2->1->0 (fixing place 4)!
# - What is its Gram of fixed vectors and what is F_A along its 4-cycle?
e_turn = []
for a in range(4):
    # c'_a - c'_{a+1} = (csB[a] - csB[a+1]) // 5
    diff = (RA["csB_5"][a] - RA["csB_5"][a+1]) // 5
    assert tuple(diff) in L.ROOT_INDEX
    e_turn.append(diff)
print("\n3. Turning-5 A4 simple roots e_0..e_3 = c'_a - c'_{a+1} all in ROOTS!")
C_turn_A3 = [[ip(e_turn[i], e_turn[j]) for j in range(3)] for i in range(3)]
print("   Cartan of {e_0, e_1, e_2}:", C_turn_A3)
T4_A = L.refl8_root(e_turn[2]) @ L.refl8_root(e_turn[1]) @ L.refl8_root(e_turn[0])
assert (np.linalg.matrix_power(T4_A, 4) == I8).all()
assert not (T4_A @ T4_A == I8).all()
# Check T4_A fixes b_A (hence Gram is [[30,30,30,30],...], RANK 1!)
print("   T4_A fixes b_A?", (T4_A @ b_A == b_A).all())
bv_A = [np.linalg.matrix_power(np.linalg.matrix_power(T4_A, 3), i) @ dayVec for i in range(4)]
Gram_A = [[ip(bv_A[i], bv_A[j]) for j in range(4)] for i in range(4)]
print("   Gram of T4_A fixed vectors:", Gram_A, "rank:", int(np.linalg.matrix_rank(np.array(Gram_A, dtype=float))))
# Check which roots T4_A fixes and its action on places 0..4
nfix_A = sum(1 for r in ROOTS if (T4_A @ r == r).all())
print("   Roots fixed by T4_A:", nfix_A)
# What about ALL elements of W(E8) keeping Reading A's Y'_A?
# Any g keeping Y'_A fixes Yv_A = b_A / 6, hence fixes dayVec = -b_A!
# Therefore for ANY g in Stab_{W(E8)}(Y'_A), <g^i alpha, dayVec> = <alpha, dayVec> identically (constant tuple (F, F, F, F), rank 1)!
print("   THEOREM: Any g in W(E8) preserving Y'_A fixes b_A = 6 Yv_A, so every g-frame has rank 1 and constant day sum (F, F, F, F)!")

# Check 256 orders for b_ord vs b_A (note b_A is standard order; does F_A = 6Y'_A depend on order?
# The definition of Reading A itself uses the tick W_ord, so for each W_ord, b_ord = 6 Yv_{A, ord},
# hence F_{A, ord} = 6 Y'_{A, ord} in ALL 256 orders!)

res = {
    "a3_in_A_kinds": {str(k): v for k, v in a3_kinds.items()},
    "b_A_eq_6Y": True,
    "T4_A_fixes_b_A": bool((T4_A @ b_A == b_A).all()),
    "T4_A_nfix": nfix_A,
    "T4_A_gram": Gram_A
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("P5 DONE")
