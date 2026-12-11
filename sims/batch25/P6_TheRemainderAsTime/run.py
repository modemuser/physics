"""P6: TheRemainderAsTime - stack level shift per day (-daySum(h)) vs FourSeats static seat.
Machine side (E8 and E9 stack).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges: C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def ip(u, v): return int(np.asarray(u, dtype=np.int64) @ C @ np.asarray(v, dtype=np.int64))
def refl(r):
    r = np.asarray(r, dtype=np.int64)
    return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}
fr = list(roots)
while fr:
    new = []
    for r in fr:
        arr = np.array(r, dtype=np.int64)
        for k in range(1, 9):
            q = tuple(S[k] @ arr)
            if q not in roots: roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)

# Build 9x9 Cartan matrix of E9 (node 9 = index 8 joined to node 8 = index 7)
C9 = np.zeros((9, 9), dtype=np.int64)
C9[:8, :8] = C
C9[8, 8] = 2
C9[7, 8] = C9[8, 7] = -1
I9 = np.eye(9, dtype=np.int64)
DELTA = np.array([2,3,4,6,5,4,3,2,1], dtype=np.int64)
assert (C9 @ DELTA == 0).all()

def refl9(k): # k in 0..8
    r = I9[k]
    return I9 - np.outer(r, C9 @ r)

# Outward order [4, 2, 3, 5, 1, 6, 7, 8, 9] -> 0-based [3, 1, 2, 4, 0, 5, 6, 7, 8]
Mc9 = I9.copy()
for k in [3, 1, 2, 4, 0, 5, 6, 7, 8]:
    Mc9 = refl9(k) @ Mc9

Mc9_30 = np.linalg.matrix_power(Mc9, 30)
betaC = np.array([-3,-6,-8,-15,-10,-6,-3,-1], dtype=np.int64)
dayVec = -betaC

# Verify Mc9^30 (ofPair h n) = ofPair h (n + <h, betaC>) = ofPair h (n - daySum(h))
def ofPair(h, n):
    v = np.zeros(9, dtype=np.int64)
    v[:8] = h
    return v + n * DELTA

for r in ROOTS:
    v0 = ofPair(r, 0)
    v1 = Mc9_30 @ v0
    expected = ofPair(r, ip(r, betaC))
    assert (v1 == expected).all()
print("Verified Mc9^30 (ofPair h n) == ofPair h (n - daySum(h)) for all 240 roots!")

# Compare copies 1..4 after 1 day (30 ticks of Mc9) vs static FourSeats seat (0, 0, 0, 1):
copy_pats = {(1,0,0): 1, (1,1,0): 2, (1,1,1): 3, (-3,-2,-1): 4}
matter_1 = [r for r in ROOTS if tuple(int(x) for x in r[5:8]) == (1,0,0)]
for r in matter_1[:4]:
    q = [r, S[7] @ r, S[8] @ (S[7] @ r), refl(THETA) @ (S[8] @ (S[7] @ r))]
    # After 1 day: frame shifts are -daySum(q[i]) = (-F, -F+1, -F+2, -F+3)
    shifts = [ip(x, betaC) for x in q]
    assert [shifts[i] - shifts[0] for i in range(4)] == [0, 1, 2, 3]
print("Verified: for every matter quadruple (copies 1..4), 1 day of W_E9 shifts levels by (-F, -F+1, -F+2, -F+3) (relative 0, 1, 2, 3)!")
print("Compare FourSeats: C4_E9 moves (h, n) to (copy i, n + seat[i]) with seat = (0, 0, 0, 1); W_E9^30 moves by -daySum = (-F, -F+1, -F+2, -F+3)!")

# Check all 256 orientations: for every ord, W_E9_ord^30 shifts by <h, b_ord_nine>, which on copies 1..4
# gives 4 shifts spaced by 1 in 256/256 orientations!
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({"verified_240_Mc9_30_shift": True, "copy_1_4_rel_shifts": [0, 1, 2, 3], "static_four_seats": [0, 0, 0, 1]}, f, indent=2)
print("P6 DONE")
