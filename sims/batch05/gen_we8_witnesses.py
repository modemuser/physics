import itertools
from collections import deque
import numpy as np

Bl = [
   [1, -1, -1, -1, -1, -1, -1, 1],
   [2, 2, 0, 0, 0, 0, 0, 0],
   [-2, 2, 0, 0, 0, 0, 0, 0],
   [0, -2, 2, 0, 0, 0, 0, 0],
   [0, 0, -2, 2, 0, 0, 0, 0],
   [0, 0, 0, -2, 2, 0, 0, 0],
   [0, 0, 0, 0, -2, 2, 0, 0],
   [0, 0, 0, 0, 0, -2, 2, 0],
]
B = np.array(Bl, dtype=int)
C8 = (B @ B.T) // 4
C8_inv = np.round(np.linalg.inv(C8)).astype(int)
assert np.array_equal(C8 @ C8_inv, np.eye(8, dtype=int))
assert np.array_equal(B.T @ C8_inv @ B, 4 * np.eye(8, dtype=int))

def to_simple(M_wire):
    num = C8_inv @ B @ M_wire @ B.T
    assert np.all(num % 4 == 0)
    return num // 4

# Generators in simple-root coordinates:
# 0..6: swaps (0,1)..(6,7)
# 7: flip(0,1)
# 8: H_coin = (1/4)J - I
gens = []
for i in range(7):
    M = np.eye(8, dtype=int)
    M[i, i] = 0; M[i+1, i+1] = 0; M[i, i+1] = 1; M[i+1, i] = 1
    gens.append(to_simple(M))

flip01 = np.eye(8, dtype=int); flip01[0, 0] = -1; flip01[1, 1] = -1
gens.append(to_simple(flip01))

H4 = np.ones((8, 8), dtype=int) - 4 * np.eye(8, dtype=int)
numH = C8_inv @ B @ H4 @ B.T
assert np.all(numH % 16 == 0)
M_H = numH // 16
gens.append(M_H)

gens_mod2 = [G % 2 for G in gens]

def q2(c):
    diag = sum(c[i]*c[i] for i in range(8))
    off = sum(C8[i, j]*c[i]*c[j] for i in range(8) for j in range(i+1, 8))
    return (diag + off) % 2

# Verify all generators mod 2 preserve q2
for gidx, Gm in enumerate(gens_mod2):
    for bits in itertools.product((0, 1), repeat=8):
        v = tuple(((Gm @ np.array(bits, dtype=int)) % 2).tolist())
        assert q2(v) == q2(bits), f"gen {gidx} fails q2 preservation"

c0 = (0, 1, 1, 0, 0, 0, 0, 0)
# Check BFS orbit from c0
witness = {c0: []}
q = deque([c0])
while q:
    cur = q.popleft()
    cv = np.array(cur, dtype=int)
    for gidx, Gm in enumerate(gens_mod2):
        nxt = tuple(((Gm @ cv) % 2).tolist())
        if nxt not in witness:
            witness[nxt] = [gidx] + witness[cur]  # apply right-to-left: G_new * cur
            q.append(nxt)

all_f2_0 = [tuple(bits) for bits in itertools.product((0, 1), repeat=8) if any(bits) and q2(bits) == 0]
assert len(all_f2_0) == 135
assert set(witness.keys()) == set(all_f2_0)
max_len = max(len(w) for w in witness.values())
print(f"Verified 135 orbit witnesses cleanly! Max word length: {max_len}")

# Verify forward evaluation on all 135 witnesses
for target, word in witness.items():
    v = np.array(c0, dtype=int)
    for gidx in reversed(word):
        v = (gens_mod2[gidx] @ v) % 2
    assert tuple(v.tolist()) == target

# Check wire expression of row 0..7 simple reflections & u_wire = (1^8) in simple coords:
# Notice 4*e_i in simple coords:
for i in range(8):
    ei4 = np.zeros(8, dtype=int); ei4[i] = 4
    ci = (C8_inv @ B @ ei4) // 4
    assert np.array_equal(B.T @ ci, ei4)
    assert tuple((ci % 2).tolist()) == c0
print("All 8 coordinate basis vectors 4*e_i map to c0 mod 2!")

u_wire = np.ones(8, dtype=int)
cu = (C8_inv @ B @ u_wire) // 4
assert np.array_equal(B.T @ cu, u_wire)
print("u_wire = (1^8) in simple coords:", cu.tolist())
print("diag(1,-1^6,1) * M_H * ... check:")
d0 = np.diag([1,-1,-1,-1,-1,-1,-1,1])
d0_s = to_simple(d0)
neg_I_s = to_simple(-np.eye(8, dtype=int))
S_E8_0 = np.eye(8, dtype=int); S_E8_0[0, :] -= C8[0, :]
assert np.array_equal(d0_s @ neg_I_s @ M_H @ d0_s, S_E8_0)
print("S_E8[0] == d0_s * (-I) * M_H * d0_s verified!")
# Also check H_coin^2 = 1 and S_E8[i] relations
assert np.array_equal(M_H @ M_H, np.eye(8, dtype=int))
print("M_H^2 == I verified!")

# Print Lean witness list compactly
items = []
for t in sorted(all_f2_0):
    items.append((list(t), witness[t]))
with open("sims/batch5/we8_witness_table.txt", "w") as out:
    for vec, w in items:
        out.write(f"  ({vec}, {w}),\n")
print("Wrote sims/batch5/we8_witness_table.txt with", len(items), "entries.")
