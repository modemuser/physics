"""Machine side. L7: The frame as one step."""
import os, json
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges:
    C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def refl(r): return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)
STD = [4,2,3,5,1,6,7,8,0]
W = I8.copy()
for k in STD:
    W = (S_TH if k == 0 else S[k]) @ W

def mord(M, cap=500):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I8).all(): return n
        X = M @ X
    return None

W30 = np.linalg.matrix_power(W, 30)
assert (W30 == I8).all()
S1, S2 = S[1], S[2]
U_frame = S2 @ W30 @ S1 @ W30 @ S2 @ W30 @ S1 @ W30
U_single = S2 @ W @ S1 @ W @ S2 @ W @ S1 @ W

interleaved = {}
for k in [1, 2, 3, 5, 6, 10, 15, 30]:
    Wk = np.linalg.matrix_power(W, k)
    Uk = S2 @ Wk @ S1 @ Wk @ S2 @ Wk @ S1 @ Wk
    interleaved[k] = mord(Uk, cap=500)

res = {
    "U_frame_4x30_is_identity": bool((U_frame == I8).all()),
    "U_single_tick_order": mord(U_single),
    "interleaved_Wk_orders": interleaved,
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write(json.dumps(res, indent=2) + "\n")
print("L7 ok:", res)
