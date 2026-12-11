import sys
sys.dont_write_bytecode = True

import json, os, math
import sympy as sp

DIR = os.path.dirname(__file__)
data = json.load(open(os.path.join(DIR, "certs.json")))
states40 = [tuple(r) for r in data["states40"]]
L0 = [tuple(r) for r in data["L0"]]
Lbar0 = [tuple(r) for r in data["Lbar0"]]
cases = data["cases"]

ROOT_DIR = os.path.abspath(os.path.join(DIR, "..", "..", ".."))
sys.path.insert(0, ROOT_DIR)
from physics.e8 import inner

E_FK = [
    [1, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 0],
    [0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 1],
]

def fk_dot(a, b):
    return sum(a[i] * E_FK[i][j] * b[j] for i in range(8) for j in range(8))

def eps(a, b):
    return 1 if fk_dot(a, b) % 2 == 0 else -1

def sgm(r):
    return eps(r, tuple(-x for x in r))

def add_v(a, b):
    return tuple(a[i] + b[i] for i in range(8))

def neg_v(a):
    return tuple(-x for x in a)

def form_B(weights):
    phi = {}
    for k, w in enumerate(weights):
        if w != 0:
            phi[Lbar0[k]] = w
            phi[L0[k]] = w
    A = sp.zeros(40, 40)
    for i, a in enumerate(states40):
        for j, b in enumerate(states40):
            if inner(a, b) == -1:
                r = neg_v(add_v(a, b))
                if r in phi:
                    A[i, j] = eps(a, b) * sgm(r) * phi[r]
    # Verify skew-symmetry and block off-diagonal structure
    assert A.T == -A
    assert A[:20, :20].is_zero_matrix
    assert A[20:, 20:].is_zero_matrix
    return A[:20, 20:]  # 20 x 20 upper-right block B

certs20 = []
for cname, weights in cases:
    B = form_B(weights)
    _, cols = B.rref()
    cols = list(cols)
    k = len(cols)
    _, rows = B[:, cols].T.rref()
    rows = list(rows)
    assert len(rows) == k
    S = B.extract(rows, cols)
    S_inv = S.inv()  # rational exact!
    denoms = [int(sp.fraction(S_inv[i, j])[1]) for i in range(k) for j in range(k)]
    d = 1
    for x in denoms:
        d = math.lcm(d, x)
    inv_int = sp.Matrix(k, k, lambda i, j: int(S_inv[i, j] * d))
    assert inv_int * S == d * sp.eye(k)
    assert d * B == B[:, cols] * (inv_int * B[rows, :])
    ker_left = B.T.nullspace()  # vectors in 20 = L0+Lbar0!
    ker_int = []
    for v in ker_left:
        ds = [int(sp.fraction(x)[1]) for x in v]
        l = 1
        for x in ds:
            l = math.lcm(l, x)
        ker_int.append([int(x * l) for x in v])
    certs20.append({
        "name": cname, "weights": weights, "k": k, "rank40": 2 * k,
        "rows": rows, "cols": cols, "d": d,
        "inv": [[int(inv_int[i, j]) for j in range(k)] for i in range(k)],
        "ker20": ker_int,
    })
    print(f"{cname}: 20x20 rk={k} (40x40 rk={2*k}), d={d}, max|inv|={max(abs(int(inv_int[i,j])) for i in range(k) for j in range(k))}, len(ker20)={len(ker_int)}")

with open(os.path.join(DIR, "certs20.json"), "w") as f:
    json.dump({"states40": data["states40"], "L0": data["L0"], "Lbar0": data["Lbar0"], "certs20": certs20}, f)
