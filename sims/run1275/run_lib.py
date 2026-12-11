"""Run 1275: the seam between the gate's NOR form and its NAND form. numpy only, exact, no chance."""
import json, time
from collections import Counter
import numpy as np

PI = [1, 2, 0]          # new slot j takes old slot PI[j]: p from q, q from r, r from p
SH = [-1, 1, -1]        # wire in slot j moves SH[j] places
NOR = lambda p, q: 1 - (p | q)
NAND = lambda p, q: 1 - (p & q)
AND = lambda p, q: p & q
OR = lambda p, q: p | q
FORMS = {"NOR": NOR, "NAND": NAND, "AND": AND, "OR": OR}

# ---------------- exhaustive rings: state bit 3i+j
def machine(N, gs):
    S = 1 << (3 * N)
    xs = np.arange(S, dtype=np.uint32)
    b = [[((xs >> np.uint32(3 * i + j)) & np.uint32(1)).astype(np.uint8) for j in range(3)] for i in range(N)]
    gw = [[b[i][0], b[i][1], b[i][2] ^ gs[i](b[i][0], b[i][1]).astype(np.uint8)] for i in range(N)]
    out = np.zeros(S, dtype=np.uint32)
    for i in range(N):
        for j in range(3):
            src = (i - SH[j]) % N
            out |= gw[src][PI[j]].astype(np.uint32) << np.uint32(3 * i + j)
    return out.astype(np.int64)

def cycle_type(F):
    m = np.arange(len(F), dtype=np.int64); p = F.copy()
    while True:
        m2 = np.minimum(m, m[p])
        if (m2 == m).all(): break
        m = m2; p = p[p]
    cnt = np.bincount(m, minlength=len(F)); lens = cnt[cnt > 0]
    return dict(sorted(Counter(lens.tolist()).items()))

def stretch_gs(N, k):
    return [NAND if i < k else NOR for i in range(N)]


def run_line(L, kinds, x0, T, flip=None):
    """kinds: uint8 array, 1 = NAND. Returns written values W[t, i] for t = 0..T-1 (r after the gate at tick t)."""
    x = x0.copy()
    if flip is not None: x[flip[0], flip[1]] ^= 1
    W = np.zeros((T, L), dtype=np.uint8)
    for t in range(T):
        p, q, r = x[:, 0], x[:, 1], x[:, 2]
        g = np.where(kinds == 1, 1 - (p & q), 1 - (p | q)).astype(np.uint8)
        r2 = r ^ g
        W[t] = r2
        gw = [p, q, r2]
        x = np.stack([np.roll(gw[PI[j]], SH[j]) for j in range(3)], axis=1)
    return W, x

def uniform_written(kind, T, start):
    """written stream of one place in a uniform machine from a uniform start (place-local)."""
    w = np.array(start, dtype=np.uint8); res = []
    for t in range(T):
        p, q, r = w
        g = (1 - (p & q)) if kind == 1 else (1 - (p | q))
        r2 = r ^ g; res.append(int(r2))
        gw = [p, q, r2]; w = np.array([gw[PI[j]] for j in range(3)], dtype=np.uint8)
    return np.array(res, dtype=np.uint8)

def period_of(s):
    n = len(s)
    for P in range(1, n // 3):
        if (s[P:] == s[:-P]).all(): return P
    return None

