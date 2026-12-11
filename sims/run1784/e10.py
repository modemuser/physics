"""Run 1784: E10 (and E11, E12) in simple-root coordinates, built on run 1780's base (E8, the hub order, the Higgs side roots).
A vector is its coefficients c_1..c_n on the simple roots (nodes 1..8 Bourbaki, 9 the closing node hung on 8, 10 on 9, ...).
E10 coordinates (x, L, f): x = sum_{i<=8} c_i alpha_i - c_9 theta (E8 part, simple-root coordinates), L = c_10, f = c_9 - c_10;
form <v, w> = v^T C w = x.x' - L f' - L' f. Checked below."""
import sys
sys.path.insert(0, '<local-path>')
import numpy as np
from stack import *          # roots R, idx, base objects (hub_signs, order_from_orient, theta, pair8, Tvec, UP_ROOTS, DN_ROOTS, ...)
from base import e8

C8 = np.array(e8.CARTAN)
TH = np.array(theta)
def cartan(n):
    C = np.zeros((n, n), dtype=np.int64); C[:8, :8] = C8
    for i in range(8, n): C[i, i] = 2
    C[8, 7] = C[7, 8] = -1
    for i in range(9, n): C[i, i-1] = C[i-1, i] = -1
    return C
def refl_mat(C, i):
    n = len(C); M = np.eye(n, dtype=np.int64); M[i, :] -= C[i, :]        # s_i v = v - (C v)_i e_i
    return M
HUB = order_from_orient(hub_signs())          # nine nodes, first applied first
def coxeter(n, extra_first=False):
    """T_n: the nine reflections in the hub order, then s_10, s_11, ..., s_n (first applied first) as an integer matrix."""
    C = cartan(n); T = np.eye(n, dtype=np.int64)
    seq = list(range(9, n)) + HUB if extra_first else HUB + list(range(9, n))
    for i in seq: T = refl_mat(C, i) @ T
    return T
def day9(n):
    C = cartan(n); T = np.eye(n, dtype=np.int64)
    for i in HUB: T = refl_mat(C, i) @ T
    return np.linalg.matrix_power(T, 30)
def vec(x, L, f, n=10):
    """(x, L, f) -> coefficients (x in E8 simple-root coordinates)."""
    c = np.zeros(n, dtype=np.int64); c9 = f + L
    c[:8] = np.asarray(x) + c9*TH; c[8] = c9
    if n > 9: c[9] = L
    return c
def xLf(c):
    c = np.asarray(c); L = int(c[9]) if len(c) > 9 else 0; c9 = int(c[8])
    return tuple(int(v) for v in (c[:8] - c9*TH)), L, c9 - L
def form(C, a, b): return a @ C @ b
UPR = [np.array(r) for r in UP_ROOTS]; DNR = [np.array(r) for r in DN_ROOTS]          # sides (12),(13),(23)
FUP = [pair8(Tvec, r) for r in UP_ROOTS]; FDN = [pair8(Tvec, r) for r in DN_ROOTS]

if __name__ == '__main__':
    C10 = cartan(10)
    print("det C10", round(np.linalg.det(C10)), "det C11", round(np.linalg.det(cartan(11))), "det C12", round(np.linalg.det(cartan(12))))
    rng = np.random.default_rng(1)
    for _ in range(200):
        x = rng.integers(-3, 4, 8); L, f = rng.integers(-3, 4, 2); y = rng.integers(-3, 4, 8); L2, f2 = rng.integers(-3, 4, 2)
        a = vec(x, L, f); b = vec(y, L2, f2)
        assert form(C10, a, b) == x @ C8 @ y - L*f2 - L2*f, "form"
        assert xLf(a) == (tuple(int(t) for t in x), L, f)
    s10 = refl_mat(C10, 9)
    for _ in range(50):
        x = rng.integers(-3, 4, 8); L, f = rng.integers(-3, 4, 2)
        assert xLf(s10 @ vec(x, L, f)) == (tuple(int(t) for t in x), f, L), "s10 exchanges level and frame"
    D = day9(10)
    for r in R:
        a = vec(r, 0, 0); assert xLf(D @ a) == (tuple(r), 0, pair8(Tvec, r)), "day on the stack"
    print("checks passed: form x.x - 2Lf; s10 swaps L and f; the hub day sends (h,0,0) to (h,0,<h,Tvec>)")
    print("F up sides (12),(13),(23):", FUP, " down:", FDN)
    for n in (10, 11, 12):
        T = coxeter(n); C = cartan(n); assert (T.T @ C @ T == C).all()
        ev = np.linalg.eigvals(T.astype(float)); print(f"E{n}: |ev| max {max(abs(ev)):.6f}; unit-circle angles/pi",
            np.round(sorted(np.angle(ev[np.abs(np.abs(ev) - 1) < 1e-9])/np.pi), 5))
