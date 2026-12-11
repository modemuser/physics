"""Shared exact E8 + E12 library for Batch 8 ("The place is a label").

Uses Bourbaki numbering throughout (0-based indices 0..11 for nodes 1..12):
- Nodes 0..7: E8 (branch node 2 at index 1 attached to hub node 4 at index 3).
- Nodes 8..11: extensions 9..12 along the chain from node 8 (index 7).
- Null links n_1..n_4: n_1 = -delta_1 = -(2,3,4,6,5,4,3,2,1,0,0,0),
  n_{j+1} = n_j - e_{9+j} (so n_j = -delta_j, matching sims/run1804/run.py and
  RowOfSeven.lean's `nLink`).
- Day vector: b = +Tvec = (3,6,8,15,10,6,3,1) = -DayOutFromHub.betaC.
  With c = s_9 s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4 (0-based [8,7,6,5,0,4,2,1,3]),
  c^30(x) = x + <x, -b> delta_1 - <x, delta_1> (-b) - 15 <x, delta_1> delta_1.
"""
import sys
import itertools
from fractions import Fraction as F
from collections import Counter
import sympy as sp

ROOT_DIR = "<local-path>"
if ROOT_DIR not in sys.path:
    sys.path.insert(0, ROOT_DIR)
if "<local-path>" not in sys.path:
    sys.path.insert(0, "<local-path>")

import lib_hinge as lh  # E8 roots, SM wires, Frenkel-Kac bracket_N, copies

N = 12
EDGES_12 = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)] + [
    (k, k + 1) for k in range(8, N)
]
C12 = [[0] * N for _ in range(N)]
for i in range(N):
    C12[i][i] = 2
for a, b in EDGES_12:
    C12[a - 1][b - 1] = C12[b - 1][a - 1] = -1

C12_NB = [[j for j in range(N) if C12[i][j] == -1] for i in range(N)]
C12_mat = sp.Matrix(C12)
C8_mat = sp.Matrix(8, 8, lambda i, j: C12[i][j])
C8_inv = C8_mat.inv()

ZERO12 = (F(0),) * N


def ip12(x, y):
    """Exact rational Killing pairing on E12 (simple-root basis)."""
    tot = F(0)
    for i in range(N):
        xi = F(x[i])
        if xi == 0:
            continue
        tot += xi * (2 * F(y[i]) - sum(F(y[j]) for j in C12_NB[i]))
    return tot


def lin12(*terms):
    out = [F(0)] * N
    for c, v in terms:
        fc = F(c)
        if fc == 0:
            continue
        for i in range(N):
            out[i] += fc * F(v[i])
    return tuple(out)


def e12(k_1based):
    return tuple(F(1 if i == k_1based - 1 else 0) for i in range(N))


def ext8(v8):
    return tuple(F(v) for v in v8) + (F(0),) * 4


def refl12(k_1based, x):
    idx = k_1based - 1
    c = 2 * F(x[idx]) - sum(F(x[j]) for j in C12_NB[idx])
    out = list(x)
    out[idx] = F(out[idx]) - c
    return tuple(out)


def reflv12(r, x):
    c = ip12(x, r)
    return tuple(F(x[i]) - c * F(r[i]) for i in range(N))


def word12(ws_1based, x):
    for k in reversed(ws_1based):
        x = refl12(k, x)
    return x


def mat_of_word12(ws_1based):
    return sp.Matrix(N, N, lambda i, j: word12(ws_1based, e12(j + 1))[i])


# Null links and copies
THETA8 = (2, 3, 4, 6, 5, 4, 3, 2)
d1 = tuple(F(v) for v in THETA8 + (1, 0, 0, 0))
DELTA = [d1]
for j in range(3):
    DELTA.append(lin12((1, DELTA[-1]), (1, e12(10 + j))))
LINKS = [lin12((-1, d)) for d in DELTA]  # n_1..n_4
W12 = lin12(*[(1, x) for x in LINKS])     # w = n_1+n_2+n_3+n_4

TAU8 = {
    1: (F(1, 2), 1, 1, F(3, 2), 1, 1, 0, 0),
    2: (F(1, 2), 1, 1, F(3, 2), 1, 1, 1, 0),
    3: (F(1, 2), 1, 1, F(3, 2), 1, 1, 1, 1),
    4: (F(-3, 2), -2, -3, F(-9, 2), -4, -3, -2, -1),
}
TAU = [ext8(TAU8[j]) for j in (1, 2, 3, 4)]
U_E8 = lin12(*[(F(1, 2), x) for x in TAU])
T_TET = [lin12((1, x), (F(-1, 2), U_E8)) for x in TAU]
S_TET = [lin12((1, x), (F(-1, 4), W12)) for x in LINKS]

# Row of seven E_1..E_7 and rho = w - 3 tau_4
RHO = lin12((1, W12), (-3, TAU[3]))
SEATS = [TAU[0], TAU[1], TAU[2]] + [lin12((1, TAU[3]), (-1, LINKS[j])) for j in range(4)]

# Day vector b = +Tvec = (3,6,8,15,10,6,3,1)
TVEC8 = (3, 6, 8, 15, 10, 6, 3, 1)
DAY_B = ext8(TVEC8)

# Project tick c = s_9 s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4 (4 applied first)
OUT_ORDER = [4, 2, 3, 5, 1, 6, 7, 8, 9]
TICK_C_WORD = list(reversed(OUT_ORDER))

# Decomposition x = E8_part + sum a_j n_j
_LINK_GRAM_INV = sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1).inv()


def dec12(x):
    """Decompose x in E12*Q into (lambda8 in E8*Q, link_coeffs a_1..a_4)."""
    pn = sp.Matrix([ip12(x, z) for z in LINKS])
    c = _LINK_GRAM_INV * pn
    a = tuple(F(int(sp.numer(ci)), int(sp.denom(ci))) for ci in c)
    rest = lin12((1, x), *[(-a[j], LINKS[j]) for j in range(4)])
    assert all(v == 0 for v in rest[8:]), (x, rest)
    return rest[:8], a


def classify_e12(v, cap=100000):
    """Exact root classification in E12: 'zero', 'real', 'imag', 'not-a-root', 'nonintegral', 'mixed'."""
    if any(F(x).denominator != 1 for x in v):
        return "nonintegral"
    vi = [int(F(x)) for x in v]
    if not any(vi):
        return "zero"
    if all(x >= 0 for x in vi):
        pass
    elif all(x <= 0 for x in vi):
        vi = [-x for x in vi]
    else:
        return "mixed"
    nrm = sum(vi[i] * (2 * vi[i] - sum(vi[j] for j in C12_NB[i])) for i in range(N))
    if nrm > 2 or nrm == 1:
        return "not-a-root"
    for _ in range(cap):
        p = [2 * vi[i] - sum(vi[j] for j in C12_NB[i]) for i in range(N)]
        pos = [i for i in range(N) if p[i] > 0]
        if not pos:
            if nrm == 2:
                return "not-a-root"
            supp = [i for i in range(N) if vi[i] > 0]
            seen = {supp[0]}
            fr = [supp[0]]
            while fr:
                a = fr.pop()
                for c_ in supp:
                    if c_ not in seen and c_ in C12_NB[a]:
                        seen.add(c_)
                        fr.append(c_)
            return "imag" if len(seen) == len(supp) else "not-a-root"
        if nrm == 2 and sum(vi) == 1:
            return "real"
        i = pos[0]
        vi[i] -= p[i]
        if vi[i] < 0 or any(x < 0 for x in vi):
            return "not-a-root"
    return "cap"


def cuts_all():
    """All 35 four-subsets S of {0..6} (0-based seats 0..6, ours = (3,4,5,6)) with sigma_S words."""
    ours = (3, 4, 5, 6)
    res = {}
    for S in itertools.combinations(range(7), 4):
        comp = [i for i in range(7) if i not in S]
        target = comp + list(S)  # E_a -> E_{target[a]}
        # Bubble sort target -> [0..6] with adjacent transpositions s_{7+k}
        arr = list(target)
        swaps = []
        for i in range(7):
            for j in range(6 - i):
                if arr[j] > arr[j + 1]:
                    arr[j], arr[j + 1] = arr[j + 1], arr[j]
                    swaps.append(7 + j)
        # Verify sigma_S sends SEATS[a] to SEATS[target[a]] (apply swaps in reverse if needed)
        # Let's check word(swaps, SEATS[a]):
        w_try = swaps
        if not all(word12(w_try, SEATS[a]) == SEATS[target[a]] for a in range(7)):
            w_try = list(reversed(swaps))
        assert all(word12(w_try, SEATS[a]) == SEATS[target[a]] for a in range(7))
        res[S] = w_try
    return res


# 256 orientations of affine E8 (run 1816 convention)
AFF_EDGES = [(4, 3), (3, 1), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
AFF_EDGE_NAMES = "ABCDEFGH"


def order_of_bits(bits):
    before = {k: set() for k in range(1, 10)}
    for (a, b), s in zip(AFF_EDGES, bits):
        if s:
            before[b].add(a)
        else:
            before[a].add(b)
    order = []
    left = set(range(1, 10))
    while left:
        nxt = sorted(k for k in left if before[k] <= set(order))
        order.append(nxt[0])
        left.remove(nxt[0])
    return order


def orient_of_order(order):
    pos = {k: i for i, k in enumerate(order)}
    return tuple(1 if pos[a] < pos[b] else 0 for a, b in AFF_EDGES)


def self_test():
    # Links and seats
    for i in range(4):
        for j in range(4):
            assert ip12(LINKS[i], LINKS[j]) == (0 if i == j else -1)
    for a in range(7):
        for b in range(7):
            assert ip12(SEATS[a], SEATS[b]) == (1 if a == b else 0)
        assert ip12(SEATS[a], RHO) == 0
    assert ip12(RHO, RHO) == -3
    assert ip12(W12, W12) == -12
    # Day readings
    assert tuple(ip12(DAY_B, SEATS[a]) for a in range(7)) == (1, 0, -1, -2, -2, -2, -2)
    assert ip12(DAY_B, RHO) == 6
    assert all(ip12(DAY_B, LINKS[j]) == 0 for j in range(4))
    # Tick c^30 check
    Mc = mat_of_word12(TICK_C_WORD)
    Mc30 = Mc ** 30
    for j in range(4):
        expected = lin12((1, LINKS[j]), (1, DAY_B), (15, LINKS[0])) if j > 0 else LINKS[0]
        got = tuple(Mc30[i, 0] if False else sum(Mc30[i, k] * LINKS[j][k] for k in range(N)) for i in range(N))
        assert got == expected, (j, got, expected)
    # Verify c(n_j) = n_j + (tau_3 - tau_4 + n_1) for j=1,2,3 (0-based)
    X1 = lin12((1, TAU[2]), (-1, TAU[3]), (1, LINKS[0]))
    assert word12(TICK_C_WORD, LINKS[0]) == LINKS[0]
    for j in (1, 2, 3):
        assert word12(TICK_C_WORD, LINKS[j]) == lin12((1, LINKS[j]), (1, X1))
    # Verify orientations
    assert orient_of_order(OUT_ORDER) == (1,) * 8


if __name__ == "__main__":
    self_test()
    print("lib_batch8 self_test passed: all E12/E8/day/tick identities verified.")
