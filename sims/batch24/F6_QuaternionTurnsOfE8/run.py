#!/usr/bin/env python3
"""F6: Explicit integer quaternion triple I, J, K on Bourbaki E8 (Machine side)."""
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent

C_E8 = [
    [2, 0, -1, 0, 0, 0, 0, 0],
    [0, 2, 0, -1, 0, 0, 0, 0],
    [-1, 0, 2, -1, 0, 0, 0, 0],
    [0, -1, -1, 2, -1, 0, 0, 0],
    [0, 0, 0, -1, 2, -1, 0, 0],
    [0, 0, 0, 0, -1, 2, -1, 0],
    [0, 0, 0, 0, 0, -1, 2, -1],
    [0, 0, 0, 0, 0, 0, -1, 2],
]

# Bourbaki simple roots in R^8 as Fractions (rows = alpha_0..alpha_7)
# Standard Bourbaki ordering:
# a0 = 1/2(1, -1, -1, -1, -1, -1, -1, 1)  (a0.a2 = -1, others 0)
# a1 = (1, 1, 0, 0, 0, 0, 0, 0)           (a1.a3 = -1, others 0)
# a2 = (-1, 1, 0, 0, 0, 0, 0, 0)          (a2.a0 = -1, a2.a3 = -1)
# a3 = (0, -1, 1, 0, 0, 0, 0, 0)
# a4 = (0, 0, -1, 1, 0, 0, 0, 0)
# a5 = (0, 0, 0, -1, 1, 0, 0, 0)
# a6 = (0, 0, 0, 0, -1, 1, 0, 0)
# a7 = (0, 0, 0, 0, 0, -1, 1, 0)
H = Fraction(1, 2)
E_BASIS = [
    [H, -H, -H, -H, -H, -H, -H, H],
    [Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0)],
]


def inv_mat_frac(M):
    n = len(M)
    A = [list(row) + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        d = A[col][col]
        A[col] = [x / d for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][j] - f * A[col][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def matmul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def transpose(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def matvec(A, v):
    return [sum(row[j] * v[j] for j in range(len(v))) for row in A]


def pair(u, v):
    return sum(u[i] * C_E8[i][j] * v[j] for i in range(8) for j in range(8))


def refl(i):
    M = [[1 if r == c else 0 for c in range(8)] for r in range(8)]
    for j in range(8):
        M[i][j] -= C_E8[i][j]
    return M


def s_mat(i):
    # Column-vector action: s_i(v) = v - (E8*v)_i e_i
    M = [[1 if r == c else 0 for c in range(8)] for r in range(8)]
    for c in range(8):
        M[i][c] -= C_E8[i][c]
    return M


def gen_roots():
    gens = [s_mat(i) for i in range(8)]
    seen = set()
    roots = []
    q = [tuple(1 if j == i else 0 for j in range(8)) for i in range(8)]
    for r in q:
        seen.add(r)
        roots.append(r)
    idx = 0
    while idx < len(q):
        v = q[idx]
        idx += 1
        for g in gens:
            w = tuple(matvec(g, v))
            if w not in seen:
                seen.add(w)
                q.append(w)
                roots.append(w)
    assert len(roots) == 240
    return roots


def left_q_block(b):
    # Matrix of left multiplication by unit quaternion b on R^4 (x0 + x1 i + x2 j + x3 k)
    if b == "i":
        B4 = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]
    elif b == "j":
        B4 = [[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]]
    else:
        B4 = [[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]
    M = [[Fraction(0) for _ in range(8)] for _ in range(8)]
    for r in range(4):
        for c in range(4):
            M[r][c] = Fraction(B4[r][c])
            M[r + 4][c + 4] = Fraction(B4[r][c])
    return M


def main():
    # Check E_BASIS * E_BASIS^T == C_E8
    G = matmul(E_BASIS, transpose(E_BASIS))
    assert G == [[Fraction(x) for x in row] for row in C_E8]

    # Column vector v in simple basis maps to r = E^T v in R^8.
    # Action L_q on R^8: r -> Q r, so in simple basis v -> (E^T)^(-1) Q E^T v = (E Q E^(-1))^T v.
    E_T = transpose(E_BASIS)
    E_T_inv = inv_mat_frac(E_T)

    mats = {}
    for nm in ("i", "j", "k"):
        Q = left_q_block(nm)
        Mf = matmul(E_T_inv, matmul(Q, E_T))
        Mi = [[int(x) for x in row] for row in Mf]
        assert [[Fraction(x) for x in row] for row in Mi] == Mf, f"{nm} not integral!"
        mats[nm.upper()] = Mi

    I_m, J_m, K_m = mats["I"], mats["J"], mats["K"]
    id8 = [[1 if r == c else 0 for c in range(8)] for r in range(8)]
    neg_id8 = [[-1 if r == c else 0 for c in range(8)] for r in range(8)]

    for nm, M in mats.items():
        assert matmul(M, M) == neg_id8, f"{nm}^2 != -1"
        assert matmul(transpose(M), matmul(C_E8, M)) == C_E8, f"{nm} does not preserve C_E8"
    assert matmul(I_m, J_m) == K_m

    roots = gen_roots()
    root_set = set(roots)
    for nm, M in mats.items():
        for r in roots:
            assert tuple(matvec(M, r)) in root_set

    # Octets {+-r, +-Ir, +-Jr, +-Kr}
    octets = set()
    for r in roots:
        ir = tuple(matvec(I_m, r))
        jr = tuple(matvec(J_m, r))
        kr = tuple(matvec(K_m, r))
        quad = [r, ir, jr, kr]
        for a in range(4):
            for b in range(a + 1, 4):
                assert pair(quad[a], quad[b]) == 0
        oct_set = frozenset(quad + [tuple(-x for x in v) for v in quad])
        assert len(oct_set) == 8
        octets.add(oct_set)
    assert len(octets) == 30

    # Tick W in outward order [0, 2, 3, 1, 4, 5, 6, 7] (left-to-right product W = s0 s2 s3 s1 s4 s5 s6 s7 or reverse)
    # Use TickIsThreeClocks order: let's check both by building W = s_0*s_2*s_3*s_1*s_4*s_5*s_6*s_7?
    # Better: compute dayVec directly as [3, 6, 8, 15, 10, 6, 3, 1] and verify W from L1!
    dayVec = [3, 6, 8, 15, 10, 6, 3, 1]
    assert pair(dayVec, dayVec) == 30

    B4 = [dayVec, matvec(I_m, dayVec), matvec(J_m, dayVec), matvec(K_m, dayVec)]
    G4 = [[pair(a, b) for b in B4] for a in B4]
    assert G4 == [[30 if i == j else 0 for j in range(4)] for i in range(4)]

    # Verify f(I chi) = -<chi, I b>
    for r in roots:
        fr = pair(r, dayVec)
        fir = pair(matvec(I_m, r), dayVec)
        fjr = pair(matvec(J_m, r), dayVec)
        fkr = pair(matvec(K_m, r), dayVec)
        assert (fr, fir, fjr, fkr) == (
            pair(r, B4[0]),
            -pair(r, B4[1]),
            -pair(r, B4[2]),
            -pair(r, B4[3]),
        )

    res = {
        "I": I_m,
        "J": J_m,
        "K": K_m,
        "octets_count": len(octets),
        "gram_b_Ib_Jb_Kb": G4,
        "sum_sq_lengths": sum(G4[i][i] for i in range(4)),
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        f.write(f"octets: {len(octets)}\n")
        f.write(f"G4: {G4}\n")
        f.write(f"sum_sq: {res['sum_sq_lengths']}\n")
        for nm in ("I", "J", "K"):
            f.write(f"{nm} = {mats[nm]}\n")
    print("F6 ok:", len(octets), "octets, G4 diagonal 30, sum 120")


if __name__ == "__main__":
    main()
