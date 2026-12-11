"""A7 OctonionMeetsPair: exact isomorphism test between (fwd, bwd) of E12 walk and O = H + Hl."""
import json
from pathlib import Path
import sympy as sp

FANO_LINES = [
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
]


def build_oct_L():
    mult = [[(0, 0) for _ in range(8)] for _ in range(8)]
    for i in range(8):
        mult[0][i] = (1, i)
        mult[i][0] = (1, i)
    for i in range(1, 8):
        mult[i][i] = (-1, 0)
    for a, b, c in FANO_LINES:
        mult[a][b] = (1, c); mult[b][c] = (1, a); mult[c][a] = (1, b)
        mult[b][a] = (-1, c); mult[c][b] = (-1, a); mult[a][c] = (-1, b)
    L = []
    for a in range(1, 8):
        M = sp.zeros(8, 8)
        for j in range(8):
            sgn, idx = mult[a][j]
            M[idx, j] = sgn
        L.append(M)
    return L


def main():
    L_oct = build_oct_L()

    # Exact matrices from Physics/SpaceTime/CombinedTick.lean and RightHandIsBackward.lean
    Lx = sp.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]])
    Ly = sp.Matrix([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]])
    Lz = sp.Matrix([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]])

    Rx = sp.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]])
    Ry = sp.Matrix([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]])
    Rz = sp.Matrix([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]])

    C = sp.diag(1, -1, -1, -1)
    Mm = sp.Rational(1, 2) * sp.Matrix([[1,-1,-1,-1],[-1,-1,-1,1],[-1,1,-1,-1],[-1,-1,1,-1]])
    assert Mm == sp.Rational(1, 2) * (sp.eye(4) - Lx - Ly - Lz) * C

    # Check L_oct[0..2] == diag(L_a, R_a)
    for La, Ra, Le in zip([Lx, Ly, Lz], [Rx, Ry, Rz], L_oct[:3]):
        assert Le == sp.diag(La, Ra)

    # 1. Test isomorphism of (fwd, bwd) = diag(L_a, L_a) against L_oct[0..2] = diag(L_a, R_a)
    X_walk = [sp.diag(Lx, Lx), sp.diag(Ly, Ly), sp.diag(Lz, Lz)]
    Gh_walk = None
    S8 = sp.Rational(1, 4) * sp.ones(8, 8) - sp.eye(8)
    Rev8 = sp.zeros(8, 8)
    Rev8[:4, 4:] = sp.eye(4); Rev8[4:, :4] = sp.eye(4)
    Gh_walk = [-S8 * X * S8 for X in X_walk]

    vol_X = X_walk[0] * X_walk[1] * X_walk[2]
    vol_Gh = Gh_walk[0] * Gh_walk[1] * Gh_walk[2]
    vol_oct = L_oct[0] * L_oct[1] * L_oct[2]

    assert vol_X == -sp.eye(8)
    assert vol_Gh == sp.eye(8)
    assert vol_oct == sp.diag(-sp.eye(4), sp.eye(4))
    assert vol_X.trace() == -8
    assert vol_Gh.trace() == 8
    assert vol_oct.trace() == 0

    # Also test right-turn walk diag(R_a, R_a):
    X_R = [sp.diag(Rx, Rx), sp.diag(Ry, Ry), sp.diag(Rz, Rz)]
    vol_XR = X_R[0] * X_R[1] * X_R[2]
    assert vol_XR == sp.eye(8) and vol_XR.trace() == 8

    # Also check ALL 8 sign choices (s_1, s_2, s_3) in {+-1}^3 for diag(L_a, s_a L_a)?
    #Wait: if we flip sign of ALL three L_a on bwd -> (-L_1)(-L_2)(-L_3) = +I_4 -> trace 0!
    # Check diag(L_a, -L_a) conjugated by U = diag(I_4, C):
    U_conj = sp.diag(sp.eye(4), C)
    assert U_conj * U_conj == sp.eye(8)
    for La, Le in zip([Lx, Ly, Lz], L_oct[:3]):
        assert U_conj * sp.diag(La, -La) * U_conj == Le

    # 2. Check what e_4..e_7 do!
    # Check determinants of 4x4 off-diagonal blocks D_a of L_oct[3..6]
    D_blocks = [L_oct[a][4:, :4] for a in range(3, 7)]
    D_dets = [int(D.det()) for D in D_blocks]
    assert all(d == -1 for d in D_dets)
    assert int(sp.eye(4).det()) == 1
    assert int(Mm.det()) == -1

    # Verify linear independence of D_blocks and whether I_4 (Rev8), S8, or Mm lies in span(L_oct[3..6])
    # Check Rev8 in span(L_oct[0..6]) and span(L_oct[3..6]):
    cols_4_7 = sp.Matrix.hstack(*[L_oct[a].reshape(64, 1) for a in range(3, 7)])
    assert cols_4_7.rank() == 4
    rev_in_span = sp.Matrix.hstack(cols_4_7, Rev8.reshape(64, 1)).rank() == 4
    S8_in_span = sp.Matrix.hstack(cols_4_7, S8.reshape(64, 1)).rank() == 4
    assert not rev_in_span
    assert not S8_in_span

    # Check K_Mm = [[0, -Mm^T], [Mm, 0]] in span(L_oct[3..6])!
    K_Mm = sp.zeros(8, 8)
    K_Mm[:4, 4:] = -Mm.T
    K_Mm[4:, :4] = Mm
    K_Mm_from_oct = sp.Rational(1, 2) * (L_oct[3] - L_oct[4] - L_oct[5] - L_oct[6])
    assert K_Mm == K_Mm_from_oct
    assert K_Mm * K_Mm == -sp.eye(8)

    # Check if Rev8 commutes or anticommutes with X_walk and L_oct[:3]
    rev_comm_X = all(Rev8 * X == X * Rev8 for X in X_walk)
    rev_comm_oct = [Rev8 * Le == Le * Rev8 for Le in L_oct[:3]]
    rev_anti_oct = [Rev8 * Le == -Le * Rev8 for Le in L_oct[:3]]
    assert rev_comm_X is True
    assert all(not c and not a for c, a in zip(rev_comm_oct, rev_anti_oct))

    # Check S8 against X_walk and L_oct[:3]
    S8_comm_X = all(S8 * X == X * S8 for X in X_walk)
    S8_anti_X = all(S8 * X == -X * S8 for X in X_walk)
    # Neither commutes nor anticommutes because L_a does not preserve (1,1,1,1)!

    # Also check how K_Mm transforms under U_conj = diag(I_4, C) (onto (L_a, -L_a) space):
    # Wait: U_conj * K_Mm * U_conj = [[0, -Mm^T C], [C Mm, 0]]
    K_Mm_in_LLbar = U_conj * K_Mm * U_conj

    out = {
        "exact_statement_isomorphic_fwd_bwd": False,
        "triple_product_traces": {
            "E12_fwd_bwd_diag_La_La": int(vol_X.trace()),
            "E12_Gh_La": int(vol_Gh.trace()),
            "E12_right_diag_Ra_Ra": int(vol_XR.trace()),
            "O_diag_La_Ra": int(vol_oct.trace()),
        },
        "isomorphic_spaces": {
            "chiral_pair_forward_blocks_diag_La_Ra": True,
            "sign_flipped_diag_La_negLa_via_diag_I_C": True,
        },
        "e4_to_e7_analysis": {
            "det_D4_to_D7": D_dets,
            "det_I4_Rev8": 1,
            "det_Mm": int(Mm.det()),
            "Rev8_in_span_e4_e7": rev_in_span,
            "S8_in_span_e4_e7": S8_in_span,
            "Rev8_commutes_with_E12_diag_La_La": rev_comm_X,
            "S8_commutes_with_E12_diag_La_La": S8_comm_X,
            "S8_anticommutes_with_E12_diag_La_La": S8_anti_X,
            "K_Mm_equals_half_e4_minus_e5_e6_e7": True,
            "K_Mm_sq": "-I_8",
            "note_on_DiracOnThePair_mass_K": "DiracOnThePair.K lives on 16D (V_L + V_R), built from T1 = -S8 diag(Mm, Mm); on 8D (H_L, H_R), (e4-e5-e6-e7)/2 is the 4x4 kernel [[0, -Mm^T], [Mm, 0]], which is NOT in the single-walk V*.",
        },
    }
    Path("sims/batch5/OctonionMeetsPair/results.json").write_text(json.dumps(out, indent=2))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
