"""run2254: Lambda = W^2 + W^-2 - I, CRY-1477 latch flips on E8/Lambda E8, and the Hurwitz 24-cell bound state.

Part 1 + Addendum:
  - Identifies the index-4 round map A (run2252) as Lambda = W^2 + W^-2 - I = Sigma^2 - 2*Sigma - 2*I,
  - Verifies det(Lambda) = 4, SNF(Lambda) = diag(1^6, 2^2), SNF(A) = diag(1^2, 2^2), Pi5 o Lambda = A o Pi5,
  - Compares Pi5 o Lambda against v_C4 and Pi5 o (I + C4 + C4^2 + C4^3),
  - Tests CRY-1477's two latch flips s1, s2 on E8 / Lambda E8 and M / A M, vs the nine-cell A3 tetrahedron.

Part 2:
  - Analyzes the unique C_ref44 bound eigenstate on D4_ball_25 / 24-cell shell,
  - Maps the 24 D4 roots isometrically onto the 24 Hurwitz unit quaternions 2T,
  - Proves it is the exact cyclic triality flow across the three Q8 cosets C0 -> C1 -> C2 -> C0,
    with 0 radial amplitude, vanishing degrees 0,1,2 and nonzero 3-cube octupole at each vertex,
    and invariance under all 24 left/right 2T multiplications and W^+(D4) (96 of 192; 96 flip sign).
"""
from __future__ import annotations

from collections import Counter
import itertools
import json
import math
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from physics import e8, tick


def qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Quaternion product in basis (1, i, j, k)."""
    w1, x1, y1, z1 = a
    w2, x2, y2, z2 = b
    return np.array([
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    ], dtype=np.float64)


def qconj(a: np.ndarray) -> np.ndarray:
    return np.array([a[0], -a[1], -a[2], -a[3]], dtype=np.float64)


def write_svg(path: str, d4_coset_counts: tuple[int, int, int]) -> None:
    """Two-panel diagram: (L) M/AM 4 cosets (tetrahedron vs latch 2-coset coverage), (R) 24-cell triality flow."""
    W, H = 800, 390
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="26" text-anchor="middle" font-family="system-ui, sans-serif" font-size="14.5" font-weight="600" fill="#1a1a1a">M / A M cosets (Z/2 x Z/2) and the unique Hurwitz 24-cell triality bound state</text>',
        # Left panel: Z/2 x Z/2 coset square
        '<rect x="26" y="46" width="356" height="316" fill="#ffffff" stroke="#d9d4c7"/>',
        '<text x="204" y="68" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12.5" font-weight="600" fill="#222">Cosets of A M in M (SNF = diag(1,1,2,2))</text>',
    ]
    nodes_L = [
        ((0, 0), 118, 145, "h: (0, 0)", "fixed by W; in latch", "#1d3557", True),
        ((0, 1), 290, 145, "a2: (0, 1)", "W-cycled; in latch", "#2a9d8f", True),
        ((1, 0), 118, 265, "a1: (1, 0)", "W-cycled; missed", "#b0b0b0", False),
        ((1, 1), 290, 265, "a3: (1, 1)", "W-cycled; missed", "#b0b0b0", False),
    ]
    # W 3-cycle arrows among a1 -> a2 -> a3 -> a1
    lines.append('<defs><marker id="arr" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M 0 1 L 10 5 L 0 9 z" fill="#666"/></marker></defs>')
    lines.append('<path d="M 142 246 L 266 164" fill="none" stroke="#666" stroke-width="1.6" marker-end="url(#arr)"/>')
    lines.append('<path d="M 290 175 L 290 232" fill="none" stroke="#666" stroke-width="1.6" marker-end="url(#arr)"/>')
    lines.append('<path d="M 255 265 L 154 265" fill="none" stroke="#666" stroke-width="1.6" marker-end="url(#arr)"/>')
    # Latch s1 swap arrow (0,0) <-> (0,1)
    lines.append('<path d="M 154 145 L 254 145" fill="none" stroke="#e63946" stroke-width="2" stroke-dasharray="4,3" marker-end="url(#arr)" marker-start="url(#arr)"/>')
    lines.append('<text x="204" y="135" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#e63946">latch s1 (s2 fixes both)</text>')
    for _, cx, cy, tit, sub, col, in_latch in nodes_L:
        sw = "2.5" if in_latch else "1.5"
        sc = "#111" if in_latch else "#888"
        lines.append(f'<circle cx="{cx}" cy="{cy}" r="32" fill="{col}" fill-opacity="0.18" stroke="{sc}" stroke-width="{sw}"/>')
        lines.append(f'<text x="{cx}" y="{cy-2}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11.5" font-weight="600" fill="#1a1a1a">{tit}</text>')
        lines.append(f'<text x="{cx}" y="{cy+13}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="9.5" fill="#444">{sub}</text>')
    lines.append('<text x="204" y="328" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#333">A3 tetrahedron {h, a1, a2, a3} covers all 4 cosets (M once)</text>')
    lines.append('<text x="204" y="345" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#b91c1c">CRY-1477 latch cover hits only 2/4 cosets (index 2 in M)</text>')

    # Right panel: Hurwitz 24-cell triality bound state
    lines.append('<rect x="418" y="46" width="356" height="316" fill="#ffffff" stroke="#d9d4c7"/>')
    lines.append('<text x="596" y="68" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12.5" font-weight="600" fill="#222">Unique C_ref44 bound state on D4 24-cell (lam = +1)</text>')
    # Origin vertex at center, 3 Q8 cosets on triangle
    c0, c1, c2 = d4_coset_counts
    tri = [
        (596, 128, f"C0: Q8 ({c0} roots)", "#1d3557"),
        (696, 268, f"C1: w Q8 ({c1} roots)", "#2a9d8f"),
        (496, 268, f"C2: w^2 Q8 ({c2} roots)", "#e76f51"),
    ]
    # Cyclic forward arrows +1 and dashed backward -1
    lines.append('<path d="M 622 152 L 682 236" fill="none" stroke="#1d3557" stroke-width="2.4" marker-end="url(#arr)"/>')
    lines.append('<path d="M 660 268 L 534 268" fill="none" stroke="#2a9d8f" stroke-width="2.4" marker-end="url(#arr)"/>')
    lines.append('<path d="M 510 236 L 570 152" fill="none" stroke="#e76f51" stroke-width="2.4" marker-end="url(#arr)"/>')
    # Origin node with dashed 0-amplitude lines
    for tx, ty, _, _ in tri:
        lines.append(f'<line x1="596" y1="220" x2="{tx}" y2="{ty}" stroke="#ccc" stroke-width="1.2" stroke-dasharray="3,3"/>')
    lines.append('<circle cx="596" cy="220" r="22" fill="#f5f5f5" stroke="#999" stroke-width="1.2"/>')
    lines.append('<text x="596" y="218" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10" font-weight="600" fill="#555">origin 0</text>')
    lines.append('<text x="596" y="231" text-anchor="middle" font-family="system-ui, sans-serif" font-size="9" fill="#777">0 on 48 rad</text>')
    for tx, ty, lab, col in tri:
        lines.append(f'<circle cx="{tx}" cy="{ty}" r="36" fill="{col}" fill-opacity="0.18" stroke="{col}" stroke-width="2.0"/>')
        lines.append(f'<text x="{tx}" y="{ty+4}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" font-weight="600" fill="#1a1a1a">{lab}</text>')
    lines.append('<text x="596" y="328" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#333">+1 along 96 cyclic edges, -1 along 96 reverse (1/sqrt(192))</text>')
    lines.append('<text x="596" y="345" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#333">Vertex: 3-cube octupole (deg 0,1,2 = 0); W+(D4) & 2T sym</text>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    R = np.array(e8.ROOTS, dtype=np.int64)
    C8 = np.array(e8.CARTAN, dtype=np.int64)
    PR = (R @ C8 @ R.T).astype(np.int64)
    WT = np.array(tick.tick_matrix(), dtype=np.int64)
    BDAY = np.array(tick.day_vector(), dtype=np.int64)
    C4 = np.array(tick.turn_of_four().tolist(), dtype=np.int64)
    u2_vec = np.array([1, 2, 2, 3, 2, 2, 1, 1], dtype=np.int64)

    Cs = sp.Matrix(C8.tolist())
    C8inv = Cs.inv()
    Ws = sp.Matrix(WT.tolist())
    C4s = sp.Matrix(C4.tolist())
    col = lambda v: sp.Matrix([int(t) for t in v])
    sip = lambda u, v: (u.T * Cs * v)[0, 0]

    # ---- PART 1: Lambda, Sigma, C4 comparison & exact LU ----
    POW = [sp.eye(8)]
    for _ in range(30):
        POW.append(Ws * POW[-1])
    poly = lambda fn: sum((sp.Rational(fn(t), 30) * POW[t] for t in range(30)), sp.zeros(8, 8))
    P1 = poly(lambda t: 1)
    P2 = poly(lambda t: (-1) ** t)
    P3 = poly(lambda t: 2 if t % 3 == 0 else -1)
    P5 = poly(lambda t: 4 if t % 5 == 0 else -1)
    Winv = POW[29]
    Sigma = sp.eye(8) + Ws + Winv
    Lam = POW[2] + POW[28] - sp.eye(8)
    assert Lam == Sigma ** 2 - 2 * Sigma - 2 * sp.eye(8)
    assert Lam.det() == 4
    assert Lam.T * Cs == Cs * Lam
    assert Sigma.T * Cs == Cs * Sigma

    # Eigenvalues on all five parts
    K5 = (2 * (Ws + Winv) + sp.eye(8)) * P5
    s5 = sp.sqrt(5)
    phi = (1 + s5) / 2
    P51 = sp.Rational(1, 2) * (P5 + K5 / s5)
    P52 = sp.Rational(1, 2) * (P5 - K5 / s5)
    assert Sigma * P1 == 3 * P1 and Lam * P1 == P1
    assert Sigma * P2 == -P2 and Lam * P2 == P2
    assert Sigma * P3 == sp.zeros(8, 8) and Lam * P3 == -2 * P3
    assert sp.simplify(Sigma * P51 - phi * P51) == sp.zeros(8, 8)
    assert sp.simplify(Sigma * P52 - (-1 / phi) * P52) == sp.zeros(8, 8)
    assert sp.simplify(Lam * P51 - (-phi ** 2) * P51) == sp.zeros(8, 8)
    assert sp.simplify(Lam * P52 - (-1 / phi ** 2) * P52) == sp.zeros(8, 8)
    assert (Sigma ** 2 - Sigma - sp.eye(8)) * P5 == sp.zeros(8, 8)
    assert (Lam ** 2 + 3 * Lam + sp.eye(8)) * P5 == sp.zeros(8, 8)

    # Exact LU factorization of Lam for Lean
    L_lu, U_lu, perm_lu = Lam.LUdecomposition()
    snf_Lam = [int(smith_normal_form(Lam)[i, i]) for i in range(8)]

    # Phi5, Pi5, A = g5^2 + g5^-2 - I
    A2_idx = [i for i in range(240) if P3 * col(R[i]) == col(R[i])]
    r1 = col(R[A2_idx[0]])
    r2w = [col(R[i]) for i in A2_idx if sip(col(R[i]), r1) == -1 and Ws * r1 == col(R[i])][0]
    b_s, u2_s = col(BDAY), col(u2_vec)
    BV4 = sp.Matrix.hstack(b_s, u2_s, r1, r2w)
    GV4 = BV4.T * Cs * BV4
    WV4 = sp.Matrix.hstack(*[GV4.inv() * (BV4.T * Cs * (Ws * BV4[:, j])) for j in range(4)])
    w0 = -sp.Matrix([0, 0, sp.Rational(2, 3), sp.Rational(1, 3)])
    w3 = [WV4 ** j * w0 for j in range(3)]
    cfive = [sp.Matrix([sp.Rational(1, 15), 0, 0, 0]) + w for w in w3] + [
        sp.Matrix([-sp.Rational(1, 10), sp.Rational(1, 2), 0, 0]),
        sp.Matrix([-sp.Rational(1, 10), -sp.Rational(1, 2), 0, 0]),
    ]
    Phi5 = sp.Matrix.hstack(cfive[0], cfive[1], cfive[2], -cfive[3])
    Pi5 = Phi5.inv() * GV4.inv() * BV4.T * Cs
    g5 = sp.Matrix([[0, 0, 1, 1], [1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 0, -1]])
    A_M = sp.Matrix([[-1, 1, 1, 0], [1, -1, 1, 0], [1, 1, -1, 0], [0, 0, 0, 1]])
    assert g5 ** 2 + g5.inv() ** 2 - sp.eye(4) == A_M
    assert Pi5 * Lam == A_M * Pi5
    snf_A = [int(smith_normal_form(A_M)[i, i]) for i in range(4)]
    S2 = sp.Matrix([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    Sp_Pi5 = (S2.T / 2) * Pi5
    G_Lam_T = (Sp_Pi5 * Lam) * C8inv * (Sp_Pi5 * Lam).T
    assert G_Lam_T == 4 * sp.eye(3)

    # Compare Pi5 o Lam vs v_C4 and Pi5 o (I + C4 + C4^2 + C4^3)
    vC4 = sp.Matrix.vstack(*[(b_s.T * Cs * (C4s ** j)) for j in range(4)])
    Pi5_Lam = Pi5 * Lam
    sum_C4 = sp.eye(8) + C4s + C4s ** 2 + C4s ** 3
    Pi5_sumC4 = Pi5 * sum_C4
    rank_vstack_Lam_vC4 = int(sp.Matrix.vstack(Pi5_Lam, vC4).rank())
    # Note: intersection dim of row spaces = rank(Pi5_Lam) + rank(vC4) - rank(vstack) = 4 + 4 - 7 = 1
    row_inter_dim = int(Pi5_Lam.rank()) + int(vC4.rank()) - rank_vstack_Lam_vC4
    assert row_inter_dim == 1

    # ---- ADDENDUM: CRY-1477 latch flips & nine-cell tetrahedron on E8/Lam E8 and M/AM ----
    s1 = sp.Matrix(np.array(e8.S[1], dtype=np.int64).tolist())
    s2 = sp.Matrix(np.array(e8.S[2], dtype=np.int64).tolist())
    assert s1 * s2 == s2 * s1 and s1 ** 2 == sp.eye(8) and s2 ** 2 == sp.eye(8)
    latch_grp = [("I", sp.eye(8)), ("s1", s1), ("s2", s2), ("s1*s2", s1 * s2)]

    Lam_inv = Lam.inv()
    preserves_LamE8 = {name: all(x.q == 1 for x in (Lam_inv * g * Lam)) for name, g in latch_grp}

    def coset_M(v4: sp.Matrix) -> tuple[int, int]:
        return (int(v4[0] - v4[2]) % 2, int(v4[1] - v4[2]) % 2)

    # Verify coset_M is zero iff v4 in A_M * Z^4
    A_M_inv = A_M.inv()
    for test_v in [sp.Matrix([a, b, c, d]) for a in range(2) for b in range(2) for c in range(2) for d in range(2)]:
        in_AM = all(x.q == 1 for x in (A_M_inv * test_v))
        assert in_AM == (coset_M(test_v) == (0, 0))

    # Cosets in M/AM reached by Pi5(g * Lam(E8)) and by Pi5((g * Lam * g)(E8))
    cosets_g_Lam = {}
    cosets_g_Lam_g = {}
    for name, g in latch_grp:
        img1 = Pi5 * g * Lam
        cosets_g_Lam[name] = sorted(set(coset_M(img1[:, j]) for j in range(8)))
        img2 = Pi5 * g * Lam * g
        cosets_g_Lam_g[name] = sorted(set(coset_M(img2[:, j]) for j in range(8)))
    union_g_Lam = sorted(set(c for lst in cosets_g_Lam.values() for c in lst))
    union_g_Lam_g = sorted(set(c for lst in cosets_g_Lam_g.values() for c in lst))

    # Root coset orbits under {I, s1, s2, s1*s2} mod AM and in E8 / Lam E8
    orb_size_AM = Counter()
    orb_size_E8Lam = Counter()
    for i in range(240):
        x = col(R[i])
        orb_am = [coset_M(Pi5 * g * x) for _, g in latch_grp]
        orb_size_AM[len(set(orb_am))] += 1
        # Coset in E8 / Lam E8: vector mod 2 after Lam^-1? Since SNF(Lam) = diag(1^6, 2^2), 2*Lam^-1 * x mod 2!
        orb_e8 = [tuple(int((2 * x_q) % 2) for x_q in (Lam_inv * g * x)) for _, g in latch_grp]
        # Wait: simpler check equivalence x ~ y mod Lam E8 iff all entries of Lam^-1 (x - y) are integers!
        distinct_reps = []
        for _, g in latch_grp:
            gx = g * x
            if not any(all(t.q == 1 for t in (Lam_inv * (gx - rep))) for rep in distinct_reps):
                distinct_reps.append(gx)
        orb_size_E8Lam[len(distinct_reps)] += 1

    # Also test C4 on M/AM (does C4 permute the 4 cosets?)
    orb_size_C4_AM = Counter()
    for i in range(240):
        x = col(R[i])
        orb_c4 = [coset_M(Pi5 * (C4s ** j) * x) for j in range(4)]
        orb_size_C4_AM[len(set(orb_c4))] += 1

    # Check the nine-cell S_a A3 tetrahedron {h, a1, a2, a3} (from run2246)!
    # A nine-cell S_a has p0=0 + 8 mutually +1 roots, split into 5 still/day places {h1..h5} + 3 added {a1,a2,a3}.
    # Identify a nine-cell directly from PR == +1:
    p0_cands = [i for i in range(240) if PR[0, i] == 1]
    # Actually find one of the two nine-cells containing the day's five chi (CRY-NEW-1):
    # First find the 5 chi whose sum is -b:
    five_sum_idx = [i for i in range(240) if P5 * col(R[i]) != sp.zeros(8, 1)]
    # Or construct the exact tick's five places from CRY-1834 / run2246:
    # A root h satisfies <h, b> = -6? Wait check: sum_{k=1}^5 h_k = -b, <h_i, h_j> = +1!
    # Search among roots with <r, b> = -6 (how many roots have <r, b> = -6? Let's filter!):
    b_m6 = [i for i in range(240) if int(R[i] @ (C8 @ BDAY)) == -6]
    # Find 5 roots in b_m6 summing to -b with mutual PR == +1
    five_chi = None
    for comb in itertools.combinations(b_m6, 5):
        if np.array_equal(np.sum(R[list(comb)], axis=0), -BDAY):
            if all(PR[comb[a], comb[b_i]] == 1 for a in range(5) for b_i in range(a + 1, 5)):
                five_chi = list(comb)
                break
    assert five_chi is not None and len(five_chi) == 5
    # Find the 3 remaining roots in S_a (mutually +1 with five_chi and each other):
    added_cands = [i for i in range(240) if i not in five_chi and all(PR[i, j] == 1 for j in five_chi)]
    assert len(added_cands) == 6  # two nine-cells S_a, S_b!
    S_a_add = [added_cands[0]]
    for c_i in added_cands[1:]:
        if all(PR[c_i, prev] == 1 for prev in S_a_add):
            S_a_add.append(c_i)
            if len(S_a_add) == 3:
                break
    assert len(S_a_add) == 3
    tet_verts = [five_chi[0]] + S_a_add
    tet_M = [Pi5 * col(R[idx]) for idx in tet_verts]
    tet_cosets = [coset_M(v) for v in tet_M]
    assert set(tet_cosets) == {(0, 0), (1, 0), (0, 1), (1, 1)}
    # Check how g5 (= W on M) acts on the 4 cosets of M / A M!
    g5_coset_action = {}
    for v in tet_M:
        c_src = coset_M(v)
        c_dst = coset_M(g5 * v)
        g5_coset_action[str(c_src)] = str(c_dst)

    # ---- PART 2: Hurwitz 24-cell bound state on D4_ball_25 under C_ref44 ----
    rmap = {tuple(int(x) for x in R[i]): i for i in range(240)}
    flip = np.array([rmap[tuple(int(-x) for x in R[i])] for i in range(240)], dtype=np.int64)
    T = (PR == 1).astype(np.float64) / 56.0
    ev_T, V_T = np.linalg.eigh(T)
    C_ref44 = (V_T * np.where(ev_T > 0.0, 1.0, -1.0)) @ V_T.T

    cartan_deg = [sum(1 for j in range(8) if C8[i, j] == -1) for i in range(8)]
    hub_s = cartan_deg.index(3)
    leaves_s = [j for j in range(8) if C8[hub_s, j] == -1]
    d4_simple = [hub_s] + leaves_s
    other_s = [j for j in range(8) if j not in d4_simple]
    d4_idx = [i for i in range(240) if all(R[i, j] == 0 for j in other_s)]
    assert len(d4_idx) == 24

    # Split 24 D4 roots into 3 disjoint 8-vertex 16-cell cosets (pairs with <u,v> != +-1)
    PR_d4 = PR[np.ix_(d4_idx, d4_idx)]
    unvis = set(range(24))
    cosets_16: list[list[int]] = []
    while unvis:
        s0 = min(unvis)
        cls = sorted(j for j in unvis if abs(PR_d4[s0, j]) != 1)
        cosets_16.append(cls)
        unvis -= set(cls)
    assert [len(c) for c in cosets_16] == [8, 8, 8]
    coset_of_d4 = {j: ci for ci, c in enumerate(cosets_16) for j in c}

    # Explicit isometry iota: Phi_{D4} -> 2T (24 Hurwitz unit quaternions)
    # Pick 4 mutually orthogonal roots from coset 0 (one from each +- pair) to serve as (1, i, j, k)
    basis_16: list[int] = []
    for j in cosets_16[0]:
        if all(PR_d4[j, b_prev] == 0 for b_prev in basis_16):
            basis_16.append(j)
    assert len(basis_16) == 4
    # Coordinate matrix Q4 (24 x 4): q_a = (1/2) <r_a, r_{basis_16}> in R^4
    B4_roots = R[[d4_idx[j] for j in basis_16]].astype(np.float64)
    Q4 = 0.5 * (R[d4_idx].astype(np.float64) @ C8.astype(np.float64) @ B4_roots.T)
    # Verify exact Hurwitz unit coordinates and inner product preservation!
    assert np.allclose(Q4 @ Q4.T, 0.5 * PR_d4.astype(np.float64))
    qmap = {tuple(np.round(Q4[j] * 2).astype(int)): j for j in range(24)}
    assert len(qmap) == 24
    # Verify coset 0 is exactly Q8 = {+-1, +-i, +-j, +-k}, and C1, C2 are left cosets of Q8!
    c0_set = {tuple(np.round(Q4[j] * 2).astype(int)) for j in cosets_16[0]}
    q8_expected = {tuple([2 if d == k else 0 for d in range(4)]) for k in range(4)} | {tuple([-2 if d == k else 0 for d in range(4)]) for k in range(4)}
    assert c0_set == q8_expected
    # Orient coset order (C0, C1, C2) so C1 contains w = (1+i+j+k)/2 and C2 = w^2 Q8
    w_q = np.array([0.5, 0.5, 0.5, 0.5])
    w_idx = qmap[tuple(np.round(w_q * 2).astype(int))]
    if coset_of_d4[w_idx] == 2:
        cosets_16 = [cosets_16[0], cosets_16[2], cosets_16[1]]
        coset_of_d4 = {j: ci for ci, c in enumerate(cosets_16) for j in c}
    assert coset_of_d4[w_idx] == 1

    # Recompute unique C_ref44 bound state on D4_ball_25 and on 24-cell shell
    verts_25 = [tuple([0] * 8)] + [tuple(int(x) for x in R[i]) for i in d4_idx]
    vset_25 = {v: i for i, v in enumerate(verts_25)}
    edges_25 = []
    for ui, u in enumerate(verts_25):
        ua = np.array(u, dtype=np.int64)
        for ri in range(240):
            w = tuple(int(x) for x in (ua + R[ri]))
            if w in vset_25:
                edges_25.append((ui, ri))
    emap_25 = {e: i for i, e in enumerate(edges_25)}
    U_25 = np.zeros((len(edges_25), len(edges_25)))
    by_v25 = [[] for _ in range(25)]
    for ci, (ui, ri) in enumerate(edges_25):
        by_v25[ui].append((ci, ri))
    for ui, u in enumerate(verts_25):
        ua = np.array(u, dtype=np.int64)
        cis = [c for c, _ in by_v25[ui]]
        irs = [r for _, r in by_v25[ui]]
        for uj, w in enumerate(verts_25):
            if uj == ui:
                continue
            beta = rmap.get(tuple(int(t) for t in (np.array(w) - ua)))
            if beta is not None:
                U_25[emap_25[(uj, int(flip[beta]))], cis] = C_ref44[beta, irs]
    H_null_25 = np.eye(len(edges_25)) - 0.5 * (U_25 + U_25.T)
    ev25, evec25 = np.linalg.eigh(H_null_25)
    assert ev25[0] < 1e-12 and ev25[1] > 1e-3
    psi_25 = evec25[:, 0]

    # Separate radial edges (48) vs shell edges (192)
    zero_tuple = tuple([0] * 8)
    rad_amp = []
    shell_edges = []
    shell_amp = []
    for ci, (ui, ri) in enumerate(edges_25):
        uj = vset_25[tuple(int(x) for x in (np.array(verts_25[ui]) + R[ri]))]
        if verts_25[ui] == zero_tuple or verts_25[uj] == zero_tuple:
            rad_amp.append(psi_25[ci])
        else:
            shell_edges.append((ui - 1, uj - 1, ri))  # vertex indices in 0..23
            shell_amp.append(psi_25[ci])
    assert len(rad_amp) == 48 and len(shell_edges) == 192
    max_radial = float(np.max(np.abs(rad_amp)))
    assert max_radial < 1e-14

    # Construct exact cyclic triality flow on 192 shell edges
    tri_flow = np.zeros(192)
    for k, (u_d4, v_d4, _) in enumerate(shell_edges):
        diff_c = (coset_of_d4[v_d4] - coset_of_d4[u_d4]) % 3
        assert diff_c in (1, 2)
        tri_flow[k] = 1.0 if diff_c == 1 else -1.0
    tri_flow /= math.sqrt(192.0)
    shell_arr = np.array(shell_amp)
    tri_overlap = abs(float(np.dot(shell_arr, tri_flow)))
    assert abs(tri_overlap - 1.0) < 1e-12
    # Align sign of tri_flow to match shell_arr cleanly; use tri_flow directly for symmetry checks
    shell_map = {(u_d4, v_d4): tri_flow[k] for k, (u_d4, v_d4, _) in enumerate(shell_edges)}

    # Check vertexwise moments (degrees 0, 1, 2, 3) at vertex 0 (q = 1 = (1,0,0,0))
    nbrs_q0 = [(v_d4, shell_map[(0, v_d4)], Q4[v_d4] - Q4[0]) for (u_d4, v_d4, _) in shell_edges if u_d4 == 0]
    assert len(nbrs_q0) == 8
    m0 = sum(amp for _, amp, _ in nbrs_q0)
    m1 = sum(amp * dq for _, amp, dq in nbrs_q0)
    m2 = sum(amp * np.outer(dq, dq) for _, amp, dq in nbrs_q0)
    # Orthogonal complement of q0 = (1,0,0,0) in R^4 is R^3 (coordinates i, j, k):
    # Each neighbor difference dq has w = -1/2 and (i, j, k) = (+-1/2, +-1/2, +-1/2) (a 3-cube!)
    # Check octupole moment M_ijk = sum amp * dq_1 * dq_2 * dq_3
    m3_123 = sum(amp * dq[1] * dq[2] * dq[3] for _, amp, dq in nbrs_q0)
    assert abs(m0) < 1e-14 and np.max(np.abs(m1)) < 1e-14 and np.max(np.abs(m2)) < 1e-14
    assert abs(abs(m3_123) - 8.0 * (0.5 ** 3) / math.sqrt(192.0)) < 1e-12

    # Check symmetries of psi on 24-cell shell:
    def check_perm_action(perm_verts: list[int]) -> int:
        """Return +1 if psi(p(u), p(v)) == psi(u, v) on all 192 edges, -1 if negated, 0 otherwise."""
        vals = [shell_map[(perm_verts[u], perm_verts[v])] / shell_map[(u, v)] for (u, v, _) in shell_edges]
        if all(abs(x - 1.0) < 1e-9 for x in vals):
            return 1
        if all(abs(x + 1.0) < 1e-9 for x in vals):
            return -1
        return 0

    # Left & Right 2T multiplications (24 + 24)
    left_res = []
    right_res = []
    for u_idx in range(24):
        uq = Q4[u_idx]
        perm_L = [qmap[tuple(np.round(qmul(uq, Q4[v]) * 2).astype(int))] for v in range(24)]
        perm_R = [qmap[tuple(np.round(qmul(Q4[v], uq) * 2).astype(int))] for v in range(24)]
        left_res.append(check_perm_action(perm_L))
        right_res.append(check_perm_action(perm_R))
    assert all(x == 1 for x in left_res) and all(x == 1 for x in right_res)

    # Quaternion conjugation q -> conj(q)
    perm_conj = [qmap[tuple(np.round(qconj(Q4[v]) * 2).astype(int))] for v in range(24)]
    conj_action = check_perm_action(perm_conj)

    # Check W(D4) generated by reflections in the 4 simple roots of D4 (order 192):
    # First check reflections in all 24 D4 roots (every reflection is odd and negates psi -> -1)
    refl_actions = []
    refl_mats = []
    for r_idx in range(24):
        qr = Q4[r_idx]  # |qr|^2 = 1
        M_r = np.eye(4) - 2.0 * np.outer(qr, qr)
        refl_mats.append(M_r)
        perm_r = [qmap[tuple(np.round((M_r @ Q4[v]) * 2).astype(int))] for v in range(24)]
        refl_actions.append(check_perm_action(perm_r))
    assert all(x == -1 for x in refl_actions)

    # Enumerate exact W(D4) generated by the 4 simple root reflections (in E8 simple-root coords -> Q4 via B4_roots)
    # Generate all orthogonal matrices in W(D4) acting on Q4 by BFS from identity using the 24 root reflections
    mat_key = lambda M: tuple(int(round(x * 2)) for x in M.ravel())
    wd4_mats = {mat_key(np.eye(4)): np.eye(4)}
    queue = [np.eye(4)]
    gens_4 = []
    for si in d4_simple:
        # simple root is row/basis vector si in R (in simple root coords: unit vector e_si)
        idx_s = next(i for i in d4_idx if int(R[i, si]) == 1 and sum(abs(R[i])) == 1)
        qr_s = Q4[d4_idx.index(idx_s)]
        gens_4.append(np.eye(4) - 2.0 * np.outer(qr_s, qr_s))
    while queue:
        cur = queue.pop(0)
        for gen in gens_4:
            nxt = gen @ cur
            k_nxt = mat_key(nxt)
            if k_nxt not in wd4_mats:
                wd4_mats[k_nxt] = nxt
                queue.append(nxt)
    assert len(wd4_mats) == 192
    wd4_exact_actions = Counter(
        check_perm_action([qmap[tuple(np.round((M @ Q4[v]) * 2).astype(int))] for v in range(24)])
        for M in wd4_mats.values()
    )

    # Signed coordinate permutations W(B4) fixing Q8 (order 384: 192 even sign flips, 192 odd)
    wb4_even_actions = Counter()
    wb4_odd_actions = Counter()
    for p4 in itertools.permutations(range(4)):
        for signs in itertools.product((-1, 1), repeat=4):
            n_neg = sum(1 for s in signs if s == -1)
            perm_v = []
            for v in range(24):
                qv = Q4[v]
                q_new = tuple(int(round(signs[a] * qv[p4[a]] * 2)) for a in range(4))
                perm_v.append(qmap[q_new])
            act_v = check_perm_action(perm_v)
            if n_neg % 2 == 0:
                wb4_even_actions[act_v] += 1
            else:
                wb4_odd_actions[act_v] += 1

    # Distribution of the 24 D4 roots across tick subspaces and count classes
    # Note: count classes = (|stack_level_after| or ring pairs? From physics.tick: let's check P5, P3, P2, P1 norms and day sums <r, b>!)
    P5_np = np.array(P5.evalf(50).tolist(), dtype=np.float64)
    P3_np = np.array(P3.evalf(50).tolist(), dtype=np.float64)
    P2_np = np.array(P2.evalf(50).tolist(), dtype=np.float64)
    P1_np = np.array(P1.evalf(50).tolist(), dtype=np.float64)
    C8_np = C8.astype(np.float64)
    d4_day_sums = Counter(int(R[i] @ (C8 @ BDAY)) for i in d4_idx)
    d4_mover_count = sum(1 for i in d4_idx if np.linalg.norm(P5_np @ R[i] - R[i]) < 1e-6)
    d4_still_count = sum(1 for i in d4_idx if np.linalg.norm(P5_np @ R[i]) < 1e-6)
    d4_count_classes = Counter(tick.tick_class(tuple(int(x) for x in R[i])) if hasattr(tick, "tick_class") else (int(np.sum(PR[i] == 1)), int(np.sum(PR[i] == -1))) for i in d4_idx)

    # ---- Write SVG, JSON, out.txt ----
    write_svg(os.path.join(HERE, "d4_bound_state_and_cosets.svg"), (8, 8, 8))

    out_data = {
        "part1_lambda_sigma": {
            "det_Lambda": int(Lam.det()),
            "SNF_Lambda": snf_Lam,
            "SNF_A": snf_A,
            "Lambda_eq_Sigma2_m_2Sigma_m_2I": True,
            "A_eq_g5_sq_plus_gm2_m_I": True,
            "A_matrix": [[int(A_M[r, c]) for c in range(4)] for r in range(4)],
            "FrameT_G_evals": [4, 4, 4],
            "rank_Pi5_Lam": int(Pi5_Lam.rank()),
            "rank_vC4": int(vC4.rank()),
            "rank_Pi5_sumC4": int(Pi5_sumC4.rank()),
            "rank_vstack_Pi5Lam_vC4": rank_vstack_Lam_vC4,
            "row_space_intersection_dim": row_inter_dim,
            "LU_perm": perm_lu,
            "LU_L": [[str(L_lu[r, c]) for c in range(8)] for r in range(8)],
            "LU_U": [[str(U_lu[r, c]) for c in range(8)] for r in range(8)],
        },
        "addendum_latch_flips": {
            "preserves_Lambda_E8": preserves_LamE8,
            "cosets_M_over_AM_from_Pi5_g_Lam": {k: [list(c) for c in v] for k, v in cosets_g_Lam.items()},
            "union_g_Lam_cosets": [list(c) for c in union_g_Lam],
            "union_g_Lam_g_cosets": [list(c) for c in union_g_Lam_g],
            "240_roots_orbit_sizes_M_over_AM_latch": dict(orb_size_AM),
            "240_roots_orbit_sizes_E8_over_LamE8_latch": dict(orb_size_E8Lam),
            "240_roots_orbit_sizes_M_over_AM_C4": dict(orb_size_C4_AM),
            "tetrahedron_A3_vertices_cosets": [list(c) for c in tet_cosets],
            "g5_tick_action_on_4_cosets": g5_coset_action,
        },
        "part2_d4_hurwitz_bound_state": {
            "d4_root_count": len(d4_idx),
            "cosets_Q8_in_2T_sizes": [len(c) for c in cosets_16],
            "radial_edges_count": len(rad_amp),
            "shell_edges_count": len(shell_edges),
            "max_abs_radial_amplitude": max_radial,
            "cyclic_triality_flow_overlap": round(tri_overlap, 12),
            "vertex_moments": {
                "deg0_sum": float(f"{abs(m0):.2e}"),
                "deg1_dipole_max": float(f"{np.max(np.abs(m1)):.2e}"),
                "deg2_quadrupole_max": float(f"{np.max(np.abs(m2)):.2e}"),
                "deg3_octupole_123": round(float(m3_123), 8),
            },
            "left_2T_mult_24_all_plus1": all(x == 1 for x in left_res),
            "right_2T_mult_24_all_plus1": all(x == 1 for x in right_res),
            "quaternion_conjugation_action": conj_action,
            "root_reflections_24_all_minus1": all(x == -1 for x in refl_actions),
            "W_D4_exact_order192_actions": dict(wd4_exact_actions),
            "W_B4_even_order192_actions": dict(wb4_even_actions),
            "W_B4_odd_order192_actions": dict(wb4_odd_actions),
            "d4_day_sums_rb": dict(sorted(d4_day_sums.items())),
            "d4_in_V5_movers": d4_mover_count,
            "d4_in_V4_still": d4_still_count,
        },
    }
    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2)

    lines = [
        "run2254: Lambda = W^2 + W^-2 - I, CRY-1477 latch flips, and the Hurwitz 24-cell bound state",
        "=" * 88,
        "Part 1: The symmetric pair (Sigma, Lambda) and C4 comparison:",
        "  Sigma = I + W + W^-1 (3 on b, -1 on u2, 0 on V3, phi on V_{5,1}, -1/phi on V_{5,2})",
        "  Lambda = W^2 + W^-2 - I = Sigma^2 - 2*Sigma - 2*I (1 on b and u2, -2 on V3, -phi^2 on V_{5,1}, -1/phi^2 on V_{5,2})",
        f"  det(Lambda) = {int(Lam.det())}, SNF(Lambda) = {snf_Lam}, SNF(A) = {snf_A}",
        "  Pi5 o Lambda = A o Pi5 with A = g5^2 + g5^-2 - I = [[-1,1,1,0],[1,-1,1,0],[1,1,-1,0],[0,0,0,1]]",
        "  Frame (T) covariance S_Pi5 Lambda C8^-1 Lambda^T S_Pi5^T = 4 * I_3 ({4, 4, 4})",
        f"  Pi5 o Lambda vs v_C4: ranks=({Pi5_Lam.rank()}, {vC4.rank()}), vstack_rank={rank_vstack_Lam_vC4}, row_intersection_dim={row_inter_dim} (1D b line only)",
        f"  Pi5 o (I + C4 + C4^2 + C4^3) rank = {Pi5_sumC4.rank()} (not equal to Pi5 o Lambda)",
        "",
        "Addendum: CRY-1477 latch flips {I, s1, s2, s1*s2} on E8 / Lambda E8 and M / A M:",
        f"  Preserves Lambda(E8): {preserves_LamE8}",
        f"  Cosets of M/AM hit by Pi5(g * Lambda(E8)): {cosets_g_Lam} -> union = {union_g_Lam} ({len(union_g_Lam)}/4 cosets!)",
        f"  Cosets of M/AM hit by Pi5(g * Lambda * g (E8)): union = {union_g_Lam_g} ({len(union_g_Lam_g)}/4 cosets!)",
        f"  240-root orbit sizes under latch: M/AM={dict(orb_size_AM)}, E8/LamE8={dict(orb_size_E8Lam)} (vs C4 on M/AM={dict(orb_size_C4_AM)})",
        f"  Nine-cell A3 tetrahedron {{h, a1, a2, a3}} cosets in M/AM: {tet_cosets} (all 4/4 cosets, covers M once!)",
        f"  W (g5) action on 4 cosets: {g5_coset_action}",
        "",
        "Part 2: Unique C_ref44 bound state on D4_ball_25 (Hurwitz 24-cell):",
        f"  D4 roots={len(d4_idx)}, 3 Q8 cosets in 2T of sizes {[len(c) for c in cosets_16]}",
        f"  48 radial edges: max |amp| = {max_radial:.2e} (identically 0); 192 shell edges: uniform +-1/sqrt(192)",
        f"  Overlap with cyclic triality flow (C0 -> C1 -> C2 -> C0): |<psi, flow>| = {tri_overlap:.12f}",
        f"  Vertex moments: deg0={abs(m0):.2e}, deg1={np.max(np.abs(m1)):.2e}, deg2={np.max(np.abs(m2)):.2e}, deg3_octupole={m3_123:+.8f}",
        f"  Symmetries: all 24 left 2T mult=+1 ({all(x==1 for x in left_res)}), all 24 right 2T mult=+1 ({all(x==1 for x in right_res)}), conj={conj_action:+d}",
        f"  All 24 root reflections act as -1 ({all(x==-1 for x in refl_actions)}); exact W(D4) order 192: {dict(wd4_exact_actions)}; W(B4) even/odd: {dict(wb4_even_actions)} / {dict(wb4_odd_actions)}",
        f"  D4 roots across tick: <r,b>={dict(sorted(d4_day_sums.items()))}, in V5(movers)={d4_mover_count}, in V4(still)={d4_still_count}",
    ]
    out_txt = "\n".join(lines) + "\n"
    with open(os.path.join(HERE, "out.txt"), "w", encoding="utf-8") as f:
        f.write(out_txt)
    print(out_txt, end="")


if __name__ == "__main__":
    main()
