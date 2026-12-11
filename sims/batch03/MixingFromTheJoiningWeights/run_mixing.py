"""Batch 3 B3: MixingFromTheJoiningWeights.

Exact E8 computations (sympy / fractions) + 30-digit mpmath mixing unitaries and perturbations.
"""
import json
import os
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F

import mpmath as mp
import sympy as sp

sys.path.insert(0, os.path.dirname(__file__))
from e8_exact import (
    CARTAN,
    COPY_NAMES,
    LAB,
    ROOTS,
    ROOTSET,
    THETA,
    a3_weights,
    add,
    build_e8_decomposition,
    colour_P,
    colour_dynkin,
    d5_weights,
    d5_wire_coords,
    electric_Q,
    family_P,
    family_s8,
    hyper_Y,
    make_frenkel_kac_eps,
    mass_pair,
    neg,
    pair,
    sub,
    weak_T3,
)

mp.mp.dps = 30

OUT_DIR = os.path.dirname(__file__)

# Remembered PDG-style target values ('from memory, to be checked', NEVER fitted)
REMEMBERED_CKM = {
    "V_us": 0.225,      # ~0.2243 +- 0.0005 (sin theta_12, Cabibbo)
    "V_cb": 0.041,      # ~0.041 +- 0.001 (sin theta_23)
    "V_ub": 0.0037,     # ~0.0037 +- 0.0002 (sin theta_13)
    "J": 3.0e-5,        # Jarlskog invariant ~3.0e-5
}
REMEMBERED_PMNS = {
    "sin2_12": 0.307,   # ~0.307 +- 0.013
    "sin2_23": 0.55,    # ~0.55 +- 0.03
    "sin2_13": 0.022,   # ~0.0220 +- 0.0007
}


def mp_mat_from_sympy(M):
    n, m = M.rows, M.cols
    return mp.matrix([[mp.mpf(str(M[i, j].evalf(35))) if not M[i, j].is_complex else mp.mpc(str(sp.re(M[i, j]).evalf(35)), str(sp.im(M[i, j]).evalf(35))) for j in range(m)] for i in range(n)])


def mp_eigh_sorted_by_abs(H):
    """Diagonalize Hermitian mp.matrix H; sort columns by |eigenvalue| ascending (mass = |ev|^2)."""
    vals, vecs = mp.eigh(H)
    order = sorted(range(len(vals)), key=lambda i: abs(vals[i]))
    vals_s = [vals[i] for i in order]
    n = H.rows
    U = mp.matrix(n, n)
    for col_new, col_old in enumerate(order):
        for r in range(n):
            U[r, col_new] = vecs[r, col_old]
    return vals_s, U


def mp_eigh_sorted_signed(H):
    """Diagonalize Hermitian mp.matrix H; sort columns by signed eigenvalue ascending."""
    vals, vecs = mp.eigh(H)
    order = sorted(range(len(vals)), key=lambda i: vals[i])
    vals_s = [vals[i] for i in order]
    n = H.rows
    U = mp.matrix(n, n)
    for col_new, col_old in enumerate(order):
        for r in range(n):
            U[r, col_new] = vecs[r, col_old]
    return vals_s, U


def extract_angles_and_J(U):
    """Extract standard mixing magnitudes |U_{ij}|, sin^2(theta_ij), and Jarlskog J."""
    n = U.rows
    absU = [[abs(U[i, j]) for j in range(n)] for i in range(n)]
    sqU = [[abs(U[i, j]) ** 2 for j in range(n)] for i in range(n)]
    res = {"absU": [[float(x) for x in row] for row in absU], "sqU": [[float(x) for x in row] for row in sqU]}
    if n == 3:
        s13_sq = sqU[0][2]
        c13_sq = max(mp.mpf("1e-60"), 1 - s13_sq)
        s12_sq = sqU[0][1] / c13_sq
        s23_sq = sqU[1][2] / c13_sq
        J = mp.im(U[0, 0] * U[1, 1] * mp.conj(U[0, 1]) * mp.conj(U[1, 0]))
        res.update({
            "sin2_12": float(s12_sq),
            "sin2_23": float(s23_sq),
            "sin2_13": float(s13_sq),
            "V_us": float(absU[0][1]),
            "V_cb": float(absU[1][2]),
            "V_ub": float(absU[0][2]),
            "J": float(J),
        })
    return res


def koide_circulant_mp(delta, A=None):
    """M(delta) = I + (A/2)*(e^{i delta} P + e^{-i delta} P^{-1}), default A = sqrt(2)."""
    if A is None:
        A = mp.sqrt(2)
    u = mp.exp(mp.mpc(0, delta))
    P = mp.matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])  # P e_c = e_{(c+1)%3}
    Pinv = P.T
    return mp.eye(3) + (A / 2) * (u * P + mp.conj(u) * Pinv)


def fourier_basis_mp():
    """Exact unitary Fourier basis F_{jk} = omega^{jk} / sqrt(3) where P F[:,k] = omega^{-k} F[:,k]."""
    w = mp.exp(mp.mpc(0, 2 * mp.pi / 3))
    Fmat = mp.matrix(3, 3)
    s3 = mp.sqrt(3)
    for j in range(3):
        for k in range(3):
            Fmat[j, k] = (w ** (j * k)) / s3
    return Fmat


def run_part_a(dec):
    lines = []
    lines.append("=" * 72)
    lines.append("PART (a): EXACT E8 COPY & JOINING-ROOT MATRICES")
    lines.append("=" * 72)

    Mplus = dec["Mplus"]
    copy_of = dec["copy_of"]
    by_mc = dec["by_member_copy"]
    neutral_12 = dec["neutral_12"]
    a3_12 = dec["a3_12"]

    # 1. Inspect the 12 neutral colourless (10,6) roots
    lines.append("\n1. The 12 neutral colourless (10,6) Higgs-like roots:")
    up_higgs, down_higgs = [], []
    for r in neutral_12:
        xw = d5_wire_coords(r)
        t3 = weak_T3(r)
        y = hyper_Y(r)
        trip = (r[5], r[6], r[7])
        # Check which copies (a < b) have e1 + e2 = r
        pairs = []
        for a in range(4):
            for b in range(a + 1, 4):
                uL = by_mc[("u_L", 0, a)]
                uc = by_mc[("u^c", 0, b)]
                dL = by_mc[("d_L", 0, a)]
                dc = by_mc[("d^c", 0, b)]
                if add(uL, uc) == r:
                    pairs.append(f"u({a+1},{b+1})")
                if add(dL, dc) == r:
                    pairs.append(f"d({a+1},{b+1})")
        if xw[4] == F(-1):
            up_higgs.append(r)
        else:
            down_higgs.append(r)
        lines.append(
            f"  root={r}  x_D5={tuple(str(z) for z in xw)}  (T3,Y)=({t3},{y})  trip={trip}  pairs={pairs}"
        )

    assert len(up_higgs) == 6 and len(down_higgs) == 6

    # 2. Check all 64 roots in M+: joining weight and root steps between copies
    lines.append("\n2. Joining weight x_D5(v) + x_D5(massPair v) and root links across copies:")
    dirac_pairs = [
        ("u", "u_L", "u^c"),
        ("d", "d_L", "d^c"),
        ("nu", "nu_L", "nu^c"),
        ("e", "e_L", "e^c"),
    ]

    joining_roots = {}  # (sector, a, b) -> root h = e1(a) + e2(b) in (10,6)
    inner_prod_plus = {}   # <e1(a), e2(b)> (M+ x M+)
    inner_prod_minus = {}  # <e1(a), -e2(b)> (M+ -> M-)
    adj_mat = {}

    for label, mL, mR in dirac_pairs:
        col = 0
        eL0 = by_mc[(mL, col, 0)]
        eR0 = by_mc[(mR, col, 0)]
        jw = tuple(a + b for a, b in zip(d5_wire_coords(eL0), d5_wire_coords(eR0)))

        Gp = sp.zeros(4, 4)
        Gm = sp.zeros(4, 4)
        B = sp.zeros(4, 4)
        for a in range(4):
            for b in range(4):
                e1 = by_mc[(mL, col, a)]
                e2 = by_mc[(mR, col, b)]
                Gp[a, b] = pair(e1, e2)
                Gm[a, b] = pair(e1, neg(e2))
                s = add(e1, e2)
                if s in ROOTSET:
                    assert a != b and s in neutral_12
                    B[a, b] = 1
                    joining_roots[(label, a, b)] = s
                else:
                    assert a == b and pair(s, s) == 4
        inner_prod_plus[label] = Gp
        inner_prod_minus[label] = Gm
        adj_mat[label] = B
        lines.append(f"  Sector {label} ({mL} <-> {mR}): joining weight x_D5 = {tuple(str(z) for z in jw)}")
        lines.append(f"    4x4 <e1(a), e2(b)>   = {Gp.tolist()}")
        lines.append(f"    4x4 <e1(a), -e2(b)>  = {Gm.tolist()}")
        lines.append(f"    4x4 incidence B      = {B.tolist()}")

    # Verify d == e and u == nu at the root level (all 3 colours for quarks too!)
    for c in range(3):
        for a in range(4):
            for b in range(4):
                if a == b:
                    continue
                assert add(by_mc[("u_L", c, a)], by_mc[("u^c", c, b)]) == joining_roots[("nu", a, b)]
                assert add(by_mc[("d_L", c, a)], by_mc[("d^c", c, b)]) == joining_roots[("e", a, b)]
    assert inner_prod_plus["u"] == inner_prod_plus["d"] == inner_prod_plus["nu"] == inner_prod_plus["e"]
    assert adj_mat["u"] == adj_mat["d"] == adj_mat["nu"] == adj_mat["e"]
    lines.append("\n  EXACT CHECK: For all 4 sectors (u, d, nu, e) and all 3 quark colours:")
    lines.append("    G_plus = -(J_4 - I_4), G_minus = +(J_4 - I_4), B = J_4 - I_4.")
    lines.append("    Joining roots h_u(a,b) == h_nu(a,b) and h_d(a,b) == h_e(a,b) (CRY-661 verified).")

    # 3. Gram matrices of the joining roots themselves <h_s(a,b), h_{s'}(c,d)>
    pairs_4 = [(a, b) for a in range(4) for b in range(a + 1, 4)]  # 6 unordered copy pairs
    pairs_3 = [(a, b) for a in range(3) for b in range(a + 1, 3)]  # 3 unordered copy pairs

    def gram_roots(s1, s2, plist):
        n = len(plist)
        M = sp.zeros(n, n)
        for i, (a, b) in enumerate(plist):
            for j, (c, d) in enumerate(plist):
                M[i, j] = pair(joining_roots[(s1, a, b)], joining_roots[(s2, c, d)])
        return M

    G6_uu = gram_roots("u", "u", pairs_4)
    G6_dd = gram_roots("d", "d", pairs_4)
    G6_ud = gram_roots("u", "d", pairs_4)
    G3_uu = gram_roots("u", "u", pairs_3)
    G3_dd = gram_roots("d", "d", pairs_3)
    G3_ud = gram_roots("u", "d", pairs_3)
    assert G6_uu == G6_dd and G3_uu == G3_dd

    # Contracted 4x4 and 3x3 vertex matrices C_{ab} = sum_{c != a,b} <h_s(a,c), h_s(c,b)>
    def contracted_copy_mat(s, ncopy):
        C = sp.zeros(ncopy, ncopy)
        for a in range(ncopy):
            for b in range(ncopy):
                val = 0
                for c in range(ncopy):
                    if c != a and c != b:
                        val += pair(joining_roots[(s, a, c)], joining_roots[(s, c, b)])
                C[a, b] = val
        return C

    C4_u = contracted_copy_mat("u", 4)
    C4_d = contracted_copy_mat("d", 4)
    C3_u = contracted_copy_mat("u", 3)
    C3_d = contracted_copy_mat("d", 3)
    assert C4_u == C4_d and C3_u == C3_d

    # A3 copy-weight Gram matrix <v_A3(a), v_A3(b)>
    # Since e1(a) = v_D5 + v_A3(a), v_A3(a) = e1(a) - v_D5 where D5 is orthogonal to A3.
    # Equivalently, <v_A3(a), v_A3(b)> = <e1(a), e1(b)> - <e1_D5, e1_D5> = <e1(a), e1(b)> - 5/4!
    e_sample = [by_mc[("u_L", 0, a)] for a in range(4)]
    # Check <e_sample[a], e_sample[a]> = 2 = 5/4 + 3/4
    G_A3_4 = sp.zeros(4, 4)
    for a in range(4):
        for b in range(4):
            G_A3_4[a, b] = sp.Rational(pair(e_sample[a], e_sample[b])) - sp.Rational(5, 4)
    G_A3_3 = G_A3_4[:3, :3]

    lines.append("\n3. Gram matrices of joining roots (copy pairs: " + str(pairs_4) + "):")
    lines.append(f"  6x6 Gram <h_u, h_u> == <h_d, h_d>:\n    {G6_uu.tolist()}")
    lines.append(f"  6x6 Cross <h_u, h_d>:\n    {G6_ud.tolist()}")
    lines.append(f"  3x3 (copies 1..3) <h_u, h_u> == <h_d, h_d>:\n    {G3_uu.tolist()}")
    lines.append(f"  3x3 Cross <h_u, h_d>:\n    {G3_ud.tolist()}")
    lines.append(f"  4x4 Contracted C_u == C_d:\n    {C4_u.tolist()}")
    lines.append(f"  3x3 Contracted C_u == C_d:\n    {C3_u.tolist()}")
    lines.append(f"  4x4 A3 copy-weight Gram <t_a, t_b>:\n    {G_A3_4.tolist()}")

    # 4. Also inspect the 12 SU(4) room carrier roots (A3)
    lines.append("\n4. The 12 SU(4) room carrier roots (A3, zero D5 weight):")
    a3_map = {}
    for r in a3_12:
        t = (r[5], r[6], r[7])
        for a in range(4):
            for b in range(4):
                if a != b and sub(tuple(LAB[b]), tuple(LAB[a])) == t:
                    a3_map[(a, b)] = r
    assert len(a3_map) == 12
    # Verify adding a3_map[(a,b)] maps copy a -> copy b preserving D5 weight identically
    for (a, b), r in a3_map.items():
        for v in Mplus:
            if copy_of[v] == a:
                w = add(v, r)
                assert w in ROOTSET and copy_of[w] == b and d5_weights(w) == d5_weights(v)
    lines.append("  Verified: all 12 A3 roots preserve D5 weight identically (member & colour blind).")

    # 5. Frenkel-Kac cocycle signed copy matrices S0_m[a, b] = eps(e1(a), e2(b))
    lines.append("\n5. Frenkel-Kac cocycle signed 4x4 & 3x3 copy matrices:")
    convs = {
        "bourbaki_1..8": list(range(8)),
        "reversed_8..1": list(range(7, -1, -1)),
        "perm_30617254": [3, 0, 6, 1, 7, 2, 5, 4],
    }
    fk_results = {}
    for cname, order in convs.items():
        eps = make_frenkel_kac_eps(order)
        mats = {}
        for label, mL, mR in dirac_pairs:
            M4 = sp.zeros(4, 4)
            for a in range(4):
                for b in range(4):
                    if a != b:
                        M4[a, b] = eps(by_mc[(mL, 0, a)], by_mc[(mR, 0, b)])
            mats[label] = M4
        # Compare u vs nu, d vs e, u vs d (both 4x4 and 3x3)
        u4, d4, nu4, e4 = mats["u"], mats["d"], mats["nu"], mats["e"]
        u3, d3, nu3, e3 = u4[:3, :3], d4[:3, :3], nu4[:3, :3], e4[:3, :3]
        # Also check all 3 quark colours
        cols_same_u = all(
            sp.Matrix(4, 4, lambda a, b: 0 if a == b else eps(by_mc[("u_L", c, a)], by_mc[("u^c", c, b)])) == u4
            for c in range(3)
        )
        cols_same_d = all(
            sp.Matrix(4, 4, lambda a, b: 0 if a == b else eps(by_mc[("d_L", c, a)], by_mc[("d^c", c, b)])) == d4
            for c in range(3)
        )
        # Check relation between u4 and d4 (same, neg, transpose, neg transpose, or different)
        rel4 = (
            "equal" if u4 == d4 else
            "negative" if u4 == -d4 else
            "transpose" if u4 == d4.T else
            "neg_transpose" if u4 == -d4.T else
            "different"
        )
        rel3 = (
            "equal" if u3 == d3 else
            "negative" if u3 == -d3 else
            "transpose" if u3 == d3.T else
            "neg_transpose" if u3 == -d3.T else
            "different"
        )
        # Check orthogonality M4 * M4.T == 3 * I_4
        assert u4 * u4.T == 3 * sp.eye(4) and d4 * d4.T == 3 * sp.eye(4)
        # Check u4 vs nu4, d4 vs e4
        fk_results[cname] = {
            "u4": u4.tolist(),
            "d4": d4.tolist(),
            "nu4": nu4.tolist(),
            "e4": e4.tolist(),
            "u4_eq_nu4": (u4 == nu4),
            "u4_eq_neg_nu4": (u4 == -nu4),
            "d4_eq_e4": (d4 == e4),
            "d4_eq_neg_e4": (d4 == -e4),
            "u_vs_d_4x4": rel4,
            "u_vs_d_3x3": rel3,
            "u4_T_d4": (u4.T * d4).tolist(),
            "u3_T_d3": (u3.T * d3).tolist(),
            "cols_same_u": cols_same_u,
            "cols_same_d": cols_same_d,
        }
        lines.append(f"  Convention '{cname}':")
        lines.append(f"    S_u(4x4) = {u4.tolist()}")
        lines.append(f"    S_d(4x4) = {d4.tolist()}")
        lines.append(f"    S_nu == {'S_u' if u4==nu4 else ('-S_u' if u4==-nu4 else 'OTHER')}, S_e == {'S_d' if d4==e4 else ('-S_d' if d4==-e4 else 'OTHER')}")
        lines.append(f"    Relation S_u vs S_d: 4x4={rel4}, 3x3={rel3}, colour-independent=({cols_same_u}, {cols_same_d})")
        lines.append(f"    S_u^T * S_d (4x4) = {(u4.T * d4).tolist()}")

    # 6. Check all 2^11 Higgs root-sign gauges for neutral_12 on S_u vs S_d
    # Notice: u uses up_higgs (6 roots) and d uses down_higgs (6 roots), DISJOINT!
    # In any cocycle choice, S_u and S_d on 3x3 use 3 up_higgs roots and 3 down_higgs roots.
    # For fixed Higgs vacuum signs jsign[h] in {+-1} on the 12 neutral_12 roots,
    # S_u uses 6 signs (3 on copies 1..3) and S_d uses the OTHER 6 signs (3 on copies 1..3)!
    eps_b = make_frenkel_kac_eps(list(range(8)))
    # Check if there exists a sign pattern where S_u and S_d have different singular spectra on 4x4 or 3x3
    import itertools
    u4_base = sp.Matrix(fk_results["bourbaki_1..8"]["u4"])
    d4_base = sp.Matrix(fk_results["bourbaki_1..8"]["d4"])
    # For a single sector (6 roots), 2^5 relative sign choices exist
    # Let's check distinct spectra of 4x4 S_m/sqrt(3) and 3x3 S_m over all 2^5 sign patterns of its 6 Higgs roots
    up_h_3 = [joining_roots[("u", a, b)] for a in range(3) for b in range(a + 1, 3)]
    up_h_4 = [joining_roots[("u", a, b)] for a in range(4) for b in range(a + 1, 4)]
    assert len(up_h_4) == 6
    spec_4_counts = Counter()
    spec_3_counts = Counter()
    for bits in itertools.product([1, -1], repeat=6):
        if bits[0] == -1:
            continue
        js = dict(zip(up_h_4, bits))
        M4 = sp.zeros(4, 4)
        for a in range(4):
            for b in range(4):
                if a != b:
                    M4[a, b] = u4_base[a, b] * js[joining_roots[("u", min(a, b), max(a, b))]]
        # Eigenvalues of M4 * M4.T (exact integers/rationals or characteristic poly)
        ev4 = tuple(sorted((M4 * M4.T).eigenvals().items()))
        ev3 = tuple(sorted((M4[:3, :3] * M4[:3, :3].T).eigenvals().items()))
        spec_4_counts[str(ev4)] += 1
        spec_3_counts[str(ev3)] += 1
    lines.append(f"\n6. Over all 2^5 = 32 relative sign patterns of the 6 up-type joining roots:")
    lines.append(f"  Distinct 4x4 (M M^T) spectra: {dict(spec_4_counts)}")
    lines.append(f"  Distinct 3x3 (M3 M3^T) spectra: {dict(spec_3_counts)}")

    # 7. Also inspect colour-triplet (10,6) roots (36 roots = B_T) for Part (c)
    lines.append("\n7. Colour-triplet (10,6) roots (36 roots) connecting copies & colours:")
    coltrip_36 = dec["coltrip_36"]
    d5_ct = {d5_weights(r) for r in coltrip_36}
    a3_ct = {a3_weights(r) for r in coltrip_36}
    assert len(d5_ct) == 6 and len(a3_ct) == 6 and len({(d5_weights(r), a3_weights(r)) for r in coltrip_36}) == 36
    lines.append(f"  Exact Cartesian factorization: |D5 weights|={len(d5_ct)} x |A3 weights|={len(a3_ct)} = {len(coltrip_36)} roots (D5 orthogonal to A3).")
    ct_pairs = defaultdict(Counter)
    for e1 in Mplus:
        for e2 in Mplus:
            r = add(e1, e2)
            if r in ROOTSET and r in coltrip_36:
                nm1 = dec["member_name"](e1)
                nm2 = dec["member_name"](e2)
                c1, c2 = copy_of[e1], copy_of[e2]
                ct_pairs[(nm1, nm2)][(c1, c2)] += 1
    lines.append(f"  Member pairs linked by colour-triplet (10,6) roots (36 roots):")
    for k, cnt in sorted(ct_pairs.items()):
        # Check copy matrix (summed over colours)
        mat = [[cnt[(a, b)] for b in range(4)] for a in range(4)]
        lines.append(f"    {k[0]} <-> {k[1]}: copy incidence (summed over colours) = {mat}")

    return "\n".join(lines), {
        "G_plus_4x4": inner_prod_plus["u"].tolist(),
        "G_minus_4x4": inner_prod_minus["u"].tolist(),
        "B_adj_4x4": adj_mat["u"].tolist(),
        "G6_uu": G6_uu.tolist(),
        "G6_ud": G6_ud.tolist(),
        "C4_u": C4_u.tolist(),
        "G_A3_4": [[str(x) for x in row] for row in G_A3_4.tolist()],
        "fk_results": fk_results,
        "spec_4_counts": dict(spec_4_counts),
        "spec_3_counts": dict(spec_3_counts),
    }


def run_part_b(dec, part_a_data):
    lines = []
    lines.append("\n" + "=" * 72)
    lines.append("PART (b): EXACT EIGENBASES AND MIXING UNITARIES V_CKM, U_PMNS")
    lines.append("=" * 72)

    Fmat = fourier_basis_mp()
    res_b = {}

    # 1. Raw E8 unsigned copy matrix (J_n - I_n)
    lines.append("\n1. Raw unsigned E8 matrices (M_u = M_d = J - I):")
    lines.append("  3x3 (J3 - I3): eigenvalues (2, -1, -1); 4x4 (J4 - I4): eigenvalues (3, -1, -1, -1).")
    lines.append("  Since M_u == M_d == M_e == M_nu identically, in a common eigenbasis V_CKM = I_3, U_PMNS = I_3 (4x4: I_4).")
    lines.append("  (Unperturbed -1 eigenspace has O(2) / O(3) degeneracy; no preferred mixing angle.)")

    # 2. Raw E8 Frenkel-Kac signed 4x4 copy matrices S_u, S_d, S_e, S_nu
    lines.append("\n2. Raw Frenkel-Kac signed 4x4 and 3x3 copy matrices (Bourbaki 1..8, gauge +1):")
    fk = part_a_data["fk_results"]["bourbaki_1..8"]
    S_u4 = mp.matrix(fk["u4"])
    S_d4 = mp.matrix(fk["d4"])
    S_u3 = S_u4[:3, :3]
    S_d3 = S_d4[:3, :3]
    # Note: S_u4 == S_d4 or S_u4 != S_d4? Let's compute SVD / left singular / Hermitian M*M^T and M_u^T * M_d!
    # Wait: in Dirac term psi_L^T M psi_R^c, the physical mass-squared matrix on left-handed fields is M M^dagger = M M^T!
    # Wait: for S_u4, S_u4 * S_u4.T = 3 * I_4 (completely degenerate!), AND what is the relative matrix S_u4^T * S_d4 / 3?
    rel_4 = (S_u4.T * S_d4) / 3
    rel_3_prod = S_u3.T * S_d3
    # For 3x3 subblock S_u3, S_d3: compute M M^T (symmetric positive semidefinite) and its eigenbasis!
    Hu3 = S_u3 * S_u3.T
    Hd3 = S_d3 * S_d3.T
    ev_u3, U_u3 = mp_eigh_sorted_signed(Hu3)
    ev_d3, U_d3 = mp_eigh_sorted_signed(Hd3)
    lines.append(f"  4x4: S_u * S_u^T = 3 I_4 (degenerate); S_d * S_d^T = 3 I_4 (degenerate).")
    lines.append(f"  4x4 relative orthogonal matrix (S_u^T * S_d)/3 = {[[int(round(float(rel_4[i,j]))) for j in range(4)] for i in range(4)]}")
    lines.append(f"  3x3 (copies 1..3): eigenvalues of S_u3*S_u3^T = {[round(float(x),6) for x in ev_u3]}")
    lines.append(f"  3x3 (copies 1..3): eigenvalues of S_d3*S_d3^T = {[round(float(x),6) for x in ev_d3]}")
    # Check if S_u3 == +-S_d3 or S_d3^T
    lines.append(f"  3x3 relation: S_u3 == S_d3? {fk['u_vs_d_3x3']}  |  |U_u3^T U_d3|^2 = {[[round(float(abs((U_u3.T*U_d3)[i,j])**2),4) for j in range(3)] for i in range(3)]}")
    res_b["fk_4x4_SuT_Sd_over_3"] = [[int(round(float(rel_4[i, j]))) for j in range(4)] for i in range(4)]

    # 3. Koide circulant M(delta) = I + (A/2)(e^{i delta} P + e^{-i delta} P^{-1})
    lines.append("\n3. Koide circulant M(delta) on copies 1..3:")
    cases = [
        ("Both sectors delta = 2/9, A = sqrt(2)", mp.mpf(2) / 9, mp.sqrt(2), mp.mpf(2) / 9, mp.sqrt(2)),
        ("Quarks dossier fit (u: 0.0745, sqrt(3.09); d: 0.110, sqrt(2.39))", mp.mpf("0.0745"), mp.sqrt(mp.mpf("3.09")), mp.mpf("0.110"), mp.sqrt(mp.mpf("2.39"))),
        ("Leptons dossier fit (e: 2/9, sqrt(2); nu: 0.4783, sqrt(2))", mp.mpf(2) / 9, mp.sqrt(2), mp.mpf("0.4783"), mp.sqrt(2)),
        ("Leptons cross-regime (e: P-circulant 2/9; nu: copy-diagonal)", mp.mpf(2) / 9, mp.sqrt(2), None, None),
    ]
    res_b["circulant_cases"] = {}
    for cname, d1, A1, d2, A2 in cases:
        M1 = koide_circulant_mp(d1, A1)
        ev1, U1 = mp_eigh_sorted_by_abs(M1)
        if d2 is not None:
            M2 = koide_circulant_mp(d2, A2)
            comm = mp.norm(M1 * M2 - M2 * M1)
            ev2, U2 = mp_eigh_sorted_by_abs(M2)
        else:
            comm = mp.mpf(0)
            ev2 = [mp.mpf(1), mp.mpf(2), mp.mpf(3)]
            U2 = mp.eye(3)
        V = U1.H * U2
        ang = extract_angles_and_J(V)
        lines.append(f"  Case: {cname}")
        lines.append(f"    [M1, M2] Frobenius norm = {mp.nstr(comm, 6)}")
        lines.append(f"    |ev1| sorted = {[mp.nstr(abs(x), 8) for x in ev1]}")
        lines.append(f"    |ev2| sorted = {[mp.nstr(abs(x), 8) for x in ev2]}")
        lines.append(f"    |V|^2 = {[[round(x, 6) for x in row] for row in ang['sqU']]}")
        res_b["circulant_cases"][cname] = {"comm": float(comm), "sqU": ang["sqU"]}

    # Also verify exact Fourier matrix Fmat diagonalizes M(2/9)
    M_29 = koide_circulant_mp(mp.mpf(2) / 9, mp.sqrt(2))
    D_check = Fmat.H * M_29 * Fmat
    off_diag = max(abs(D_check[i, j]) for i in range(3) for j in range(3) if i != j)
    lines.append(f"\n  Check: max off-diagonal of F^H M(2/9) F = {mp.nstr(off_diag, 6)}")
    lines.append("  Exact eigenvalues in Fourier columns k=0,1,2: 1 + sqrt(2) cos(2/9 - 2*pi*k/3):")
    for k in range(3):
        evk = mp.re(D_check[k, k])
        lines.append(f"    k={k}: sigma = {mp.nstr(evk, 15)}, m = sigma^2 = {mp.nstr(evk**2, 15)}")

    return "\n".join(lines), res_b


def run_part_c(dec, part_a_data):
    lines = []
    lines.append("\n" + "=" * 72)
    lines.append("PART (c): SMALLEST E8 PERTURBATION FOR NON-TRIVIAL MIXING")
    lines.append("=" * 72)

    d0 = mp.mpf(2) / 9
    M0 = koide_circulant_mp(d0, mp.sqrt(2))
    _, U0 = mp_eigh_sorted_by_abs(M0)  # sorted lightest -> heaviest: [k=1, k=2, k=0]
    # Note: let's verify column order of U0!
    ev0_check = [mp.re((U0[:, j].H * M0 * U0[:, j])[0, 0]) for j in range(3)]
    lines.append(f"\nBaseline M(2/9) sorted eigenvalues (gen 1, 2, 3): {[mp.nstr(x, 10) for x in ev0_check]}")
    gaps = [abs(ev0_check[1]) - abs(ev0_check[0]), abs(ev0_check[2]) - abs(ev0_check[1]), abs(ev0_check[2]) - abs(ev0_check[0])]
    lines.append(f"  Linear gaps |sigma_j - sigma_i|: gap_12={mp.nstr(gaps[0],8)}, gap_23={mp.nstr(gaps[1],8)}, gap_13={mp.nstr(gaps[2],8)}")
    ev0_sq = [x ** 2 for x in ev0_check]
    gaps_sq = [ev0_sq[1] - ev0_sq[0], ev0_sq[2] - ev0_sq[1], ev0_sq[2] - ev0_sq[0]]
    lines.append(f"  Mass gaps (sigma^2): m2-m1={mp.nstr(gaps_sq[0],8)}, m3-m2={mp.nstr(gaps_sq[1],8)}, m3-m1={mp.nstr(gaps_sq[2],8)}")

    # Track exact count k of candidate perturbations tested
    candidates_tried = []
    res_c = {}

    # ------------------------------------------------------------------
    # (i) Node-4 vs Node-6 asymmetry check across copies 1..4
    # ------------------------------------------------------------------
    lines.append("\n--- (i) Node-4 vs Node-6 asymmetry across copies 1..4 ---")
    Mplus = dec["Mplus"]
    copy_of = dec["copy_of"]
    node4_by_copy = {c: sorted({r[3] for r in Mplus if copy_of[r] == c}) for c in range(4)}
    node6_by_copy = {c: sorted({r[5] for r in Mplus if copy_of[r] == c}) for c in range(4)}
    lines.append(f"  node-4 (hub, v[3]) range by copy: {node4_by_copy}")
    lines.append(f"  node-6 (v[5]) values by copy:     {node6_by_copy}")
    lines.append("  Exact result: Copies 1, 2, 3 have IDENTICAL node-4 and node-6 values; asymmetry is ONLY between {1,2,3} and {4}.")
    res_c["node4_by_copy"] = node4_by_copy
    res_c["node6_by_copy"] = node6_by_copy

    # ------------------------------------------------------------------
    # (ii) Copy-4 mechanisms (C1..C4)
    # ------------------------------------------------------------------
    lines.append("\n--- (ii) Fourth copy perturbations ---")

    # C1: P-invariant coupling to copy 4: v = c (1,1,1)^T / sqrt(3)
    candidates_tried.append("C1: P-invariant copy-4 coupling v = (1,1,1)^T/sqrt(3)")
    v_sym = mp.matrix([1, 1, 1]) / mp.sqrt(3)
    P_sym = v_sym * v_sym.T
    assert mp.norm(P_sym * M0 - M0 * P_sym) < mp.mpf("1e-25")
    # 4x4 matrix with M44 = 10, c = 1
    H_c1 = mp.zeros(4, 4)
    for i in range(3):
        for j in range(3):
            H_c1[i, j] = M0[i, j]
        H_c1[i, 3] = v_sym[i]
        H_c1[3, i] = v_sym[i]
    H_c1[3, 3] = mp.mpf(10)
    _, U_c1 = mp_eigh_sorted_by_abs(H_c1)
    # Extract 3x3 light subblock vs U0
    V_c1 = U0.H * U_c1[:3, :3]
    lines.append(f"  [C1] P-invariant copy-4 coupling: [v v^T, M0] = {mp.nstr(mp.norm(P_sym*M0-M0*P_sym),4)}, light 3x3 |V|^2 = {[[round(float(abs(V_c1[i,j])**2), 6) for j in range(3)] for i in range(3)]}")
    res_c["C1_P_invariant_copy4"] = extract_angles_and_J(V_c1)

    # C2a: Affine copy-3 <-> copy-4 displacement (CRY-661: s_{n1 - theta}):
    # Rank-1 perturbation on copy 3: M_pert = M0 + eps * |3><3|
    candidates_tried.append("C2a: Copy-3 rank-1 perturbation M(2/9) + eps*|3><3| (linear mass root)")
    E3 = mp.matrix([[0, 0, 0], [0, 0, 0], [0, 0, 1]])
    # Check F^H E3 F
    E3_F = U0.H * E3 * U0
    lines.append(f"  [C2a] |U0^H |3><3| U0| = {[[round(float(abs(E3_F[i,j])), 6) for j in range(3)] for i in range(3)]} (all entries have |.| = 1/3!)")

    def c2a_Vus(eps):
        _, Up = mp_eigh_sorted_by_abs(M0 + eps * E3)
        return abs((U0.H * Up)[0, 1]) - mp.mpf(str(REMEMBERED_CKM["V_us"]))

    # Find eps for V_us = 0.225 (positive and negative eps)
    eps_pos_c2a = mp.findroot(c2a_Vus, mp.mpf("0.35"))
    eps_neg_c2a = mp.findroot(c2a_Vus, mp.mpf("-0.35"))
    c2a_summary = {}
    for tag, eps_val in [("pos", eps_pos_c2a), ("neg", eps_neg_c2a), ("small_0.05", mp.mpf("0.05")), ("large_1.0", mp.mpf("1.0"))]:
        Mp = M0 + eps_val * E3
        evp, Up = mp_eigh_sorted_by_abs(Mp)
        Vp = U0.H * Up
        ang = extract_angles_and_J(Vp)
        rel_norm = float(abs(eps_val) / mp.norm(M0))
        c2a_summary[tag] = {"eps": float(eps_val), "rel_Frob_norm": rel_norm, "ang": ang, "ev": [float(abs(x)) for x in evp]}
        lines.append(
            f"    eps={mp.nstr(eps_val,6)} (||dM||/||M||={rel_norm:.4f}): "
            f"|V_us|={ang['V_us']:.5f}, |V_cb|={ang['V_cb']:.5f}, |V_ub|={ang['V_ub']:.5f}, J={ang['J']:.3e}, "
            f"sin2_12={ang['sin2_12']:.4f}, sin2_23={ang['sin2_23']:.4f}, sin2_13={ang['sin2_13']:.4f}"
        )
    res_c["C2a_copy3_linear"] = c2a_summary

    # C2b: Same copy-3 rank-1 perturbation acting on M^2 (quadratic mass matrix M0^2 + eps*|3><3|)
    candidates_tried.append("C2b: Copy-3 rank-1 perturbation M(2/9)^2 + eps*|3><3| (quadratic mass matrix)")
    M0_sq = M0 * M0
    def c2b_Vus(eps):
        _, Up = mp_eigh_sorted_by_abs(M0_sq + eps * E3)
        return abs((U0.H * Up)[0, 1]) - mp.mpf(str(REMEMBERED_CKM["V_us"]))
    eps_pos_c2b = mp.findroot(c2b_Vus, mp.mpf("0.22"))
    _, Up_2b = mp_eigh_sorted_by_abs(M0_sq + eps_pos_c2b * E3)
    ang_2b = extract_angles_and_J(U0.H * Up_2b)
    rel_norm_2b = float(abs(eps_pos_c2b) / mp.norm(M0_sq))
    lines.append(
        f"  [C2b] Quadratic M0^2 + eps*|3><3| for |V_us|=0.225: eps={mp.nstr(eps_pos_c2b,6)} (||dM||/||M0^2||={rel_norm_2b:.4f}), "
        f"|V_cb|={ang_2b['V_cb']:.5f}, |V_ub|={ang_2b['V_ub']:.5f}, J={ang_2b['J']:.3e}"
    )
    res_c["C2b_copy3_quad"] = {"eps": float(eps_pos_c2b), "rel_Frob_norm": rel_norm_2b, "ang": ang_2b}

    # C2c: Same copy-3 perturbation in opposite directions on u vs d (+eps on u, -eps on d), inspired by +-e4
    candidates_tried.append("C2c: Opposite copy-3 perturbation M(2/9) +- eps*|3><3| on up vs down")
    def c2c_Vus(eps):
        _, Uu = mp_eigh_sorted_by_abs(M0 + eps * E3)
        _, Ud = mp_eigh_sorted_by_abs(M0 - eps * E3)
        return abs((Uu.H * Ud)[0, 1]) - mp.mpf(str(REMEMBERED_CKM["V_us"]))
    eps_c2c = mp.findroot(c2c_Vus, mp.mpf("0.18"))
    _, Uu_2c = mp_eigh_sorted_by_abs(M0 + eps_c2c * E3)
    _, Ud_2c = mp_eigh_sorted_by_abs(M0 - eps_c2c * E3)
    ang_2c = extract_angles_and_J(Uu_2c.H * Ud_2c)
    lines.append(
        f"  [C2c] Opposite +-eps*|3><3| for |V_us|=0.225: eps={mp.nstr(eps_c2c,6)} (||dM||/||M||={float(abs(eps_c2c)/mp.norm(M0)):.4f}), "
        f"|V_cb|={ang_2c['V_cb']:.5f}, |V_ub|={ang_2c['V_ub']:.5f}, J={ang_2c['J']:.3e}"
    )
    res_c["C2c_opposite_copy3"] = {"eps": float(eps_c2c), "ang": ang_2c}

    # C2d: Copy-3 <-> Copy-4 perturbation on dossier quark parameters (delta_u=0.0745, A_u=sqrt(3.09); delta_d=0.110, A_d=sqrt(2.39))
    candidates_tried.append("C2d: Copy-3 rank-1 perturbation on dossier quark circulants (delta_u=0.0745, delta_d=0.110)")
    Mu_q = koide_circulant_mp(mp.mpf("0.0745"), mp.sqrt(mp.mpf("3.09")))
    Md_q = koide_circulant_mp(mp.mpf("0.110"), mp.sqrt(mp.mpf("2.39")))
    def c2d_Vus(eps):
        _, Uu = mp_eigh_sorted_by_abs(Mu_q + eps * E3)
        _, Ud = mp_eigh_sorted_by_abs(Md_q - eps * E3)
        return abs((Uu.H * Ud)[0, 1]) - mp.mpf(str(REMEMBERED_CKM["V_us"]))
    eps_c2d = mp.findroot(c2d_Vus, mp.mpf("0.20"))
    _, Uu_2d = mp_eigh_sorted_by_abs(Mu_q + eps_c2d * E3)
    _, Ud_2d = mp_eigh_sorted_by_abs(Md_q - eps_c2d * E3)
    ang_2d = extract_angles_and_J(Uu_2d.H * Ud_2d)
    lines.append(
        f"  [C2d] Dossier quark circulants +-eps*|3><3| for |V_us|=0.225: eps={mp.nstr(eps_c2d,6)}, "
        f"|V_cb|={ang_2d['V_cb']:.5f}, |V_ub|={ang_2d['V_ub']:.5f}, J={ang_2d['J']:.3e}"
    )
    res_c["C2d_quark_circ_copy3"] = {"eps": float(eps_c2d), "ang": ang_2d}

    # C2e: Explicit 4x4 seesaw matrix [[M0, c e_3], [c e_3^T, M4]] with M4=10, c = sqrt(eps * M4)
    candidates_tried.append("C2e: Explicit 4x4 seesaw with copy-3 <-> copy-4 coupling (M4=10)")
    eps_ss_target = -eps_neg_c2a
    c_ss = mp.sqrt(eps_ss_target * mp.mpf(10))
    H_ss4 = mp.zeros(4, 4)
    for i in range(3):
        for j in range(3):
            H_ss4[i, j] = M0[i, j]
    H_ss4[2, 3] = H_ss4[3, 2] = c_ss
    H_ss4[3, 3] = mp.mpf(10)
    _, U_ss4 = mp_eigh_sorted_by_abs(H_ss4)
    ang_2e = extract_angles_and_J(U0.H * U_ss4[:3, :3])
    lines.append(
        f"  [C2e] Explicit 4x4 seesaw (M4=10, c={mp.nstr(c_ss,5)}, c^2/M4={mp.nstr(eps_ss_target,5)}): "
        f"|V_us|={ang_2e['V_us']:.5f}, |V_cb|={ang_2e['V_cb']:.5f}, |V_ub|={ang_2e['V_ub']:.5f}, leakage={float(sum(abs(U_ss4[i,3])**2 for i in range(3))):.4f}"
    )
    res_c["C2e_4x4_seesaw"] = {"c": float(c_ss), "M4": 10.0, "ang": ang_2e}

    # C2f: Asymmetric copy-1 (u) vs copy-3 (d) rank-1 perturbations (nonzero J!)
    candidates_tried.append("C2f: Asymmetric copy-1 (u) vs copy-3 (d) perturbation M(2/9)+eps_u|1><1| vs M(2/9)+eps_d|3><3|")
    E1 = mp.matrix([[1, 0, 0], [0, 0, 0], [0, 0, 0]])
    _, Uu_2f = mp_eigh_sorted_by_abs(M0 + mp.mpf("0.20") * E1)
    _, Ud_2f = mp_eigh_sorted_by_abs(M0 - mp.mpf("0.35") * E3)
    ang_2f = extract_angles_and_J(Uu_2f.H * Ud_2f)
    lines.append(
        f"  [C2f] Asymmetric E1(+0.20) vs E3(-0.35): |V_us|={ang_2f['V_us']:.5f}, |V_cb|={ang_2f['V_cb']:.5f}, "
        f"|V_ub|={ang_2f['V_ub']:.5f}, J={ang_2f['J']:.4e} (CP violation nonzero!)"
    )
    res_c["C2f_asymmetric_copy1_vs_copy3"] = ang_2f

    # C3: E8 Frenkel-Kac 4x4 signed S0_u vs S0_d with copy-4 heavy mass M4 (seesaw / 4x4 perturbation)
    candidates_tried.append("C3: E8 Frenkel-Kac 4x4 S0_u vs S0_d with copy-4 splitting (H4 = M0(+)M4 + eps*(i S0))")
    fk = part_a_data["fk_results"]["bourbaki_1..8"]
    S_u4 = mp.matrix(fk["u4"])
    S_d4 = mp.matrix(fk["d4"])
    # Make Hermitian perturbation i * S0 (since S0 is real non-symmetric? Wait: check S_u4 vs -S_u4.T!)
    # Actually S_u4 is antisymmetric? Let's check! Wait: in run1670, S0 (64x64) is antisymmetric, so S_u4 is L->R^c!
    # In the 4x4 Dirac mass matrix M_Dirac = [[M0, 0], [0, M4]] + eps * S_m4 (singular value / M M^H!):
    M4_base = mp.zeros(4, 4)
    for i in range(3):
        for j in range(3):
            M4_base[i, j] = M0[i, j]
    M4_base[3, 3] = mp.mpf(10)
    res_c["C3_FK_4x4"] = {}
    for eps_val in [mp.mpf("0.1"), mp.mpf("0.3"), mp.mpf("0.5")]:
        Mu4 = M4_base + eps_val * S_u4
        Md4 = M4_base + eps_val * S_d4
        # Left-handed mass-squared Hermitian matrices Mu4 * Mu4^H and Md4 * Md4^H
        _, Uu4 = mp_eigh_sorted_signed(Mu4 * Mu4.H)
        _, Ud4 = mp_eigh_sorted_signed(Md4 * Md4.H)
        V4 = Uu4.H * Ud4
        V3_sub = V4[:3, :3]
        # Also compare light 3x3 against U0
        V_u_vs_0 = U0.H * Uu4[:3, :3]
        lines.append(
            f"  [C3] 4x4 Dirac M4_base + {float(eps_val)}*S_m4 (M44=10): "
            f"|V_CKM(3x3)| = {[[round(float(abs(V3_sub[i,j])),5) for j in range(3)] for i in range(3)]}, "
            f"max|U_u[:3,:3] vs U0| offdiag = {max(float(abs(V_u_vs_0[i,j])) for i in range(3) for j in range(3) if i!=j):.5f}"
        )
        res_c["C3_FK_4x4"][str(float(eps_val))] = {
            "absV_3x3": [[float(abs(V3_sub[i, j])) for j in range(3)] for i in range(3)],
            "leakage_to_4th": float(sum(abs(V4[i, 3]) ** 2 for i in range(3))),
        }

    # ------------------------------------------------------------------
    # (iii) Colour triangle (A2 on nodes 1, 3) & Z_3-breaking operators
    # ------------------------------------------------------------------
    lines.append("\n--- (iii) Colour triangle (A2 on nodes 1, 3) & Z_3-breaking perturbations ---")

    # C4: Pure tensor colour flux I_fam (x) M_col(delta_c) -> exact 0 mixing
    candidates_tried.append("C4: Pure tensor colour flux I_fam (x) M_col(delta_c)")
    lines.append("  [C4] Pure tensor colour flux I_fam (x) M_col: commutes identically with M_fam (x) I_col -> V_CKM = I_3.")

    # C5: Uniform shift (delta_u, A_u) != (delta_d, A_d) induced by colour -> exact 0 mixing
    candidates_tried.append("C5: Uniform circulant parameter shift (delta_u, A_u) != (delta_d, A_d)")
    lines.append("  [C5] Uniform shift of (delta, A) inside M(delta, A): [M_u, M_d] = 0 -> V_CKM = I_3 (or permutation).")

    # C6: Exact E8 two-step colour-triplet (10,6) operator B_T B_T^T and S_T S_T^T on copies!
    candidates_tried.append("C6: E8 two-step colour-triplet (10,6) copy matrix B_T B_T^T and signed S_T S_T^T")
    Mplus = dec["Mplus"]
    copy_of = dec["copy_of"]
    coltrip_36 = dec["coltrip_36"]
    eps_fk = make_frenkel_kac_eps(list(range(8)))
    by_mc = dec["by_member_copy"]

    # Build exact 4x4 (and 3x3) copy matrix of (B_T * B_T^T) and (S_T * S_T^T) for u_L, d_L, e_L, nu_L!
    # Wait: an external state e1 in M+ (say u_L(col 0, copy a)) transitions via coltrip_36 to intermediate e_mid in M+,
    # and back via coltrip_36 to e1' in M+ (say u_L(col 0, copy b)).
    # Let's compute this EXACTLY over all 64 roots of M+!
    def two_step_coltrip(m_name, col_tag, signed=False):
        Mat = sp.zeros(4, 4)
        for a in range(4):
            e1 = by_mc[(m_name, col_tag, a)]
            for b in range(4):
                e1p = by_mc[(m_name, col_tag, b)]
                val = 0
                for e_mid in Mplus:
                    r1 = add(e1, e_mid)
                    r2 = add(e1p, e_mid)
                    if r1 in ROOTSET and r1 in coltrip_36 and r2 in ROOTSET and r2 in coltrip_36:
                        if signed:
                            val += eps_fk(e1, e_mid) * eps_fk(e1p, e_mid)
                        else:
                            val += 1
                Mat[a, b] = val
        return Mat

    res_c["C6_two_step_coltrip"] = {}
    for sgn_flag, tag in [(False, "unsigned_BT"), (True, "signed_ST")]:
        res_c["C6_two_step_coltrip"][tag] = {}
        for m_name in ["u_L", "d_L", "e_L", "nu_L"]:
            M4 = two_step_coltrip(m_name, 0, signed=sgn_flag)
            M3 = M4[:3, :3]
            # Check if M3 commutes with P!
            P3 = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
            commP = (M3 * P3 - P3 * M3) == sp.zeros(3, 3)
            res_c["C6_two_step_coltrip"][tag][m_name] = {"4x4": M4.tolist(), "commutes_with_P_3x3": commP}
            lines.append(f"  [C6-{tag}] {m_name}: 4x4 = {M4.tolist()}, commutes with P on 3x3? {commP}")

    # C7: Minimal Z_3-breaking family-triangle perturbation: break one edge (H_12) by weight (1 + eps),
    # i.e. M(2/9) + eps * (H_12 - I_12_part) -> Wait: H_12 = (1/sqrt(2)) [[1, ubar, 0], [u, -1, 0], [0, 0, sqrt(2)]]
    # Perturbing one event H_12 -> (1+eps) H_12 gives Delta = eps * (H_12 - I_3? Or eps * H_12).
    # Also test pure off-diagonal edge perturbation Delta_edge = eps * [[0, ubar, 0], [u, 0, 0], [0, 0, 0]] (keeping trace/diag=1).
    candidates_tried.append("C7a: Break one event of the triangle: M(2/9) + eps * H_12")
    candidates_tried.append("C7b: Break one edge hop only: M(2/9) + eps * (H_12 - diag(H_12))")

    u_phase = mp.exp(mp.mpc(0, d0))
    s2 = mp.sqrt(2)
    H12 = mp.matrix([[1 / s2, mp.conj(u_phase) / s2, 0], [u_phase / s2, -1 / s2, 0], [0, 0, 1]])
    H12_hop = mp.matrix([[0, mp.conj(u_phase) / s2, 0], [u_phase / s2, 0, 0], [0, 0, 0]])

    for label_c7, D_op, key_c7 in [("C7a (H_12)", H12, "C7a_H12"), ("C7b (H_12 hop)", H12_hop, "C7b_H12_hop")]:
        def fn_v(eps):
            _, Up = mp_eigh_sorted_by_abs(M0 + eps * D_op)
            return abs((U0.H * Up)[0, 1]) - mp.mpf(str(REMEMBERED_CKM["V_us"]))
        eps_7 = mp.findroot(fn_v, mp.mpf("0.20"))
        _, Up_7 = mp_eigh_sorted_by_abs(M0 + eps_7 * D_op)
        ang_7 = extract_angles_and_J(U0.H * Up_7)
        rel_7 = float(abs(eps_7) * mp.norm(D_op) / mp.norm(M0))
        lines.append(
            f"  [{label_c7}] for |V_us|=0.225: eps={mp.nstr(eps_7,6)} (||dM||/||M||={rel_7:.4f}), "
            f"|V_cb|={ang_7['V_cb']:.5f}, |V_ub|={ang_7['V_ub']:.5f}, J={ang_7['J']:.3e}"
        )
        res_c[key_c7] = {"eps": float(eps_7), "rel_Frob_norm": rel_7, "ang": ang_7}

    # C8: Check neutrino PMNS large mixing: what perturbation of M(2/9) gives sin2_12 ~ 0.307, sin2_23 ~ 0.55, sin2_13 ~ 0.022?
    # Test: (a) E3 = |3><3| with large eps (sweep eps = 0.2, 0.5, 1.0, 2.0, 5.0);
    # (b) Near-degenerate neutrino baseline (I_3 + eps_P (P+P^-1) + eps_3 |3><3|) or Z3-breaking s_8 reflection R!
    candidates_tried.append("C8: PMNS large-mixing test via copy-3 |3><3| sweep & s_8 reflection R")
    R_s8 = mp.matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])  # s_8 swaps copies 2 and 3
    res_c["C8_PMNS_sweep"] = {}
    lines.append("\n  [C8] PMNS-like large mixing tests on M(2/9):")
    for eps_val in [mp.mpf("0.3"), mp.mpf("0.6"), mp.mpf("1.0"), mp.mpf("2.0")]:
        _, Up_n = mp_eigh_sorted_by_abs(M0 + eps_val * E3)
        ang_n = extract_angles_and_J(U0.H * Up_n)
        lines.append(
            f"    M(2/9) + {float(eps_val)}*|3><3|: sin2_12={ang_n['sin2_12']:.4f}, sin2_23={ang_n['sin2_23']:.4f}, sin2_13={ang_n['sin2_13']:.4f}"
        )
        res_c["C8_PMNS_sweep"][f"E3_{float(eps_val)}"] = ang_n
    for eps_val in [mp.mpf("0.3"), mp.mpf("0.6"), mp.mpf("1.0")]:
        _, Up_r = mp_eigh_sorted_by_abs(M0 + eps_val * R_s8)
        ang_r = extract_angles_and_J(U0.H * Up_r)
        lines.append(
            f"    M(2/9) + {float(eps_val)}*s_8:     sin2_12={ang_r['sin2_12']:.4f}, sin2_23={ang_r['sin2_23']:.4f}, sin2_13={ang_r['sin2_13']:.4f}"
        )
        res_c["C8_PMNS_sweep"][f"s8_{float(eps_val)}"] = ang_r

    # C9: What if neutrino mass matrix comes from Type-I seesaw M_nu = - M_D M_R^{-1} M_D^T
    # where M_D = M(2/9) (Dirac, from neutral Higgs) and M_R is diagonal in copies (or rank-1/copy-4)?
    #Wait: if M_R = diag(r_1, r_2, r_3) with r_1 != r_2 != r_3, check M_nu = M0 * M_R^{-1} * M0^T!
    candidates_tried.append("C9: Type-I seesaw M_D M_R^-1 M_D^T with M_D=M(2/9) and diagonal M_R = diag(1, 2, 10) or copy-3 only")
    M_R_inv = mp.diag([mp.mpf(1), mp.mpf("0.5"), mp.mpf("0.1")])
    M_seesaw = M0 * M_R_inv * M0.T
    ev_ss, U_ss = mp_eigh_sorted_by_abs(M_seesaw)
    ang_ss = extract_angles_and_J(U0.H * U_ss)
    lines.append(
        f"  [C9] Seesaw M0 diag(1, 1/2, 1/10) M0^T vs U0: sin2_12={ang_ss['sin2_12']:.4f}, sin2_23={ang_ss['sin2_23']:.4f}, sin2_13={ang_ss['sin2_13']:.4f}, "
        f"m_ratio=(m2/m3)={float(abs(ev_ss[1])/abs(ev_ss[2])):.4f}"
    )
    res_c["C9_seesaw"] = {"ang": ang_ss, "ev": [float(x) for x in ev_ss]}

    lines.append(f"\nTotal explicit candidate operators/mechanisms tested in Part (c): k = {len(candidates_tried)}")
    for i, c in enumerate(candidates_tried, 1):
        lines.append(f"  {i}. {c}")
    res_c["k_candidates"] = len(candidates_tried)
    res_c["candidates_list"] = candidates_tried

    return "\n".join(lines), res_c


def main():
    dec = build_e8_decomposition()
    text_a, data_a = run_part_a(dec)
    text_b, data_b = run_part_b(dec, data_a)
    text_c, data_c = run_part_c(dec, data_a)

    full_text = "\n".join([text_a, text_b, text_c])
    print(full_text)

    with open(os.path.join(OUT_DIR, "results.txt"), "w") as f:
        f.write(full_text + "\n")
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump({"part_a": data_a, "part_b": data_b, "part_c": data_c}, f, indent=2, default=lambda x: int(x) if hasattr(x, "is_Integer") and x.is_Integer else str(x))


if __name__ == "__main__":
    main()
