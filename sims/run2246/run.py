"""run2246: the nine-cell to the tetrahedron (Step 2).

Exact SymPy computation of how the projections from E8 to E12's four null links
M = span_Z(n_1, n_2, n_3, n_4) (Gram 1 - J) carry the nine mutually adjacent holons
of the tick's nine-cells S_a and S_b, which of the 72 directed edges and 240 roots
become null links, A3 space steps, or vanish, and how the 126 regular tetrahedra inside
S_a land in 4D spacetime and 3D space.
"""
from __future__ import annotations

import collections
import itertools
import json
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

import numpy as np
import sympy as sp
from physics import e8, spacetime, tick


def m_str(v) -> str:
    return "(" + ", ".join(str(sp.Rational(x)) for x in v) + ")"


def tuple_str(v) -> list[str]:
    return [str(sp.Rational(x)) for x in v]


def main() -> None:
    # ---- 1. E8 setup, tick eigenspaces, and nine-cells S_a, S_b ----------------------
    R = np.array(e8.ROOTS, dtype=np.int64)
    C8 = np.array(e8.CARTAN, dtype=np.int64)
    PR = (R @ C8 @ R.T).astype(np.int64)
    INDEX = e8.INDEX
    TH = np.array(e8.THETA, dtype=np.int64)
    WT = np.array(tick.tick_matrix(), dtype=np.int64)
    BDAY = np.array(tick.day_vector(), dtype=np.int64)
    U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)

    Cs = sp.Matrix(C8.tolist())
    Ws = sp.Matrix(WT.tolist())
    col = lambda v: sp.Matrix([int(t) for t in v])
    sip = lambda u, v: (u.T * Cs * v)[0, 0]

    b = col(BDAY)
    u2 = col(U2)
    th = col(TH)
    assert Ws * b == b and sip(b, b) == 30
    assert Ws * u2 == -u2 and sip(u2, u2) == 2 and sip(b, u2) == 0

    POW = [sp.eye(8)]
    for _ in range(30):
        POW.append(Ws * POW[-1])
    assert POW[30] == sp.eye(8)

    def poly(coef):
        M_mat = sp.zeros(8, 8)
        for t in range(30):
            M_mat += sp.Rational(coef(t), 30) * POW[t]
        return M_mat

    P1 = poly(lambda t: 1)
    P2 = poly(lambda t: (-1) ** t)
    P3 = poly(lambda t: 2 if t % 3 == 0 else -1)
    P5 = poly(lambda t: 4 if t % 5 == 0 else -1)
    PV4 = P1 + P2 + P3
    assert P1 + P2 + P3 + P5 == sp.eye(8)
    for Pi in (P1, P2, P3, P5):
        assert Pi * Pi == Pi and Pi.T * Cs == Cs * Pi

    FDAY = (R @ C8 @ BDAY).astype(np.int64)
    SIGMA = (R @ C8 @ U2).astype(np.int64)

    # Order the five places cyclically under W: W(h_k) = h_{(k+1)%5}
    five_raw = [i for i in range(240) if FDAY[i] == -6]
    assert len(five_raw) == 5
    idx_of = lambda v: INDEX[tuple(int(t) for t in v)]
    five = [five_raw[0]]
    for _ in range(4):
        nxt = idx_of(WT @ R[five[-1]])
        five.append(nxt)
    assert set(five) == set(five_raw)
    assert idx_of(WT @ R[five[-1]]) == five[0]
    assert sum((col(R[i]) for i in five), sp.zeros(8, 1)) == -b

    join = [i for i in range(240) if i not in five and all(PR[i, j] == 1 for j in five)]
    assert len(join) == 6
    three_a = [i for i in join if SIGMA[i] == -1]
    three_b = [i for i in join if SIGMA[i] == 1]
    assert len(three_a) == 3 and len(three_b) == 3

    # Order three_a along the 6-cycle W: W^2 cycles three_a, W swaps three_a <-> three_b
    ta0 = three_a[0]
    tb0 = idx_of(WT @ R[ta0])
    ta1 = idx_of(WT @ R[tb0])
    tb1 = idx_of(WT @ R[ta1])
    ta2 = idx_of(WT @ R[tb1])
    tb2 = idx_of(WT @ R[ta2])
    assert idx_of(WT @ R[tb2]) == ta0
    three_a = [ta0, ta1, ta2]
    three_b = [tb0, tb1, tb2]

    Sa = [sp.zeros(8, 1)] + [col(R[i]) for i in five] + [col(R[i]) for i in three_a]
    Sb = [sp.zeros(8, 1)] + [col(R[i]) for i in five] + [col(R[i]) for i in three_b]
    names_a = ["p0"] + [f"h{k+1}" for k in range(5)] + [f"a{k+1}" for k in range(3)]
    names_b = ["p0"] + [f"h{k+1}" for k in range(5)] + [f"b{k+1}" for k in range(3)]
    roles_a = ["origin"] + ["five"] * 5 + ["added"] * 3

    for S in (Sa, Sb):
        for i in range(9):
            for j in range(9):
                d = S[i] - S[j]
                assert sip(d, d) == (0 if i == j else 2)
    assert {tuple(Ws * p) for p in Sa} == {tuple(p) for p in Sb}
    assert {tuple(Ws * p) for p in Sb} == {tuple(p) for p in Sa}

    # Check the 72 edges and 168 signed triangles equal all 240 roots
    s_sum_a = sum(Sa, sp.zeros(8, 1))
    assert all(x % 3 == 0 for x in s_sum_a)
    edges_a = [(i, j, Sa[j] - Sa[i]) for i in range(9) for j in range(9) if i != j]
    tri_plus = [(i, j, k, Sa[i] + Sa[j] + Sa[k] - s_sum_a / 3)
                for i, j, k in itertools.combinations(range(9), 3)]
    tri_minus = [(i, j, k, -(Sa[i] + Sa[j] + Sa[k] - s_sum_a / 3))
                 for i, j, k in itertools.combinations(range(9), 3)]
    all_from_Sa = {tuple(v) for _, _, v in edges_a} | {tuple(v) for _, _, _, v in tri_plus + tri_minus}
    assert all_from_Sa == {tuple(int(t) for t in r) for r in R}

    # ---- 2. V4 basis and intertwiners Phi_5, Phi_tau, Phi_Z ---------------------------
    A2ROOTS = [i for i in range(240) if P3 * col(R[i]) == col(R[i])]
    assert len(A2ROOTS) == 6
    r1 = col(R[A2ROOTS[0]])
    r2 = [col(R[i]) for i in A2ROOTS if sip(col(R[i]), r1) == -1 and Ws * r1 == col(R[i])][0]
    BV = sp.Matrix.hstack(b, u2, r1, r2)
    GV = BV.T * Cs * BV
    assert GV == sp.Matrix([[30, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, -1], [0, 0, -1, 2]])
    v4c = lambda v: GV.inv() * (BV.T * Cs * v)
    WV = sp.Matrix.hstack(*[v4c(Ws * BV[:, j]) for j in range(4)])
    assert BV * WV == Ws * BV

    GM = sp.eye(4) - sp.ones(4, 4)
    qM = lambda x, y=None: (x.T * GM * (x if y is None else y))[0, 0]
    links = [sp.eye(4)[:, j] for j in range(4)]
    TAU = sp.Matrix([1, 1, 1, 1])
    DELP = sp.Matrix([1, -1, 1, -1])
    S2 = sp.Matrix([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    space_tau = lambda x: (S2.T * x) / 2
    A3_steps = {tuple(links[i] - links[j]) for i in range(4) for j in range(4) if i != j}
    null_link_vecs = {tuple(s * l) for l in links for s in (1, -1)}

    # Build g_5 and Phi_5 (as in CRY-1836 / run2155)
    g5 = sp.Matrix([[0, 0, 1, 1], [1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 0, -1]])
    assert g5.T * GM * g5 == GM
    w0 = -sp.Matrix([0, 0, sp.Rational(2, 3), sp.Rational(1, 3)])
    w3 = [WV ** j * w0 for j in range(3)]
    cfive = [sp.Matrix([sp.Rational(1, 15), 0, 0, 0]) + w for w in w3] + [
        sp.Matrix([-sp.Rational(1, 10), sp.Rational(1, 2), 0, 0]),
        sp.Matrix([-sp.Rational(1, 10), -sp.Rational(1, 2), 0, 0]),
    ]
    still_set = {tuple(v4c(col(R[i]))) for i in range(240) if P5 * col(R[i]) == sp.zeros(8, 1)}
    assert {tuple(cfive[i] - cfive[j]) for i in range(5) for j in range(5) if i != j} == still_set
    Phi5 = sp.Matrix.hstack(cfive[0], cfive[1], cfive[2], -cfive[3])
    assert Phi5 * g5 == WV * Phi5
    q5_form = sp.diag(-5 * 30, 3 * 2, sp.Matrix([[2, -1], [-1, 2]]))
    assert Phi5.T * q5_form * Phi5 == GM

    # Build g_tau and Phi_tau
    gt = sp.Matrix([
        [-sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 2)],
        [sp.Rational(1, 2), -sp.Rational(1, 6), -sp.Rational(1, 6), sp.Rational(5, 6)],
        [sp.Rational(1, 2), sp.Rational(5, 6), -sp.Rational(1, 6), -sp.Rational(1, 6)],
        [sp.Rational(1, 2), -sp.Rational(1, 6), sp.Rational(5, 6), -sp.Rational(1, 6)],
    ])
    assert gt.T * GM * gt == GM
    ph = sp.symbols("p0:16")
    Ph = sp.Matrix(4, 4, ph)
    A_int_t = sp.Matrix([[sp.diff(e, s) for s in ph] for e in list(Ph * gt - WV * Ph)])
    bast = [sp.Matrix(4, 4, list(v)) for v in A_int_t.nullspace()]
    p_ = sp.symbols("q0:4")
    gen_t = sum((p_[i] * bast[i] for i in range(4)), sp.zeros(4, 4))
    sol_t = sp.solve(list(gen_t * links[1] - v4c(th)), p_, dict=True)[0]
    PhiT = gen_t.subs(sol_t)
    assert PhiT * gt == WV * PhiT
    assert PhiT * TAU == sp.Matrix([sp.Rational(2, 15), 0, 0, 0])

    # Build g_Z and Phi_Z
    gz = sp.Matrix([[0, 1, 2, 1], [1, 0, 2, 1], [0, 0, 0, 1], [0, 0, -1, -1]])
    assert gz.T * GM * gz == GM
    A_int_z = sp.Matrix([[sp.diff(e, s) for s in ph] for e in list(Ph * gz - WV * Ph)])
    basz = [sp.Matrix(4, 4, list(v)) for v in A_int_z.nullspace()]
    gen_z = sum((p_[i] * basz[i] for i in range(4)), sp.zeros(4, 4))
    W0 = (b + u2) / 2
    W1 = (b - u2) / 2
    p3_z = links[2] - links[0] - links[1]
    PhiZ = None
    for rt in (
        sp.Matrix([0, 0, 1, 0]),
        sp.Matrix([0, 0, 0, 1]),
        sp.Matrix([0, 0, 1, 1]),
        sp.Matrix([0, 0, -1, 0]),
        sp.Matrix([0, 0, 0, -1]),
        sp.Matrix([0, 0, -1, -1]),
    ):
        eqs = (
            list(gen_z * (links[0] + links[1]) - sp.Matrix([1, 0, 0, 0]))
            + list(gen_z * (links[0] - links[1]) - sp.Matrix([0, 1, 0, 0]))
            + list(gen_z * p3_z - rt)
        )
        s_ = sp.solve(eqs, p_, dict=True)
        if s_:
            cand = gen_z.subs(s_[0])
            if cand * links[0] == v4c(W0):
                PhiZ = cand
                break
    assert PhiZ is not None and PhiZ * gz == WV * PhiZ

    # Linear projections E8 -> M (4 x 8 matrices in link coordinates)
    V4_from_E8 = GV.inv() * BV.T * Cs
    Pi5_mat = Phi5.inv() * V4_from_E8
    PiT_mat = PhiT.inv() * V4_from_E8
    PiZ_mat = PhiZ.inv() * V4_from_E8

    # ---- 3. Four-day frame maps v_C4 and v_latch (E8 -> M) ---------------------------
    C4 = sp.Matrix(tick.turn_of_four().tolist())
    assert C4 ** 4 == sp.eye(8)
    C4_rows = [(C4.T ** j * Cs * b).T for j in range(4)]
    # Check: <(C4^j x), b> = b^T Cs C4^j x
    vC4_mat = sp.Matrix.vstack(*[(b.T * Cs * (C4 ** j)) for j in range(4)])

    # Latch map: id, s1, s1 s2, s2
    S1m = sp.Matrix(e8.S[1].tolist())
    S2m = sp.Matrix(e8.S[2].tolist())
    latch_ops = [sp.eye(8), S1m, S1m * S2m, S2m]
    vLatch_mat = sp.Matrix.vstack(*[(b.T * Cs * op) for op in latch_ops])

    # ---- Helper for analyzing any linear map M_map: Z^8 -> Q^4 (link coords) --------
    def space_v1(x):
        """3D spatial projection in g5's rest frame, orthogonal to v1 = n1 + n2 + n3 (qM(v1) = -6).
        Orthogonal basis in M:
            e1 = n1 - n2   (<e1,e1> = 2)
            e2 = n1 + n2 - 2*n3 (<e2,e2> = 6, <e1,e2> = 0)
            e3 = n1 + n2 + n3 - 2*n4 (<e3,e3> = 6, <e3,v1> = 0, <e3,e1>=<e3,e2>=0)
        Wait: check orthogonality with v1 = (1,1,1,0):
          qM(e3, v1) = (1,1,1,-2)*(I-J)*(1,1,1,0) = 1+1+1 - 1*3 = 0!
          qM(e1, e3) = 0, qM(e2, e3) = 0.
        Returns orthonormal coordinates (x_A/sqrt(2), y_A/sqrt(6), z_A/sqrt(6)) as (c1, c2, c3)
        plus exact squared length (1/2)*c1^2 + (1/6)*c2^2 + (1/6)*c3^2, or raw rational coeffs.
        """
        v1 = sp.Matrix([1, 1, 1, 0])
        e1 = sp.Matrix([1, -1, 0, 0])
        e2 = sp.Matrix([1, 1, -2, 0])
        e3 = sp.Matrix([1, 1, 1, -2])
        # x_perp = x - (qM(x, v1)/qM(v1, v1)) * v1
        xp = x - (qM(x, v1) / qM(v1)) * v1
        return [qM(xp, e1) / qM(e1), qM(xp, e2) / qM(e2), qM(xp, e3) / qM(e3)]

    def v1_space_sq(c):
        return sp.Rational(1, 1) * (2 * c[0] ** 2 + 6 * c[1] ** 2 + 6 * c[2] ** 2)

    def analyze_map(name: str, M_mat: sp.Matrix, extra_frame: bool = False) -> dict:
        ker = M_mat.nullspace()
        ker_roots = [i for i in range(240) if M_mat * col(R[i]) == sp.zeros(4, 1)]
        # Kernel overlap with W-eigenspaces
        ker_mat = sp.Matrix.hstack(*ker) if ker else sp.zeros(8, 0)
        ker_in = {}
        for lbl, Pj in (("V1(b)", P1), ("V2(u2)", P2), ("V3(thirds)", P3), ("V5(fifths)", P5)):
            # dim(ker cap Vj): vectors in ker killed by (I - Pj)
            if ker:
                sub_ker = ((sp.eye(8) - Pj) * ker_mat).nullspace()
                ker_in[lbl] = len(sub_ker)
            else:
                ker_in[lbl] = 0

        # Images of Sa and Sb
        imgs_a = [M_mat * p for p in Sa]
        imgs_b = [M_mat * p for p in Sb]
        sp_a = [space_tau(x) for x in imgs_a]
        distinct_4d = collections.OrderedDict()
        for nm, x in zip(names_a, imgs_a):
            distinct_4d.setdefault(tuple(x), []).append(nm)
        distinct_3d_tau = collections.OrderedDict()
        for nm, s in zip(names_a, sp_a):
            distinct_3d_tau.setdefault(tuple(s), []).append(nm)

        # Pairwise distances among distinct 3D (tau-frame) vertices
        d3_keys = list(distinct_3d_tau.keys())
        d3_sq_dists = sorted({
            str(sum((sp.Rational(d3_keys[i][k]) - sp.Rational(d3_keys[j][k])) ** 2 for k in range(3)))
            for i in range(len(d3_keys))
            for j in range(i + 1, len(d3_keys))
        })

        # Edge census (72 directed edges of Sa)
        edge_types = collections.defaultdict(lambda: collections.Counter())
        edge_norms = collections.Counter()
        special_edges = {"zero": [], "single_link": [], "A3_step": [], "other_null": []}
        for i, j, e in edges_a:
            y = M_mat * e
            nrm = qM(y)
            edge_norms[str(nrm)] += 1
            ri, rj = roles_a[i], roles_a[j]
            pair_lbl = f"{ri}->{rj}"
            yt = tuple(y)
            if all(t == 0 for t in yt):
                cat = "zero"
                special_edges["zero"].append(f"{names_a[i]}->{names_a[j]}")
            elif yt in null_link_vecs:
                cat = "single_link"
                special_edges["single_link"].append((f"{names_a[i]}->{names_a[j]}", m_str(y)))
            elif yt in A3_steps:
                cat = "A3_step"
                special_edges["A3_step"].append((f"{names_a[i]}->{names_a[j]}", m_str(y)))
            elif nrm == 0:
                cat = "other_null"
                special_edges["other_null"].append((f"{names_a[i]}->{names_a[j]}", m_str(y)))
            elif nrm < 0:
                cat = "timelike"
            else:
                cat = "spacelike_other"
            edge_types[pair_lbl][cat] += 1

        # All 240 roots census
        root_cats = collections.Counter()
        root_norms = collections.Counter()
        for r_idx in range(240):
            y = M_mat * col(R[r_idx])
            nrm = qM(y)
            root_norms[str(nrm)] += 1
            yt = tuple(y)
            if all(t == 0 for t in yt):
                root_cats["zero"] += 1
            elif yt in null_link_vecs:
                root_cats["single_link"] += 1
            elif yt in A3_steps:
                root_cats["A3_step"] += 1
            elif nrm == 0:
                root_cats["other_null"] += 1
            elif nrm < 0:
                root_cats["timelike"] += 1
            else:
                root_cats["spacelike_other"] += 1

        # Fate of all 126 four-holon subsimplices (regular tetrahedra) in Sa
        tet_4d_ranks = collections.Counter()
        tet_3d_tau_ranks = collections.Counter()
        regular_3d_tets = 0
        for quad in itertools.combinations(range(9), 4):
            # Affine rank in 4D M
            base4 = imgs_a[quad[0]]
            diffs4 = sp.Matrix.hstack(*[imgs_a[q] - base4 for q in quad[1:]])
            tet_4d_ranks[int(diffs4.rank())] += 1
            # Affine rank in 3D tau-space
            base3 = sp_a[quad[0]]
            diffs3 = sp.Matrix.hstack(*[sp_a[q] - base3 for q in quad[1:]])
            rk3 = int(diffs3.rank())
            tet_3d_tau_ranks[rk3] += 1
            if rk3 == 3:
                dists = {
                    sum((sp_a[a][k] - sp_a[b_][k]) ** 2 for k in range(3))
                    for a, b_ in itertools.combinations(quad, 2)
                }
                if len(dists) == 1:
                    regular_3d_tets += 1

        out = {
            "rank": int(M_mat.rank()),
            "ker_dim": len(ker),
            "ker_roots": len(ker_roots),
            "ker_dim_in_W_spaces": ker_in,
            "Sa_vertices_4d": {nm: m_str(x) for nm, x in zip(names_a, imgs_a)},
            "Sb_vertices_4d": {nm: m_str(x) for nm, x in zip(names_b, imgs_b)},
            "Sa_vertices_3d_tau": {nm: m_str(s) for nm, s in zip(names_a, sp_a)},
            "distinct_4d": [[m_str(k), v] for k, v in distinct_4d.items()],
            "distinct_3d_tau": [[m_str(k), v] for k, v in distinct_3d_tau.items()],
            "distinct_4d_count": len(distinct_4d),
            "distinct_3d_tau_count": len(distinct_3d_tau),
            "distinct_3d_tau_sq_dists": d3_sq_dists,
            "edges_72_by_role": {k: dict(v) for k, v in edge_types.items()},
            "edges_72_norms": dict(edge_norms),
            "special_edges": special_edges,
            "roots_240_cats": dict(root_cats),
            "roots_240_norms": dict(sorted(root_norms.items(), key=lambda kv: sp.Rational(kv[0]))),
            "tets_126_4d_affine_ranks": dict(tet_4d_ranks),
            "tets_126_3d_tau_affine_ranks": dict(tet_3d_tau_ranks),
            "tets_126_regular_3d_tau": regular_3d_tets,
        }
        if extra_frame:
            v1_coords = [space_v1(x) for x in imgs_a]
            dist_v1 = collections.OrderedDict()
            for nm, c in zip(names_a, v1_coords):
                dist_v1.setdefault(tuple(c), []).append(nm)
            v1_keys = list(dist_v1.keys())
            v1_dists = sorted({
                str(v1_space_sq([v1_keys[i][k] - v1_keys[j][k] for k in range(3)]))
                for i in range(len(v1_keys))
                for j in range(i + 1, len(v1_keys))
            })
            out["v1_frame_distinct_3d"] = [[m_str(k), v] for k, v in dist_v1.items()]
            out["v1_frame_sq_dists"] = v1_dists
        return out

    res_Pi5 = analyze_map("Pi5 = Phi5^-1 o PV4", Pi5_mat, extra_frame=True)
    res_PiT = analyze_map("Pi_tau = Phi_tau^-1 o PV4", PiT_mat)
    res_PiZ = analyze_map("Pi_Z = Phi_Z^-1 o PV4", PiZ_mat)
    res_vC4 = analyze_map("v_C4 (four-day frame map)", vC4_mat)
    res_vLatch = analyze_map("v_latch (latch frame map)", vLatch_mat)

    # Verify tick swap Sa <-> Sb under Pi5 equals g5 action
    assert [Pi5_mat * p for p in Sb] == [g5 * (Pi5_mat * p) for p in Sa]

    # Check exact single-link scaling in vC4: if edge maps to multiple of n_j, record it
    vC4_scaled_links = []
    for i, j, e in edges_a:
        y = vC4_mat * e
        nz = [(k, y[k]) for k in range(4) if y[k] != 0]
        if len(nz) == 1:
            vC4_scaled_links.append((f"{names_a[i]}->{names_a[j]}", f"{nz[0][1]}*n_{nz[0][0]+1}"))

    # ---- 4. Image of S_a, S_b, and 240 roots on the hexagonal plane V3 ----------------
    # Basis of V3: r1, r2 with Gram [[2, -1], [-1, 2]]
    BV3 = sp.Matrix.hstack(r1, r2)
    GV3 = BV3.T * Cs * BV3
    assert GV3 == sp.Matrix([[2, -1], [-1, 2]])
    V3_from_E8 = GV3.inv() * BV3.T * Cs

    # Dual lattice / projected lattice of E8 on V3: express in basis (w1, w2) of A2* where
    # w1 = (2*r1 + r2)/3, w2 = (r1 + 2*r2)/3, <w1, w1> = <w2, w2> = 2/3, <w1, w2> = 1/3
    # or simple A2* basis (w1, -w2 + w1)? Actually <w1, w1>=2/3, <w1, w2-w1>=-1/3 (angle 120 deg)
    # Better: V3_A2star_mat maps (c1, c2) in (r1, r2) coords to (u1, u2) in (w1, w2) coords
    # Note w = (2r1+r2)/3, w' = (r1+2r2)/3 => [w1, w2] = [[2/3, 1/3],[1/3, 2/3]], inverse = [[2, -1], [-1, 2]] = GV3!
    # Wait: c1*r1 + c2*r2 = m1*w1 + m2*w2 with m = GV3 * c! Because <x, r_i> = m_i!
    # Yes! Since <w_i, r_j> = delta_ij, any projected vector P3(x) has <x, r1> = m1, <x, r2> = m2 integer!
    V3_Sa = {nm: tuple_str(GV3 * V3_from_E8 * p) for nm, p in zip(names_a, Sa)}
    V3_Sb = {nm: tuple_str(GV3 * V3_from_E8 * p) for nm, p in zip(names_b, Sb)}
    V3_roots_240 = collections.Counter(
        tuple(int(x) for x in (GV3 * V3_from_E8 * col(R[i]))) for i in range(240)
    )
    V3_sq_norms_240 = collections.Counter(
        str(sip(P3 * col(R[i]), P3 * col(R[i]))) for i in range(240)
    )

    # Check if any 4 holons of Sa form a regular tetrahedron under vC4 in 3D space
    # and check the 3-space distances of vC4
    summary = {
        "S_a_sum_norm_sq": int(sip(s_sum_a, s_sum_a)),
        "edges_plus_triangles_is_240": True,
        "tick_swaps_Sa_Sb": True,
        "Pi5_swaps_by_g5": True,
        "Pi5": res_Pi5,
        "Pi_tau": res_PiT,
        "Pi_Z": res_PiZ,
        "v_C4": res_vC4,
        "v_C4_scaled_single_links": vC4_scaled_links,
        "v_latch": res_vLatch,
        "V3_projection": {
            "basis_note": "coordinates (m1, m2) = (<x, r1>, <x, r2>) in dual basis w1=(2r1+r2)/3, w2=(r1+2r2)/3 of A2*",
            "Sa_in_V3_dual_coords": V3_Sa,
            "Sb_in_V3_dual_coords": V3_Sb,
            "distinct_V3_points_240_roots": len(V3_roots_240),
            "V3_root_counts_by_sq_norm": dict(sorted(V3_sq_norms_240.items(), key=lambda kv: sp.Rational(kv[0]))),
        },
    }

    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    # ---- Readable stdout report -------------------------------------------------------
    print("run2246: The nine-cell to the tetrahedron (exact SymPy)")
    print("=" * 72)
    print(f"S_a and S_b constructed: 9 holons each, |sum(S_a)|^2 = {summary['S_a_sum_norm_sq']}")
    print("Verified: 72 edges + 168 signed triangles == 240 roots; W(S_a) == S_b.")
    print("Verified: Pi5(S_b) == g5(Pi5(S_a)).")
    print()

    for label, res in (
        ("Map A: Pi5 = Phi5^-1 o P_V4 (lattice bijection M <-> P_V4(Lambda))", res_Pi5),
        ("Map B1: Pi_tau = Phi_tau^-1 o P_V4 (tau along b)", res_PiT),
        ("Map B2: Pi_Z = Phi_Z^-1 o P_V4", res_PiZ),
        ("Map C: v_C4 (four-day frame map, C4 = s_0 s_8 s_7)", res_vC4),
        ("Map D: v_latch (latch frame map, s_1, s_2)", res_vLatch),
    ):
        print(f"--- {label} ---")
        print(f"rank={res['rank']}, ker_dim={res['ker_dim']}, roots_in_ker={res['ker_roots']}, ker_in_W_spaces={res['ker_dim_in_W_spaces']}")
        print(f"distinct 4D vertices of S_a: {res['distinct_4d_count']} -> {res['distinct_4d']}")
        print(f"distinct 3D (tau-frame) vertices of S_a: {res['distinct_3d_tau_count']} -> {res['distinct_3d_tau']}")
        print(f"3D (tau-frame) squared distances among distinct vertices: {res['distinct_3d_tau_sq_dists']}")
        if "v1_frame_distinct_3d" in res:
            print(f"3D (g5 rest frame v1=n1+n2+n3) distinct vertices: {res['v1_frame_distinct_3d']}")
            print(f"3D (g5 rest frame) squared distances (scaled by 1): {res['v1_frame_sq_dists']}")
        print(f"72 edges by role: {res['edges_72_by_role']}")
        print(f"72 edges Minkowski norms qM: {res['edges_72_norms']}")
        print(f"special edges: zero={len(res['special_edges']['zero'])}, single_link={res['special_edges']['single_link']}, A3_step={len(res['special_edges']['A3_step'])}, other_null={res['special_edges']['other_null']}")
        print(f"240 roots categories: {res['roots_240_cats']}")
        print(f"240 roots norms qM: {res['roots_240_norms']}")
        print(f"126 tetrahedra 4D affine ranks: {res['tets_126_4d_affine_ranks']}, 3D tau-frame ranks: {res['tets_126_3d_tau_affine_ranks']}, regular 3D tets: {res['tets_126_regular_3d_tau']}")
        print()

    print(f"v_C4 scaled single-link edges (c * n_j): {vC4_scaled_links}")
    print("--- Image of S_a and S_b on hexagonal plane V3 ---")
    print("S_a in dual A2* coords (m1, m2) = (<x,r1>, <x,r2>):", V3_Sa)
    print("S_b in dual A2* coords (m1, m2) = (<x,r1>, <x,r2>):", V3_Sb)
    print("240 roots distinct points on V3:", len(V3_roots_240), "by squared norm:", summary["V3_projection"]["V3_root_counts_by_sq_norm"])


if __name__ == "__main__":
    main()
