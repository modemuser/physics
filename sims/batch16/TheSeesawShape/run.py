"""B8: TheSeesawShape (sims/batch16/TheSeesawShape/run.py)

Extends Batch 15 B8 (NeutrinosOnTheGraph) across all 15 non-empty link sets kept by E7's
clock of three (0 1 2)(3)(4):
  O_fix = {(3,4)}, O_tri = {(0,1),(0,2),(1,2)}, O_3 = {(0,3),(1,3),(2,3)}, O_4 = {(0,4),(1,4),(2,4)}.
Computes exact rational seesaw M_nu = -M_D M_bare^{-1} M_D^T on L_nu (10) and restricted/projected
onto the triple {(0,1),(0,2),(1,2)}, tests bare + safe-singlet M_M variants, identifies sets with
3 distinct eigenvalues, and computes the exact mixing matrix U against the fixed-link charged-lepton basis.
"""
import collections
import itertools
import json
import math
import os
import sys
import numpy as np
import sympy as sp
from fractions import Fraction as Fr

ROOT_DIR = "<local-path>"
for p in (f"{ROOT_DIR}/sims/batch9",):
    if p not in sys.path:
        sys.path.insert(0, p)

import lib_batch9 as ln9

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
R = np.array(ln9.ROOTS, dtype=np.int64)
C = ln9.C8.astype(np.int64)
N_ROOT = 240
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}


def rid(v):
    return IDX.get(tuple(int(x) for x in v))


E_fk = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    for j in range(8):
        if i == j:
            E_fk[i, j] = 1
        elif i < j:
            E_fk[i, j] = int(C[i, j]) % 2


def eps(a, b):
    return -1 if int(np.asarray(a) @ E_fk @ np.asarray(b)) % 2 else 1


LA = ln9.RA["labels"]
KIND = [l["kind"] for l in LA]
Y5 = [[int(5 * float(v)) for v in l["yp"]] for l in LA]


def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5):
        return ()
    for val in (5, 4, 3):
        if val in a:
            return tuple(i for i in range(5) if abs(v5[i]) == val)
    return ()


SET = [involved(y) for y in Y5]

L_nu = sorted([i for i in range(N_ROOT) if KIND[i] == "L" and LA[i]["Q"] == 0], key=lambda i: SET[i])
L_e = sorted([i for i in range(N_ROOT) if KIND[i] == "L" and LA[i]["Q"] == -1], key=lambda i: SET[i])
e_c = sorted([i for i in range(N_ROOT) if KIND[i] == "e^c"], key=lambda i: SET[i])
S_20 = sorted([i for i in range(N_ROOT) if KIND[i] == "nu^c/singlet"], key=lambda i: (SET[i], LA[i]["yp"]))
pure_012 = [i for i in range(N_ROOT) if KIND[i] in ("Q", "u^c", "d^c", "L", "e^c") and set(SET[i]).issubset({0, 1, 2})]
safe_singlets_8 = [i for i in S_20 if all(rid(-(R[a] + R[i])) is None for a in pure_012)]

TRI_PAIRS = ((0, 1), (0, 2), (1, 2))
TRI_ROWS = [k for k, i in enumerate(L_nu) if SET[i] in TRI_PAIRS]  # indices in L_nu (should be 0,1,3? Let's print!)

ORBITS_E7 = [
    ("fix", {(3, 4)}),
    ("tri", {(0, 1), (0, 2), (1, 2)}),
    ("to3", {(0, 3), (1, 3), (2, 3)}),
    ("to4", {(0, 4), (1, 4), (2, 4)}),
]


def dirac_mat_nu(link_set):
    M = np.zeros((10, 20), dtype=int)
    for ri, a in enumerate(L_nu):
        for ci, b in enumerate(S_20):
            h = rid(-(R[a] + R[b]))
            if h is not None and KIND[h] == "Lbar" and LA[h]["Q"] == 0 and SET[h] in link_set:
                M[ri, ci] = eps(R[a], R[b])
    return M


def dirac_mat_lep(link_set):
    # (e^c (5), L_e (10))
    M = np.zeros((5, 10), dtype=int)
    for ri, a in enumerate(e_c):
        for ci, b in enumerate(L_e):
            h = rid(-(R[a] + R[b]))
            if h is not None and KIND[h] == "L" and LA[h]["Q"] == 0 and SET[h] in link_set:
                M[ri, ci] = eps(R[a], R[b])
    return M


def exact_rational_spectrum(M_int):
    """Return sorted exact eigenvalues (or characteristic polynomial factors) of symmetric integer matrix."""
    Ms = sp.Matrix(M_int.tolist())
    x = sp.Symbol("x")
    cp = sp.Poly(Ms.charpoly(x).as_expr(), x)
    evs_dict = Ms.eigenvals()
    evs = []
    for val, mult in evs_dict.items():
        for _ in range(mult):
            evs.append(val)
    evs_sorted = sorted(evs, key=lambda z: float(sp.N(z)))
    return evs_sorted, sp.factor(cp.as_expr())


def extract_pmns_angles(U):
    """Extract standard mixing |U_e3|^2, tan^2 theta_12, sin^2 theta_23 up to row/col permutation of degenerate states."""
    U2 = np.abs(U) ** 2
    # Standard convention: sin^2(theta13) = |U_e3|^2, sin^2(theta12) = |U_e2|^2/(1-|U_e3|^2), sin^2(theta23) = |U_mu3|^2/(1-|U_e3|^2)
    s13_sq = float(U2[0, 2])
    denom = max(1e-12, 1.0 - s13_sq)
    s12_sq = float(U2[0, 1]) / denom
    s23_sq = float(U2[1, 2]) / denom
    return {
        "sin2_th12": round(s12_sq, 6),
        "sin2_th23": round(s23_sq, 6),
        "sin2_th13": round(s13_sq, 6),
    }


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B8: TheSeesawShape ===\n")
    log(f"L_nu sets: {[SET[i] for i in L_nu]}")
    log(f"L_e  sets: {[SET[i] for i in L_e]}")
    log(f"Triple indices in L_nu/L_e: {TRI_ROWS} -> {[SET[L_nu[k]] for k in TRI_ROWS]}")

    # Bare Majorana matrix M_bare (s <-> -s on S_20, invertible)
    M_bare = np.zeros((20, 20), dtype=int)
    for ci, a in enumerate(S_20):
        cj = S_20.index(rid(-R[a]))
        M_bare[ci, cj] = 1
    # Test also bare + safe-singlet perturbation (say M_safe_34 added)
    M_safe8 = np.zeros((20, 20), dtype=int)
    safe_set = set(safe_singlets_8)
    for ci, a in enumerate(S_20):
        for cj, b in enumerate(S_20):
            h = rid(-(R[a] + R[b]))
            if h is not None and h in safe_set:
                M_safe8[ci, cj] = 1  # symmetric unsigned cubic test (antisymmetric has odd det=0 on skew)

    # Fixed-link {3,4} charged-lepton mass matrix M_lep({3,4}) (5 x 10):
    M_lep_34 = dirac_mat_lep({(3, 4)})
    # M_lep_34^T M_lep_34 on 10 L_e states: check support!
    H_lep_10 = M_lep_34.T @ M_lep_34
    ev_lep, vec_lep = np.linalg.eigh(H_lep_10)
    log(f"Fixed-link {{3,4}} charged-lepton M_lep^T M_lep on L_e (10): eigenvalues = {[round(float(x), 4) for x in ev_lep]}")
    log(f"Fixed-link {{3,4}} charged-lepton 3x3 triple block M_lep^T M_lep[tri, tri]:\n{H_lep_10[np.ix_(TRI_ROWS, TRI_ROWS)]}")
    # Notice M_lep_34 on {(0,1),(0,2),(1,2)} is I_3 (3 equal nonzero eigs = 1 on the triple!), and 0 on the other 7 L_e pairs!
    # Also compute full P10 walk O(lam^2) charged-lepton diagonalization on L_e for comparison:
    # (Remember Batch 15 B3 gave e_c <-> L(Q=-1) at {3,4}: 5 pairs, split in ratio golden phi!)

    all_15_res = {}
    distinct_3_sets = []
    log("\n=== All 15 non-empty E7-clock-invariant link sets ===")
    for mask in range(1, 16):
        names = [nm for b, (nm, _) in enumerate(ORBITS_E7) if (mask >> b) & 1]
        lset = set().union(*(orb for b, (_, orb) in enumerate(ORBITS_E7) if (mask >> b) & 1))
        label = "+".join(names)

        MD = dirac_mat_nu(lset)
        M_nu10 = MD @ M_bare @ MD.T  # since M_bare^-1 = M_bare!
        # Full 10x10 nonzero spectrum
        evs10, cp10 = exact_rational_spectrum(M_nu10)
        nz10 = [str(sp.simplify(v)) for v in evs10 if abs(float(sp.N(v))) > 1e-10]
        # 3x3 triple block (exact M_nu restricted to {(0,1), (0,2), (1,2)})
        M_tri3 = M_nu10[np.ix_(TRI_ROWS, TRI_ROWS)]
        evs3, cp3 = exact_rational_spectrum(M_tri3)
        # Also Schur complement integrating out the 7 non-triple L_nu pairs (when invertible/pseudoinverse on nonzero part):
        other_rows = [k for k in range(10) if k not in TRI_ROWS]
        #Wait: let's inspect both direct M_tri3 and full 10x10 modes overlapping triple!
        ev_full, vec_full = np.linalg.eigh(M_nu10)
        tri_modes = []
        for idx in range(10):
            wt = float(np.sum(np.abs(vec_full[TRI_ROWS, idx]) ** 2))
            if abs(ev_full[idx]) > 1e-10 or wt > 0.1:
                tri_modes.append((round(float(ev_full[idx]), 6), round(wt, 4)))

        # Check exact multiplicity of nonzero eigenvalues on 10x10 and 3x3 triple:
        uniq3 = sorted({round(float(sp.N(v)), 8) for v in evs3})
        uniq10_nz = sorted({round(float(sp.N(v)), 8) for v in evs10 if abs(float(sp.N(v))) > 1e-10})
        has_3_distinct_tri = (len(uniq3) == 3 and all(abs(x) > 1e-10 for x in uniq3))
        has_3plus_distinct_10 = (len(uniq10_nz) >= 3)
        if has_3_distinct_tri:
            distinct_3_sets.append(label)

        # Eigenvectors of 3x3 triple block M_tri3 vs charged-lepton triple basis I_3:
        _, vec3 = np.linalg.eigh(M_tri3)
        # Also test if M_tri3 has clean rational/tribimaximal eigenvectors:
        U2_round = np.round(np.abs(vec3) ** 2, 6).tolist()

        log(f"\n[{mask:2d}] {label:16s} (|S|={len(lset):2d}):")
        log(f"  Full 10x10 nonzero eigs (exact): {nz10}")
        log(f"  Triple 3x3 matrix M_tri3:\n{M_tri3}")
        log(f"  Triple 3x3 eigs (exact): {[str(sp.simplify(v)) for v in evs3]} (3 distinct nonzero? {has_3_distinct_tri})")
        log(f"  Triple |U_ij|^2 (vs fixed-link I_3): {U2_round}")
        log(f"  Full 10x10 modes (val, tri_wt): {tri_modes}")

        all_15_res[label] = {
            "links": sorted(list(lset)),
            "nz10_exact": nz10,
            "M_tri3": M_tri3.tolist(),
            "tri3_exact": [str(sp.simplify(v)) for v in evs3],
            "tri3_distinct_3_nonzero": has_3_distinct_tri,
            "tri_U2": U2_round,
            "full_10_modes_tri_wt": tri_modes,
        }

    # Test mixing against the SECOND-ORDER walk charged-lepton basis on triple (P10 on {3,4}) vs bare M_lep({3,4}):
    # Also test safe-singlet perturbed M_M = 10*M_bare + M_safe8 on all 15 link sets to see if symmetric safe-singlet couplings lift degeneracy!
    log("\n=== Check if safe-singlet Majorana M_M = 10*M_bare + M_safe8 breaks (1,1) triple degeneracy ===")
    M_M_pert = 10.0 * M_bare + 1.0 * M_safe8
    M_M_inv = np.linalg.inv(M_M_pert)
    pert_3_distinct = []
    for mask in range(1, 16):
        names = [nm for b, (nm, _) in enumerate(ORBITS_E7) if (mask >> b) & 1]
        lset = set().union(*(orb for b, (_, orb) in enumerate(ORBITS_E7) if (mask >> b) & 1))
        label = "+".join(names)
        MD = dirac_mat_nu(lset)
        M_nu10_p = MD @ M_M_inv @ MD.T
        evs3_p = sorted(np.linalg.eigvalsh(M_nu10_p[np.ix_(TRI_ROWS, TRI_ROWS)]))
        uniq_p = len({round(x, 6) for x in evs3_p if abs(x) > 1e-8})
        if uniq_p == 3:
            pert_3_distinct.append((label, [round(x, 6) for x in evs3_p]))
        log(f"  [{label:16s}]: pert M_tri3 eigs = {[round(x, 6) for x in evs3_p]} (distinct nonzero={uniq_p})")

    # Exact non-degenerate 3-neutrino sets tri+to3 and tri+to4: extract exact mixing vectors & angles
    log("\n=== Exact eigenvector & mixing analysis for (1, 2, 3)-spectrum sets (tri+to3, tri+to4) ===")
    # Also construct Batch 15 B3's O(lam^2) charged-lepton basis on L_e (10) from {3,4}:
    # P5, P10 cyclic shift on places:
    P5 = np.zeros((5, 5), dtype=float)
    for m in range(5):
        P5[(m + 1) % 5, m] = 1.0
    PAIRS = list(itertools.combinations(range(5), 2))
    PAIR_IDX = {p: k for k, p in enumerate(PAIRS)}
    P10 = np.zeros((10, 10), dtype=float)
    for k, (a, b) in enumerate(PAIRS):
        P10[PAIR_IDX[tuple(sorted(((a + 1) % 5, (b + 1) % 5)))], k] = 1.0
    # Compute U_5 walk at lam=1e-3 for leptons on {3,4} to get exact L_e eigenvectors in Batch 15 B3!
    from scipy.linalg import expm
    H0_lep = np.zeros((15, 15), dtype=complex)
    H0_lep[:5, 5:] = M_lep_34
    H0_lep[5:, :5] = M_lep_34.T
    P_lep = np.block([[P5, np.zeros((5, 10))], [np.zeros((10, 5)), P10]]).astype(complex)
    U5_lep = np.linalg.matrix_power(P_lep @ expm(-1j * 1e-3 * H0_lep), 5)
    ev_w, vec_w = np.linalg.eig(U5_lep)
    # 4 O(lam^2) light charged-lepton modes sit purely on L_e (weight > 0.99 on indices 5:15):
    le_wt = np.sum(np.abs(vec_w[5:, :]) ** 2, axis=0)
    light_le_cols = [i for i in range(15) if le_wt[i] > 0.95 and abs(np.angle(ev_w[i])) > 1e-10]
    light_le_cols.sort(key=lambda i: abs(np.angle(ev_w[i])))
    log(f"  Batch 15 B3 walk light O(lam^2) charged-lepton modes on {3,4}: {len(light_le_cols)} modes, angles = {[round(float(abs(np.angle(ev_w[i]))), 9) for i in light_le_cols]}")

    for nm_tag, orb_mask in [("tri+to3", 0b0110), ("tri+to4", 0b1010)]:
        lset = set().union(*(orb for b, (_, orb) in enumerate(ORBITS_E7) if (orb_mask >> b) & 1))
        MD = dirac_mat_nu(lset)
        M10 = MD @ M_bare @ MD.T
        Ms = sp.Matrix(M10.tolist())
        tri_vecs = []
        full_vecs = []
        for val in (2, 4, -6):
            for eval_v, mult, vecs in Ms.eigenvects():
                if eval_v == val:
                    v = vecs[0]
                    vn = np.array([float(sp.N(x)) for x in v])
                    vn = vn / np.linalg.norm(vn)
                    full_vecs.append((int(val), vn))
                    vt = [v[k] for k in TRI_ROWS]
                    vtn = np.array([float(sp.N(x)) for x in vt])
                    vtn = vtn / np.linalg.norm(vtn)
                    tri_vecs.append((int(val), vt, vtn))
                    log(f"  [{nm_tag}] eig={int(val):+d}: exact tri coeffs={vt}, |normalized|^2={np.round(vtn**2, 6).tolist()}")
        # Orthonormalize the 3 triple projections via polar decomposition (nearest unitary)
        V_raw = np.column_stack([x[2] for x in tri_vecs])
        Up, _, Vtp = np.linalg.svd(V_raw)
        U_polar = Up @ Vtp
        log(f"  [{nm_tag}] |U_polar|^2 (cols ordered |m|=2, 4, 6; rows (01),(02),(12)):\n{np.round(U_polar**2, 6)}")
        # Overlap between full 10D neutrino eigenvectors (|m|=2,4,6) and the 4 O(lam^2) walk charged-lepton vectors:
        V_le_walk = vec_w[5:, light_le_cols]
        V_nu_10 = np.column_stack([x[1] for x in full_vecs])
        ov_walk = np.abs(V_le_walk.conj().T @ V_nu_10) ** 2
        log(f"  [{nm_tag}] Overlap^2 between Batch 15 B3 walk L_e modes (4 rows) and |m|=2,4,6 nu modes (3 cols):\n{np.round(ov_walk, 6)}")

    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump({"sets": all_15_res, "distinct_3_bare": distinct_3_sets, "pert_3_distinct": pert_3_distinct}, f, indent=2)
    log("\nWrote out.txt and results.json.")


if __name__ == "__main__":
    main()
