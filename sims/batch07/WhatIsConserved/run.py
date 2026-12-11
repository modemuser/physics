"""A5 WhatIsConserved: exact conservation laws and counterexamples for the full hinge rule."""
import json
import os
import sys
from fractions import Fraction as F
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
import lib_hinge as lh
from MassFromTheBracket.run import analyze_higgs_backgrounds

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
e8 = lh.e8
ip = lh.ip


def cartan_orthogonal_rank(roots):
    """Exact rank of `roots` in simple-root coords and dimension of conserved Cartan subspace."""
    r = lh.rank_exact(roots)
    return {"num_roots": len(roots), "rank": r, "conserved_cartan_dim": 8 - r}


def check_bracket_charge_conservation():
    """Verify exact weight additivity for all 8 Cartan charges under E8 bracket."""
    basis_8 = [
        ("Q", lh.Qv),
        ("Z", lh.Zv),
        ("T3", lh.T3v),
        ("Y", lh.Yv),
        ("BL", lh.BLv),
        ("col1", lh.N1),
        ("col3", lh.N3),
    ] + [(f"room_{i}", r) for i, r in enumerate(lh.ROOM_BASIS)]

    max_err = F(0)
    for name, W in basis_8:
        for a in lh.ROOTS:
            for b in lh.ROOTS:
                s = e8.add(a, b)
                if s in lh.ROOT_SET:
                    diff = abs(ip(s, W) - (ip(a, W) + ip(b, W)))
                    if diff > max_err:
                        max_err = diff
                elif s == (0,) * 8:
                    diff = abs(ip(a, W) + ip(b, W))
                    if diff > max_err:
                        max_err = diff
    return {"exact_max_charge_violation_in_bracket": str(max_err)}


def check_higgs_background_conservation():
    H0 = lh.HIGGS_NEUTRAL_ROOTS
    # Pairs of conjugate roots
    seen = set()
    pairs = []
    for r in H0:
        if r not in seen:
            nr = e8.neg(r)
            seen.add(r)
            seen.add(nr)
            pairs.append(r)

    configs = {
        "1_pair": pairs[:1],
        "3_pairs_triangle": pairs[:3],
        "all_6_pairs_12_roots": pairs,
    }
    subspace_stats = {k: cartan_orthogonal_rank(v) for k, v in configs.items()}

    # Check pairing of all 12 neutral Higgs roots with Q, col1, col3, BL, T3, Y
    named = [("Q", lh.Qv), ("col1", lh.N1), ("col3", lh.N3), ("BL", lh.BLv), ("T3", lh.T3v), ("Y", lh.Yv)]
    pairings = {}
    for nm, w in named:
        vals = sorted({str(ip(r, w)) for r in H0})
        pairings[nm] = vals

    # Verify rank([Q, N1, N3, BL]) == 4 and orthogonal to all H0
    cons_basis = [lh.Qv, lh.N1, lh.N3, lh.BLv]
    cons_rank = lh.rank_exact(cons_basis)
    orth_to_H0 = all(ip(r, w) == 0 for r in H0 for w in cons_basis)

    return {
        "subspace_stats": subspace_stats,
        "named_pairings_with_H0": pairings,
        "conserved_4_basis_rank": cons_rank,
        "conserved_4_orth_to_all_H0": orth_to_H0,
    }


def check_walk_step_commutators():
    """Verify exact commutators [W_h, O_charge] on the 1024-dim matter walk space
    (16 wires x 64 chi-pairs, where M_- carries the conjugate charge, i.e.,
    left walker on v in M_+ has charge q(v) and right walker on -v in M_- has charge -q(-v) = q(v),
    Wait! Let's be super careful about the sign!
    In the 1024-dim space of A3:
    - Top 512 = L-wires (8) x M_+ (64): walker on root v in M_+ has charge +q_w(v).
    - Bottom 512 = R-wires (8) x M_- (64): row i is -v_i in M_-.
    Remember CRY-827 / CRY-832: a right-handed walker on -v is the conjugate of a left walker on v,
    and in E8 root coordinates, the root -v HAS charge q_w(-v) = -q_w(v)!
    Wait: in X_h, M_64 maps v in M_+ to -pi(v) in M_- (via E_{-r} or E_{+r} where r = v + pi(v) has q_w(r) = 0 for conserved w!).
    If q_w(r) = 0, then q_w(-pi(v)) = q_w(v - r) = q_w(v)!
    Look how clean that is: on the ACTUAL E8 root labels {v in M_+} union {-v in M_-},
    the E8 Cartan operator H_w assigns q_w(v) to L-copy(v) AND q_w(-pi(v)) to R-copy(-pi(v)),
    Wait: in X_h, col is v in M_+, row is -u in M_-. What is the E8 root of row (-u)? It is -u!
    Wait: so the E8 charge operator on (M_+ on L, M_- on R) is:
    Q_top[v] = +q_w(v) (root v in M_+), and Q_bot[-u] = q_w(-u) = -q_w(u) (root -u in M_-)!
    Let's check: when v -> -pi(v), q_w(v) -> q_w(-pi(v)) = -q_w(pi(v))!
    They are equal iff q_w(v) + q_w(pi(v)) = 0 — which is EXACTLY CRY-827's theorem!
    """
    _, _, _, res6_cplx, _ = analyze_higgs_backgrounds()
    M64 = res6_cplx["M_64"]  # row i is -M_PLUS[i], col j is M_PLUS[j]
    T1 = lh.T1.astype(complex)
    Z512 = np.zeros((512, 512), dtype=complex)
    X_h = np.block([[Z512, np.kron(T1.T, M64.conj().T)], [np.kron(T1, M64), Z512]])
    exp_Xh = sl.expm(-1j * X_h)

    k = [0.35, 0.62, 0.91]
    VL = lh.lib1659.VL(k).astype(complex)
    VR = lh.lib1659.VR(k).astype(complex)
    I64 = np.eye(64, dtype=complex)
    U0 = np.block([[np.kron(VL, I64), Z512], [Z512, np.kron(VR, I64)]])
    W_h = exp_Xh @ U0

    I8 = np.eye(8, dtype=complex)
    charges_to_test = [
        ("Q", lh.Qv),
        ("col1", lh.N1),
        ("col3", lh.N3),
        ("BL", lh.BLv),
        ("T3", lh.T3v),
        ("Y", lh.Yv),
        ("room_0", lh.ROOM_BASIS[0]),
    ]
    comms = {}
    for nm, w in charges_to_test:
        q_plus = np.array([float(ip(v, w)) for v in lh.M_PLUS])
        q_minus = np.array([float(ip(e8.neg(v), w)) for v in lh.M_PLUS])
        Op = np.block([[np.kron(I8, np.diag(q_plus)), Z512], [Z512, np.kron(I8, np.diag(q_minus))]])
        comm_Wh = float(np.max(np.abs(W_h @ Op - Op @ W_h)))
        comm_U0 = float(np.max(np.abs(U0 @ Op - Op @ U0)))
        comm_Xh = float(np.max(np.abs(X_h @ Op - Op @ X_h)))
        comms[nm] = {"comm_U0": comm_U0, "comm_Xh": comm_Xh, "comm_Wh": comm_Wh}

    # Explicit counterexample for T3 and Y: electron e_L[1] on L wire 0
    idx_eL1 = lh.M_PLUS.index(lh.copy_member("e", 1))
    psi0 = np.zeros(1024, dtype=complex)
    psi0[0 * 64 + idx_eL1] = 1.0
    psi1 = W_h @ psi0
    qT3_vec = np.r_[np.kron(np.ones(8), [float(ip(v, lh.T3v)) for v in lh.M_PLUS]),
                    np.kron(np.ones(8), [float(ip(e8.neg(v), lh.T3v)) for v in lh.M_PLUS])]
    qQ_vec = np.r_[np.kron(np.ones(8), [float(ip(v, lh.Qv)) for v in lh.M_PLUS]),
                   np.kron(np.ones(8), [float(ip(e8.neg(v), lh.Qv)) for v in lh.M_PLUS])]
    T3_before = float(np.sum(np.abs(psi0)**2 * qT3_vec))
    T3_after = float(np.sum(np.abs(psi1)**2 * qT3_vec))
    Q_before = float(np.sum(np.abs(psi0)**2 * qQ_vec))
    Q_after = float(np.sum(np.abs(psi1)**2 * qQ_vec))

    return {
        "norm_Wh_err": float(abs(np.linalg.norm(psi1) - 1.0)),
        "commutators_1024": comms,
        "counterexample_eL1_state": {
            "Q_before": Q_before,
            "Q_after": Q_after,
            "T3_before": T3_before,
            "T3_after": T3_after,
            "delta_T3": T3_after - T3_before,
        },
    }


def main():
    res = {
        "bracket_conservation": check_bracket_charge_conservation(),
        "higgs_background": check_higgs_background_conservation(),
        "walk_commutators": check_walk_step_commutators(),
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
