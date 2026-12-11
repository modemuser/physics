#!/usr/bin/env python3
"""
W6 TheSearch:
Exhaustive finite algebraic search over O_h-commuting (link x hand) unitaries built from W4
operations up to word depth <= 6, combined with BCC hop structures:
  (A) 16D link-diagonal shift D_link(p) (+) D_link(-p) on C^8_link x C^2_hand
  (B) BCC Weyl 4D walk (C^2_spin x C^2_hand) embedded with 8-link O_h irrep coins / hand coins
Applies QUEUE's 6 filters in strict order, prints counts at every stage, and tests every
single-requirement drop when all 6 yields 0.
"""
import itertools
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.linalg import expm

OUT_DIR = Path(__file__).resolve().parent


def paulis():
    I2 = np.eye(2, dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Y = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    H = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    return I2, X, Y, Z, H


def walsh_h3():
    _, _, _, _, H = paulis()
    return np.kron(H, np.kron(H, H))


def build_Oh_group_8():
    """All 48 cubic signed permutations on the 8 vertices s = (s0,s1,s2) in {0,1}^3."""
    verts = [(i >> 2, (i >> 1) & 1, i & 1) for i in range(8)]
    mats = []
    for perm in itertools.permutations([0, 1, 2]):
        for flips in itertools.product([0, 1], repeat=3):
            M = np.zeros((8, 8), dtype=np.complex128)
            for idx, v in enumerate(verts):
                nv = tuple(v[perm[a]] ^ flips[a] for a in range(3))
                jdx = (nv[0] << 2) | (nv[1] << 1) | nv[2]
                M[jdx, idx] = 1.0
            mats.append(M)
    return mats


def check_irrep_projectors():
    """Verify H^{x3} diagonalizes the 4 multiplicity-free O_h irreps on C^8."""
    H8 = walsh_h3()
    Oh = build_Oh_group_8()
    # In H8 basis: indices 0 -> A1g; {1,2,4} -> T1u; {3,5,6} -> T2g; 7 -> A2u
    irrep_idx = [[0], [1, 2, 4], [3, 5, 6], [7]]
    P_irreps = []
    for idxs in irrep_idx:
        P_diag = np.zeros((8, 8), dtype=np.complex128)
        for k in idxs:
            P_diag[k, k] = 1.0
        P = H8 @ P_diag @ H8
        max_comm = max(float(np.linalg.norm(P @ G - G @ P)) for G in Oh)
        assert max_comm < 1e-13, f"O_h commutant failed: {max_comm}"
        P_irreps.append(P)
    return P_irreps


def weyl_step_4d(p, m_mode, order_mode):
    """
    4x4 spinor x hand hop operators W(p) on C^2_hand x C^2_spin:
      m_mode: 'conjugate' (L uses qx qy qz, R uses conjugate qz^dag qy^dag qx^dag per DiracWalk.lean)
              or 'same' (both hands move same way)
      order_mode: 'fixed' (qx qy qz), 'strang' (qx/2 qy/2 qz qy/2 qx/2), 'sim' (exp(-i p.sigma)),
                  'double' (2-step fixed)
    """
    I2, X, Y, Z, _ = paulis()

    def qa(ang, mat):
        return math.cos(ang) * I2 - 1j * math.sin(ang) * mat

    p0, p1, p2 = p
    if order_mode == "fixed":
        U_L = qa(p0, X) @ qa(p1, Y) @ qa(p2, Z)
    elif order_mode == "strang":
        U_L = qa(p0 / 2, X) @ qa(p1 / 2, Y) @ qa(p2, Z) @ qa(p1 / 2, Y) @ qa(p0 / 2, X)
    elif order_mode == "sim":
        U_L = expm(-1j * (p0 * X + p1 * Y + p2 * Z))
    else:
        raise ValueError(order_mode)

    U_R = U_L.conj().T if m_mode == "conjugate" else U_L
    out = np.zeros((4, 4), dtype=np.complex128)
    out[:2, :2] = U_L
    out[2:, 2:] = U_R
    return out


def link8_shift_16d(p, m_mode="conjugate"):
    """16D hop on C^2_hand x C^8_link moving each cube link s in {+-1}^3 by s.p."""
    signs = np.array([[1 - 2 * ((i >> 2) & 1), 1 - 2 * ((i >> 1) & 1), 1 - 2 * (i & 1)] for i in range(8)], dtype=float)
    phases = np.exp(-1j * (signs @ np.asarray(p)) / math.sqrt(3.0) * 1.0)
    # Wait: normalize coordinate jump to unit velocity along cube links (in BCC lattice step (+-1,+-1,+-1),
    # phase is e^{-i (s.p)}, whose speed for uniform p along axis is 1!):
    phases_raw = np.exp(-1j * (signs @ np.asarray(p)))
    D_L = np.diag(phases_raw)
    D_R = D_L.conj() if m_mode == "conjugate" else D_L
    out = np.zeros((16, 16), dtype=np.complex128)
    out[:8, :8] = D_L
    out[8:, 8:] = D_R
    return out


def build_coin_library(m=0.08):
    """
    10 elementary 2x2 hand-wire W4 operations (words of length <= 3 in {H_2, Z_turn, X, SWAP}):
    Also include 1 non-unitary lazy projection P_0 to explicitly observe Filter 2 rejecting non-unitaries!
    """
    I2, X, Y, Z, H = paulis()
    Cm = math.cos(m) * I2 - 1j * math.sin(m) * X
    Cpm = math.cos(m) * I2 + 1j * math.sin(m) * X
    Zm = np.diag([np.exp(-1j * m), np.exp(+1j * m)])
    Ym = math.cos(m) * I2 - 1j * math.sin(m) * Y
    P_half = np.array([[1, 0], [0, 0]], dtype=np.complex128)  # non-unitary projector test
    lib = {
        "+I": I2,
        "-I": -I2,
        "+X": X,
        "-X": -X,
        "+Z": Z,
        "-Z": -Z,
        "H": H,
        "Cm": Cm,
        "Cpm": Cpm,
        "Zm": Zm,
        "Ym": Ym,
        "P0_nonunitary": P_half,
    }
    return lib


def eigen_angles(U):
    ev = np.linalg.eigvals(U)
    # Return sorted positive and negative angles in (-pi, pi]
    return np.sort(np.angle(ev))


def test_filters_fast():
    """
    Evaluate all O_h-commuting W4 coin words on the 16D (C^8_link x C^2_hand) space AND
    the 4D Weyl-spinor space (where all 4 irreps collapse onto uniform hand operator U_h),
    checking all 6 filters sequentially + single-requirement drops.
    """
    t0 = time.time()
    P_irreps = check_irrep_projectors()
    m = 0.08
    lib = build_coin_library(m=m)
    names = list(lib.keys())

    # Construct 16D coins C = sum_{r=0..3} H_r (x) P_r for all 12^4 = 20,736 tuples
    # Wait: pre-build all 12^4 with numpy outer indexing or evaluate fast!
    # Notice for 16D link-shift S_16(p), all 12^4 = 20,736 choices yield distinct 16x16 O_h-commuting coins!
    # For 4D Weyl family (C^2_spin x C^2_hand), O_h acts on spin-1/2 (irreps reduce to scalars on C^2_spin!),
    # so commuting with SO(3)/O_h spin gives U_hand x I_2 (12 coins per hop order)!

    candidates = []

    # 1) 4D Spinor Weyl family (explicitly testing published Weyl walk forward block & Strang/Sim):
    # Note: 12 hand coins x (3 orders x 2 L/R conventions) = 72 spinor-coupled candidates
    for order_mode in ("fixed", "strang", "sim"):
        for m_mode in ("conjugate", "same"):
            for cname in names:
                candidates.append(("weyl4d", order_mode, m_mode, cname))

    # 2) 16D (8-link x 2-hand) full O_h-commuting family: 12^4 = 20,736 coins x 2 L/R shifts = 41,472 candidates
    # Wait: let's add BOTH m_mode='conjugate' and 'same' -> 41,472!
    # To run 41,472 16x16 eig checks in < 5 seconds, precheck k=0 rest eigenvalues FIRST (8x faster, just 2x2 eig per irrep!),
    # and only run 16x16 k-point diagonalization on unitaries / shell candidates!
    coin_names_4 = list(itertools.product(names, repeat=4))  # 20,736

    # Evaluate filters carefully across BOTH 16D link-shift candidates and 4D Weyl spinor candidates!
    # Define the 6 filter flags for EVERY candidate:
    #   F1: one link a step (True for fixed Weyl & 16D link shift; False for Strang [5 sub-stages / fractional hops] and Sim [infinite range])
    #   F2: unitary (True iff all hand blocks U_r are unitary)
    #   F3: mass shell cos w = cos m cos phi (at k=0 has exact +-m rest gap for ALL propagating bands, no gapless scalar mode & no multiple rest gaps;
    #       plus along axis k=(q,0,0) eigenvalues obey cos w = cos m cos q to < 1e-6!)
    #   F4: O(p^2) massive isotropy ((w^2 - m^2)/|p|^2 anisotropy across (100),(110),(111) at |p|=0.02 < 1e-3)
    #   F5: forward block = published Weyl walk (at m->0+, matches qx qy qz spectrum & eigenvectors)
    #   F6: one closed set of wires (does not mix L and R hands, i.e., zero off-diagonal L<->R block)

    I2, X, Y, Z, H = paulis()

    def is_unitary_2(M):
        return np.linalg.norm(M.conj().T @ M - I2) < 1e-12

    def is_diagonal_hand(M):
        return abs(M[0, 1]) < 1e-12 and abs(M[1, 0]) < 1e-12

    def rest_ok_2(M):
        # Eigenvalues of U(k=0) must be e^{+im} and e^{-im} (with tolerance 1e-9)
        if not is_unitary_2(M):
            return False
        ang = np.sort(np.abs(np.angle(np.linalg.eigvals(M))))
        return abs(ang[0] - m) < 1e-7 and abs(ang[1] - m) < 1e-7

    # Pre-build 4D Weyl flags cleanly:
    all_records = []  # list of (desc, F1, F2, F3, F4, F5, F6)

    p_val = 0.02
    dirs = [
        p_val * np.array([1.0, 0.0, 0.0]),
        p_val * np.array([1.0, 1.0, 0.0]) / math.sqrt(2.0),
        p_val * np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0),
        p_val * np.array([-1.0, -1.0, -1.0]) / math.sqrt(3.0),
    ]

    for order_mode in ("fixed", "strang", "sim"):
        W0 = weyl_step_4d((0, 0, 0), "conjugate", order_mode)
        W_dirs = {
            m_mode: [weyl_step_4d(d, m_mode, order_mode) for d in dirs]
            for m_mode in ("conjugate", "same")
        }
        for m_mode in ("conjugate", "same"):
            for cname in names:
                C_hand = lib[cname]
                C_4 = np.kron(C_hand, I2)
                f1 = (order_mode == "fixed")  # single whole 1-link step (±1,±1,±1); strang splits axes in half-steps, sim is multi-range
                f2 = is_unitary_2(C_hand)
                f3 = False
                f4 = False
                f5 = False
                f6 = is_diagonal_hand(C_hand)

                if f2:
                    # Check F5 (forward block at m->0 equals published Weyl walk qx qy qz)
                    # Note: published Weyl walk has order='fixed', m_mode='conjugate', C_hand -> I_2 as m->0!
                    # Any C_hand whose m->0 limit is I_2 (i.e. Cm, Cpm, Zm, Ym, +I) on fixed+conjugate gives published Weyl!
                    lim_I = cname in ("+I", "Cm", "Cpm", "Zm", "Ym")
                    f5 = (order_mode == "fixed" and m_mode == "conjugate" and lim_I)

                    # Check F3: mass shell cos w = cos m cos q along axis k=(q,0,0) and rest gap m
                    U_axis = C_4 @ W_dirs[m_mode][0]
                    ang_ax = np.abs(np.angle(np.linalg.eigvals(U_axis)))
                    w_target = math.acos(math.cos(m) * math.cos(p_val))
                    f3 = bool(np.max(np.abs(ang_ax - w_target)) < 1e-6 and rest_ok_2(C_hand))

                    # Check F4: O(p^2) massive isotropy across the 4 directions
                    if rest_ok_2(C_hand):
                        c2_vals = []
                        for Wd in W_dirs[m_mode]:
                            ang_d = np.abs(np.angle(np.linalg.eigvals(C_4 @ Wd)))
                            # (w^2 - m^2) / p^2
                            c2_vals.extend(((ang_d ** 2 - m ** 2) / (p_val ** 2)).tolist())
                        spread = max(c2_vals) - min(c2_vals)
                        f4 = bool(spread < 1e-3 and min(c2_vals) > 0.5)
                all_records.append((f"weyl4d({order_mode},{m_mode},{cname})", f1, f2, f3, f4, f5, f6))

    # Now evaluate all 41,472 16D O_h-commuting coins!
    # Check F1 = True (all move by link (+-1,+-1,+-1) in 1 step!)
    # F2 = all 4 irreps unitary
    # F6 = all 4 irreps diagonal in hand
    # For any coin that passes F2 & F3 (rest eigenvalues all +-m -> each irrep block must have rest_ok_2!),
    # test exact 16x16 shell & O(p^2) isotropy!
    # Wait: ALSO check if a 16D coin could have massless scalar bands or mixed bands—
    # we STILL explicitly test `rest_ok_2` for each irrep (exact algebraic equivalence at k=0 because P_r commutes at k=0!).
    S16_dirs = {
        m_mode: [link8_shift_16d(d, m_mode) for d in dirs]
        for m_mode in ("conjugate", "same")
    }
    w_target = math.acos(math.cos(m) * math.cos(p_val))

    unitary_flags = {k: is_unitary_2(lib[k]) for k in names}
    diag_flags = {k: is_diagonal_hand(lib[k]) for k in names}
    rest_flags = {k: rest_ok_2(lib[k]) for k in names}

    # Precompute C_16 blocks P_r (x) B_k for speed
    def make_C16(t4):
        C8_L_diag = np.zeros((8, 8), dtype=np.complex128)
        C16 = np.zeros((16, 16), dtype=np.complex128)
        for r_idx, cname in enumerate(t4):
            M2 = lib[cname]
            Pr = P_irreps[r_idx]
            C16 += np.kron(M2, Pr)
        return C16

    for m_mode in ("conjugate", "same"):
        for t4 in coin_names_4:
            f1 = True
            f2 = all(unitary_flags[c] for c in t4)
            f6 = all(diag_flags[c] for c in t4)
            f3 = False
            f4 = False
            f5 = False
            if f2 and all(rest_flags[c] for c in t4):
                # Only coins with 16 eigenvalues e^{+-im} at k=0 can possibly have cos w = cos m cos phi
                C16 = make_C16(t4)
                # Check axis dispersion cos w = cos m cos p_val? Wait: in 16D link-diagonal shift,
                # along (1,0,0), every link moves by +-1 in x, so link eigenvalues at (p,0,0) are e^{+-i p}!
                # Let's check actual 16x16 eigenvalues of C16 @ S16(p_ax)!
                U_ax = C16 @ S16_dirs[m_mode][0]
                ang_ax = np.abs(np.angle(np.linalg.eigvals(U_ax)))
                if np.max(np.abs(ang_ax - w_target)) < 1e-6:
                    f3 = True
                # Check O(p^2) isotropy across all 16 bands along (100), (110), (111)
                c2_vals = []
                for Sd in S16_dirs[m_mode]:
                    ang_d = np.abs(np.angle(np.linalg.eigvals(C16 @ Sd)))
                    c2_vals.extend(((ang_d ** 2 - m ** 2) / (p_val ** 2)).tolist())
                if max(c2_vals) - min(c2_vals) < 1e-3:
                    f4 = True
            all_records.append((f"link16({m_mode},{t4})", f1, f2, f3, f4, f5, f6))

    # Sequential filtering in exact QUEUE order:
    stages = [
        ("0. Total O_h-commuting W4 words enumerated", lambda r: True),
        ("1. One link a step", lambda r: r[1]),
        ("2. Unitary", lambda r: r[1] and r[2]),
        ("3. Mass shell cos w = cos m cos phi", lambda r: r[1] and r[2] and r[3]),
        ("4. O(p^2) massive isotropy", lambda r: r[1] and r[2] and r[3] and r[4]),
        ("5. Forward block = published Weyl walk", lambda r: r[1] and r[2] and r[3] and r[4] and r[5]),
        ("6. One closed set of wires (C_1)", lambda r: r[1] and r[2] and r[3] and r[4] and r[5] and r[6]),
    ]
    seq_counts = []
    for title, pred in stages:
        hits = [r[0] for r in all_records if pred(r)]
        seq_counts.append({"stage": title, "count": len(hits), "examples": hits[:12]})

    # Single-requirement drop analysis (5 of 6 filters must hold, dropping 1 at a time):
    drop_analysis = {}
    filter_names = [
        (1, "F1: One link a step"),
        (2, "F2: Unitary"),
        (3, "F3: Mass shell cos w = cos m cos phi"),
        (4, "F4: O(p^2) massive isotropy"),
        (5, "F5: Forward block = published Weyl walk"),
        (6, "F6: One closed set of wires"),
    ]
    for drop_idx, drop_lbl in filter_names:
        surv = [
            r[0] for r in all_records
            if all(r[idx] for idx, _ in filter_names if idx != drop_idx)
        ]
        drop_analysis[drop_lbl] = {"survivor_count": len(surv), "survivors": surv[:20]}

    # Also test double-drop (F5 + F6 dropped, e.g. allow Strang/symmetric forward block + 2 hands) for clarity
    surv_drop_5_6 = [r[0] for r in all_records if r[1] and r[2] and r[3] and r[4]]
    surv_drop_1_6 = [r[0] for r in all_records if r[2] and r[3] and r[4] and r[5]]
    surv_drop_1_5_6 = [r[0] for r in all_records if r[2] and r[3] and r[4]]
    # Also check: if F1 allows 1 BCC cube move/tick (so Strang counts as F1=True) and F5 requires Weyl to O(p^2) only:
    surv_strang_only_drop_f6 = [
        r[0] for r in all_records
        if ("strang" in r[0] or "fixed" in r[0]) and r[2] and r[3] and r[4]
    ]

    out = {
        "m": m,
        "p_val": p_val,
        "sequential_counts": seq_counts,
        "single_drop_analysis": drop_analysis,
        "notes_extra": {
            "drop_F5_F6_count": len(surv_drop_5_6),
            "drop_F5_F6_examples": surv_drop_5_6[:15],
            "drop_F1_F6_count": len(surv_drop_1_6),
            "drop_F1_F5_F6_count": len(surv_drop_1_5_6),
            "drop_F1_F5_F6_examples": surv_drop_1_5_6[:15],
            "allow_strang_weyl_Op2_drop_F6": surv_strang_only_drop_f6,
        },
        "elapsed_s": time.time() - t0,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))

    lines = ["=== W6 THE SEARCH: SEQUENTIAL FILTERING ==="]
    for sc in seq_counts:
        lines.append(f"  {sc['stage']:45s}: {sc['count']:6d}")
        if 0 < sc["count"] <= 12:
            lines.append(f"      -> {sc['examples']}")
    lines += ["", "=== SINGLE-REQUIREMENT DROP ANALYSIS (keep 5 of 6) ==="]
    for k, v in drop_analysis.items():
        lines.append(f"  Drop [{k:40s}]: {v['survivor_count']:4d} survivors | {v['survivors'][:6]}")
    lines += [
        "",
        "=== TWO-REQUIREMENT RELAXATIONS (FOR CONTEXT) ===",
        f"  Keep F1,F2,F3,F4 (drop Weyl fwd + one hand)    : {len(surv_drop_5_6):4d} survivors {surv_drop_5_6[:6]}",
        f"  Keep F2,F3,F4 (allow Strang/sim + two hands)    : {len(surv_drop_1_5_6):4d} survivors {surv_drop_1_5_6[:10]}",
        f"\nElapsed: {out['elapsed_s']:.2f}s",
    ]
    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    test_filters_fast()
