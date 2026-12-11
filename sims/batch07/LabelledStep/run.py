"""A1 LabelledStep: state space psi(x, w, a), free step U_0, hand assignment, and photon options."""
import json
import os
import sys
from collections import Counter
import numpy as np

sys.path.insert(0, "<local-path>")
import lib_hinge as lh

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def check_1d_and_3d_unitarity():
    # 1D real space N = 32, full 16 * 248 * N check via tensor structure
    N = 32
    U16 = np.zeros((16 * N, 16 * N), dtype=complex)
    psi = np.zeros((16, N), dtype=complex)
    for w in range(16):
        for x in range(N):
            psi.fill(0.0)
            psi[w, x] = 1.0
            out = lh.lib60.tick16(psi, np.zeros(N))  # m(x) = 0 -> free step U_0
            U16[:, w * N + x] = out.reshape(-1)
    unit_err_1d = float(np.max(np.abs(U16.conj().T @ U16 - np.eye(16 * N))))

    # Verify U16 splits into exact 8x8 L block and 8x8 R block
    LR_off = float(np.max(np.abs(U16[:8 * N, 8 * N:]))) + float(np.max(np.abs(U16[8 * N:, :8 * N])))

    # Verify k-space 1D eigenvalues at random momenta
    ks = [0.23, 0.71, 1.45, 2.33]
    band_err_1d = 0.0
    for k in ks:
        VL = lh.lib1659.VL([k, 0, 0])
        VR = lh.lib1659.VR([k, 0, 0])
        for V in (VL, VR):
            ev = np.linalg.eigvals(V)
            w = lh.lib1659.oms([k, 0, 0])
            th = lh.lib1659.theta([k, 0, 0])
            expected = [0.0, np.pi, w, -w, th, -th, np.pi - th, -(np.pi - th)]
            band_err_1d = max(band_err_1d, lh.lib1659.cmpset(np.angle(ev), expected))

    # 3D momentum space on 12^3 grid (exact V_L, V_R unitarity and spectrum)
    rng = np.random.default_rng(7)
    qs = rng.uniform(-np.pi, np.pi, size=(12**3, 3))
    VL_b = lh.lib03.V_b(qs, lh.lib03.Lq)
    VR_b = lh.lib03.V_b(qs, lh.lib03.Rq)
    err_3d_L = float(np.max(np.abs(np.einsum("mij,mkj->mik", VL_b.conj(), VL_b) - np.eye(8))))
    err_3d_R = float(np.max(np.abs(np.einsum("mij,mkj->mik", VR_b.conj(), VR_b) - np.eye(8))))

    # Check conjugation relation T2 conj(V_L(-k)) T2^-1 = V_R(k) (CRY-832 / CRY-623)
    T2 = lh.T2
    conj_err = 0.0
    for q in qs[:50]:
        k = 2 * q
        VL_neg = lh.lib1659.VL(-k)
        VR_pos = lh.lib1659.VR(k)
        conj_err = max(conj_err, float(np.max(np.abs(T2 @ VL_neg.conj() @ T2.T - VR_pos))))

    # Check label-diagonal evolution U_0 = U_walk (x) I_248 on 248 labels in 1D (N=32)
    # Put unit packet at x0=16 on L wire (w=0..7 spin-1/2 state) with label e_L[1] and R wire with label -e^c[1]
    idx_eL1 = lh.ROOT_INDEX[lh.copy_member("e", 1)]
    idx_mec1 = lh.ROOT_INDEX[lh.copy_member("e^c", 1, neg=True)]
    state = np.zeros((N, 16, 248), dtype=complex)
    k0 = 0.6
    xs = np.arange(N)
    env = np.exp(-((xs - 16.0) ** 2) / (2 * 3.0 ** 2)) * np.exp(1j * k0 * xs)
    # spin-1/2 positive-energy eigenstate of V_L(k0)
    stL = lh.lib1659.spin12_states("L", [k0, 0, 0])["w-"][1]
    stR = lh.lib1659.spin12_states("R", [-k0, 0, 0])["w-"][1]
    for w in range(8):
        state[:, w, idx_eL1] = env * stL[w]
        state[:, 8 + w, idx_mec1] = env.conj() * stR[w]
    state /= np.linalg.norm(state)
    norm0 = float(np.linalg.norm(state))
    # Step 10 times with free U_0 (acts on (x, w) only, leaves label a untouched)
    cur = state.copy()
    for _ in range(10):
        # apply tick8 L to cur[:, :8, :] and tick8 R to cur[:, 8:, :] across all 248 labels
        # reshape (16, N * 248) -> apply per label
        nxt = np.zeros_like(cur)
        for a in (idx_eL1, idx_mec1):
            nxt[:, :8, a] = lh.lib60.tick8(cur[:, :8, a].T, "L").T
            nxt[:, 8:, a] = lh.lib60.tick8(cur[:, 8:, a].T, "R").T
        cur = nxt
    norm10 = float(np.linalg.norm(cur))
    other_weight = float(np.sum(np.abs(cur[:, :, [i for i in range(248) if i not in (idx_eL1, idx_mec1)]]) ** 2))
    L_on_mec1 = float(np.sum(np.abs(cur[:, :8, idx_mec1]) ** 2))
    R_on_eL1 = float(np.sum(np.abs(cur[:, 8:, idx_eL1]) ** 2))

    return {
        "unit_err_1d_N32": unit_err_1d,
        "LR_off_block_1d": LR_off,
        "band_err_1d": band_err_1d,
        "unit_err_3d_VL": err_3d_L,
        "unit_err_3d_VR": err_3d_R,
        "T2_conj_err_3d": conj_err,
        "packet_norm_err": abs(norm10 - norm0),
        "packet_other_label_leak": other_weight,
        "packet_hand_leak": L_on_mec1 + R_on_eL1,
    }


def classify_248_labels():
    counts = Counter()
    by_category = {
        "matter_M_plus": 0,
        "matter_M_minus": 0,
        "gauge_SO10_SU4": Counter(),
        "higgs_10_6": Counter(),
        "cartan_wires": 8,
    }
    for v in lh.ROOTS:
        cls = lh.classify_root(v)
        counts[cls.split("(")[0]] += 1
        if v in lh.M_PLUS_SET:
            by_category["matter_M_plus"] += 1
        elif v in lh.M_MINUS_SET:
            by_category["matter_M_minus"] += 1
        elif cls in ("gluon", "W_boson", "leptoquark_3_2", "room_carrier", "Higgs_10_6", "other_triplet_or_10_6"):
            # Separate 52 gauge roots of SO(10)xSU(4) vs 60 roots of (10,6)
            # In E8 under SO(10)xSU(4), trip v = (v[5],v[6],v[7]):
            # gauge roots have trip == (0,0,0) (40 of SO(10)) or trip in SU(4) roots (12 of SU(4))
            t = lh.trip(v)
            if t == (0, 0, 0) or cls == "room_carrier":
                by_category["gauge_SO10_SU4"][cls] += 1
            else:
                by_category["higgs_10_6"][cls] += 1

    # Verify closure under negation for non-matter subsets
    non_matter = [v for v in lh.ROOTS if v not in lh.M_PLUS_SET and v not in lh.M_MINUS_SET]
    neg_closed = all(lh.e8.neg(v) in set(non_matter) for v in non_matter)

    # Explicit electron-family root assignments
    efam = {}
    for cp in (1, 2, 3, 4):
        eL = lh.copy_member("e", cp)
        eC = lh.copy_member("e^c", cp)
        nuL = lh.copy_member("nu", cp)
        nuC = lh.copy_member("nu^c", cp)
        efam[f"copy_{cp}"] = {
            "e_L": {"root": eL, "hand": "L", "Q": str(lh.charges.electric(eL))},
            "e^c": {"root": eC, "hand": "L (L-pos)", "Q": str(lh.charges.electric(eC))},
            "-e_L": {"root": lh.e8.neg(eL), "hand": "R (R-pos)", "Q": str(lh.charges.electric(lh.e8.neg(eL)))},
            "-e^c": {"root": lh.e8.neg(eC), "hand": "R (e_R)", "Q": str(lh.charges.electric(lh.e8.neg(eC)))},
            "nu_L": {"root": nuL, "hand": "L", "Q": str(lh.charges.electric(nuL))},
            "-nu^c": {"root": lh.e8.neg(nuC), "hand": "R (nu_R)", "Q": str(lh.charges.electric(lh.e8.neg(nuC)))},
        }

    return {
        "total_labels": 248,
        "matter_M_plus": by_category["matter_M_plus"],
        "matter_M_minus": by_category["matter_M_minus"],
        "gauge_52": dict(by_category["gauge_SO10_SU4"]),
        "higgs_60": dict(by_category["higgs_10_6"]),
        "cartan_8": 8,
        "non_matter_negation_closed": neg_closed,
        "electron_family_roots": efam,
    }


def check_photon_options():
    # Option 1: single walker on V*(k) with Cartan wire H_Q; check spin-1 band S8=-1, Rev=+1
    qs = [[0.4, 0.0, 0.0], [0.3, 0.5, 0.7]]
    spin1_details = []
    for q in qs:
        k = 2 * np.array(q)
        V = lh.lib1659.VL(k)
        ev, vec = np.linalg.eig(V)
        th = lh.lib1659.theta(k)
        # Find the -e^{+- i theta} modes
        modes = []
        for i, val in enumerate(ev):
            ang = np.angle(val)
            # check distance to pi - th or -(pi - th)
            if abs(val + np.exp(1j * th)) < 1e-8 or abs(val + np.exp(-1j * th)) < 1e-8:
                v = vec[:, i]
                s8_exp = float(np.real(v.conj() @ lh.S8 @ v))
                rev_exp = float(np.real(v.conj() @ lh.Rev @ v))
                modes.append({"phase": float(ang), "S8_exp": s8_exp, "Rev_exp": rev_exp})
        spin1_details.append({"q": q, "theta": float(th), "modes_minus_exp_pm_itheta": modes})

    # Option 2: Check 3D intertwiner obstruction for L (x) conj(R) (CRY-631)
    # Test if there is any nonzero 8x8 A such that A V_L(k) = V_R(-k)^*^{-1} A (or V_L(k) -> conj(V_R(k)))
    # In fact V_R^*(k) = T2 V_L(-k) T2^T, so L (x) R^* ~ L(k1) (x) L(-k2).
    # For a mass intertwiner Y on L (x) R^*, we want Y (V_L(k) (x) V_R(k)^*) = (V_L(k) (x) V_R(k)^*)^{-1} Y.
    # On single factor, test dimension of {A in M_8(C) : A V_L(k) = V_R(k)^T A} vs {A : A V_L(k) = conj(V_R(k))^{-1} A}.
    ks_test = [[0.2, 0.3, 0.5], [0.7, -0.4, 0.9], [-0.5, 0.8, 0.1], [1.1, 0.2, -0.6], [0.3, -0.9, 1.2]]
    eqs_LR = []
    eqs_LRbar = []
    I8 = np.eye(8, dtype=complex)
    for k in ks_test:
        VLk = lh.lib1659.VL(k)
        VRk = lh.lib1659.VR(k)
        VR_negk = lh.lib1659.VR(-np.array(k))
        VR_inv = VRk.conj().T
        # Antiparticle of R at momentum k is conj(V_R(-k)); its inverse is V_R(-k)^T
        VRbar_inv = VR_negk.T
        # A VLk - VR_inv A = 0 -> (VLk^T (x) I - I (x) VR_inv) vec(A) = 0
        eqs_LR.append(np.kron(VLk.T, I8) - np.kron(I8, VR_inv))
        eqs_LRbar.append(np.kron(VLk.T, I8) - np.kron(I8, VRbar_inv))
    M_LR = np.vstack(eqs_LR)
    M_LRbar = np.vstack(eqs_LRbar)
    s_LR = np.linalg.svd(M_LR, compute_uv=False)
    U_b, s_LRbar, Vh_b = np.linalg.svd(M_LRbar, full_matrices=True)
    dim_LR = int(np.sum(s_LR < 1e-10))
    dim_LRbar = int(np.sum(s_LRbar < 1e-10))
    rank_LRbar_A = 0
    if dim_LRbar >= 1:
        A_cand = Vh_b[-1].reshape(8, 8)
        sv_A = np.linalg.svd(A_cand, compute_uv=False)
        rank_LRbar_A = int(np.sum(sv_A > 1e-8))

    return {
        "option1_spin1_modes": spin1_details,
        "option2_intertwiner_dim_LR": dim_LR,
        "option2_intertwiner_dim_L_Rbar": dim_LRbar,
        "option2_intertwiner_rank_L_Rbar": rank_LRbar_A,
        "option2_smallest_sv_L_Rbar": float(s_LRbar[-1]),
    }


def main():
    res = {
        "a_free_step": check_1d_and_3d_unitarity(),
        "b_label_split": classify_248_labels(),
        "c_photon_options": check_photon_options(),
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
