"""A3 MassFromTheBracket: Higgs background acting via E8 bracket, walk mass shell, and lepton ratios."""
import json
import os
import sys
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
import lib_hinge as lh

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
e8 = lh.e8
ip = lh.ip
N = lh.bracket_N


def build_ad_h_exact(coeffs_pos):
    """Build 248x248 matrix ad(h) for h = sum_{r in H0_pos} (c_r E_r + conj(c_r) E_{-r})
    in the basis (M_+[64], M_-[64], non_matter_roots[112], cartan_orth[8]).
    Also return the 64x64 block M: M_+ -> M_- (actually row in M_-, col in M_+).
    Wait: for Hermitian h, is ad(h) Hermitian or skew-Hermitian?
    Let's check directly: in compact real form, [E_r, E_{-r}] = +H_r and <[X,Y], Z> = -<Y, [X,Z]>,
    and on root vectors (E_a)^dagger = E_{-a}, so <E_a, E_b> = delta_{a,-b} is NOT the Hilbert inner product!
    The Hilbert inner product is (E_a, E_b) = delta_{a,b} = <E_a^dagger, E_b>.
    With respect to (., .), ad(E_r)^dagger = ad(E_{-r})? Let's verify in the matrix itself!
    """
    M_248 = lh.adjoint_matrix_248_orth(coeffs_pos)
    # Reorder rows/cols into M_+ (64), M_- (64), non_matter (112), cartan (8)
    mplus_idx = [lh.ROOT_INDEX[v] for v in lh.M_PLUS]
    mminus_idx = [lh.ROOT_INDEX[e8.neg(v)] for v in lh.M_PLUS]  # paired by pi? No, by -v first, then pi!
    nonm_idx = [i for i in range(240) if i not in set(mplus_idx) and i not in set(mminus_idx)]
    order = mplus_idx + mminus_idx + nonm_idx + list(range(240, 248))
    P = M_248[np.ix_(order, order)]
    return P, order, mplus_idx, mminus_idx, nonm_idx


def analyze_higgs_backgrounds():
    # Group 12 neutral Higgs roots into 6 conjugate pairs (one per pair of copies? Let's check!)
    H0 = lh.HIGGS_NEUTRAL_ROOTS
    H0_pairs = []
    seen = set()
    for r in H0:
        if r in seen:
            continue
        nr = e8.neg(r)
        seen.add(r)
        seen.add(nr)
        # Find which copy pairs (i, j) in M_+ have e1 + e2 == r or -r
        links = []
        for e1 in lh.M_PLUS:
            for e2 in lh.M_PLUS:
                if e8.add(e1, e2) == r:
                    links.append((lh.NAME_MAP[e1], lh.NAME_MAP[e2], "+r"))
                elif e8.add(e1, e2) == nr:
                    links.append((lh.NAME_MAP[e1], lh.NAME_MAP[e2], "-r"))
        # Unique unordered copy pairs joined
        copy_pairs = sorted({tuple(sorted((a[1], b[1]))) for a, b, _ in links})
        H0_pairs.append({"pos": r, "neg": nr, "copy_pairs": copy_pairs, "n_links": len(links)})

    # Build ordered M_+ by (member_slot_in_copy1, copy 1..4)
    # 16 members in copy 1: u(3), d(3), u^c(3), d^c(3), e, e^c, nu, nu^c
    # Actually let's order M_+ by 8 Dirac pairs: (u_c, u^c_c) x3, (d_c, d^c_c) x3, (e, e^c), (nu, nu^c)
    # Wait: let's keep the 8 member types (u0,u1,u2, d0,d1,d2, e, nu) and for each member v in copy 1,
    # its pi-partner is sixteen.mass_pair(v)!
    base_members = []
    for v in lh.COPIES[1]:
        nm = lh.NAME_MAP[v][0]
        if nm in ("u", "d", "e", "nu"):
            base_members.append((nm, (ip(v, lh.N1), ip(v, lh.N3)), v, lh.sixteen.mass_pair(v)))
    # Order base_members deterministically: u(3), d(3), e, nu
    base_members.sort(key=lambda x: ({"u": 0, "d": 1, "e": 2, "nu": 3}[x[0]], x[1]))
    assert len(base_members) == 8

    def get_copy_blocks(coeffs):
        P, order, _, _, nonm_idx = build_ad_h_exact(coeffs)
        # Check M_+ -> M_+ and M_- -> M_- vanish
        mp_mp = float(np.max(np.abs(P[:64, :64])))
        mm_mm = float(np.max(np.abs(P[64:128, 64:128])))
        mp_nonm = float(np.max(np.abs(P[:128, 128:])))
        # Extract M: M_+ -> M_- where M_- is ordered as -v for v in M_+
        M_64 = P[64:128, :64]  # row i is -M_PLUS[i], col j is M_PLUS[j]
        M_upper = P[:64, 64:128]
        # Check Hermitian vs skew-Hermitian
        herm_err = float(np.max(np.abs(M_upper - M_64.conj().T)))
        skewh_err = float(np.max(np.abs(M_upper + M_64.conj().T)))

        # Extract the 8 copy blocks (4x4 each) where row is copy_i of -pi(v), col is copy_j of v
        # Wait: if v in copy j, its mass partner in copy i is pi(v)[i], so in M_- it sits at -pi(v)[i]!
        mplus_pos = {v: idx for idx, v in enumerate(lh.M_PLUS)}
        blocks = {}
        reconstructed = np.zeros_like(M_64)
        for nm, col, v1, piv1 in base_members:
            key = f"{nm}_{col}"
            B = np.zeros((4, 4), dtype=complex)
            B_conj = np.zeros((4, 4), dtype=complex)
            for ci in range(1, 5):
                for cj in range(1, 5):
                    vi = lh.shift_copy(v1, ci)
                    vj = lh.shift_copy(v1, cj)
                    pivi = lh.shift_copy(piv1, ci)
                    pivj = lh.shift_copy(piv1, cj)
                    # -pivi in M_- (index in M_PLUS is pivi) paired with vj in M_+
                    B[ci - 1, cj - 1] = M_64[mplus_pos[pivi], mplus_pos[vj]]
                    # -vi in M_- paired with pivj in M_+
                    B_conj[ci - 1, cj - 1] = M_64[mplus_pos[vi], mplus_pos[pivj]]
                    reconstructed[mplus_pos[pivi], mplus_pos[vj]] = B[ci - 1, cj - 1]
                    reconstructed[mplus_pos[vi], mplus_pos[pivj]] = B_conj[ci - 1, cj - 1]
            D_copy = np.diag([1.0, 1.0, 1.0, -1.0])
            DB = D_copy @ B
            blocks[key] = {
                "B_L_to_R": B,
                "B_conj": B_conj,
                "sv": np.linalg.svd(B, compute_uv=False),
                "skew_sym_err": float(np.max(np.abs(B + B.T))),
                "gauged_skew_sym_err": float(np.max(np.abs(DB + DB.T))),
                "sym_err": float(np.max(np.abs(B - B.T))),
            }
        block_decomp_err = float(np.max(np.abs(M_64 - reconstructed)))

        # Non-matter 120x120 block
        N_120 = P[128:, 128:]
        # Photon wire is index 112 + 0 = 240 in original, which is index 112 + 0 in N_120
        photon_col_norm = float(np.linalg.norm(N_120[:, 112 + 0]))
        photon_row_norm = float(np.linalg.norm(N_120[112 + 0, :]))
        # Z wire is index 112 + 1
        Z_col_norm = float(np.linalg.norm(N_120[:, 112 + 1]))
        # Colour wires 112+2, 112+3 and gluon roots
        gluon_local = [idx for idx, orig_i in enumerate(nonm_idx) if lh.classify_root(lh.ROOTS[orig_i]) == "gluon"]
        gluon_norm = float(np.max([np.linalg.norm(N_120[:, idx]) for idx in gluon_local + [114, 115]]))
        W_local = [idx for idx, orig_i in enumerate(nonm_idx) if lh.classify_root(lh.ROOTS[orig_i]) == "W_boson"]
        W_norm = float(np.max([np.linalg.norm(N_120[:, idx]) for idx in W_local]))
        ev_120 = np.sort(np.abs(np.linalg.eigvals(N_120)))

        return {
            "mp_mp_zero": mp_mp,
            "mm_mm_zero": mm_mm,
            "mp_nonm_zero": mp_nonm,
            "M_upper_eq_M64_dag_err": herm_err,
            "M_upper_eq_minus_M64_dag_err": skewh_err,
            "block_decomp_err": block_decomp_err,
            "blocks": blocks,
            "M_64": M_64,
            "P_248": P,
            "nonmatter": {
                "photon_norm": photon_col_norm + photon_row_norm,
                "gluon_max_norm": gluon_norm,
                "Z_norm": Z_col_norm,
                "W_max_norm": W_norm,
                "zero_eigenvalues_count": int(np.sum(ev_120 < 1e-10)),
                "nonzero_sv_unique": sorted({round(float(x), 8) for x in np.linalg.svd(N_120, compute_uv=False) if x > 1e-10}),
            },
        }

    # Case 1: Single Higgs root pair (e.g. pair 0: joins {1,2} and {3,4}!)
    r0 = H0_pairs[0]["pos"]
    nr0 = H0_pairs[0]["neg"]
    c1 = {r0: 0.25, nr0: 0.25}
    res1 = get_copy_blocks(c1)

    # Case 2: Three Higgs pairs (the down/lepton triangle {1,4}, {2,4}, {3,4}!)
    # Find the 3 pairs that join {1,4}, {2,4}, {3,4} (each also joins {2,3}, {1,3}, {1,2})
    # Check which pairs join u vs d/e: in CRY-841, a pair {a,b} is joined directly by one root and {c,d} by the same or conjugate!
    c3 = {}
    for p in H0_pairs[:3]:
        c3[p["pos"]] = 0.2
        c3[p["neg"]] = 0.2
    res3 = get_copy_blocks(c3)

    # Case 3: All 6 neutral Higgs pairs with unequal real/complex weights
    rng = np.random.default_rng(42)
    c6_real = {}
    c6_cplx = {}
    for p in H0_pairs:
        w = float(rng.uniform(0.1, 0.5))
        c6_real[p["pos"]] = w
        c6_real[p["neg"]] = w
        wc = complex(rng.uniform(0.1, 0.5), rng.uniform(-0.4, 0.4))
        c6_cplx[p["pos"]] = wc
        c6_cplx[p["neg"]] = np.conj(wc)
    res6_real = get_copy_blocks(c6_real)
    res6_cplx = get_copy_blocks(c6_cplx)

    # Print and verify CRY-841 (which root joins u/nu vs d/e across copies)
    # Check for single root r0: which copies of e vs nu have nonzero entry in B_L_to_R?
    r0_e_nz = np.argwhere(np.abs(res1["blocks"]["e_(0, 0)"]["B_L_to_R"]) > 1e-10).tolist()
    r0_nu_nz = np.argwhere(np.abs(res1["blocks"]["nu_(0, 0)"]["B_L_to_R"]) > 1e-10).tolist()

    return {
        "h0_pairs_summary": [
            {"pos": p["pos"], "copy_pairs": p["copy_pairs"], "n_links": p["n_links"]}
            for p in H0_pairs
        ],
        "single_pair": {
            "mp_mp_zero": res1["mp_mp_zero"],
            "M_upper_eq_M64_dag_err": res1["M_upper_eq_M64_dag_err"],
            "block_decomp_err": res1["block_decomp_err"],
            "e_sv": [float(x) for x in res1["blocks"]["e_(0, 0)"]["sv"]],
            "nu_sv": [float(x) for x in res1["blocks"]["nu_(0, 0)"]["sv"]],
            "u_sv": [float(x) for x in res1["blocks"]["u_(1, 0)"]["sv"]],
            "d_sv": [float(x) for x in res1["blocks"]["d_(1, 0)"]["sv"]],
            "e_gauged_skew_err": res1["blocks"]["e_(0, 0)"]["gauged_skew_sym_err"],
            "e_nonzero_ij": r0_e_nz,
            "nu_nonzero_ij": r0_nu_nz,
            "nonmatter": res1["nonmatter"],
        },
        "three_pairs": {
            "e_sv": [float(x) for x in res3["blocks"]["e_(0, 0)"]["sv"]],
            "nu_sv": [float(x) for x in res3["blocks"]["nu_(0, 0)"]["sv"]],
            "e_gauged_skew_err": res3["blocks"]["e_(0, 0)"]["gauged_skew_sym_err"],
            "nonmatter": res3["nonmatter"],
        },
        "all6_real_generic": {
            "e_sv": [float(x) for x in res6_real["blocks"]["e_(0, 0)"]["sv"]],
            "nu_sv": [float(x) for x in res6_real["blocks"]["nu_(0, 0)"]["sv"]],
            "u_sv": [float(x) for x in res6_real["blocks"]["u_(1, 0)"]["sv"]],
            "d_sv": [float(x) for x in res6_real["blocks"]["d_(1, 0)"]["sv"]],
            "e_gauged_skew_err": res6_real["blocks"]["e_(0, 0)"]["gauged_skew_sym_err"],
            "nonmatter": res6_real["nonmatter"],
        },
        "all6_complex_generic": {
            "e_sv": [float(x) for x in res6_cplx["blocks"]["e_(0, 0)"]["sv"]],
            "e_gauged_skew_err": res6_cplx["blocks"]["e_(0, 0)"]["gauged_skew_sym_err"],
        },
    }, res1, res6_real, res6_cplx, H0_pairs


def check_walk_mass_shell(res6_cplx):
    """Part (b): Plug M_64 into W_h = exp(-i X_h) U_0 on the 1024-dim matter space
    (16 wires x 64 chi-pairs) and verify unitarity, X_h U_0 = U_0^{-1} X_h, and
    cos(omega) = cos(sigma_r) * cos(phi_j(k)) in 1D and 3D."""
    M64 = res6_cplx["M_64"]  # 64 x 64
    T1 = lh.T1.astype(complex)
    # Build 1024 x 1024 X_h = [[0, T1^T (x) M^dag], [T1 (x) M, 0]]
    Z512 = np.zeros((512, 512), dtype=complex)
    X_upper = np.kron(T1.T, M64.conj().T)
    X_lower = np.kron(T1, M64)
    X_h = np.block([[Z512, X_upper], [X_lower, Z512]])
    herm_err = float(np.max(np.abs(X_h - X_h.conj().T)))

    exp_Xh = sl.expm(-1j * X_h)
    I64 = np.eye(64, dtype=complex)

    # Check in 1D (k = [0.73, 0, 0]) and 3D (k = [0.35, 0.62, 0.91])
    svs_64 = np.linalg.svd(M64, compute_uv=False)
    checks = {}
    for label, k in [("1D", [0.73, 0.0, 0.0]), ("3D", [0.35, 0.62, 0.91])]:
        VL = lh.lib1659.VL(k).astype(complex)
        VR = lh.lib1659.VR(k).astype(complex)
        U0 = np.block([[np.kron(VL, I64), Z512], [Z512, np.kron(VR, I64)]])
        W_h = exp_Xh @ U0
        unit_err = float(np.max(np.abs(W_h.conj().T @ W_h - np.eye(1024))))
        # Check X_h U0 == U0^{-1} X_h
        intertwine_err = float(np.max(np.abs(X_h @ U0 - U0.conj().T @ X_h)))

        # Check all 1024 eigenphases against cos(omega) = cos(sigma_r) * cos(phi_j(k))
        evals = np.linalg.eigvals(W_h)
        cos_omegas = np.sort(np.real(evals))
        # Expected cos(phi_j): {+1, -1, cos(oms), cos(theta), -cos(theta)} with mults {1, 1, 2, 2, 2}
        # Wait: V_L has 8 eigenvalues: 1, -1, e^{+-i oms}, e^{+-i th}, -e^{+-i th}
        # So cos(phi_j) for the 8 bands are: 1, -1, cos(oms), cos(oms), cos(th), cos(th), -cos(th), -cos(th)
        w_ph = lh.lib1659.oms(k)
        th_ph = lh.lib1659.theta(k)
        cphi = np.array([1.0, -1.0, np.cos(w_ph), np.cos(w_ph), np.cos(th_ph), np.cos(th_ph), -np.cos(th_ph), -np.cos(th_ph)])
        expected_cos = []
        for sig in svs_64:
            for cp in cphi:
                expected_cos.append(np.cos(sig) * cp)
                expected_cos.append(np.cos(sig) * cp)  # L and R -> 2 copies
        expected_cos = np.sort(np.array(expected_cos))
        shell_err = float(np.max(np.abs(cos_omegas - expected_cos)))
        checks[label] = {
            "unitarity_err": unit_err,
            "intertwine_err": intertwine_err,
            "cos_shell_max_err_1024": shell_err,
        }

    # Check full 248-label non-matter wire (photon H_Q sits at sigma=0 -> massless cos(omega) = cos(phi))
    return {
        "X_h_hermitian_err": herm_err,
        "distinct_sv_64": sorted({round(float(x), 8) for x in svs_64}),
        "checks": checks,
    }


def check_lepton_ratios(H0_pairs):
    """Part (c): Test whether ANY background h on the 6 neutral Higgs pairs can produce
    three distinct nonzero charged-lepton masses (e.g. spine/lepton-masses.md delta=2/9)."""
    # Target from spine/lepton-masses.md at delta = 2/9:
    delta = 2.0 / 9.0
    sig_target = sorted([1.0 + np.sqrt(2.0) * np.cos(delta + 2 * np.pi * n / 3.0) for n in range(3)])
    m_ratios_target = [s**2 / sig_target[0]**2 for s in sig_target]  # 1, 206.77, 3477.47

    # Exact algebraic test: extract the 6 basis matrices B_k (k=0..5) for the electron 4x4 block!
    e1 = lh.copy_member("e", 1)
    ec1 = lh.copy_member("e^c", 1)
    e_copies = [lh.shift_copy(e1, i) for i in range(1, 5)]
    ec_copies = [lh.shift_copy(ec1, i) for i in range(1, 5)]

    basis_B = []
    for p in H0_pairs:
        r, nr = p["pos"], p["neg"]
        P_248 = lh.adjoint_matrix_248_orth({r: 1.0})  # just E_r
        P_neg = lh.adjoint_matrix_248_orth({nr: 1.0})  # just E_{-r}
        for label, Mat in [("+", P_248), ("-", P_neg)]:
            B = np.zeros((4, 4), dtype=complex)
            for ci in range(4):
                row_idx = lh.ROOT_INDEX[e8.neg(ec_copies[ci])]
                for cj in range(4):
                    col_idx = lh.ROOT_INDEX[e_copies[cj]]
                    B[ci, cj] = Mat[row_idx, col_idx]
            if np.max(np.abs(B)) > 0:
                basis_B.append((p["pos"], label, B))

    # Every B in basis_B is real antisymmetric! Verify:
    D_copy = np.diag([1.0, 1.0, 1.0, -1.0])
    all_skew = all(float(np.max(np.abs((D_copy @ B) + (D_copy @ B).T))) < 1e-14 for _, _, B in basis_B)
    # Check if ANY complex linear combination B = sum z_k B_k can avoid B^T = -B:
    # Since each basis matrix B_k satisfies B_k^T = -B_k, ANY linear combination over C ALSO satisfies B^T = -B!
    # Wait: for a 4x4 complex skew-symmetric matrix B = -B^T, what are the eigenvalues of B^dag B?
    # By Youla's theorem (or direct characteristic polynomial of B^dag B):
    # Wait: does a COMPLEX 4x4 skew-symmetric matrix have degenerate singular values?!
    # YES! For any skew-symmetric B (real OR complex!), det(lambda I - B^dag B) is ALWAYS a PERFECT SQUARE!
    # Proof: B^T = -B => B^* = -B^dag, and (B^dag B)^T = B^T B^* = (-B)(-B^dag) = B B^dag, wait:
    # Let's check directly with 1000 random complex combinations!
    rng = np.random.default_rng(123)
    max_pair_split = 0.0
    for _ in range(1000):
        z = rng.normal(size=len(basis_B)) + 1j * rng.normal(size=len(basis_B))
        B = sum(zk * Bk for zk, (_, _, Bk) in zip(z, basis_B))
        sv = np.sort(np.linalg.svd(B, compute_uv=False))
        # sv should be (s1, s1, s2, s2)
        max_pair_split = max(max_pair_split, float(abs(sv[0] - sv[1]) + abs(sv[2] - sv[3])))

    # Also test 3x3 restriction (copies 1, 2, 3 only, decoupling copy 4):
    max_3x3_min_sv = 0.0
    max_3x3_pair_split = 0.0
    for _ in range(1000):
        z = rng.normal(size=len(basis_B)) + 1j * rng.normal(size=len(basis_B))
        B = sum(zk * Bk for zk, (_, _, Bk) in zip(z, basis_B))[:3, :3]
        sv = np.sort(np.linalg.svd(B, compute_uv=False))
        max_3x3_min_sv = max(max_3x3_min_sv, float(sv[0]))
        max_3x3_pair_split = max(max_3x3_pair_split, float(abs(sv[1] - sv[2])))

    return {
        "delta_2_9_target_sigmas": sig_target,
        "delta_2_9_target_mass_ratios": m_ratios_target,
        "num_active_electron_basis_matrices": len(basis_B),
        "all_basis_matrices_skew_symmetric": all_skew,
        "max_pair_split_over_1000_complex_h": max_pair_split,
        "restriction_3x3_max_smallest_sv": max_3x3_min_sv,
        "restriction_3x3_max_nonzero_pair_split": max_3x3_pair_split,
    }


def main():
    summary, res1, res6_real, res6_cplx, H0_pairs = analyze_higgs_backgrounds()
    walk_res = check_walk_mass_shell(res6_cplx)
    lepton_res = check_lepton_ratios(H0_pairs)
    out = {
        "a_higgs_bracket": summary,
        "b_walk_mass_shell": walk_res,
        "c_lepton_mass_ratios": lepton_res,
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
