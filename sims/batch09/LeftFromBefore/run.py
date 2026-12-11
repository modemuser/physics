"""B1 LeftFromBefore: (1) 3D finite-b Coulomb deflection in F2 with static eta=-1 Green potential;
(2) Exact E8 YM quartic Higgs potential & discrete Z_3/Z_5 minima vs 2/9 in Readings A and B."""
import json
import os
import sys
from fractions import Fraction as F
import numpy as np
import scipy.linalg as sl
import scipy.optimize as opt

sys.path.insert(0, "<local-path>")
import lib_batch9 as ln9

HERE = os.path.dirname(os.path.abspath(__file__))
lh = ln9.lh


# ------------------------------------------------------------------
# Part 1: 3D finite-b deflection in exact F2 walk with static eta=-1 Green potential
# (Reuses 3D walk operator from sims/run1803/lib03.py / Batch 7 D2)
# ------------------------------------------------------------------
def run_3d_finite_b():
    sys.path.insert(0, "<local-path>")
    import lib1659 as l60

    N = 16
    m_e = 0.25
    T = 10
    mu = 0.20
    g_val = 0.35

    # Build 3D free 1-particle walk U1(k) on (16, N, N, N)
    # Using fixed total P = 0 on relative coord r = x1 - x2 (exact 3D F2 reduction, dim = 256 * N^3 ~ 1.05M complex)
    ks = 2.0 * np.pi * np.fft.fftfreq(N, 1.0)
    KX, KY, KZ = np.meshgrid(ks, ks, ks, indexing="ij")
    # Build U1(k) for all k: shape (N, N, N, 16, 16)
    Mm = 0.5 * np.array([[1, -1, -1, -1], [-1, -1, -1, 1], [-1, 1, -1, -1], [-1, -1, 1, -1]], dtype=float)
    T2 = np.kron(np.eye(2), Mm)
    T1 = -l60.S8 @ T2
    Z8 = np.zeros((8, 8), dtype=complex)
    X16 = np.block([[Z8, T1.T], [T1, Z8]])
    M_mass = sl.expm(-1j * m_e * X16)

    # Free U1_fwd(k) and U1_bwd(k) = U1(-k):
    # Note U_free(k) = M_mass @ U0(k). On relative coord r = x1 - x2, step for P=0 is U1(+k) (x) U1(-k)!
    U1_p = np.zeros((N, N, N, 16, 16), dtype=complex)
    U1_m = np.zeros((N, N, N, 16, 16), dtype=complex)
    for ix in range(N):
        for iy in range(N):
            for iz in range(N):
                kv = np.array([ks[ix], ks[iy], ks[iz]])
                U1_p[ix, iy, iz] = M_mass @ l60.U0(kv)
                U1_m[ix, iy, iz] = M_mass @ l60.U0(-kv)

    # Build 3D static Yukawa-Coulomb lattice Green function G_3(r; mu) = IFFT( 1 / (mu^2 + sum 4 sin^2(k_a/2)) )
    denom = mu ** 2 + 4.0 * (np.sin(KX / 2.0) ** 2 + np.sin(KY / 2.0) ** 2 + np.sin(KZ / 2.0) ** 2)
    G3_r = np.fft.ifftn(1.0 / denom).real  # strictly positive!

    # Prepare packet centered at k0 = (0.55, 0.0, 0.0) shifted to r0 = (-5, b, 0) (relative velocity ~ +0.86)
    # Build 1-particle positive-energy spinor u(k0) on the w-band at k0 = (0.55, 0, 0):
    k0 = np.array([0.55, 0.0, 0.0])
    U_k0 = M_mass @ l60.U0(k0)
    ev, ec = np.linalg.eig(U_k0)
    # Pick positive-energy mode with largest vx = -d(angle)/dkx > 0 (angle < 0, real dE/dkx > 0):
    ang = np.angle(ev)
    eps_k = 1e-4
    # Match eigenvector overlap to get +x velocity mode:
    best_idx = None
    best_vx = -1.0
    for idx in range(16):
        if -1.2 < ang[idx] < -0.1:
            u = ec[:, idx]
            Up = M_mass @ l60.U0(k0 + np.array([eps_k, 0, 0]))
            Um = M_mass @ l60.U0(k0 - np.array([eps_k, 0, 0]))
            vx = np.vdot(u, 1j * (Up - Um) / (2 * eps_k) @ (U_k0.conj().T @ u)).real
            if vx > best_vx:
                best_vx = vx
                best_idx = idx
    u1_vec = ec[:, best_idx]
    # Second particle moving opposite (-k0):
    U_mk0 = M_mass @ l60.U0(-k0)
    ev2, ec2 = np.linalg.eig(U_mk0)
    # Check velocity of ec2[:, m] along -x:
    best_idx2 = None
    best_mvx = -1.0
    for idx in range(16):
        if -1.2 < np.angle(ev2[idx]) < -0.1:
            u = ec2[:, idx]
            Up = M_mass @ l60.U0(-k0 + np.array([eps_k, 0, 0]))
            Um = M_mass @ l60.U0(-k0 - np.array([eps_k, 0, 0]))
            vx = np.vdot(u, 1j * (Up - Um) / (2 * eps_k) @ (U_mk0.conj().T @ u)).real
            if -vx > best_mvx:
                best_mvx = -vx
                best_idx2 = idx
    u2_vec = ec2[:, best_idx2]

    # Spatial Gaussian envelope psi(r) around r0 = (-5, b, 0) in periodic grid [-N/2..N/2-1]:
    xs = np.arange(N)
    xs_signed = np.where(xs <= N // 2, xs, xs - N)
    RX, RY, RZ = np.meshgrid(xs_signed, xs_signed, xs_signed, indexing="ij")
    sigma = 2.0

    results_3d = []
    for b in (3, 5, 7):
        env = np.exp(-((RX + 5.0) ** 2 + (RY - float(b)) ** 2 + RZ ** 2) / (2 * sigma ** 2))
        env = env * np.exp(1j * k0[0] * RX)  # relative wavevector k0 along +x
        env /= np.linalg.norm(env)
        # Initial 2-particle tensor state psi[a, b_s, ix, iy, iz]: shape (16, 16, N, N, N)
        psi_free0 = np.einsum("a,b,xyz->abxyz", u1_vec, u2_vec, env)
        # Evolve free and interacting (e^- e^-, e^- e^+, e^- nu) for T steps:
        for ch_name, q1q2 in [("e_minus_e_minus", +1.0), ("e_minus_e_plus", -1.0), ("e_minus_nu", 0.0)]:
            phase_r = np.exp(-1j * (g_val ** 2) * q1q2 * G3_r)
            psi = psi_free0.copy()
            for _ in range(T):
                # Momentum-space free step:
                psi_k = np.fft.fftn(psi, axes=(2, 3, 4))
                # Apply U1_p on index a and U1_m on index b:
                psi_k = np.einsum("xyzca,xyzdb,abxyz->cdxyz", U1_p, U1_m, psi_k)
                psi = np.fft.ifftn(psi_k, axes=(2, 3, 4))
                # Position-space static eta=-1 Green potential phase:
                psi = psi * phase_r[None, None, :, :, :]
            # Compute expectation <k_y> = mean of sin(ky) or unwrapped ky in [-pi, pi):
            psi_k = np.fft.fftn(psi, axes=(2, 3, 4))
            prob_k = np.sum(np.abs(psi_k) ** 2, axis=(0, 1))
            prob_k /= np.sum(prob_k)
            ky_exp = float(np.sum(prob_k * KY))
            norm_err = float(abs(np.linalg.norm(psi) - 1.0))
            if ch_name == "e_minus_nu":
                ky_ref = ky_exp
            results_3d.append({
                "b": b, "channel": ch_name, "q1_q2": q1q2,
                "norm_err": norm_err, "ky_final": round(ky_exp, 8),
            })

    # Compute net deflection Delta<k_y> = ky_final - ky(e^- nu baseline):
    by_b = {}
    for row in results_3d:
        by_b.setdefault(row["b"], {})[row["channel"]] = row
    summary_b = []
    for b in (3, 5, 7):
        base = by_b[b]["e_minus_nu"]["ky_final"]
        d_ee = by_b[b]["e_minus_e_minus"]["ky_final"] - base
        d_ep = by_b[b]["e_minus_e_plus"]["ky_final"] - base
        summary_b.append({
            "b": b,
            "d_ky_e_minus_e_minus": round(d_ee, 8),
            "d_ky_e_minus_e_plus": round(d_ep, 8),
            "d_ky_e_minus_nu": 0.0,
            "opp_charge_symmetry_sum": round(d_ee + d_ep, 8),
        })
    return {
        "N": N, "T": T, "m_e": m_e, "v_rel": round(float(best_vx + best_mvx), 6),
        "mu": mu, "g": g_val,
        "summary_by_b": summary_b,
    }


# ------------------------------------------------------------------
# Part 2: E8 YM quartic Higgs potential & 2/9 in Reading A and Reading B
# ------------------------------------------------------------------
def run_e8_quartic_higgs():
    # For any Higgs field Phi = sum_h z_h E_h (z_h complex coeffs on higgs_plus roots H+),
    # E8 bracket M_adj(Phi) = sum_h z_h ad(E_h) on g_E8 (dim 248):
    # Yang-Mills D-term commutator D(Phi) = [Phi, Phi^dag] = sum_{h1, h2} z_{h1} z_{h2}^* [E_{h1}, E_{-h2}]
    # Since <H+, -H+> has Cartan piece sum |z_h|^2 H_h + root pieces E_{h1 - h2}:
    # V_YM(Phi) = (1/4) <[Phi, Phi^dag], [Phi, Phi^dag]>_Killing!
    # Normalize Killing form by standard <E_a, E_{-a}> = 1, <H_i, H_j> = C8_{ij}:
    # Compute D = sum_{h1, h2} z[a]*conj(z[b]) [E_{h_a}, E_{-h_b}] directly in the 248-dim basis!
    ROOTS = ln9.ROOTS
    IDX = ln9.ROOT_INDEX
    NEG = ln9.NEG_IDX
    C8 = np.array(ln9.C8, dtype=float)

    def ym_potential(h_list, z):
        """Compute exact E8 Yang-Mills quartic potential V_YM(z) = (1/4) <[Phi, Phi^dag], [Phi, Phi^dag]>."""
        # Cartan part: h_cartan = sum_a |z_a|^2 * root(h_a) (8-vector in alpha_i basis)
        h_cart = np.zeros(8, dtype=complex)
        root_terms = {}
        for a, idx_a in enumerate(h_list):
            ra = ROOTS[idx_a]
            h_cart += (abs(z[a]) ** 2) * np.array(ra, dtype=float)
            for b, idx_b in enumerate(h_list):
                if a == b:
                    continue
                rnb = ROOTS[NEG[idx_b]]
                s = lh.e8.add(ra, rnb)
                if s in lh.ROOT_SET:
                    # Wait: sign of [E_a, E_{-b}] with Chevalley adjoint E_{-b} = -E_b^dag or +E_b^dag?
                    # Use E_a^dag = E_{-a} (positive-definite norm!), so <E_r, E_{-s}> = delta_{r,s}:
                    n_ab = lh.bracket_N(ra, rnb)
                    s_idx = IDX[s]
                    root_terms[s_idx] = root_terms.get(s_idx, 0j) + z[a] * np.conj(z[b]) * n_ab
        # Killing norm^2: h_cart^dag C8 h_cart + sum_{r} |root_terms[r]|^2
        cart_norm2 = float(np.real(h_cart.conj() @ C8 @ h_cart))
        root_norm2 = float(sum(abs(v) ** 2 for v in root_terms.values()))
        return 0.25 * (cart_norm2 + root_norm2), cart_norm2, root_norm2

    out = {}
    for frame in ("A", "B"):
        fr = ln9.get_frame(frame)
        H_plus = fr["higgs_plus"]
        m_len = len(H_plus)
        # Partition H_plus into W-orbits (in A: 2 rings of 5? Wait: check!) or H_0/W orbits (in B):
        W_mat = fr["W"]
        WP = [IDX[tuple(int(x) for x in (W_mat @ np.array(ROOTS[i])))] for i in range(240)]
        h_set = set(H_plus)
        orbits = []
        seen = set()
        for h in H_plus:
            if h not in seen:
                orb = [h]
                seen.add(h)
                cur = WP[h]
                for _ in range(30):
                    if cur in h_set and cur not in seen:
                        orb.append(cur)
                        seen.add(cur)
                    cur = WP[cur]
                orbits.append(orb)

        # Evaluate Z_k symmetric modes inside each orbit and numerical minimization of V_YM / ||z||^4!
        # Also count max mutually commuting pair size inside H_plus (<h_a, -h_b> != root <=> ip8(h_a, h_b) <= 0? Wait: root s = h_a - h_b iff ip8(h_a, h_b) == 1!)
        # Actually [E_a, E_{-b}] = 0 for a != b iff ip8(h_a, h_b) != 1 (for roots, ip8 in {-2,-1,0,1,2}; a!=b -> !=2, so root iff ip8 == 1!).
        pair_commutes = [[(ln9.ip8(ROOTS[a], ROOTS[b]) != 1 if a != b else True) for b in H_plus] for a in H_plus]
        n_commuting_pairs = sum(1 for i in range(m_len) for j in range(i + 1, m_len) if pair_commutes[i][j])

        # Minimize dimensionless quartic ratio lambda_4(z) = V_YM(z) / (sum |z_a|^2)^2 via real and complex optimization:
        def obj_complex(vec):
            z = vec[:m_len] + 1j * vec[m_len:]
            n2 = float(np.sum(np.abs(z) ** 2))
            if n2 < 1e-12:
                return 10.0
            v, _, _ = ym_potential(H_plus, z)
            return v / (n2 ** 2)

        best_c = 10.0
        best_z = None
        rng = np.random.default_rng(42)
        for _ in range(8):
            x0 = rng.normal(size=2 * m_len)
            r = opt.minimize(obj_complex, x0, method="BFGS")
            if r.fun < best_c:
                best_c = float(r.fun)
                z = r.x[:m_len] + 1j * r.x[m_len:]
                best_z = z / np.linalg.norm(z)

        # Also evaluate symmetric uniform background z = (1, 1, ..., 1)/sqrt(m_len) and discrete Z_5 / Z_3 harmonics on orbits:
        z_uni = np.ones(m_len, dtype=complex) / np.sqrt(m_len)
        v_uni, c_uni, r_uni = ym_potential(H_plus, z_uni)

        # Check discrete harmonic eigenstates on first orbit of len >= 3 (e.g., Z_5 in A, or Z_3 copy modes in B):
        orb_harmonics = []
        for o_idx, orb in enumerate(orbits):
            L = len(orb)
            if L >= 2:
                for k_mode in range(L):
                    z_k = np.zeros(m_len, dtype=complex)
                    for j, h_id in enumerate(orb):
                        pos = H_plus.index(h_id)
                        z_k[pos] = np.exp(2j * np.pi * k_mode * j / L) / np.sqrt(L)
                    vk, _, _ = ym_potential(H_plus, z_k)
                    orb_harmonics.append({"orbit_idx": o_idx, "orbit_len": L, "mode": k_mode, "V_YM_unit": round(vk, 8)})

        # Compare quartic stationary / harmonic values against 2/9 = 0.22222222 and 1/9 = 0.11111111:
        vals_check = [v_uni, best_c] + [x["V_YM_unit"] for x in orb_harmonics]
        closest_2_9 = min(abs(v - 2.0 / 9.0) for v in vals_check)
        closest_1_9 = min(abs(v - 1.0 / 9.0) for v in vals_check)

        out[frame] = {
            "num_H_plus": m_len,
            "W_orbit_lengths_in_H_plus": [len(o) for o in orbits],
            "num_commuting_H_plus_pairs": n_commuting_pairs,
            "uniform_V_YM": round(v_uni, 8),
            "uniform_cartan_part": round(c_uni, 8),
            "uniform_root_part": round(r_uni, 8),
            "global_min_V_YM_unit": round(best_c, 8),
            "orbit_harmonics": orb_harmonics,
            "min_dist_to_2_over_9": round(closest_2_9, 8),
            "min_dist_to_1_over_9": round(closest_1_9, 8),
        }
        if frame == "B":
            # Also evaluate H_0 orbits and Z_3 copy-symmetric harmonics (F = s7 s8 / copies 1..3 vs copy 4)
            H0_mat = fr["H0"]
            H0P = [IDX[tuple(int(x) for x in (H0_mat @ np.array(ROOTS[i])))] for i in range(240)]
            h0_orbits = []
            h0_seen = set()
            for h in H_plus:
                if h not in h0_seen:
                    orb = [h]
                    h0_seen.add(h)
                    cur = H0P[h]
                    for _ in range(30):
                        if cur in h_set and cur not in h0_seen:
                            orb.append(cur)
                            h0_seen.add(cur)
                        cur = H0P[cur]
                    h0_orbits.append(orb)
            # Z_3 copy symmetry across F = s7 s8 orbits inside H_plus
            Fmat = ln9.refl8_simple(7) @ ln9.refl8_simple(8)
            FP = [IDX[tuple(int(x) for x in (Fmat @ np.array(ROOTS[i])))] for i in range(240)]
            z3_modes = []
            z3_orbs = []
            z3_seen = set()
            for h in H_plus:
                if h in z3_seen:
                    continue
                cyc = [h]
                z3_seen.add(h)
                cur = FP[h]
                while cur in h_set and cur not in z3_seen:
                    cyc.append(cur)
                    z3_seen.add(cur)
                    cur = FP[cur]
                z3_orbs.append(cyc)
                if len(cyc) == 3:
                    for km in range(3):
                        zk = np.zeros(m_len, dtype=complex)
                        for j, hid in enumerate(cyc):
                            zk[H_plus.index(hid)] = np.exp(2j * np.pi * km * j / 3) / np.sqrt(3)
                        vk, _, _ = ym_potential(H_plus, zk)
                        z3_modes.append({"cycle_idx": len(z3_orbs) - 1, "mode": km, "V_YM_unit": round(vk, 8)})
            out[frame]["H0_orbit_lengths_in_H_plus"] = [len(o) for o in h0_orbits]
            out[frame]["F_Z3_orbit_lengths_in_H_plus"] = [len(o) for o in z3_orbs]
            out[frame]["Z3_copy_F_harmonics"] = z3_modes
            out[frame]["min_dist_to_2_over_9_including_H0_Z3"] = round(
                min([closest_2_9] + [abs(m["V_YM_unit"] - 2.0 / 9.0) for m in z3_modes]), 8
            )
    return out


if __name__ == "__main__":
    p1 = run_3d_finite_b()
    p2 = run_e8_quartic_higgs()
    res = {"part1_3d_finite_b_deflection": p1, "part2_e8_quartic_higgs": p2}
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    txt = json.dumps(res, indent=2)
    with open(os.path.join(HERE, "output.txt"), "w") as f:
        f.write(txt + "\n")
    print(txt)
