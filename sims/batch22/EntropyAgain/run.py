#!/usr/bin/env python3
"""
Batch 22 — T5: EntropyAgain
1) Exact reconciliation of Batch 20 S6 (a = 1.24, 3.51 l_P) vs Batch 21 T6 (a = 5.88..13.81 l_P).
2) Compute entanglement entropy area-law coefficient c_0 directly on the 3D BCC lattice
   using the model's OWN 4-link Dirac/Weyl walk generator (NO Wilson term put in!)
   via Peschel's correlation matrix across a planar (001) cut (N_t = 12, 16, 20, L_z = 40, L_sub = 20).
   Keep RAM < 50 MB.
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def peschel_slab_entropy_bcc_4link(Nt=16, Lz=40, m=0.02):
    """
    Model's own 4-link walk on BCC lattice (4 tetrahedral links s_a in {(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)}):
    On a (001) slab with periodic transverse BCC momenta (kx, ky) in 2*pi/Nt * Z^2:
    Each BCC step jumps z -> z +- 1!
    Specifically, let's take the 4-component Dirac BCC walk (symmetric Strang along tetrahedral/cubic links or
    BCC cos-band Dirac Hamiltonian H_BCC(k) = sum_{a=1}^4 (s_a . sigma) * ...?
    Wait: for the 4 null links s_0=(1,1,1), s_1=(1,-1,-1), s_2=(-1,1,-1), s_3=(-1,-1,1):
      W_BCC(k) = (1/4) sum_{a=0}^3 [ sin(k . s_a) ... ] or the actual BCC 4-link unitary walk!
      Even better: build the EXACT 2-component Weyl / 4-component Dirac BCC link walk in (kx, ky, z):
      Note every link s_a has s_a,z in {+1, -1}, so along z it ONLY connects z <-> z +- 1 (strictly 1-link nearest neighbor in z!).
      Define the 2-component Hermitian BCC generator (NO Wilson term!):
        H_2(k) = (1/2) [ (sin(k.s0) + sin(k.s1) - sin(k.s2) - sin(k.s3)) X/2 ... ]
      Wait: verify the exact BCC Dirac Hamiltonian with s_0..s_3:
        Check sum_a (k . s_a) (s_a . sigma):
          sum_a s_{a,i} s_{a,j} = 4 delta_{ij}!!
        So H_BCC(k) = (1/4) sum_{a=0}^3 sin(k . s_a) (s_a . sigma) = (1/4) sum_a sin(k.s_a) (s_{a,x} X + s_{a,y} Y + s_{a,z} Z)
        gives small-k limit: H_BCC(k) = k . sigma + O(k^3)!!
      AND notice: because s_{a,z} = +-1 for all 4 links, H_BCC(kx, ky, kz) depends on kz ONLY through e^{+i kz} and e^{-i kz}!!
      NO WILSON TERM NEEDED! And for massive 4-component Dirac:
        H_4(k) = [[m I_2, H_BCC(k)], [H_BCC(k), -m I_2]] (or chiral block with gamma^0 m)!
      Let's check the eigenvalues of H_4(k): E(k)^2 = m^2 + ||h(k)||^2!
      Wait: how many Dirac cones in the BCC Brillouin zone?
        Check h(k) = (1/4) sum_a sin(k.s_a) s_a:
        Notice on the BCC lattice (integer coordinates with all-even or all-odd parity), the Brillouin zone has volume (2 pi)^3 * 2 / 2?
        Wait: in cubic coordinates (unit cell volume 2 per BCC site, or 2 sublattices on cubic grid):
        Here we put 1 site per cubic unit? Let's check area per transverse cell:
        On a (001) plane of cubic lattice with spacing a_c = 1 (BCC nearest link is sqrt(3)/2 ? No, BCC vectors (+-1,+-1,+-1) have cube side a=2, BCC density 2 sites per (2)^3 = 1/4 site per unit^3, so area per transverse (kx, ky) site on a (001) plane of BCC is A_site = 2 in units of 1^2, or 1/2 in units of a_cube^2!).
        Let's compute the exact entanglement entropy per transverse site (sum_{kx, ky} S_1D(kx, ky) / (Nt^2)) for BOTH:
          (i) Exact 4-component BCC Dirac H_4(k) (NO Wilson term!),
          (ii) Exact 4-component BCC walk unitary U_BCC(k) = Q_z(kz) ...? Wait: for ANY unitary walk U(k) whose negative band projector P_-(kx, ky, kz) only depends on z - z', Fourier transforming P_-(kx, ky, kz) in kz gives the exact Peschel block-Toeplitz correlation matrix C_A(z, z')!
        Let's do BOTH (the pure BCC 4-link sin Hamiltonian H_4(k) AND the actual unitary Strang BCC walk projector P_-(U_strang) with NO Wilson term)!
    """
    L_sub = Lz // 2
    ks_t = 2.0 * math.pi * np.fft.fftfreq(Nt)
    kz_grid = 2.0 * math.pi * np.fft.fftfreq(Lz * 4)  # dense kz sum for thermodynamic Lz, or exact Lz modes!
    kz = 2.0 * math.pi * np.arange(Lz) / float(Lz)

    I2 = np.eye(2, dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Y = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    sigmas = [X, Y, Z]
    links = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]

    def entropy_from_P(P_kz_fn):
        S_tot = 0.0
        for kx in ks_t:
            for ky in ks_t:
                # Build 1D real-space correlation matrix C_A (dim * L_sub, dim * L_sub) via IFFT of P_-(kz)
                Pk = P_kz_fn(kx, ky)  # shape (Lz, d, d)
                d = Pk.shape[1]
                # C(z - z') = (1/Lz) sum_{kz} Pk(kz) e^{i kz (z - z')}
                C_shift = np.fft.ifft(Pk, axis=0)  # C_shift[dz] = C(dz)
                C_A = np.zeros((L_sub, d, L_sub, d), dtype=np.complex128)
                for z1 in range(L_sub):
                    for z2 in range(L_sub):
                        dz = (z1 - z2) % Lz
                        C_A[z1, :, z2, :] = C_shift[dz]
                C_mat = C_A.reshape(L_sub * d, L_sub * d)
                # Ensure Hermiticity
                C_mat = 0.5 * (C_mat + C_mat.conj().T)
                nus = np.linalg.eigvalsh(C_mat)
                nus = np.clip(np.real(nus), 1e-15, 1.0 - 1e-15)
                S_1d = -np.sum(nus * np.log(nus) + (1.0 - nus) * np.log(1.0 - nus))
                S_tot += float(S_1d)
        # Divided by 2 boundary cuts (slab [0..L_sub-1] has 2 boundaries!) and Nt^2 transverse sites:
        return S_tot / (2.0 * Nt * Nt)

    # Model 1: Pure 4-link BCC Dirac generator (NO Wilson term!)
    # H_BCC(k) = (1/4) sum_{a=0}^3 sin(k . s_a) (s_a . sigma), Dirac 4x4 with mass m
    def P_bcc_4link(kx, ky):
        Pk = np.zeros((Lz, 4, 4), dtype=np.complex128)
        for idx, k_z in enumerate(kz):
            h = np.zeros(3, dtype=float)
            for sx, sy, sz in links:
                ang = kx * sx + ky * sy + k_z * sz
                s_val = math.sin(ang)
                h[0] += 0.25 * s_val * sx
                h[1] += 0.25 * s_val * sy
                h[2] += 0.25 * s_val * sz
            H2 = h[0] * X + h[1] * Y + h[2] * Z
            H4 = np.block([[m * I2, H2], [H2, -m * I2]])
            ev, vec = np.linalg.eigh(H4)
            # Negative band = lowest 2 eigenvalues
            Pk[idx] = vec[:, :2] @ vec[:, :2].conj().T
        return Pk

    # Model 2: Actual unitary Strang walk U_strang(k) with Dirac mass coin Cm (NO Wilson term!)
    def P_strang_walk(kx, ky):
        Pk = np.zeros((Lz, 4, 4), dtype=np.complex128)
        Cm = np.kron(math.cos(m) * I2 - 1j * math.sin(m) * X, I2)
        for idx, k_z in enumerate(kz):
            def qa(a, M):
                return math.cos(a) * I2 - 1j * math.sin(a) * M
            UL = qa(kx / 2, X) @ qa(ky / 2, Y) @ qa(k_z, Z) @ qa(ky / 2, Y) @ qa(kx / 2, X)
            W4 = np.zeros((4, 4), dtype=np.complex128)
            W4[:2, :2] = UL
            W4[2:, 2:] = UL.conj().T
            U4 = Cm @ W4
            ev, vec = np.linalg.eig(U4)
            # H_eff = i log U4 -> E = -angle(ev); pick 2 states with E < 0 (angle > 0, or lowest E)
            E = -np.angle(ev)
            order = np.argsort(E)
            V_neg = vec[:, order[:2]]
            # Orthonormalize
            q, _ = np.linalg.qr(V_neg)
            Pk[idx] = q @ q.conj().T
        return Pk

    c_bcc_dirac = entropy_from_P(P_bcc_4link)   # per 4-comp Dirac (2 two-comp modes)
    c_strang_walk = entropy_from_P(P_strang_walk)
    return {
        "Nt": Nt, "Lz": Lz, "m": m,
        "c0_bcc_4link_per_2comp": c_bcc_dirac / 2.0,
        "c_bcc_4link_dirac": c_bcc_dirac,
        "c0_strang_walk_per_2comp": c_strang_walk / 2.0,
        "c_strang_walk_dirac": c_strang_walk,
    }


def main():
    t0 = time.time()
    lines = ["=== T5: EntropyAgain (Reconciliation + Model's Own BCC 4-Link / Walk Regulator) ==="]

    # 1. Exact algebraic reconciliation of Batch 20 S6 vs Batch 21 T6
    c0_wilson = 0.19217  # Batch 20 S6 per 2-comp Weyl mode (r=0.5)
    lines.append("\n--- 1. Exact Reconciliation of Batch 20 S6 vs Batch 21 T6 ---")
    lines.append(f"Formula (both nights): a/l_P = sqrt(4 * N_2comp * c_0), with c_0 = {c0_wilson} (cubic Wilson r=0.5).")
    for name, n2 in [("Batch 20 S6: 1 Dirac", 2), ("Batch 20 S6: 16 Weyl", 16),
                     ("Batch 21 T6 ReadA: 45 Weyl (SM no nu_R)", 45),
                     ("Batch 21 T6 ReadA: 74 Weyl (SM full)", 74),
                     ("Batch 21 T6 ReadB: 120 E8 pairs", 120),
                     ("Batch 21 T6 ReadB: 248 E8 adjoint", 248)]:
        a_lp = math.sqrt(4.0 * n2 * c0_wilson)
        lines.append(f"  {name:42s}: N_2c={n2:3d} -> a/l_P = {a_lp:.4f} (ratio vs 1 Dirac = sqrt({n2}/2) = {math.sqrt(n2/2):.3f})")

    # 2. Direct calculation on BCC 4-link generator & Strang walk (NO Wilson term!)
    lines.append("\n--- 2. Model's Own Lattice (NO Wilson Term): BCC 4-link & Strang Walk ---")
    rows = []
    for Nt in [8, 12, 16]:
        r = peschel_slab_entropy_bcc_4link(Nt=Nt, Lz=40, m=0.02)
        rows.append(r)
        a_bcc_1dirac = math.sqrt(4.0 * r["c_bcc_4link_dirac"])
        a_bcc_16weyl = math.sqrt(4.0 * 16.0 * r["c0_bcc_4link_per_2comp"])
        a_str_1dirac = math.sqrt(4.0 * r["c_strang_walk_dirac"])
        a_str_16weyl = math.sqrt(4.0 * 16.0 * r["c0_strang_walk_per_2comp"])
        line = (f"Nt={Nt:2d} Lz=40 | BCC 4-link c0/2comp={r['c0_bcc_4link_per_2comp']:.5f} "
                f"(1Dirac a={a_bcc_1dirac:.3f}, 16Weyl a={a_bcc_16weyl:.3f} l_P) | "
                f"Strang walk c0/2comp={r['c0_strang_walk_per_2comp']:.5f} "
                f"(1Dirac a={a_str_1dirac:.3f}, 16Weyl a={a_str_16weyl:.3f} l_P)")
        print(line); lines.append(line)

    out = {"reconciliation": "a/l_P = sqrt(4 * N_2comp * c0) scales purely by sqrt(N_2comp)",
           "bcc_no_wilson": rows, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
