"""B3: BindingInThreeDimensions (sims/batch17/BindingInThreeDimensions/run.py)

Exact diagonalisation of the two-body problem in the centre-of-mass frame (P_tot = 0)
on the 3D BCC periodic lattice up to box side L = 24:
  - Long-range lattice Coulomb kernel K(r) -> 1/(pi r) (rank-1 opposite bits & rank-2 equal bodies)
  - Short-range contact attraction V(r) = -g_eff delta_{r,0} (control showing finite threshold)
Tests both BCC lattice Laplacian H_0 = 2(1 - cos kx cos ky cos kz) and walk mass-shell dispersion.
Uses dense eigvalsh for L <= 8 and matrix-free 3D FFT + scipy.sparse.linalg.eigsh for L = 8..24.
"""
import sys
sys.dont_write_bytecode = True

import json
import math
import os
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def bcc_box_data(L):
    """Build 3D periodic BCC lattice on L x L x L primitive cubic grid where symbol is
    lam(q) = 1 - cos(qx) cos(qy) cos(qz) (matching run 1886/1888), OR single BCC coset.
    WAIT: in Z^3 periodic box of side L (even), hops (+-1, +-1, +-1) split Z^3 into 4 decoupled cosets.
    To represent ONE connected BCC lattice of L_prim^3 sites (or full Z^3 single coset of size L^3 / 4):
    Wait: in primitive BCC coordinates (basis a1=(1,1,-1), a2=(1,-1,1), a3=(-1,1,1) in Z^3),
    let's check BOTH:
      - In run 1886, q in (-pi, pi]^3 on N^3, lam = 1 - cos qx cos qy cos qz, K2(r) = (1/N^3) sum_{q!=0} cos(q.r)/(2 lam).
        Because cos(qx)cos(qy)cos(qz) is invariant under q -> q + (pi,pi,0) etc., on even L the even-parity
        BCC sublattice {(x,y,z) in [0,L)^3 : x%2==y%2==z%2} has L^3/4 sites and is a single connected BCC lattice!
      - Let's verify exact correspondence between the single BCC sublattice of size M = L^3 // 4 (for L=8..24)
        and the primitive BCC Brillouin zone!
    Actually, working on the EXACT single connected BCC sublattice {(x,y,z) in [0, L)^3 : x%2 == y%2 == z%2}:
      - For L = 8: 128 sites (dense exact!)
      - For L = 12: 432 sites (dense exact!)
      - For L = 16: 1024 sites (dense exact!)
      - For L = 20: 2000 sites (sparse eigsh!)
      - For L = 24: 3456 sites (sparse eigsh!)
    Let's verify that every site in this sublattice has 8 neighbors (+-1,+-1,+-1) mod L inside the SAME sublattice!
    """
    assert L % 2 == 0
    sites = []
    site_idx = {}
    for x in range(L):
        for y in range(L):
            for z in range(L):
                if (x % 2) == (y % 2) == (z % 2):
                    site_idx[(x, y, z)] = len(sites)
                    sites.append((x, y, z))
    M = len(sites)
    assert M == (L ** 3) // 4

    # Build sparse/dense Laplacian L_mat and Green kernel K_mat on the M sites!
    # Wait: (L_mat psi)(x) = psi(x) - (1/8) sum_{s in {-1,1}^3} psi((x + s) mod L)
    # Note: in run 1886, om^2 = 2 * lam, and K_2(r) -> 1/(pi * r_Z) in Z^3 units, i.e., 1/(2 pi * r_cube) where 1 cube = 2 Z-steps?
    # Wait: let's check run 1886 line 324: rvecs=(2,0,0)..(6,6,6), 4 pi |r| K2(r) = 4.00 => K2(r) = 1/(pi |r|) in Z^3 units!
    # Let's compute K_2(r) directly by inverting 2 * L_mat on the zero-mean subspace of the M-site BCC sublattice!
    # That guarantees K_2(r) is the EXACT periodic lattice Green function of THAT finite box!
    shifts = [(sx, sy, sz) for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)]
    adj = np.zeros((M, 8), dtype=np.int32)
    for idx, (x, y, z) in enumerate(sites):
        for k, (sx, sy, sz) in enumerate(shifts):
            adj[idx, k] = site_idx[((x + sx) % L, (y + sy) % L, (z + sz) % L)]

    # Compute exact K_2(r) on the M sites via full-grid FFT of 1 / (2 * lam) restricted to the BCC sublattice!
    # Wait: because the 4 cosets are identical and decoupled, (1/L^3) sum_{q in full BZ, lam != 0} e^{iq.r}/(2 lam)
    # for r in the (0,0,0) coset is IDENTICAL to (1/M) sum_{q in coset BZ, lam != 0} e^{iq.r}/(2 lam)! Let's assert this!
    q = 2.0 * np.pi * np.fft.fftfreq(L)
    qx, qy, qz = np.meshgrid(q, q, q, indexing="ij")
    lam = 1.0 - np.cos(qx) * np.cos(qy) * np.cos(qz)
    inv_2lam = np.zeros_like(lam)
    mask = np.abs(lam) > 1e-12
    inv_2lam[mask] = 1.0 / (2.0 * lam[mask])
    K_grid = np.real(np.fft.ifftn(inv_2lam))

    # Extract K_2(r) on the M sublattice sites and radial distances |r|_min_image
    K_vec = np.zeros(M, dtype=np.float64)
    r_vec = np.zeros(M, dtype=np.float64)
    for idx, (x, y, z) in enumerate(sites):
        K_vec[idx] = K_grid[x, y, z]
        dx = x if x <= L // 2 else x - L
        dy = y if y <= L // 2 else y - L
        dz = z if z <= L // 2 else z - L
        r_vec[idx] = math.sqrt(dx * dx + dy * dy + dz * dz)

    # Verify (2 * L_mat) K_vec == delta_0 - 1/M (exact!)
    L_K = K_vec - np.mean(K_vec[adj], axis=1)
    resid = 2.0 * L_K - (np.eye(1, M, 0)[0] - 1.0 / M)
    assert np.max(np.abs(resid)) < 1e-12, f"Green residual {np.max(np.abs(resid))}"

    return sites, adj, K_vec, r_vec, K_grid, lam


def solve_lowest_states(L, adj, V_vec, kinetic="laplacian", m_walk=0.3, k_eigs=12):
    """Find lowest k_eigs eigenvalues & eigenvectors of H = H_0 + V on M-site BCC sublattice."""
    M = len(V_vec)

    if kinetic == "laplacian":
        # Two-body relative kinetic operator: H_0 = 2 * (1 - P) (sum of two 1-body kinetic operators lam(q) + lam(-q) = 2 lam(q))
        # In continuum: 2 lam(q) ~ q^2 (so reduced mass mu = 1/2).
        def matvec(psi):
            return 2.0 * (psi - np.mean(psi[adj], axis=1)) + V_vec * psi
    elif kinetic == "walk_shell":
        # Two-body relativistic walk dispersion in CM frame (P_tot = 0):
        # E_2body(q) = 2 * arccos(cos(m) * cos(phi(q))) - 2*m, where cos(phi(q)) = cos(qx)*cos(qy)*cos(qz) = 1 - lam(q)
        # Apply exactly in FFT space on the L^3 grid? Even easier: build exact dense on L<=16 or FFT on L^3!
        q = 2.0 * np.pi * np.fft.fftfreq(L)
        qx, qy, qz = np.meshgrid(q, q, q, indexing="ij")
        cphi = np.cos(qx) * np.cos(qy) * np.cos(qz)
        E_q = 2.0 * np.arccos(np.clip(math.cos(m_walk) * cphi, -1.0, 1.0)) - 2.0 * m_walk
        # Only use sites of coset 0
        sites_arr = np.array([(x, y, z) for x in range(L) for y in range(L) for z in range(L) if (x % 2) == (y % 2) == (z % 2)])
        xs, ys, zs = sites_arr[:, 0], sites_arr[:, 1], sites_arr[:, 2]

        def matvec(psi):
            grid = np.zeros((L, L, L), dtype=np.float64)
            grid[xs, ys, zs] = psi
            psi_q = np.fft.fftn(grid)
            t_grid = np.real(np.fft.ifftn(E_q * psi_q))
            return t_grid[xs, ys, zs] + V_vec * psi
    else:
        raise ValueError(kinetic)

    if M <= 1024 and kinetic == "laplacian":
        # Exact dense diagonalisation!
        H = np.zeros((M, M), dtype=np.float64)
        for i in range(M):
            H[i, i] = 2.0 + V_vec[i]
            for nb in adj[i]:
                H[i, nb] -= 0.25
        evals, evecs = np.linalg.eigh(H)
        return evals[:k_eigs], evecs[:, :k_eigs]
    else:
        op = LinearOperator((M, M), matvec=matvec, dtype=np.float64)
        evals, evecs = eigsh(op, k=k_eigs, which="SA", tol=1e-11, maxiter=10000)
        order = np.argsort(evals)
        return evals[order], evecs[:, order]


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B3: BindingInThreeDimensions ===")
    G0_exact = (math.gamma(0.25) ** 4) / (4.0 * math.pi ** 3)
    log(f"BCC Watson G_0 = {G0_exact:.10f}; K_2(0) = G_0/2 = {G0_exact/2:.10f}; short-range threshold for H_0=2*L_BCC is g_c = 2/G_0 = {2.0/G0_exact:.6f}")

    # 1. Verify box sizes L = 8, 12, 16, 20, 24 at fixed coupling g_eff (and check small g_eff)
    # Note: in CRY-1202 / CRY-1204, V(r) = -g_eff * K_2(r) with g_eff = (3/2) g^2 |g_a g_b| (rank 1) or (3/2) g_2^2 c_a c_b (rank 2).
    # Note that at infinite L, continuum limit of H_0 = 2 L_BCC is k^2 (mu = 1/2), and K_2(r) -> 1/(pi r),
    # so continuum Bohr radius is a_0 = 2 * pi / g_eff and Hydrogen energies E_n = -g_eff^2 / (4 * pi^2 * n^2)!
    #Wait: let's check that! H = -nabla^2 - g_eff / (pi r) = 2 * (-nabla^2 / 2 - (g_eff/(2 pi)) / r)!
    # With mu_eff = 1/2 and alpha_eff = g_eff / pi, E_n = - (1/2) * (1/2) * (g_eff / pi)^2 / n^2 = - g_eff^2 / (4 pi^2 n^2)!
    # Let's check with g_eff = 1.0, 2.0, 4.0, 6.0, 8.0! At g_eff = 4.0: a_0 = pi/2 ~ 1.57 Z-steps (fits nicely in L=16..24!),
    # while at g_eff = 2.0: a_0 = pi ~ 3.14 Z-steps (also fits in L=24!). At g_eff = 1.0: a_0 = 2*pi ~ 6.28 Z-steps!

    log("\n1. Finite-size scaling across L = 8, 12, 16, 20, 24 (Laplacian H_0 = 2 L_BCC, Coulomb V = -g_eff K_2(r)):")
    box_cache = {L: bcc_box_data(L) for L in (8, 12, 16, 20, 24)}

    g_list = [0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0]
    sweep_results = {}
    for g_eff in g_list:
        row = {}
        for L in (8, 12, 16, 20, 24):
            sites, adj, K_vec, r_vec, _, _ = box_cache[L]
            V = -g_eff * K_vec
            evals, evecs = solve_lowest_states(L, adj, V, kinetic="laplacian", k_eigs=15)
            #Note: the continuum threshold on a finite periodic box with zero-mode subtracted K(r) has <V> = 0,
            #Wait: a constant wave psi = 1/sqrt(M) has <H> = 0 EXACTLY because sum_r K_2(r) = 0!
            #Check if E_0 < 0 and localized (RMS radius < box radius ~ L/2)!
            psi0 = evecs[:, 0]
            prob0 = psi0 ** 2
            r_rms = float(math.sqrt(np.sum(prob0 * (r_vec ** 2))))
            ipr = float(np.sum(prob0 ** 2))  # 1/M for extended, O(1/a_0^3) for bound
            row[L] = {
                "E0": float(evals[0]),
                "E1": float(evals[1]),
                "E2": float(evals[2]),
                "r_rms": r_rms,
                "ipr": ipr,
                "ipr_times_M": ipr * len(sites),
                "evals15": [round(float(x), 8) for x in evals],
            }
        sweep_results[str(g_eff)] = row
        r24 = row[24]
        E_cont = -(g_eff ** 2) / (4.0 * math.pi ** 2)
        log(f"  g_eff={g_eff:4.1f} | L=12 E0={row[12]['E0']:+.6f} | L=16 E0={row[16]['E0']:+.6f} | L=24 E0={r24['E0']:+.6f} (cont={E_cont:+.6f}), r_rms={r24['r_rms']:.3f}, IPR*M={r24['ipr_times_M']:.2f}")

    # 2. Control: short-range contact attraction V = -g_eff delta_{r,0} on L = 24
    log("\n2. Control: short-range contact attraction V = -g_eff delta_{r,0} on L = 24 (threshold g_c = 2/G_0 = 1.43554):")
    sites24, adj24, K24, r24_vec, _, _ = box_cache[24]
    contact_results = {}
    for g_eff in [0.5, 1.0, 1.4, 1.5, 2.0, 3.0, 4.0]:
        V_c = np.zeros_like(K24)
        V_c[0] = -g_eff
        evals, evecs = solve_lowest_states(24, adj24, V_c, kinetic="laplacian", k_eigs=4)
        prob0 = evecs[:, 0] ** 2
        r_rms = float(math.sqrt(np.sum(prob0 * (r24_vec ** 2))))
        ipr_M = float(np.sum(prob0 ** 2)) * len(sites24)
        contact_results[str(g_eff)] = {"E0": float(evals[0]), "r_rms": r_rms, "ipr_times_M": ipr_M}
        log(f"  contact g_eff={g_eff:4.1f} | E0={evals[0]:+.6f}, r_rms={r_rms:.3f}, IPR*M={ipr_M:.2f}")

    # 3. Spectrum, Hydrogenic ratios 1 : 1/4 : 1/9, and O_h degeneracies at L = 24
    log("\n3. Excited spectrum, ratios against 1 : 1/4 : 1/9, and O_h degeneracies on L = 24:")
    spec_details = {}
    for g_eff in (2.0, 3.0, 4.0):
        V = -g_eff * K24
        evals, _ = solve_lowest_states(24, adj24, V, kinetic="laplacian", k_eigs=20)
        # Cluster near-degenerate eigenvalues (within 1e-6)
        clusters = []
        for e in evals:
            if not clusters or abs(e - clusters[-1][0]) > 1e-5:
                clusters.append([float(e), 1])
            else:
                clusters[-1][1] += 1
        E1 = clusters[0][0]
        E2s = clusters[1][0] if len(clusters) > 1 else 0.0
        E2p = clusters[2][0] if len(clusters) > 2 else 0.0
        log(f"  g_eff={g_eff:.1f}: clusters (E, deg) = " + ", ".join(f"({e:+.6f}, {d})" for e, d in clusters[:8]))
        if E1 < -1e-6:
            ratios = [(e / E1, d) for e, d in clusters[:6] if e < 0]
            log(f"    ratios E_shell / E_1: " + ", ".join(f"{r:.4f} (deg {d})" for r, d in ratios))
        spec_details[str(g_eff)] = clusters[:10]

    # 4. Relativistic walk mass-shell dispersion on L = 20 (and 24)
    log("\n4. Relativistic walk mass-shell dispersion E_2body = 2 arccos(cos m cos phi(q)) - 2m on L = 20 (m = 0.5):")
    sites20, adj20, K20, r20_vec, _, _ = box_cache[20]
    walk_res = {}
    for g_eff in (1.0, 2.0, 3.0, 4.0):
        evals, evecs = solve_lowest_states(20, adj20, -g_eff * K20, kinetic="walk_shell", m_walk=0.5, k_eigs=8)
        prob0 = evecs[:, 0] ** 2
        r_rms = float(math.sqrt(np.sum(prob0 * (r20_vec ** 2))))
        ipr_M = float(np.sum(prob0 ** 2)) * len(sites20)
        walk_res[str(g_eff)] = {"E0": float(evals[0]), "E1": float(evals[1]), "r_rms": r_rms, "ipr_times_M": ipr_M}
        log(f"  walk_shell m=0.5, g_eff={g_eff:.1f}: E0={evals[0]:+.6f}, E1={evals[1]:+.6f}, r_rms={r_rms:.3f}, IPR*M={ipr_M:.2f}")

    # 5. Madelung finite-box offset Delta_L = G_0/2 - K_L(0) and rank-2 equivalence check
    log("\n5. Madelung zero-mode offset Delta_L = K_inf(0) - K_L(0) and O_h shell ratios (L = 24):")
    madelung = {}
    for L in (8, 12, 16, 20, 24):
        _, _, KL, _, _, _ = box_cache[L]
        delta_L = float(G0_exact / 2.0 - KL[0])
        madelung[str(L)] = {"K_L0": float(KL[0]), "Delta_L": delta_L, "L_times_Delta_L": L * delta_L}
        log(f"  L={L:2d}: K_L(0)={KL[0]:.8f}, Delta_L={delta_L:.8f}, L*Delta_L={L*delta_L:.6f}")

    delta_24 = madelung["24"]["Delta_L"]
    madelung_spectra = {}
    for g_eff in (1.0, 1.5, 2.0):
        # Shifting V -> -g_eff * (K_24 + delta_24) removes the constant zero-mode finite-box offset while preserving wavefunctions
        E_cont = -(g_eff ** 2) / (4.0 * math.pi ** 2)
        V_shifted = -g_eff * (K24 + delta_24)
        evals, _ = solve_lowest_states(24, adj24, V_shifted, kinetic="laplacian", k_eigs=20)
        # Cluster near-degenerate levels
        clusters = []
        for e in evals:
            if not clusters or abs(e - clusters[-1][0]) > 1e-5:
                clusters.append([float(e), 1])
            else:
                clusters[-1][1] += 1
        E1 = clusters[0][0]
        ratios = [(e / E1, d) for e, d in clusters[:8] if e < 0]
        madelung_spectra[str(g_eff)] = {"E_cont": E_cont, "clusters": clusters[:10], "ratios": ratios}
        log(f"  Madelung-shifted g_eff={g_eff:.1f} (E_cont={E_cont:+.6f}):")
        log("    clusters (E, deg) = " + ", ".join(f"({e:+.6f}, {d})" for e, d in clusters[:8]))
        log("    ratios E / E1 (<0) = " + ", ".join(f"{r:.4f} (deg {d})" for r, d in ratios))

    # Rank-2 check: two equal bodies (c_a = c_b = c) attract with V(r) = -g_eff_2 * K_2(r) (symmetric spatial state).
    # In CM frame P_tot = 0, spatial exchange r -> -r matches parity of s, d, ... states (+1) and p states (-1);
    # the symmetric rank-2 wavefunction covers 1s, 2s, 3s, 3d (and antisymmetric p requires singlet/triplet spin/label factor).
    log("\n  Rank-2 (two equal bodies, V = -g_eff * K_2(r)): identical spatial Hamiltonian as rank-1 for equal g_eff;")
    log("  ground state 1s and 2s/3s/3d are spatially even (r <-> -r), while 2p (deg 3) is spatially odd.")

    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump({
            "G0_exact": G0_exact,
            "coulomb_sweep": sweep_results,
            "contact_control_L24": contact_results,
            "spectrum_clusters_L24": spec_details,
            "walk_shell_L20_m05": walk_res,
            "madelung_offsets": madelung,
            "madelung_spectra_L24": madelung_spectra,
        }, f, indent=2)
    log("\nDone B3.")


if __name__ == "__main__":
    main()
