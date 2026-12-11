"""Part 1: Verify BCC lattice geometry, plaquette fluxes, unitarity,
gauge invariance across Landau-y, Landau-x, and symmetric gauges on a full BCC torus,
and exact equivalence between the full real-space torus and the q-site magnetic Bloch cell.
Also tests:
- non-unitarity of naive direct-BCC-bond Peierls phases on the Weyl walk (P1.1),
- exactness of T1 V_L(A) T1^{-1} = V_R(A)^{-1} in an arbitrary gauge field (P2.4).
"""
import json
import numpy as np
from itertools import combinations
from lib_bcc_mag import (
    S_FWD, S_ALL, SIGMAS,
    PI2_P, PI2_M, PI4L_P, PI4L_M, PI4R_P, PI4R_M, S8, REV, T1_8,
    weyl_P_sigma, weyl_P_sigma_rev,
    mag_bloch_weyl, mag_bloch_dirac4, mag_bloch_Vstar, mag_bloch_scattering,
)


def check_bcc_plaquettes():
    """Verify the 4 links, BCC lattice, and all 24 elementary 4-cycle plaquettes."""
    assert np.allclose(S_FWD.sum(axis=0), 0.0)
    gram = S_FWD @ S_FWD.T
    expected_gram = np.eye(4) - 0.25 * np.ones((4, 4))
    assert np.allclose(gram, expected_gram)

    # Enumerate unordered pairs {u, v} with v != +-u
    plaq_z = []
    for i, j in combinations(range(8), 2):
        u, v = S_ALL[i], S_ALL[j]
        if np.allclose(u, -v):
            continue
        area_vec = np.cross(u, v)
        plaq_z.append(area_vec[2])
    plaq_z = np.array(plaq_z)
    # 24 pairs: 8 vertical (area_z = 0), 8 with +1/2, 8 with -1/2
    n0 = int(np.sum(np.isclose(plaq_z, 0.0)))
    np_ = int(np.sum(np.isclose(plaq_z, 0.5)))
    nm_ = int(np.sum(np.isclose(plaq_z, -0.5)))
    assert (n0, np_, nm_) == (8, 8, 8), (n0, np_, nm_)
    return {"n_pairs": len(plaq_z), "z_area_counts": {"0": n0, "+0.5": np_, "-0.5": nm_}}


def build_bcc_torus_sites(L1, L2, L3):
    """Build BCC vertices inside an L1 x L2 x L3 cube-side periodic box (2 * L1 * L2 * L3 vertices).
    Half-step integer coords (X, Y, Z) in [0, 2*L1) x [0, 2*L2) x [0, 2*L3) with X=Y=Z mod 2.
    """
    sites = []
    idx = {}
    for X in range(2 * L1):
        for Y in range(2 * L2):
            for Z in range(2 * L3):
                if (X % 2) == (Y % 2) == (Z % 2):
                    idx[(X, Y, Z)] = len(sites)
                    sites.append((X, Y, Z))
    return sites, idx


def test_direct_bcc_peierls_nonunitary():
    """P1.1: Naive direct-BCC-bond Peierls phases on Weyl walk fail unitarity."""
    p, q = 1, 3
    Phi = 2 * np.pi * p / q
    B = 2 * Phi  # per cube^2
    L1, L2, L3 = 6, 6, 2
    sites, idx = build_bcc_torus_sites(L1, L2, L3)
    N = len(sites)
    W = np.zeros((2 * N, 2 * N), dtype=complex)
    for i, (X, Y, Z) in enumerate(sites):
        x = np.array([X, Y, Z], dtype=float) / 2.0
        for sx, sy, sz in SIGMAS:
            X1 = (X + sx) % (2 * L1)
            Y1 = (Y + sy) % (2 * L2)
            Z1 = (Z + sz) % (2 * L3)
            j = idx[(X1, Y1, Z1)]
            u = np.array([sx, sy, sz], dtype=float) / 2.0
            # Straight-line Landau-y integral: B * (x_0 + u_0/2) * u_1
            th = B * (x[0] + 0.5 * u[0]) * u[1]
            W[2*j:2*j+2, 2*i:2*i+2] += np.exp(1j * th) * weyl_P_sigma(sx, sy, sz)
    unitarity_err = float(np.max(np.abs(W.conj().T @ W - np.eye(2 * N))))
    return unitarity_err


def halfstep_torus_weyl_and_Vstar(L1, L2, L3, p, q, gauge='landau_y'):
    """Build split-step Weyl (2N x 2N) and V* (8N x 8N) on BCC torus L1 x L2 x L3
    with BCC rhombic flux Phi = 2*pi*p/q (half-step flux beta = pi*p/q).
    Requires p * L1 * L2 / q ... wait:
    - Landau-y: A = (0, B x, 0). Half-step phase theta_y = beta * X; periodic in X mod 2*L1 iff 2*L1*beta in 2*pi*Z iff q | L1*p.
    - Landau-x: A = (-B y, 0, 0). Half-step phase theta_x = -beta * Y; periodic in Y mod 2*L2 iff q | L2*p.
    - Symmetric: A = (B/2)(-y, x, 0). Let's check periodicity on half-step torus:
      theta_x = -(beta/2) * Y, theta_y = +(beta/2) * X.
      Wait: on a torus, A cannot be globally periodic without transition functions (magnetic boundary conditions)!
      To compare gauges on the EXACT same torus with periodic boundary conditions, we apply a
      pure lattice gauge transformation chi(X, Y, Z) on the half-step grid (2*L1, 2*L2, 2*L3) to Landau-y!
    """
    beta = np.pi * p / q
    sites, idx = build_bcc_torus_sites(L1, L2, L3)
    N = len(sites)

    # Define gauge field theta_a on ALL half-step edges (X, Y, Z) -> +e_a
    # Start from periodic Landau-y (requires q | L1):
    assert (p * L1) % q == 0, "Toroidal periodicity in Landau-y requires q | p*L1"

    rng = np.random.default_rng(42)
    chi_grid = np.zeros((2 * L1, 2 * L2, 2 * L3))
    if gauge == 'landau_y':
        pass
    elif gauge == 'landau_x_equiv':
        # Pure gauge chi(X, Y) = -beta * X * Y? Wait: on a torus, chi(X+2L1, Y) - chi(X,Y) = -2*beta*L1*Y.
        # Since beta * 2 * L1 = 2*pi * (p * L1 / q), if q | p*L1, chi is periodic in X mod 2*L1 up to 2*pi*Z ONLY if Y is integer!
        # Wait: Y IS integer! And in Y: chi(X, Y+2L2) - chi(X, Y) = -2*beta*L2*X in 2*pi*Z iff q | p*L2!
        assert (p * L2) % q == 0, "Requires q | p*L2 for periodic gauge transformation to Landau-x"
        for X in range(2 * L1):
            for Y in range(2 * L2):
                chi_grid[X, Y, :] = -beta * X * Y
    elif gauge == 'symmetric_equiv':
        assert (p * L1) % (2 * q) == 0 and (p * L2) % (2 * q) == 0 or ((p * L1) % q == 0 and (p * L2) % q == 0)
        # Note: -(beta/2)*X*Y has jump -beta*L1*Y = -pi*(p*L1/q)*Y; to be in 2*pi*Z for all integer Y we need 2q | p*L1 and 2q | p*L2!
        assert (p * L1) % (2 * q) == 0 and (p * L2) % (2 * q) == 0
        for X in range(2 * L1):
            for Y in range(2 * L2):
                chi_grid[X, Y, :] = -0.5 * beta * X * Y
    elif gauge == 'random_gauge':
        chi_grid = rng.uniform(0, 2 * np.pi, size=(2 * L1, 2 * L2, 2 * L3))
    else:
        raise ValueError(gauge)

    def theta(a, X, Y, Z):
        X0, Y0, Z0 = X % (2 * L1), Y % (2 * L2), Z % (2 * L3)
        base = beta * X0 if a == 1 else 0.0
        if a == 0:
            X1, Y1, Z1 = (X0 + 1) % (2 * L1), Y0, Z0
        elif a == 1:
            X1, Y1, Z1 = X0, (Y0 + 1) % (2 * L2), Z0
        else:
            X1, Y1, Z1 = X0, Y0, (Z0 + 1) % (2 * L3)
        return base + chi_grid[X1, Y1, Z1] - chi_grid[X0, Y0, Z0]

    def build_Fa(a, pi_p, pi_m, comp_dim):
        # F_a acts on ALL 8*L1*L2*L3 half-step sites, or directly compose Fz @ Fy @ Fx on BCC!
        # Let's compose along the 3 substeps directly from each BCC site:
        pass

    # Build Weyl (2N) and V* (8N) by tracing each BCC site through the 3 half-step hops
    W = np.zeros((2 * N, 2 * N), dtype=complex)
    A = np.zeros((4 * N, 4 * N), dtype=complex)
    B = np.zeros((4 * N, 4 * N), dtype=complex)
    for i, (X0, Y0, Z0) in enumerate(sites):
        for sx, sy, sz in SIGMAS:
            X1 = (X0 + sx) % (2 * L1)
            Y1 = (Y0 + sy) % (2 * L2)
            Z1 = (Z0 + sz) % (2 * L3)
            j = idx[(X1, Y1, Z1)]
            # Path A: x -> y -> z
            ph_xA = theta(0, X0, Y0, Z0) if sx == 1 else -theta(0, X0 - 1, Y0, Z0)
            ph_yA = theta(1, X1, Y0, Z0) if sy == 1 else -theta(1, X1, Y0 - 1, Z0)
            ph_zA = theta(2, X1, Y1, Z0) if sz == 1 else -theta(2, X1, Y1, Z0 - 1)
            ph_A = np.exp(1j * (ph_xA + ph_yA + ph_zA))
            # Path B: z -> y -> x
            ph_zB = theta(2, X0, Y0, Z0) if sz == 1 else -theta(2, X0, Y0, Z0 - 1)
            ph_yB = theta(1, X0, Y0, Z1) if sy == 1 else -theta(1, X0, Y0 - 1, Z1)
            ph_xB = theta(0, X0, Y1, Z1) if sx == 1 else -theta(0, X0 - 1, Y1, Z1)
            ph_B = np.exp(1j * (ph_zB + ph_yB + ph_xB))

            W[2*j:2*j+2, 2*i:2*i+2] += ph_A * weyl_P_sigma(sx, sy, sz)
            A[4*j:4*j+4, 4*i:4*i+4] += ph_A * weyl_P_sigma(sx, sy, sz, PI4L_P, PI4L_M)
            B[4*j:4*j+4, 4*i:4*i+4] += ph_B * weyl_P_sigma_rev(sx, sy, sz, PI4L_P, PI4L_M)

    S_blk = np.kron(np.eye(N, dtype=complex), S8)
    idx_fwd = np.concatenate([np.arange(8*m, 8*m+4) for m in range(N)])
    idx_bwd = np.concatenate([np.arange(8*m+4, 8*m+8) for m in range(N)])
    RD = np.zeros((8*N, 8*N), dtype=complex)
    RD[np.ix_(idx_bwd, idx_fwd)] = A
    RD[np.ix_(idx_fwd, idx_bwd)] = B
    Vstar = RD @ S_blk
    return W, Vstar


def circle_hausdorff(angles_a, angles_b):
    z1 = np.exp(1j * angles_a)
    z2 = np.exp(1j * angles_b)
    d12 = np.max(np.min(np.abs(z1[:, None] - z2[None, :]), axis=1))
    d21 = np.max(np.min(np.abs(z2[:, None] - z1[None, :]), axis=1))
    return float(max(d12, d21))


def main():
    out = {}
    out["plaquettes"] = check_bcc_plaquettes()
    print("Plaquettes:", out["plaquettes"])

    # P1.1: direct BCC Peierls on Weyl
    err_direct = test_direct_bcc_peierls_nonunitary()
    out["direct_weyl_nonunitary_err"] = err_direct
    print(f"Direct BCC Peierls Weyl ||W^dag W - I||_max = {err_direct:.6f}")

    # P1.2 & P1.3: Torus unitarity & gauge invariance (L1=L2=6, L3=2, p/q=1/3 -> 2q=6 divides 6)
    L1, L2, L3, p, q = 6, 6, 2, 1, 3
    gauges = ["landau_y", "landau_x_equiv", "symmetric_equiv", "random_gauge"]
    torus_eigs_W = {}
    torus_eigs_V = {}
    unitarity_W = {}
    unitarity_V = {}
    for g in gauges:
        W, V = halfstep_torus_weyl_and_Vstar(L1, L2, L3, p, q, gauge=g)
        unitarity_W[g] = float(np.max(np.abs(W.conj().T @ W - np.eye(len(W)))))
        unitarity_V[g] = float(np.max(np.abs(V.conj().T @ V - np.eye(len(V)))))
        torus_eigs_W[g] = np.sort(np.angle(np.linalg.eigvals(W)))
        torus_eigs_V[g] = np.sort(np.angle(np.linalg.eigvals(V)))
    out["torus_unitarity_W"] = unitarity_W
    out["torus_unitarity_V"] = unitarity_V
    gauge_diffs_W = {g: circle_hausdorff(torus_eigs_W["landau_y"], torus_eigs_W[g]) for g in gauges[1:]}
    gauge_diffs_V = {g: circle_hausdorff(torus_eigs_V["landau_y"], torus_eigs_V[g]) for g in gauges[1:]}
    out["gauge_diffs_W"] = gauge_diffs_W
    out["gauge_diffs_V"] = gauge_diffs_V
    print("Torus unitarity W:", unitarity_W)
    print("Torus unitarity V*:", unitarity_V)
    print("Gauge diffs W:", gauge_diffs_W)
    print("Gauge diffs V*:", gauge_diffs_V)

    # Verify exact equivalence between full BCC torus L1 x L2 x L3 and q-cell magnetic Bloch momenta!
    # On torus (2*L1, 0, 0), (2, 2, 0), (1, 1, 1):
    # Note: the torus periodicities are:
    # (2*L1, 0, 0) = (L1/q)*(2q, 0, 0) -> K1 in {2*pi*n1 / (L1/q) : n1 = 0..L1/q-1}
    # (0, 2*L2, 0) = L2*(2, 2, 0) - (L2/q)*(2q, 0, 0) -> wait: U2^{L2} has geometric phase?
    # Let's check: U2 shifts Y -> Y + 2*L2, gauge phase exp(i*2*beta*(2*1+...+2*L2)) = exp(i*2*beta*L2*(L2+1))!
    # Wait: 2*beta*L2*(L2+1) = Phi*L2*(L2+1). Since L2*(L2+1) is EVEN, and Phi = 2*pi*p/q, if q | L2, that's 2*pi*Z!
    # For general (L1, L2, L3) = (6, 6, 2), let's check which Bloch momenta K correspond to (2*L1,0,0), (0,2*L2,0), (0,0,2*L3)!
    # Let's express the torus Bravais vectors in the magnetic basis a_mag = [(2q,0,0), (2,2,0), (1,1,1)]:
    # v1 = (2*L1, 0, 0) = (L1/q) * a1_mag
    # v2 = (0, 2*L2, 0) = (-L2/q) * a1_mag + L2 * a2_mag
    # v3 = (0, 0, 2*L3) = (0) * a1_mag - L3 * a2_mag + 2*L3 * a3_mag
    # Check total magnetic phase of U1^{-L2} U2^{L2} = T_{(0, 2*L2, 0)} with phase?
    # Wait: U2^{L2} has geometric phase exp(i*beta*2*L2*(L2+1)). When q | L2, 2*beta*L2*(L2+1) in 2*pi*Z!
    # And for v3 = (0, 0, 2*L3): U2^{-L3} U3^{2*L3} has geom phase:
    # Let's evaluate _bloch_phase at r2 = -L3, r3 = 2*L3:
    # geom = beta * (2*(-L3)*(-L3+1) + 2*(-L3)*(2*L3) + 2*L3*(2*L3+1)//2)
    #      = beta * (2*L3^2 - 2*L3 - 4*L3^2 + L3*(2*L3+1)) = beta * (-L3) = -beta * L3!
    # Wait: at L3 = 2, -beta*L3 = -2*beta = -Phi != 0 mod 2*pi! That means periodic boundary conditions along Z (0,0,2*L3)
    # shift K3 by +beta/2? Wait: in _bloch_phase, K3*r3 + geom = (2*L3)*K3 - beta*L3 = 0 mod 2*pi -> K3 = beta/2 + 2*pi*n3/(2*L3)!
    # Let's verify this!
    n_k1 = L1 // q
    bloch_eigs_W = []
    bloch_eigs_V = []
    # For torus vectors (2*L1,0,0), (0,2*L2,0), (0,0,2*L3):
    # Condition psi(X + v_i) = psi(X):
    # v1: (L1/q)*K1 = 0 mod 2*pi
    # v2: (-L2/q)*K1 + L2*K2 + beta*2*L2*(L2+1) = 0 mod 2*pi
    # v3: -L3*K2 + 2*L3*K3 - beta*L3 = 0 mod 2*pi
    beta = np.pi * p / q
    # Check if 2*beta*L2*(L2+1) mod 2*pi == 0: for L2=6, q=3 -> 2*(pi/3)*6*7 = 28*pi = 0 mod 2*pi!
    for n1 in range(n_k1):
        K1 = 2 * np.pi * n1 / n_k1
        for n2 in range(L2):
            K2 = (2 * np.pi * n2 + (L2 / q) * K1 - 2 * beta * L2 * (L2 + 1)) / L2
            for n3 in range(2 * L3):
                K3 = (2 * np.pi * n3 + L3 * K2 + beta * L3) / (2 * L3)
                Wm = mag_bloch_weyl(p, q, K1, K2, K3)
                Vm = mag_bloch_Vstar(p, q, K1, K2, K3)
                bloch_eigs_W.append(np.angle(np.linalg.eigvals(Wm)))
                bloch_eigs_V.append(np.angle(np.linalg.eigvals(Vm)))
    bloch_eigs_W = np.sort(np.concatenate(bloch_eigs_W))
    bloch_eigs_V = np.sort(np.concatenate(bloch_eigs_V))
    assert len(bloch_eigs_W) == len(torus_eigs_W["landau_y"])
    bloch_match_W = circle_hausdorff(torus_eigs_W["landau_y"], bloch_eigs_W)
    bloch_match_V = circle_hausdorff(torus_eigs_V["landau_y"], bloch_eigs_V)
    out["bloch_vs_torus_W"] = bloch_match_W
    out["bloch_vs_torus_V"] = bloch_match_V
    print(f"Bloch vs full torus Hausdorff: Weyl = {bloch_match_W:.3e}, V* = {bloch_match_V:.3e}")

    # Test unitarity of mag_bloch_* across odd & even q, and test T1 V_L(A) T1^{-1} = V_R(A)^{-1}
    print("\nTesting Bloch unitarity and T1 intertwiner across q = 2, 3, 4, 5, 6, 8, 12:")
    intertwiner_errs = {}
    unitarity_bloch = {}
    for q_test in [2, 3, 4, 5, 6, 8, 12]:
        K1, K2, K3 = 0.37, 1.13, 0.79
        W = mag_bloch_weyl(1, q_test, K1, K2, K3)
        D4 = mag_bloch_dirac4(1, q_test, 0.35, K1, K2, K3)
        VL = mag_bloch_Vstar(1, q_test, K1, K2, K3, hand='L')
        VR = mag_bloch_Vstar(1, q_test, K1, K2, K3, hand='R')
        Ws, H_adj = mag_bloch_scattering(1, q_test, K1, K2, K3)
        T1_blk = np.kron(np.eye(q_test, dtype=complex), T1_8)
        int_err = float(np.max(np.abs(T1_blk @ VL @ T1_blk.conj().T - VR.conj().T)))
        intertwiner_errs[q_test] = int_err
        unitarity_bloch[q_test] = {
            "Weyl": float(np.max(np.abs(W.conj().T @ W - np.eye(len(W))))),
            "Dirac4": float(np.max(np.abs(D4.conj().T @ D4 - np.eye(len(D4))))),
            "Vstar": float(np.max(np.abs(VL.conj().T @ VL - np.eye(len(VL))))),
            "Scat": float(np.max(np.abs(Ws.conj().T @ Ws - np.eye(len(Ws))))),
        }
        print(f"  q={q_test:2d}: unitarity={max(unitarity_bloch[q_test].values()):.2e}, T1 intertwiner err={int_err:.2e}")
    out["unitarity_bloch"] = unitarity_bloch
    out["intertwiner_errs"] = intertwiner_errs

    with open("<local-path>", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
