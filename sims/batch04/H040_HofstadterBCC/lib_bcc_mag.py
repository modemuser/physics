"""Core library for H040_HofstadterBCC:
BCC lattice of the four links s_1..s_4, Peierls fluxes, magnetic Bloch matrices
for the 2-component Weyl, 4-component Dirac, 8-link combined V*, 16-component Dirac,
and 8-link scattering (Grover) walks.
"""
import numpy as np

# Four forward links in cube-side units (the working rules / spine/null-links.md)
S_FWD = 0.5 * np.array([
    [ 1,  1,  1],
    [ 1, -1, -1],
    [-1,  1, -1],
    [-1, -1,  1],
], dtype=float)
S_ALL = np.vstack([S_FWD, -S_FWD])  # 8 BCC nearest neighbors in {+-1/2}^3
SIGMAS = np.array([[sx, sy, sz] for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)], dtype=int)

# Pauli matrices and 2-component Weyl projectors
I2 = np.eye(2, dtype=complex)
SIGMA = [
    np.array([[0, 1], [1, 0]], dtype=complex),
    np.array([[0, -1j], [1j, 0]], dtype=complex),
    np.array([[1, 0], [0, -1]], dtype=complex),
]
# F_a(k_a) = cos(k_a/2) I2 + i sin(k_a/2) sigma_a = exp(i k_a sigma_a / 2)
# Projectors Pi_+^a (moves +1 half-step along a) and Pi_-^a (moves -1 half-step)
PI2_P = [0.5 * (I2 + s) for s in SIGMA]
PI2_M = [0.5 * (I2 - s) for s in SIGMA]

# 4-component quaternion left/right multiplication matrices (lib91 / lib58 convention)
Lx = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]], dtype=float)
Ly = np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]], dtype=float)
Lz = np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]], dtype=float)
L_MATS = [Lx, Ly, Lz]

Rx = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]], dtype=float)
Ry = np.array([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]], dtype=float)
Rz = np.array([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]], dtype=float)
R_MATS = [Rx, Ry, Rz]

I4 = np.eye(4, dtype=complex)
PI4L_P = [0.5 * (I4 - 1j * La) for La in L_MATS]
PI4L_M = [0.5 * (I4 + 1j * La) for La in L_MATS]
PI4R_P = [0.5 * (I4 - 1j * Ra) for Ra in R_MATS]
PI4R_M = [0.5 * (I4 + 1j * Ra) for Ra in R_MATS]

S8 = np.ones((8, 8), dtype=complex) / 4.0 - np.eye(8, dtype=complex)
REV = np.kron(np.array([[0, 1], [1, 0]], dtype=complex), np.eye(4, dtype=complex))

# Intertwiner T1 from CRY-617: T2 = L_{wbar} C, T1 = -S8 T2
# Let's build quaternion conjugation C and L_{wbar} with wbar = (1, -1, -1, -1)/2
def _qmul(p, q):
    a0,a1,a2,a3 = p; b0,b1,b2,b3 = q
    return np.array([
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ], dtype=float)

_C4 = np.diag([1.0, -1.0, -1.0, -1.0])
_wbar = 0.5 * np.array([1.0, -1.0, -1.0, -1.0])
_Lwbar = np.column_stack([_qmul(_wbar, np.eye(4)[:, j]) for j in range(4)])
T2_BLOCK = _Lwbar @ _C4
T2_8 = np.kron(np.eye(2), T2_BLOCK)
T1_8 = (-S8 @ T2_8).real.astype(complex)


def weyl_P_sigma(sx, sy, sz, pi_p=PI2_P, pi_m=PI2_M):
    """Transition matrix Pi_{sz}^z Pi_{sy}^y Pi_{sx}^x for step (sx, sy, sz)."""
    Px = pi_p[0] if sx == 1 else pi_m[0]
    Py = pi_p[1] if sy == 1 else pi_m[1]
    Pz = pi_p[2] if sz == 1 else pi_m[2]
    return Pz @ Py @ Px


def weyl_P_sigma_rev(sx, sy, sz, pi_p=PI4L_P, pi_m=PI4L_M):
    """Reversed-order matrix Pi_{sx}^x Pi_{sy}^y Pi_{sz}^z (backward block B)."""
    Px = pi_p[0] if sx == 1 else pi_m[0]
    Py = pi_p[1] if sy == 1 else pi_m[1]
    Pz = pi_p[2] if sz == 1 else pi_m[2]
    return Px @ Py @ Pz


def _bloch_decomp(X, Y, Z, q):
    """Decompose BCC integer half-step vertex (X, Y, Z) (X=Y=Z mod 2) into
    r1*(2q,0,0) + r2*(2,2,0) + r3*(1,1,1) + (2m,0,0) with m in 0..q-1."""
    r3 = Z
    r2 = (Y - Z) // 2
    diff = (X - Y) // 2
    m = diff % q
    r1 = (diff - m) // q
    return m, r1, r2, r3


def _bloch_phase(r1, r2, r3, beta, K1, K2, K3):
    """Exact phase from U1^{q r1} U2^{r2} U3^{r3} in Landau-y gauge (theta_y = beta * X)."""
    # U2: psi(X+2, Y+2, Z) = exp(i K2 + i 2*beta*(Y+2)) psi(X, Y, Z)
    # U3: psi(X+1, Y+1, Z+1) = exp(i K3 + i beta*(Y+1)) psi(X, Y, Z)
    # U1^q: psi(X+2q, Y, Z) = exp(i K1) psi(X, Y, Z)
    geom = beta * (2 * r2 * (r2 + 1) + 2 * r2 * r3 + (r3 * (r3 + 1)) // 2)
    return np.exp(1j * (K1 * r1 + K2 * r2 + K3 * r3 + geom))


def mag_bloch_weyl(p, q, K1, K2, K3, hand='L'):
    """Exact 2q x 2q magnetic Bloch unitary for the 2-component Weyl walk on Lambda_BCC
    with BCC rhombic plaquette flux Phi = 2*pi*p/q (half-step flux beta = Phi/2 = pi*p/q).
    Landau-y gauge: theta_x = 0, theta_z = 0, theta_y(X,Y,Z) = beta * X.
    """
    beta = np.pi * p / q
    dim = 2 * q
    U = np.zeros((dim, dim), dtype=complex)
    # Sign of sigma_a: L uses exp(i k_a sigma_a/2) -> Pi_+ moves +1 (phase e^{+ik/2})
    # Wait: in momentum space F_a = cos(k_a/2) + i sin(k_a/2) sigma_a = e^{ik_a/2} Pi_+ + e^{-ik_a/2} Pi_-
    # Wait: if psi(x) = e^{i k.x}, then (T_{+1} psi)(x) = psi(x - e_a/2) = e^{-ik_a/2} psi(x)!
    # That only flips k -> -k, keeping spectrum identical; let's match lib58/CRY-636:
    # W_L(k) = exp(i kz sz/2) exp(i ky sy/2) exp(i kx sx/2)
    # Let's use Pi_+ shifts +1 (so T_{+1} has e^{-ik/2}, wait: let's match c2_landau: Pi_+ shifts X->X+1 with +beta*X)
    pi_p, pi_m = (PI2_P, PI2_M) if hand == 'L' else (PI2_M, PI2_P)
    for m_src in range(q):
        X0, Y0, Z0 = 2 * m_src, 0, 0
        for sx, sy, sz in SIGMAS:
            X1, Y1, Z1 = X0 + sx, Y0 + sy, Z0 + sz
            m_dst, r1, r2, r3 = _bloch_decomp(X1, Y1, Z1, q)
            # In F_z F_y F_x: F_x moves X0 -> X0 + sx, then F_y moves Y0 -> Y0 + sy at X1 = X0 + sx
            # Hop Y0 -> Y0 + sy picks up exp(i * sy * beta * X1)
            link_ph = np.exp(1j * sy * beta * X1)
            bloch_ph = _bloch_phase(r1, r2, r3, beta, K1, K2, K3)
            # psi(X_dst) = bloch_ph * psi(m_dst, 0, 0), so contribution to (U psi)(m_dst) from m_src:
            # Wait: (U psi)(X1) gets link_ph * P * psi(X0). Since X1 = R + m_dst, psi(X1) = bloch_ph * psi(m_dst),
            # therefore psi_new(m_dst) = bloch_ph^{-1} * link_ph * P * psi(m_src)!
            U[2*m_dst:2*m_dst+2, 2*m_src:2*m_src+2] += np.conj(bloch_ph) * link_ph * weyl_P_sigma(sx, sy, sz, pi_p, pi_m)
    return U


def mag_bloch_dirac4(p, q, m_angle, K1, K2, K3):
    """Exact 4q x 4q magnetic Bloch unitary for the 4-component Dirac walk (Raynal/Bisio):
    W_D(m) = [[cos(m) W_L, i sin(m) I], [i sin(m) I, cos(m) W_L^dagger]].
    """
    WL = mag_bloch_weyl(p, q, K1, K2, K3, hand='L')
    WR = WL.conj().T
    I = np.eye(2 * q, dtype=complex)
    c, s = np.cos(m_angle), np.sin(m_angle)
    return np.block([[c * WL, 1j * s * I], [1j * s * I, c * WR]])


def mag_bloch_Vstar(p, q, K1, K2, K3, hand='L'):
    """Exact 8q x 8q magnetic Bloch unitary for the combined 8-link walk V* on Lambda_BCC."""
    beta = np.pi * p / q
    if hand == 'L':
        pi_p, pi_m = PI4L_P, PI4L_M
    else:
        pi_p, pi_m = PI4R_P, PI4R_M
    n = 4 * q
    A = np.zeros((n, n), dtype=complex)
    B = np.zeros((n, n), dtype=complex)
    for m_src in range(q):
        X0, Y0, Z0 = 2 * m_src, 0, 0
        for sx, sy, sz in SIGMAS:
            X1, Y1, Z1 = X0 + sx, Y0 + sy, Z0 + sz
            m_dst, r1, r2, r3 = _bloch_decomp(X1, Y1, Z1, q)
            bloch_ph = _bloch_phase(r1, r2, r3, beta, K1, K2, K3)
            # In A = F_z F_y F_x: F_y acts at X = X0 + sx = X1 -> link phase exp(i sy beta X1)
            link_A = np.exp(1j * sy * beta * X1)
            # In B = F_x F_y F_z: F_y acts BEFORE F_x, i.e. at X = X0 -> link phase exp(i sy beta X0)!
            link_B = np.exp(1j * sy * beta * X0)
            A[4*m_dst:4*m_dst+4, 4*m_src:4*m_src+4] += np.conj(bloch_ph) * link_A * weyl_P_sigma(sx, sy, sz, pi_p, pi_m)
            B[4*m_dst:4*m_dst+4, 4*m_src:4*m_src+4] += np.conj(bloch_ph) * link_B * weyl_P_sigma_rev(sx, sy, sz, pi_p, pi_m)
    S_blk = np.kron(np.eye(q, dtype=complex), S8)
    # Reorder between site-interleaved (8*m + comp) and block-split (A on 0..4q, B on 4q..8q)
    # Build directly in site-interleaved order: [fwd_4(m), back_4(m)]
    # In block-split order: D = diag(A, B), Rev swaps 0..4q and 4q..8q
    idx_fwd = np.concatenate([np.arange(8*m, 8*m+4) for m in range(q)])
    idx_bwd = np.concatenate([np.arange(8*m+4, 8*m+8) for m in range(q)])
    RD = np.zeros((8*q, 8*q), dtype=complex)
    RD[np.ix_(idx_bwd, idx_fwd)] = A
    RD[np.ix_(idx_fwd, idx_bwd)] = B
    return RD @ S_blk


def mag_bloch_scattering(p, q, K1, K2, K3):
    """Exact 8q x 8q magnetic Bloch unitary for the BCC scattering (Grover) walk
    with direct Peierls phases on the 8 BCC links (flip-flop shift T(A) S8).
    Landau-y gauge straight-line integral: theta(x, x + s) = B * (x_1 + s_1/2) * s_2.
    In half-step integer coords X = 2x, B = 2 Phi = 4 beta: theta = beta * (X0 + sx/2) * sy.
    """
    beta = np.pi * p / q
    # Note: straight-line integral B*(x1 + u1/2)*u2 with x1 = X0/2, u1 = sx/2, u2 = sy/2, B = 4*beta
    # gives 4*beta * (X0/2 + sx/4) * (sy/2) = beta * (X0 + sx/2) * sy!
    # Check flux around rhombus: B*(u1 v2 - v1 u2) = 4*beta * (sx*ty - sy*tx)/4 = beta*(sx*ty - sy*tx) in {0, +-2*beta} = {0, +-Phi}!
    T = np.zeros((8 * q, 8 * q), dtype=complex)
    H_adj = np.zeros((q, q), dtype=complex)
    for m_src in range(q):
        X0, Y0, Z0 = 2 * m_src, 0, 0
        for ell, (sx, sy, sz) in enumerate(SIGMAS):
            X1, Y1, Z1 = X0 + sx, Y0 + sy, Z0 + sz
            m_dst, r1, r2, r3 = _bloch_decomp(X1, Y1, Z1, q)
            bloch_ph = _bloch_phase(r1, r2, r3, beta, K1, K2, K3)
            link_ph = np.exp(1j * beta * (X0 + 0.5 * sx) * sy)
            # Flip-flop shift maps link ell = (sx, sy, sz) to opposite link ell_bar = (-sx, -sy, -sz) = 7 - ell
            ell_bar = 7 - ell
            T[8 * m_dst + ell_bar, 8 * m_src + ell] += np.conj(bloch_ph) * link_ph
            H_adj[m_dst, m_src] += np.conj(bloch_ph) * link_ph
    S_blk = np.kron(np.eye(q, dtype=complex), S8)
    return T @ S_blk, H_adj / 8.0
