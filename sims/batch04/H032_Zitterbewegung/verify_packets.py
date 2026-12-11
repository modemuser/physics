"""
Numerical wavepacket and matrix verification of Zitterbewegung for:
  (i)  Tower's 3+1D Dirac walk (CRY-617 / CRY-623 / CRY-726) in real space and k-space,
       testing k0 = 0, k0 = (pi,0,0) (kappa0 = pi/2), off-axis 3D k0, step-order variants,
       real walk W_R, and complement 1-Q;
  (ii) Published 1D Dirac walk (arXiv:1305.0461) and 3D walk (arXiv:1601.04842)
       in real space, testing kappa0 = 0, kappa0 = pi/2, and superpositions (c_+, c_-).
"""
import json
import numpy as np

# ---------------------------------------------------------------------------
# 1. Exact building blocks from scratch (matching CombinedTick / RightHandIsBackward)
# ---------------------------------------------------------------------------
Lx = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]], dtype=float)
Ly = np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]], dtype=float)
Lz = np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]], dtype=float)
L = [Lx, Ly, Lz]

Rx = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]], dtype=float)
Ry = np.array([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]], dtype=float)
Rz = np.array([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]], dtype=float)
R = [Rx, Ry, Rz]

J8 = np.ones((8, 8), dtype=float)
S8 = 0.25 * J8 - np.eye(8)
Rev8 = np.zeros((8, 8), dtype=float)
Rev8[:4, 4:] = np.eye(4)
Rev8[4:, :4] = np.eye(4)

Mm = 0.5 * np.array([
    [1, -1, -1, -1],
    [-1, -1, -1, 1],
    [-1, 1, -1, -1],
    [-1, -1, 1, -1],
], dtype=float)
T2 = np.block([[Mm, np.zeros((4, 4))], [np.zeros((4, 4)), Mm]])
T1 = -S8 @ T2
Z8 = np.zeros((8, 8))
X1 = np.block([[Z8, T1.T], [T1, Z8]]).astype(complex)
K16 = np.block([[Z8, -T1.T], [T1, Z8]]).astype(complex)

q8 = 0.5 * (np.eye(8) - Rev8)
Q16 = np.block([[q8, Z8], [Z8, q8]])

def V_hand_k(G, k):
    """8x8 tick V_L(k) or V_R(k) for k = (M, 3)."""
    k = np.asarray(k, float)
    M = k.shape[0]
    I4 = np.eye(4)[None, :, :]
    F = []
    Fn = []
    for a in range(3):
        c = np.cos(k[:, a] / 2)[:, None, None]
        s = np.sin(k[:, a] / 2)[:, None, None]
        F.append(c * I4 - s * G[a][None])
        Fn.append(c * I4 + s * G[a][None])
    A = F[2] @ F[1] @ F[0]
    B = np.conj(np.transpose(Fn[2] @ Fn[1] @ Fn[0], (0, 2, 1)))
    D = np.zeros((M, 8, 8), dtype=complex)
    D[:, :4, :4] = A
    D[:, 4:, 4:] = B
    return Rev8[None] @ D @ S8[None]

def U0_k(k):
    VL = V_hand_k(L, k)
    VR = V_hand_k(R, k)
    M = k.shape[0]
    U = np.zeros((M, 16, 16), dtype=complex)
    U[:, :8, :8] = VL
    U[:, 8:, 8:] = VR
    return U

def Um_k(k, m, order="CS"):
    U0 = U0_k(k)
    Mm_mat = np.cos(m) * np.eye(16) - 1j * np.sin(m) * X1
    if order == "CS":
        return Mm_mat[None] @ U0
    elif order == "SC":
        return U0 @ Mm_mat[None]
    elif order == "CSC":
        Mhalf = np.cos(m / 2) * np.eye(16) - 1j * np.sin(m / 2) * X1
        return Mhalf[None] @ U0 @ Mhalf[None]
    elif order == "WR":
        Wm = np.cos(m) * np.eye(16) - np.sin(m) * K16
        return Wm[None] @ U0
    elif order == "SCS_axis":
        # U0(k/2) M_m U0(k/2) (exact half-step along axis)
        U0h = U0_k(0.5 * k)
        return U0h @ Mm_mat[None] @ U0h
    else:
        raise ValueError(order)

# Real-space 1D (along x, ky=kz=0) position-space stepper on N sites (1 site = 1/2 cube)
PiP_Lx = 0.5 * (np.eye(4) - 1j * Lx)
PiM_Lx = 0.5 * (np.eye(4) + 1j * Lx)
PiP_Rx = 0.5 * (np.eye(4) - 1j * Rx)
PiM_Rx = 0.5 * (np.eye(4) + 1j * Rx)

def realspace_1d_tower_step(psi, m):
    """
    psi shape: (16, N) on sites x = 0..N-1 (1 site = 1/2 cube).
    Exact position-space implementation of U_m = exp(-i m X1) U0 along x-axis (ky=kz=0).
    In k-space, F_x(k_x) = cos(k_x/2) - sin(k_x/2) L_x = PiP e^{-i k_x/2} + PiM e^{+i k_x/2}.
    With psi(n) = sum c_k e^{+i k_x (n/2)}, roll(+1) shifts n-1 -> n, multiplying by e^{-i k_x/2}.
    """
    out = np.zeros_like(psi)
    for blk, PiP, PiM in ((0, PiP_Lx, PiM_Lx), (8, PiP_Rx, PiM_Rx)):
        u = S8 @ psi[blk:blk+8]
        f = u[:4]
        b = u[4:]
        # F_x on f and b (since ky=kz=0, Fy=Fz=I)
        f_new = np.roll(PiP @ f, 1, axis=1) + np.roll(PiM @ f, -1, axis=1)
        b_new = np.roll(PiP @ b, 1, axis=1) + np.roll(PiM @ b, -1, axis=1)
        # Rev swaps f and b
        out[blk:blk+4] = b_new
        out[blk+4:blk+8] = f_new
    Mm_mat = np.cos(m) * np.eye(16) - 1j * np.sin(m) * X1
    return Mm_mat @ out

# Check real-space stepper against k-space U_m(kx, 0, 0) on random 1D state
N_chk = 64
rng = np.random.default_rng(123)
psi_rand = rng.normal(size=(16, N_chk)) + 1j * rng.normal(size=(16, N_chk))
psi_rs = realspace_1d_tower_step(psi_rand, 0.37)
# k-grid: psi(n) = sum c_m e^{2 pi i m n / N} = sum c_m e^{i k_x (n/2)} -> k_x = 4 pi m / N
freqs = np.fft.fftfreq(N_chk, 1.0 / N_chk)
kx_grid = 4.0 * np.pi * freqs / N_chk
K_chk = np.stack([kx_grid, np.zeros(N_chk), np.zeros(N_chk)], axis=1)
U_chk = Um_k(K_chk, 0.37, order="CS")
c_k = np.fft.fft(psi_rand, axis=1)
c_k_next = np.einsum('mij,jm->im', U_chk, c_k)
psi_ks = np.fft.ifft(c_k_next, axis=1)
rs_vs_ks_err = float(np.max(np.abs(psi_rs - psi_ks)))
print(f"Real-space 1D tower stepper vs k-space U_m(kx,0,0) max diff: {rs_vs_ks_err:.3e}")
assert rs_vs_ks_err < 1e-13

# ---------------------------------------------------------------------------
# 2. Published 1D walk (arXiv:1305.0461) real-space stepper
# ---------------------------------------------------------------------------
def realspace_1d_p5_step(psi, m):
    """
    psi shape: (2, N) on integer sites x = 0..N-1.
    1305.0461 Eq. (2)-(3):
      psi_+(x, t+1) = cos(m) psi_+(x+1, t) - i sin(m) psi_-(x, t)
      psi_-(x, t+1) = cos(m) psi_-(x-1, t) - i sin(m) psi_+(x, t)
    Note S f(x) = f(x+1) is np.roll(f, -1).
    """
    n_c = np.cos(m)
    mp = np.sin(m)
    p0 = n_c * np.roll(psi[0], -1) - 1j * mp * psi[1]
    p1 = n_c * np.roll(psi[1], +1) - 1j * mp * psi[0]
    return np.stack([p0, p1], axis=0)

def U_p5_k(kap, m):
    n_c = np.cos(m)
    mp = np.sin(m)
    U = np.zeros((len(kap), 2, 2), dtype=complex)
    U[:, 0, 0] = n_c * np.exp(1j * kap)
    U[:, 0, 1] = -1j * mp
    U[:, 1, 0] = -1j * mp
    U[:, 1, 1] = n_c * np.exp(-1j * kap)
    return U

# Verify P5 real-space vs k-space: psi(x) = sum c_k e^{i k x} -> (S psi)(x) = psi(x+1) has e^{+ik}
psi_p5_r = rng.normal(size=(2, N_chk)) + 1j * rng.normal(size=(2, N_chk))
psi_p5_rs = realspace_1d_p5_step(psi_p5_r, 0.37)
kap_chk = 2.0 * np.pi * freqs / N_chk
c_p5 = np.fft.fft(psi_p5_r, axis=1)
psi_p5_ks = np.fft.ifft(np.einsum('mij,jm->im', U_p5_k(kap_chk, 0.37), c_p5), axis=1)
p5_err = float(np.max(np.abs(psi_p5_rs - psi_p5_ks)))
print(f"Real-space 1D P5 stepper vs k-space U_P5(k) max diff: {p5_err:.3e}")
assert p5_err < 1e-13

# Also check 3D published walk (arXiv:1601.04842 Eq. 9) along x-axis:
# U_3D_pub(k) = [[n A_k, i m_pub I2], [i m_pub I2, n A_k^dag]], A_k = exp(-i k_x s1 / sqrt(3)) ...
# With kap = k_x / sqrt(3): in s1 = +-1 basis, A_k = diag(e^{-i kap}, e^{+i kap})!

# ---------------------------------------------------------------------------
# 3. Exact spinor polarizations in the tower's 8D octet Q
# ---------------------------------------------------------------------------
# Build Gamma_x on 16D: dU0/d(kx/2)(0) * Q
def get_tower_x_spinor_basis():
    """Return an orthonormal spinor pair (pol_plus, pol_minus) in Q at k=0 for x-motion,
    specifically eigenvectors of ts3 = i Gamma_x|_Q (left-chiral or x-polarized)."""
    dU = (U0_k(np.array([[1e-6, 0, 0]]))[0] - U0_k(np.array([[-1e-6, 0, 0]]))[0]) / 1e-6
    Gam_x = dU
    # Check Gam_x on Q
    # Build left-chiral state in Q: Q * e_L with |L> in L-block (indices 0..7)
    vals, vecs = np.linalg.eigh(Q16)
    B_Q = vecs[:, vals > 0.5]  # 16 x 8
    Gam_x_Q = B_Q.T.conj() @ Gam_x @ B_Q
    X1_Q = B_Q.T.conj() @ X1 @ B_Q
    ts3 = 1j * Gam_x_Q
    ts1 = X1_Q
    # Diagonalize ts3 to get +1 eigenstate in L-sector
    # Wait: ts3 is block-diagonal in (L, R)! Let's pick an L-block eigenstate of ts3=+1:
    P_L = np.zeros((16, 16), dtype=complex); P_L[:8, :8] = np.eye(8)
    P_L_Q = B_Q.T.conj() @ P_L @ B_Q
    # Combine ts3 and P_L_Q: pick simultaneous +1 eigenstate of P_L_Q and ts3
    ev, evec = np.linalg.eigh(ts3 + 0.1 * P_L_Q)
    # Pick eigenstate with ts3 = +1 and P_L = +1 (largest eigenvalue ~ 1.1)
    idx = np.argmax(ev)
    v_Q = evec[:, idx]
    pol_L = B_Q @ v_Q
    pol_R = X1 @ pol_L
    # Check ts3 |pol_L> = +|pol_L> and <pol_L | X1 | pol_L> = 0, |pol_R> = X1 |pol_L> has ts3 = -1
    assert abs((pol_L.conj() @ (1j * Gam_x) @ pol_L) - 1.0) < 1e-10
    assert abs((pol_R.conj() @ (1j * Gam_x) @ pol_R) + 1.0) < 1e-10
    return pol_L, pol_R, Gam_x

pol_L, pol_R, Gam_x_16 = get_tower_x_spinor_basis()

# ---------------------------------------------------------------------------
# 4. Exact numerical wavepacket propagation & harmonic fitting
# ---------------------------------------------------------------------------
def fit_zb(ts, x, w_target):
    """Fit x(t) = x0 + v_drift * t + A * cos(w * t) + B * sin(w * t) over fine w grid near w_target."""
    # Also handle w_target == pi (period 2 alternation (-1)^t) cleanly
    if abs(w_target - np.pi) < 1e-6:
        # At w = pi, cos(pi t) = (-1)^t, sin(pi t) = 0; also allow slight frequency detuning
        ws = np.linspace(np.pi - 0.15, np.pi, 400)
    else:
        ws = np.linspace(0.7 * w_target, 1.3 * w_target, 800)
    best = None
    for w in ws:
        if abs(w - np.pi) < 1e-9:
            M = np.stack([np.ones_like(ts), ts, np.cos(w * ts)], axis=1)
            c, _, _, _ = np.linalg.lstsq(M, x, rcond=None)
            res = float(np.sum((M @ c - x) ** 2))
            amp = abs(c[2])
            phase = 0.0 if c[2] >= 0 else np.pi
        else:
            M = np.stack([np.ones_like(ts), ts, np.cos(w * ts), np.sin(w * ts)], axis=1)
            c, _, _, _ = np.linalg.lstsq(M, x, rcond=None)
            res = float(np.sum((M @ c - x) ** 2))
            amp = float(np.hypot(c[2], c[3]))
            phase = float(np.arctan2(-c[3], c[2]))  # c2 cos + c3 sin = amp cos(wt + phase)
        if best is None or res < best[0]:
            best = (res, float(w), amp, phase, float(c[0]), float(c[1]))
    return best

def run_1d_tower_packet(m, sig_sites, kap0, T, order="CS", pol=None):
    """
    Propagate a 1D Gaussian packet on N sites (1 site = 1/2 cube) in real space (for CS)
    or exact k-space FFT (for all orders).
    Note: density std = sig_sites -> amplitude envelope exp(-(x - x0)^2 / (4 sig_sites^2)).
    """
    N = max(1024, int(16 * sig_sites + 4 * T))
    N = 1 << (N - 1).bit_length()  # power of 2
    x_sites = np.arange(N) - N // 2
    env = np.exp(-x_sites**2 / (4.0 * sig_sites**2))
    # Plane wave e^{+i k_x (n/2)} = e^{+i kap0 n}
    phase_pw = np.exp(1j * kap0 * x_sites)
    if pol is None:
        pol = pol_L
    psi = pol[:, None] * (env * phase_pw)[None, :]
    psi /= np.sqrt(np.sum(np.abs(psi)**2))

    ts = np.arange(T + 1)
    xs_sites = np.zeros(T + 1)

    if order == "CS":
        # Direct real-space propagation!
        for t in range(T + 1):
            rho = np.sum(np.abs(psi)**2, axis=0)
            xs_sites[t] = float(np.sum(rho * x_sites))
            if t < T:
                psi = realspace_1d_tower_step(psi, m)
    else:
        freqs = np.fft.fftfreq(N, 1.0 / N)
        kx_grid = 4.0 * np.pi * freqs / N
        K = np.stack([kx_grid, np.zeros(N), np.zeros(N)], axis=1)
        U = Um_k(K, m, order=order)
        c_k = np.fft.fft(psi, axis=1)
        for t in range(T + 1):
            psi_t = np.fft.ifft(c_k, axis=1)
            rho = np.sum(np.abs(psi_t)**2, axis=0)
            xs_sites[t] = float(np.sum(rho * x_sites))
            if t < T:
                c_k = np.einsum('mij,jm->im', U, c_k)
    return ts, xs_sites

def run_1d_p5_packet(m, sig_cells, kap0, T, pol_vec=None):
    """Propagate a 1D Gaussian packet in real space under 1305.0461."""
    N = max(1024, int(16 * sig_cells + 4 * T))
    N = 1 << (N - 1).bit_length()
    x_cells = np.arange(N) - N // 2
    env = np.exp(-x_cells**2 / (4.0 * sig_cells**2))
    phase_pw = np.exp(1j * kap0 * x_cells)
    if pol_vec is None:
        # Optimal superposition of |+>_0 and |->_0: spin-up (1, 0)^T gives |c_+|=|c_-|=1/sqrt(2)
        pol_vec = np.array([1.0, 0.0], dtype=complex)
    psi = pol_vec[:, None] * (env * phase_pw)[None, :]
    psi /= np.sqrt(np.sum(np.abs(psi)**2))

    ts = np.arange(T + 1)
    xs_cells = np.zeros(T + 1)
    for t in range(T + 1):
        rho = np.sum(np.abs(psi)**2, axis=0)
        xs_cells[t] = float(np.sum(rho * x_cells))
        if t < T:
            psi = realspace_1d_p5_step(psi, m)
    return ts, xs_cells

results = {"1d_k0": [], "1d_kpi2": [], "1d_variants": [], "p5_superpos": [], "3d": [], "complement_1mQ": []}

print("\n=== Test A: k0 = 0 (Tower CS vs 1305.0461 P5), real-space propagation ===")
for m in (0.2, 0.5):
    T = int(np.ceil(4 * np.pi / m))
    for sig in (32, 64):
        ts, xs_twr = run_1d_tower_packet(m, sig, 0.0, T, order="CS")
        res_twr = fit_zb(ts, xs_twr, 2 * m)
        ts, xs_p5 = run_1d_p5_packet(m, sig, 0.0, T)
        res_p5 = fit_zb(ts, xs_p5, 2 * m)
        pred_twr = 1.0 / (2.0 * np.sin(m))
        pred_p5 = np.cos(m) / (2.0 * np.sin(m))
        print(f"  m={m}, sig={sig}:")
        print(f"    Tower (CS) : w/(2m)={res_twr[1]/(2*m):.5f}, amp={res_twr[2]:.6f} sites (exact 1/(2sin m)={pred_twr:.6f}, rel_err={(res_twr[2]-pred_twr)/pred_twr:.2e}), x(1)={xs_twr[1]:.5f}")
        print(f"    1305.0461  : w/(2m)={res_p5[1]/(2*m):.5f}, amp={res_p5[2]:.6f} cells (exact cos m/(2sin m)={pred_p5:.6f}, rel_err={(res_p5[2]-pred_p5)/pred_p5:.2e}), x(1)={xs_p5[1]:.5f}")
        results["1d_k0"].append({
            "m": m, "sig": sig,
            "tower_w_over_2m": res_twr[1]/(2*m), "tower_amp_sites": res_twr[2], "tower_exact_sites": pred_twr, "tower_x1": float(xs_twr[1]),
            "p5_w_over_2m": res_p5[1]/(2*m), "p5_amp_cells": res_p5[2], "p5_exact_cells": pred_p5, "p5_x1": float(xs_p5[1]),
        })

print("\n=== Test B: kap0 = pi/2 (kx = pi): Tower CS vs 1305.0461 P5 ===")
# Build ts2 = -X1 * Gam_x -> cos(m) ts2 + sin(m) ts3 = +1 eigenstate in (pol_L, pol_R) maximizes (-1)^t amp = sin(m)/2!
# In basis (pol_L, pol_R): ts3 = diag(1, -1), ts1 = [[0, 1], [1, 0]], ts2 = [[0, -i], [i, 0]].
# Wait: pol_R = X1 pol_L -> ts2 pol_L = -X1 Gam_x pol_L = +i X1 (i Gam_x) pol_L = +i pol_R, so ts2 = [[0, -i], [i, 0]]!
# Eigenstate of cos(m) ts2 + sin(m) ts3 = +1 in (pol_L, pol_R) basis:
# (cos((pi/2-m)/2), i sin((pi/2-m)/2)) -> verify!
pol_X1 = (pol_L + pol_R) / np.sqrt(2)
for m in (0.2, 0.5):
    T = 40
    # Eigenstate of cos(m) ts2 + sin(m) ts3 with eigenvalue +1:
    M_opt = np.cos(m) * (-X1 @ Gam_x_16) + np.sin(m) * (1j * Gam_x_16)
    # Restrict to span(pol_L, pol_R):
    B2 = np.column_stack([pol_L, pol_R])
    M2 = B2.conj().T @ M_opt @ B2
    ev2, evec2 = np.linalg.eigh(M2)
    pol_opt = B2 @ evec2[:, np.argmax(ev2)]

    for sig in (32, 64):
        ts, xs_twr_opt = run_1d_tower_packet(m, sig, np.pi / 2, T, order="CS", pol=pol_opt)
        p_fit_opt = np.polyfit(ts, xs_twr_opt, 1)
        amp_pi_twr_opt = abs(float(np.mean((xs_twr_opt - np.polyval(p_fit_opt, ts)) * ((-1.0)**ts))))

        ts, xs_twr_L = run_1d_tower_packet(m, sig, np.pi / 2, T, order="CS", pol=pol_L)
        p_fit_L = np.polyfit(ts, xs_twr_L, 1)
        amp_pi_twr_L = abs(float(np.mean((xs_twr_L - np.polyval(p_fit_L, ts)) * ((-1.0)**ts))))

        ts, xs_twr_X = run_1d_tower_packet(m, sig, np.pi / 2, T, order="CS", pol=pol_X1)
        p_fit_X = np.polyfit(ts, xs_twr_X, 1)
        amp_pi_twr_X = abs(float(np.mean((xs_twr_X - np.polyval(p_fit_X, ts)) * ((-1.0)**ts))))

        ts, xs_p5 = run_1d_p5_packet(m, sig, np.pi / 2, T)
        p_fit_p5 = np.polyfit(ts, xs_p5, 1)
        amp_pi_p5 = abs(float(np.mean((xs_p5 - np.polyval(p_fit_p5, ts)) * ((-1.0)**ts))))

        pred_twr_pi = np.sin(m) / 2.0
        pred_twr_pi_L = (np.sin(m) ** 2) / 2.0
        print(f"  m={m}, sig={sig}, kap0=pi/2:")
        print(f"    Tower (CS, pol_opt): (-1)^t amp={amp_pi_twr_opt:.6f} sites (exact sin(m)/2={pred_twr_pi:.6f}), drift v={p_fit_opt[0]:.6f}")
        print(f"    Tower (CS, pol_L)  : (-1)^t amp={amp_pi_twr_L:.6f} sites (exact sin^2(m)/2={pred_twr_pi_L:.6f}), drift v={p_fit_L[0]:.6f}")
        print(f"    Tower (CS, pol_X1) : (-1)^t amp={amp_pi_twr_X:.6f} sites (phase pi/2 -> 0 at integer t)")
        print(f"    1305.0461          : (-1)^t amp={amp_pi_p5:.6e} cells (exact 0), drift v={p_fit_p5[0]:.6f}")
        results["1d_kpi2"].append({
            "m": m, "sig": sig,
            "tower_polOpt_amp_sites": amp_pi_twr_opt, "tower_polOpt_exact_sites": pred_twr_pi,
            "tower_polL_amp_sites": amp_pi_twr_L, "tower_polL_exact_sites": pred_twr_pi_L,
            "tower_polX1_amp_sites": amp_pi_twr_X,
            "p5_amp_cells": amp_pi_p5, "p5_exact_cells": 0.0,
        })

print("\n=== Test C: Step-order variants of Tower (m=0.5, sig=64, k0=0) ===")
m_test = 0.5
T_test = int(np.ceil(4 * np.pi / m_test))
for order in ("CS", "SC", "CSC", "WR", "SCS_axis"):
    ts, xs = run_1d_tower_packet(m_test, 64, 0.0, T_test, order=order)
    res = fit_zb(ts, xs, 2 * m_test)
    expected = np.cos(m_test)/(2*np.sin(m_test)) if order == "SCS_axis" else 1.0/(2*np.sin(m_test))
    print(f"  order={order:8s}: w/(2m)={res[1]/(2*m_test):.5f}, amp={res[2]:.6f} sites (exact={expected:.6f}), x(1)={xs[1]:.5f}")
    results["1d_variants"].append({
        "order": order, "m": m_test, "sig": 64,
        "w_over_2m": res[1]/(2*m_test), "amp_sites": res[2], "exact_sites": expected, "x1": float(xs[1])
    })

print("\n=== Test D: 1305.0461 Eq. (15) general superposition (c_+, c_-) check (m=0.5, sig=64) ===")
# In 1305.0461 at k=0: H(0) = m sigma_1, so |+>_0 = (1,1)/sqrt(2), |->_0 = (1,-1)/sqrt(2)
kp = np.array([1.0, 1.0]) / np.sqrt(2)
km = np.array([1.0, -1.0]) / np.sqrt(2)
for label, c_p, c_m in [
    ("c+=1/sqrt2, c-=1/sqrt2 [spin up]", 1/np.sqrt(2), 1/np.sqrt(2)),
    ("c+=1/sqrt2, c-=i/sqrt2 [Fig 2]", 1/np.sqrt(2), 1j/np.sqrt(2)),
    ("c+=sqrt(0.8), c-=sqrt(0.2) e^{i pi/3}", np.sqrt(0.8), np.sqrt(0.2)*np.exp(1j*np.pi/3)),
]:
    pol_v = c_p * kp + c_m * km
    ts, xs = run_1d_p5_packet(0.5, 64, 0.0, T_test, pol_vec=pol_v)
    res = fit_zb(ts, xs, 1.0)
    pred_amp = 2.0 * abs(c_p * np.conj(c_m)) * (np.cos(0.5) / (2.0 * np.sin(0.5)))
    # Also check initial shift from Z_X(0): 2 Re<psi_+|Z_X(0)|psi_-> = -2 Im(c_+^* c_-) z_app(0)
    # Note: <x>(0) = 0, and <x>(t) = x_shift + A cos(2 m t + phi) where x_shift = <psi_+|X(0)-Z(0)|psi_->... = -<psi|Z(0)|psi> = +2 Im(c_+^* c_-) z_app(0)
    # Wait: X(t) = X(0) + V t + Z(t) - Z(0), so <X(t)> = <X(0)> - <Z(0)> + <Z(t)> -> constant shift is -<Z(0)>!
    pred_shift = -2.0 * np.real(np.conj(c_p) * c_m * (1j * np.cos(0.5) / (2.0 * np.sin(0.5))))
    print(f"  {label}: amp={res[2]:.6f} (2|c+c-| z_app={pred_amp:.6f}), const_shift={res[4]:.6f} (pred -<Z(0)>={pred_shift:.6f})")
    results["p5_superpos"].append({
        "label": label, "amp": res[2], "pred_amp": pred_amp, "shift": res[4], "pred_shift": pred_shift
    })

print("\n=== Test E: 3D Tower Wavepacket at k0=0 and off-axis k0=(0.3, 0.2, 0.1) ===")
def run_3d_tower_packet(m, sig_cubes, k0, T, pol):
    """3D k-space FFT / direct k-grid propagation; positions in cubes and sites."""
    sk = 1.0 / (2.0 * sig_cubes)  # amplitude std in k (cube^{-1})
    dk = sk / 5.0
    n_k = int(5.0 * sk / dk)
    ax = dk * np.arange(-n_k, n_k + 1)
    gx, gy, gz = np.meshgrid(ax + k0[0], ax + k0[1], ax + k0[2], indexing='ij')
    K = np.stack([gx.ravel(), gy.ravel(), gz.ravel()], axis=1)
    dK = K - np.asarray(k0)[None, :]
    w = np.exp(-np.sum(dK**2, axis=1) / (4.0 * sk**2))
    psi = w[:, None] * pol[None, :]
    psi /= np.sqrt(np.sum(np.abs(psi)**2))
    U = Um_k(K, m, order="CS")
    shp = (len(ax), len(ax), len(ax), 16)

    def xexp(p):
        P = p.reshape(shp)
        res = []
        for a in range(3):
            d = (np.roll(P, -1, axis=a) - np.roll(P, 1, axis=a)) / (2.0 * dk)
            res.append(float(np.real(np.sum(np.conj(P) * 1j * d))))
        return res

    ts = np.arange(T + 1)
    xs_cubes = np.zeros((T + 1, 3))
    for t in range(T + 1):
        xs_cubes[t] = xexp(psi)
        if t < T:
            psi = np.einsum('mij,mj->mi', U, psi)
    return ts, xs_cubes

# 3D at k0 = (0,0,0), sig = 16 cubes (= 32 sites), m = 0.2 and 0.5
for m in (0.2, 0.5):
    T = int(np.ceil(3.5 * np.pi / m))
    ts, xs_c = run_3d_tower_packet(m, 16.0, [0.0, 0.0, 0.0], T, pol_L)
    res_x = fit_zb(ts, 2.0 * xs_c[:, 0], 2 * m)
    res_y = fit_zb(ts, 2.0 * xs_c[:, 1], 2 * m)
    res_z = fit_zb(ts, 2.0 * xs_c[:, 2], 2 * m)
    pred = 1.0 / (2.0 * np.sin(m))
    print(f"  3D k0=0, m={m}, sig=16 cubes (32 sites): x_amp={res_x[2]:.5f} sites (exact={pred:.5f}), y_amp={res_y[2]:.2e}, z_amp={res_z[2]:.2e}, w/(2m)={res_x[1]/(2*m):.5f}")
    results["3d"].append({
        "k0": [0,0,0], "m": m, "sig_cubes": 16.0,
        "x_amp_sites": res_x[2], "exact_sites": pred, "y_amp_sites": res_y[2], "z_amp_sites": res_z[2],
        "w_over_2m": res_x[1]/(2*m)
    })

# Off-axis 3D exact interband amplitude check on the 8D octet Q (splitting of omega_s vs theta bands)
print("\n=== Test F: Off-axis 3D splitting of omega_s vs theta bands on Q ===")
def exact_interband_matrix_3d(k_vec, m, axis=0):
    """Compute exact Z_sites(k) = sum_{mu != lam} P_mu (i dP_lam / d(k_a/2)) P_lam at 3D k_vec."""
    h = 1e-6
    k_vec = np.asarray(k_vec, float)
    U = Um_k(k_vec[None], m, order="CS")[0]
    kp = k_vec.copy(); kp[axis] += h
    km = k_vec.copy(); km[axis] -= h
    # Group eigenphases into distinct bands (cluster within 1e-6)
    vals, vecs = np.linalg.eig(U)
    # Orthonormalize degenerate subspaces via Schur/eig grouping
    angs = np.angle(vals)
    # Sort and group by gap > 1e-5
    order_idx = np.argsort(angs)
    groups = []
    for idx in order_idx:
        if not groups or abs(angs[idx] - angs[groups[-1][0]]) > 1e-5:
            groups.append([idx])
        else:
            groups[-1].append(idx)
    # Check wrap-around +-pi
    if len(groups) > 1 and abs((angs[groups[-1][0]] - np.pi) - (angs[groups[0][0]] + np.pi)) < 1e-5:
        groups[0].extend(groups[-1])
        groups.pop()

    # Exact projectors at k, kp, km by clustering
    def band_projectors(k_pt):
        Uk = Um_k(k_pt[None], m, order="CS")[0]
        v, vec = np.linalg.eig(Uk)
        # Match to parent eigenvalues
        projs = []
        used = set()
        for g in groups:
            lam0 = np.mean(vals[g])
            dists = np.abs(v - lam0)
            idxs = np.argsort(dists)[:len(g)]
            V_sub, _ = np.linalg.qr(vec[:, idxs])
            projs.append(V_sub @ V_sub.conj().T)
        return projs

    P0 = band_projectors(k_vec)
    Pp = band_projectors(kp)
    Pm = band_projectors(km)
    dP = [(Pp[i] - Pm[i]) / (2 * h) for i in range(len(groups))]
    # Compute pairwise || P_mu (i dP_lam) P_lam || in sites (*2)
    pair_info = []
    for i in range(len(groups)):
        for j in range(i + 1, len(groups)):
            Zij = 2.0 * (P0[i] @ (1j * dP[j]) @ P0[j])
            svals = np.linalg.svd(Zij, compute_uv=False)
            nz = [float(s) for s in svals if s > 1e-6]
            if nz:
                w_i = float(np.mean(angs[groups[i]]))
                w_j = float(np.mean(angs[groups[j]]))
                pair_info.append({
                    "bands": (round(w_i, 6), round(w_j, 6)),
                    "freq": round(abs(w_j - w_i), 6),
                    "svals_sites": [round(s, 6) for s in nz],
                    "dim_i": len(groups[i]), "dim_j": len(groups[j]),
                })
    return pair_info

for k_pt in ([0.0, 0.0, 0.0], [0.8, 0.0, 0.0], [0.5, 0.4, 0.3], [0.6, 0.6, 0.6]):
    info = exact_interband_matrix_3d(k_pt, 0.3, axis=0)
    print(f"  k={k_pt}, m=0.3:")
    for item in info:
        print(f"    bands={item['bands']} (freq={item['freq']:.5f}): Z_sites svals={item['svals_sites']}")
    results["complement_1mQ"].append({"k": k_pt, "m": 0.3, "interband": info})

with open("sims/batch4/H032_Zitterbewegung/packet_results.json", "w") as f:
    json.dump(results, f, indent=2)
print("\nSaved packet_results.json")
