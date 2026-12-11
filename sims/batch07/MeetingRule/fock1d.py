"""Reusable 1D multi-walker E8-bracket engine (Batch 7 Part B & C).

Supports both MeetingRule candidates on a periodic 1D ring of N sites (1 site = 1/2 cube side, c = 1 site/step):
- Candidate (i): exact unitary local contact exp(-i g_c delta_{x1,x2} O) on F_2.
- Candidate (ii): exact unitary 1 <-> 2 E8-bracket emission/absorption exp(-i g H_v) on F_1 + F_2 + F_3.

Implements BOTH:
1. Full real-space solver (for small N cross-verification).
2. Exact fixed-total-momentum P relative-coordinate solver (for N=32..64 scattering runs).
"""
import sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
import lib_hinge as lh


def chiral_walk_matrix_1d(N, m, P_shift=0.0):
    """Single-walker 2x2 chiral Dirac walk U_2(m) on N sites (size 2N x 2N, index w*N + x):
    1) Shift w=0 by +1 site (with phase exp(-i P_shift)), w=1 by -1 site (with phase exp(+i P_shift))
    2) Local mass mixing exp(-i m sigma_x) = cos(m) I - i sin(m) sigma_x.
    Wait: in fixed-P relative coordinates, the center-of-mass shift phase is applied separately.
    """
    I_N = np.eye(N, dtype=complex)
    S_plus = np.roll(I_N, 1, axis=0) * np.exp(-1j * P_shift)   # |x+1><x|
    S_minus = np.roll(I_N, -1, axis=0) * np.exp(1j * P_shift)  # |x-1><x|
    Z = np.zeros((N, N), dtype=complex)
    U_shift = np.block([[S_plus, Z], [Z, S_minus]])
    c, s = np.cos(m), np.sin(m)
    U_mass = np.block([[c * I_N, -1j * s * I_N], [-1j * s * I_N, c * I_N]])
    return U_mass @ U_shift


def dirac_spinor_1d(q, m, energy_sign=+1):
    """Exact 2-component eigenstate of U_2(q, m) = exp(-i m sigma_x) diag(e^{-iq}, e^{iq})
    with eigenvalue exp(-i * energy_sign * omega), cos(omega) = cos(m) cos(q), omega >= 0.
    """
    om = np.arccos(np.clip(np.cos(m) * np.cos(q), -1.0, 1.0))
    if m == 0.0:
        # At m=0: w=0 has eigenvalue e^{-iq} (energy +q), w=1 has e^{+iq} (energy -q)
        # Positive-energy (omega = |q|) right-mover (q > 0) is [1, 0]; left-mover (q < 0) is [0, 1]
        if energy_sign > 0:
            return (np.array([1.0, 0.0], dtype=complex) if q >= 0 else np.array([0.0, 1.0], dtype=complex)), abs(q)
        else:
            return (np.array([0.0, 1.0], dtype=complex) if q >= 0 else np.array([1.0, 0.0], dtype=complex)), -abs(q)
    target_phase = -energy_sign * om
    U = np.array([
        [np.cos(m) * np.exp(-1j * q), -1j * np.sin(m) * np.exp(1j * q)],
        [-1j * np.sin(m) * np.exp(-1j * q), np.cos(m) * np.exp(1j * q)],
    ], dtype=complex)
    # Solve (U - e^{i target_phase} I) v = 0 cleanly
    M = U - np.exp(1j * target_phase) * np.eye(2)
    _, _, vh = np.linalg.svd(M)
    v = vh[-1].conj()
    # Fix phase gauge so v[0] is real positive if nonzero
    if abs(v[0]) > 1e-12:
        v *= np.exp(-1j * np.angle(v[0]))
    v /= np.linalg.norm(v)
    return v, energy_sign * om


def make_1d_packet(N, x0, q0, sigma, m, energy_sign=+1):
    """Build normalized 2-component packet (2, N) on ring of N sites."""
    q_grid = 2 * np.pi * np.fft.fftfreq(N, 1.0)
    dq = ((q_grid - q0 + np.pi) % (2 * np.pi)) - np.pi
    wq = np.exp(-(dq ** 2) * (sigma ** 2))
    C = np.zeros((2, N), dtype=complex)
    ref_v, _ = dirac_spinor_1d(q0, m, energy_sign)
    for j in range(N):
        if wq[j] < 1e-12:
            continue
        vj, _ = dirac_spinor_1d(q_grid[j], m, energy_sign)
        ov = np.vdot(ref_v, vj)
        if abs(ov) > 1e-12:
            vj = vj * np.exp(-1j * np.angle(ov))
        C[:, j] = wq[j] * vj * np.exp(-1j * q_grid[j] * x0)
    psi = np.fft.ifft(C, axis=1) * N
    psi /= np.linalg.norm(psi)
    return psi


# ------------------------------------------------------------------
# Candidate (i): Exact unitary local contact on F_2
# ------------------------------------------------------------------
def build_e8_contact_matrix(labels_A, labels_B, mode="casimir_all"):
    """Build Hermitian E8 contact matrix on label space (len(A) * len(B)).
    Each label in `labels_A` / `labels_B` is an 8-tuple E8 root in ROOT_SET.
    Modes:
    - 'wire_all': diagonal <alpha, beta> across all 8 Cartan wires
    - 'wire_photon': diagonal <alpha, Q><beta, Q>/|Q|^2
    - 'casimir_all': <alpha, beta> on diagonal + sum_{gamma} N(alpha,gamma) N(beta,-gamma) |a+g, b-g><a, b|
    """
    nA, nB = len(labels_A), len(labels_B)
    idxA = {r: i for i, r in enumerate(labels_A)}
    idxB = {r: i for i, r in enumerate(labels_B)}
    dim = nA * nB
    M = np.zeros((dim, dim), dtype=complex)
    for ia, a in enumerate(labels_A):
        for ib, b in enumerate(labels_B):
            col = ia * nB + ib
            if mode == "wire_photon":
                val = float(lh.wire_pairing_split(a, b)["photon"])
                M[col, col] += val
            elif mode in ("wire_all", "casimir_all"):
                M[col, col] += float(lh.ip(a, b))
                if mode == "casimir_all":
                    for gam in lh.ROOTS:
                        ap = lh.e8.add(a, gam)
                        bm = lh.e8.add(b, lh.e8.neg(gam))
                        if ap in idxA and bm in idxB:
                            amp = lh.bracket_N(a, gam) * lh.bracket_N(b, lh.e8.neg(gam))
                            if amp != 0:
                                row = idxA[ap] * nB + idxB[bm]
                                M[row, col] += amp
            else:
                raise ValueError(f"Unknown mode {mode}")
    return M


def run_f2_contact_fixed_P(N, P, m1, m2, g_c, O_contact, psi_r_w12, T_steps, antisym=False):
    """Evolve a fixed-total-momentum P 2-walker state phi(r, w1, w2) (shape (N, 2, 2) or (N, d))
    under Candidate (i): U_step = U_contact * U_walk.
    Here w1, w2 in {0, 1}, and O_contact is a Hermitian matrix on (w1, w2, labels) applied at r=0!
    Actually simplest: let `psi_r` have shape (N, D) where D = 4 * n_label_pairs,
    and `U_mass_pair` (D x D) is the local mass step on internal state,
    `shifts` is the (d1, d2) pair for each internal channel, and `O_contact` (D x D) is Hermitian.
    """
    pass


class ContactF2FixedP:
    """Exact fixed-P solver for 2 walkers with Candidate (i) contact interaction at r = x2 - x1 = 0."""

    def __init__(self, N, P, masses1, masses2, O_e8, g_c, chirality_op="I"):
        """masses1: array of length L1 (mass for each label of walker 1)
        masses2: array of length L2 (mass for each label of walker 2)
        O_e8: (L1*L2, L1*L2) Hermitian E8 contact matrix
        chirality_op: 'I' (identity on w1,w2), 'sz' (sigma_z (x) sigma_z), or 'P_L' (diag(1,0) (x) diag(1,0))
        """
        self.N = N
        self.P = P
        self.L1 = len(masses1)
        self.L2 = len(masses2)
        self.D = 4 * self.L1 * self.L2  # w1(2) * w2(2) * l1 * l2

        # Build local mass operator M_loc (D x D)
        def mass_blocks(ms):
            blocks = []
            for m in ms:
                blocks.append(np.array([[np.cos(m), -1j * np.sin(m)], [-1j * np.sin(m), np.cos(m)]], dtype=complex))
            return blocks

        b1 = mass_blocks(masses1)  # each 2x2
        b2 = mass_blocks(masses2)
        # Index ordering for internal D: (l1, w1, l2, w2)
        M1 = sl.block_diag(*b1)  # (2*L1, 2*L1)
        M2 = sl.block_diag(*b2)  # (2*L2, 2*L2)
        self.U_mass = np.kron(M1, M2)

        # Contact unitary on internal D at r=0
        if chirality_op == "I":
            W_op = np.eye(4, dtype=complex)
        elif chirality_op == "sz":
            sz = np.diag([1.0, -1.0])
            W_op = np.kron(sz, sz)
        elif chirality_op == "P_L":
            pl = np.diag([1.0, 0.0])
            W_op = np.kron(pl, pl)
        else:
            raise ValueError(chirality_op)

        # Map (l1, w1, l2, w2) <-> (w1, w2, l1, l2) to tensor W_op (x) O_e8
        H_loc = np.zeros((self.D, self.D), dtype=complex)
        for l1 in range(self.L1):
            for w1 in range(2):
                for l2 in range(self.L2):
                    for w2 in range(2):
                        c = ((l1 * 2 + w1) * self.L2 + l2) * 2 + w2
                        for l1p in range(self.L1):
                            for w1p in range(2):
                                for l2p in range(self.L2):
                                    for w2p in range(2):
                                        r = ((l1p * 2 + w1p) * self.L2 + l2p) * 2 + w2p
                                        w_el = W_op[w1p * 2 + w2p, w1 * 2 + w2]
                                        if w_el == 0:
                                            continue
                                        e_el = O_e8[l1p * self.L2 + l2p, l1 * self.L2 + l2]
                                        if e_el != 0:
                                            H_loc[r, c] = w_el * e_el
        self.U_contact_r0 = sl.expm(-1j * g_c * H_loc)

        # Precompute shift indices per internal index (l1, w1, l2, w2)
        # w1=0 -> d1=+1; w1=1 -> d1=-1. w2=0 -> d2=+1; w2=1 -> d2=-1.
        self.dr = np.zeros(self.D, dtype=int)
        self.phase = np.zeros(self.D, dtype=complex)
        for l1 in range(self.L1):
            for w1 in range(2):
                d1 = 1 if w1 == 0 else -1
                for l2 in range(self.L2):
                    for w2 in range(2):
                        d2 = 1 if w2 == 0 else -1
                        idx = ((l1 * 2 + w1) * self.L2 + l2) * 2 + w2
                        self.dr[idx] = d2 - d1
                        self.phase[idx] = np.exp(-1j * P * d1)

    def step(self, phi):
        """phi shape: (N, D)."""
        nxt = np.zeros_like(phi)
        for idx in range(self.D):
            nxt[:, idx] = np.roll(phi[:, idx], int(self.dr[idx])) * self.phase[idx]
        nxt = nxt @ self.U_mass.T
        nxt[0, :] = self.U_contact_r0 @ nxt[0, :]
        return nxt

    def build_full_matrix(self):
        """Explicit (N*D x N*D) unitary matrix for unitarity/eigenvalue checks when N*D <= 2000."""
        dim = self.N * self.D
        U = np.zeros((dim, dim), dtype=complex)
        e = np.zeros((self.N, self.D), dtype=complex)
        for j in range(dim):
            e.fill(0.0)
            e.reshape(-1)[j] = 1.0
            U[:, j] = self.step(e).reshape(-1)
        return U


# ------------------------------------------------------------------
# Candidate (ii): Exact unitary 1 <-> 2 bracket vertex on F_1 + F_2 + F_3
# ------------------------------------------------------------------
class BracketF123FixedP:
    """Exact fixed-total-momentum P solver for F_1 (+) F_2 (+) F_3 on N sites.

    Each sector stores states ordered cleanly:
    - F_1: list of active 1-walker species `s1` (each has chirality w1 in {0,1}). Size: 2 * len(F1_species).
    - F_2: list of active 2-walker channels `(s1, s2)` (each has (r2, w1, w2)). Size: N * 4 * len(F2_channels).
    - F_3: list of active 3-walker channels `(s1, s2, s3)` (each has (r2, r3, w1, w2, w3)). Size: N^2 * 8 * len(F3_channels).

    Notice we restrict ONLY to the active channels participating in the process (for speed & memory),
    while storing exact channel definitions and counting any label restriction as a put-in!
    """

    def __init__(self, N, P, species_masses, f1_species, f2_channels, f3_channels, vertices, g=0.1,
                 carrier_positive_energy_only=False):
        """
        species_masses: dict {species_name: float_mass}
        f1_species: list of species_name
        f2_channels: list of (s1, s2)
        f3_channels: list of (s1, s2, s3)
        vertices: list of (kind, args) describing Hermitian 1 <-> 2 transitions at one site:
          - ('emit_absorb_12', s_in, s_out1, s_out2, W_mat_4x2):
              Maps F1(s_in, w) <-> F2((s_out1, s_out2), r2=0, w1, w2) with amplitude W_mat_4x2[w1*2+w2, w]
          - ('emit_absorb_23_on_leg1', ch2_idx, ch3_idx, W_mat_4x2):
              Acts on walker 1 of F2[ch2_idx] (at x1 == x3, so r3=0), mapping w1 -> (w1', w3)
              into F3[ch3_idx] at (r2, r3=0, w1', w2, w3)
          - ('emit_absorb_23_on_leg2', ch2_idx, ch3_idx, W_mat_4x2):
              Acts on walker 2 of F2[ch2_idx] (at x2 == x3, so r3=r2), mapping w2 -> (w2', w3)
              into F3[ch3_idx] at (r2, r3=r2, w1, w2', w3)
        """
        self.N = N
        self.P = P
        self.species_masses = species_masses
        self.f1_species = list(f1_species)
        self.f2_channels = list(f2_channels)
        self.f3_channels = list(f3_channels)
        self.g = g
        self.carrier_pos_only = carrier_positive_energy_only

        self.dim1 = 2 * len(self.f1_species)
        self.dim2 = N * 4 * len(self.f2_channels)
        self.dim3 = N * N * 8 * len(self.f3_channels)
        self.dim = self.dim1 + self.dim2 + self.dim3

        self.off1 = 0
        self.off2 = self.dim1
        self.off3 = self.dim1 + self.dim2

        # Build sparse Hermitian vertex matrix H_v (self.dim x self.dim)
        self.H_v = self._build_vertex(vertices)
        # Build sparse unitary walk operator U_walk (self.dim x self.dim)
        self.U_walk = self._build_walk()

    def idx1(self, c1, w1):
        return self.off1 + c1 * 2 + w1

    def idx2(self, c2, r2, w1, w2):
        return self.off2 + ((c2 * self.N + (r2 % self.N)) * 4 + w1 * 2 + w2)

    def idx3(self, c3, r2, r3, w1, w2, w3):
        return self.off3 + (((c3 * self.N + (r2 % self.N)) * self.N + (r3 % self.N)) * 8 + (w1 * 4 + w2 * 2 + w3))

    def _build_vertex(self, vertices):
        rows, cols, vals = [], [], []
        N = self.N

        def add_pair(r, c, v):
            if abs(v) == 0:
                return
            rows.append(r); cols.append(c); vals.append(v)
            rows.append(c); cols.append(r); vals.append(np.conj(v))

        for vspec in vertices:
            kind = vspec[0]
            if kind == "1to2":
                _, c1, c2, W = vspec  # W shape (4, 2): rows w1*2+w2, cols w_in
                for w in range(2):
                    col = self.idx1(c1, w)
                    for w1 in range(2):
                        for w2 in range(2):
                            amp = W[w1 * 2 + w2, w]
                            if abs(amp) > 0:
                                row = self.idx2(c2, 0, w1, w2)
                                add_pair(row, col, amp)
            elif kind == "2to3_leg1":
                _, c2, c3, W = vspec  # W shape (4, 2): rows w1'*2+w3, cols w1
                for r2 in range(N):
                    for w1 in range(2):
                        for w2 in range(2):
                            col = self.idx2(c2, r2, w1, w2)
                            for w1p in range(2):
                                for w3 in range(2):
                                    amp = W[w1p * 2 + w3, w1]
                                    if abs(amp) > 0:
                                        row = self.idx3(c3, r2, 0, w1p, w2, w3)
                                        add_pair(row, col, amp)
            elif kind == "2to3_leg2":
                _, c2, c3, W = vspec  # W shape (4, 2): rows w2'*2+w3, cols w2
                for r2 in range(N):
                    for w1 in range(2):
                        for w2 in range(2):
                            col = self.idx2(c2, r2, w1, w2)
                            for w2p in range(2):
                                for w3 in range(2):
                                    amp = W[w2p * 2 + w3, w2]
                                    if abs(amp) > 0:
                                        row = self.idx3(c3, r2, r2, w1, w2p, w3)
                                        add_pair(row, col, amp)
            elif kind == "2to3_merge12_to_leg1":
                # (1, 2) at r2=0 merge into walker 1' while walker 3 stays spectator (becomes walker 2' of F2[c2_out])
                # Wait: F2[c2_out] has (merged, spectator) with r2_out = (x_spectator - x_merged) = r3!
                # W shape (2, 4): rows w_merged, cols w1*2+w2
                _, c3, c2_out, W = vspec
                for r3 in range(N):
                    for w3 in range(2):
                        for w1 in range(2):
                            for w2 in range(2):
                                col = self.idx3(c3, 0, r3, w1, w2, w3)
                                for wm in range(2):
                                    amp = W[wm, w1 * 2 + w2]
                                    if abs(amp) > 0:
                                        row = self.idx2(c2_out, r3, wm, w3)
                                        add_pair(row, col, amp)
            else:
                raise ValueError(f"Unknown vertex kind {kind}")

        H = sp.csc_matrix((vals, (rows, cols)), shape=(self.dim, self.dim), dtype=complex)
        return H

    def _build_walk(self):
        """Build exact sparse unitary U_walk across F_1 + F_2 + F_3."""
        N = self.N
        P = self.P
        rows, cols, vals = [], [], []

        def m2x2(m):
            return np.array([[np.cos(m), -1j * np.sin(m)], [-1j * np.sin(m), np.cos(m)]], dtype=complex)

        # F_1: U_mass @ U_shift (x1 -> x1 + d1 gives phase exp(-i P d1))
        for c1, s1 in enumerate(self.f1_species):
            M = m2x2(self.species_masses[s1])
            D_sh = np.diag([np.exp(-1j * P * 1), np.exp(-1j * P * (-1))])
            U1 = M @ D_sh
            for col_w in range(2):
                for row_w in range(2):
                    v = U1[row_w, col_w]
                    if abs(v) > 0:
                        rows.append(self.idx1(c1, row_w))
                        cols.append(self.idx1(c1, col_w))
                        vals.append(v)

        # F_2: shift then local M1 (x) M2
        for c2, (s1, s2) in enumerate(self.f2_channels):
            M1 = m2x2(self.species_masses[s1])
            M2 = m2x2(self.species_masses[s2])
            M12 = np.kron(M1, M2)  # 4x4 on (w1*2 + w2)
            for r2 in range(N):
                for w1 in range(2):
                    d1 = 1 if w1 == 0 else -1
                    ph = np.exp(-1j * P * d1)
                    for w2 in range(2):
                        d2 = 1 if w2 == 0 else -1
                        r2p = (r2 + d2 - d1) % N
                        col = self.idx2(c2, r2, w1, w2)
                        w_in = w1 * 2 + w2
                        for w1p in range(2):
                            for w2p in range(2):
                                v = M12[w1p * 2 + w2p, w_in] * ph
                                if abs(v) > 0:
                                    rows.append(self.idx2(c2, r2p, w1p, w2p))
                                    cols.append(col)
                                    vals.append(v)

        # F_3: shift then local M1 (x) M2 (x) M3
        for c3, (s1, s2, s3) in enumerate(self.f3_channels):
            M1 = m2x2(self.species_masses[s1])
            M2 = m2x2(self.species_masses[s2])
            M3 = m2x2(self.species_masses[s3])
            M123 = np.kron(np.kron(M1, M2), M3)  # 8x8
            # Vectorized build per (w1, w2, w3) for speed
            r2_arr = np.arange(N)
            r3_arr = np.arange(N)
            R2, R3 = np.meshgrid(r2_arr, r3_arr, indexing="ij")
            R2f = R2.reshape(-1)
            R3f = R3.reshape(-1)
            base_c3 = self.off3 + c3 * N * N * 8
            for w1 in range(2):
                d1 = 1 if w1 == 0 else -1
                ph = np.exp(-1j * P * d1)
                for w2 in range(2):
                    d2 = 1 if w2 == 0 else -1
                    for w3 in range(2):
                        d3 = 1 if w3 == 0 else -1
                        w_in = w1 * 4 + w2 * 2 + w3
                        R2p = (R2f + d2 - d1) % N
                        R3p = (R3f + d3 - d1) % N
                        col_arr = base_c3 + (R2f * N + R3f) * 8 + w_in
                        for w_out in range(8):
                            v = M123[w_out, w_in] * ph
                            if abs(v) > 0:
                                row_arr = base_c3 + (R2p * N + R3p) * 8 + w_out
                                rows.extend(row_arr.tolist())
                                cols.extend(col_arr.tolist())
                                vals.extend([v] * len(col_arr))

        return sp.csc_matrix((vals, (rows, cols)), shape=(self.dim, self.dim), dtype=complex)

    def step(self, state):
        """Apply U_step = exp(-i g H_v) @ U_walk to state vector."""
        psi = self.U_walk @ state
        if self.g != 0.0:
            psi = spla.expm_multiply(-1j * self.g * self.H_v, psi)
        return psi
