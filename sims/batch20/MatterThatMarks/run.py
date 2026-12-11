import sys
sys.dont_write_bytecode = True

import json
import math
from math import pi
from pathlib import Path
import numpy as np
from scipy.special import jv

OUT_DIR = Path(__file__).resolve().parent


def Wk(k, m):
    cw = np.cos(m) * np.cos(k)
    w = np.arccos(np.clip(cw, -1.0, 1.0))
    b = np.stack([np.sin(m) * np.cos(k), np.sin(m) * np.sin(k), -np.cos(m) * np.sin(k)], -1)
    sw = np.sin(w)
    fac = np.where(sw > 1e-14, w / np.where(sw > 1e-14, sw, 1.0), 1.0)
    bs = b * fac[:, None]
    sx = np.array([[0, 1], [1, 0]], complex)
    sy = np.array([[0, -1j], [1j, 0]], complex)
    sz = np.array([[1, 0], [0, -1]], complex)
    W = -(bs[:, 0, None, None] * sx + bs[:, 1, None, None] * sy + bs[:, 2, None, None] * sz)
    return W, w


class Field:
    def __init__(self, M):
        self.M = M
        xs = np.linspace(M / 2.0 * 1.00001, 10000.0, 120001)
        self.xs = xs
        self.ys = xs + M * np.log(2.0 * xs / M) - M * M / (4.0 * xs) + M / 2.0

    def u(self, x):
        return self.M / (2.0 * x)

    def N_x(self, x):
        u = self.u(x)
        return (1.0 - u) / (1.0 + u)

    def y_of_x(self, x):
        return x + self.M * np.log(2.0 * x / self.M) - self.M ** 2 / (4.0 * x) + self.M / 2.0

    def x_of_y(self, y):
        return np.interp(y, self.ys, self.xs)

    def N_y(self, y):
        return self.N_x(self.x_of_y(y))


class Chain:
    def __init__(self, n, m, Narr):
        self.n = n
        self.m = m
        self.y = np.arange(n, dtype=float)
        self.k = 2.0 * np.pi * np.fft.fftfreq(n)
        self.Wm, self.w = Wk(self.k, m)
        self.N = Narr.copy()

    def Wapply(self, psi):
        pk = np.fft.fft(psi, axis=-1)
        out = np.einsum("kab,...bk->...ak", self.Wm, pk)
        return np.fft.ifft(out, axis=-1)

    def H(self, psi):
        return 0.5 * (self.N * self.Wapply(psi) + self.Wapply(self.N * psi))

    def packet(self, y0_idx, sig, q0=0.0, band=+1):
        g = np.exp(-((self.y - y0_idx) ** 2) / (4.0 * sig ** 2)) * np.exp(1j * q0 * self.y)
        gk = np.fft.fft(g)
        W, _ = Wk(self.k, self.m)
        _, V = np.linalg.eigh(W)
        v = V[:, :, 1 if band > 0 else 0]
        if self.m > 0:
            ph = np.angle(v[:, 0] + 1e-300)
            v = v * np.exp(-1j * ph)[:, None]
        psik = gk[None, :] * v.T
        psi = np.fft.ifft(psik, axis=1)
        return psi / np.sqrt(np.sum(np.abs(psi) ** 2))


def cheb_step(H_fn, b_bound, psi, dt):
    x = dt * b_bound
    nmax = int(x + 30 + 3 * x ** (1.0 / 3.0))
    T0 = psi
    T1 = H_fn(psi) / b_bound
    out = jv(0, x) * T0 + 2.0 * (-1j) * jv(1, x) * T1
    for n in range(2, nmax):
        T2 = 2.0 * (H_fn(T1) / b_bound) - T0
        out = out + 2.0 * ((-1j) ** n) * jv(n, x) * T2
        T0, T1 = T1, T2
    return out


def setup_chain(M_mass=120.0, m=0.8, x0=300.0, n=1024, left=420):
    F = Field(M_mass)
    y0 = F.y_of_x(x0)
    N0 = F.N_x(x0)
    N_turn = N0 * m / (pi - m)
    u_turn = (1.0 - N_turn) / (1.0 + N_turn)
    x_turn = M_mass / (2.0 * u_turn)
    y_turn = F.y_of_x(x_turn)

    ylo = y0 - left
    yy = ylo + np.arange(n, dtype=float)
    Narr = F.N_y(np.maximum(yy, 0.001))
    P = 32
    nl, nr = Narr[0], Narr[-1]
    Narr[:P] = nr + (nl - nr) * np.linspace(0.5, 1.0, P)
    Narr[-P:] = nr + (nl - nr) * np.linspace(0.0, 0.5, P)
    ch = Chain(n, m, Narr)
    idx0 = int(round(y0 - ylo))
    idx_turn = int(round(y_turn - ylo))
    b_bound = pi * float(np.max(np.abs(Narr))) * 1.0002
    return ch, yy, y0, y_turn, idx0, idx_turn, b_bound


def vne_from_matrix(M_state: np.ndarray) -> float:
    """Von Neumann entropy (in nats) of bipartite wavefunction M_state[a, b]."""
    svals = np.linalg.svd(M_state, compute_uv=False)
    p = svals ** 2
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log(p)))


def main():
    lines = ["J2 MatterThatMarks (S7 unitary mark register + 2-body collision + thermal crowd)"]
    lines.append("=" * 80)

    ch, yy, y0, y_turn, idx0, idx_turn, b_bound = setup_chain(M_mass=120.0, m=0.8, x0=300.0, n=1024, left=420)
    psi0 = ch.packet(idx0, sig=24.0, q0=0.0, band=+1)
    E0 = float(np.real(np.vdot(psi0, ch.H(psi0))))
    dt = 20.0
    n_ticks_full = 200
    outer_mask = yy >= (y0 - 120.0)
    near_turn_mask = yy <= (y_turn + 80.0)

    # Smooth strong-field window centered around turning zone (y < y_turn + 220 -> ch.N < 0.68)
    # Exclude periodic seam yy[:64] & yy[-64:]
    zone = np.exp(-0.5 * ((ch.N - 0.50) / 0.14) ** 2)
    zone[:64] = 0.0
    zone[-64:] = 0.0

    # ---- 1) Coherent control ----
    psi = psi0.copy()
    for _ in range(n_ticks_full):
        psi = cheb_step(ch.H, b_bound, psi, dt)
    pr_coh = np.sum(np.abs(psi) ** 2, axis=0)
    rec_coh = float(np.sum(pr_coh[outer_mask]))
    lines.append(
        f"\n1) Coherent elastic control: y0={y0:.1f}, y_turn={y_turn:.1f}, "
        f"outer_rec={rec_coh:.4f}, E_end/E0={float(np.real(np.vdot(psi, ch.H(psi))))/E0:.4f}"
    )

    # ---- 2) Unitary S7 System + Mark Register Entanglement ----
    # psi_tot shape (2, 2, n): index 0 is mark register |0_reg>, |1_reg>.
    # H_tot = H_sys (x) I + g_cpl * zone(y) (x) sigma_x^(reg) + Delta_reg * I (x) |1><1|
    g_cpl = 0.06
    reg_rows = []
    lines.append("\n2) Unitary S7 system + 2-level mark register (Delta=0: pure phase-loss vs Delta>0: energy-absorbing):")
    for Delta in (0.0, 0.25, 0.50, 0.70):
        st = np.zeros((2, 2, ch.n), dtype=complex)
        st[0] = psi0.copy()  # |psi_in> (x) |0_reg>

        def H_tot(s, dl=Delta):
            H0 = ch.H(s[0])
            H1 = ch.H(s[1])
            out0 = H0 + g_cpl * zone[None, :] * s[1]
            out1 = H1 + g_cpl * zone[None, :] * s[0] + dl * s[1]
            return np.stack([out0, out1], axis=0)

        b_tot = b_bound + abs(g_cpl) + abs(Delta) + 0.05
        for _ in range(n_ticks_full):
            st = cheb_step(H_tot, b_tot, st, dt)

        # Trace out mark register -> reduced state rho_sys = |s0><s0| + |s1><s1|
        pr0 = np.sum(np.abs(st[0]) ** 2, axis=0)
        pr1 = np.sum(np.abs(st[1]) ** 2, axis=0)
        pr = pr0 + pr1
        p_reg1 = float(np.sum(pr1))
        E_sys = float(np.real(np.vdot(st[0], ch.H(st[0])) + np.vdot(st[1], ch.H(st[1]))))
        S_mark = vne_from_matrix(st.reshape(2, 2 * ch.n))
        rec = float(np.sum(pr[outer_mask]))
        trapped = float(np.sum(pr[near_turn_mask]))
        row = {
            "Delta_reg": Delta,
            "p_reg1": p_reg1,
            "S_mark_nats": S_mark,
            "outer_rec": rec,
            "trapped": trapped,
            "E_sys_over_E0": E_sys / E0,
            "y_mean": float(np.sum(yy * pr)),
        }
        reg_rows.append(row)
        lines.append(
            f"   Delta={Delta:.2f}: p_reg1={p_reg1:.4f}, S_vN={S_mark:.4f}, "
            f"outer_rec={rec:.4f}, trapped={trapped:.4f}, E_sys/E0={E_sys/E0:.4f}, y_mean={row['y_mean']:.1f}"
        )

    # ---- 3) Two-body collision sweep U in {0.0, 0.25, 0.45, 0.75} + unequal mass (m_A=0.7, m_B=0.5) ----
    n2 = 64
    M2 = 10.0
    F2 = Field(M2)
    y2_0 = F2.y_of_x(24.0)
    y2_lo = y2_0 - 38.0
    yy2 = y2_lo + np.arange(n2, dtype=float)
    N2 = F2.N_y(np.maximum(yy2, 0.005))
    P2 = 4
    N2[:P2] = N2[-1] + (N2[0] - N2[-1]) * np.linspace(0.5, 1.0, P2)
    N2[-P2:] = N2[-1] + (N2[0] - N2[-1]) * np.linspace(0.0, 0.5, P2)

    def build_H1_mat(m_val):
        ch_i = Chain(n2, m_val, N2)
        I1 = np.eye(2 * n2, dtype=complex)
        Hm = np.empty((2 * n2, 2 * n2), dtype=complex)
        for col in range(2 * n2):
            Hm[:, col] = ch_i.H(I1[:, col].reshape(2, n2)).reshape(2 * n2)
        return ch_i, 0.5 * (Hm + Hm.conj().T)

    chA_eq, H1_eq = build_H1_mat(0.7)
    _, H1_un = build_H1_mat(0.5)
    chB_un = Chain(n2, 0.5, N2)

    idx2_a = int(round(y2_0 - y2_lo))
    idx2_b = idx2_a - 6
    split_y2 = yy2[idx2_a - 10]
    outer2_mask = yy2 >= split_y2
    diff_y = yy2[:, None] - yy2[None, :]

    def run_two_body(H_A, H_B, pa, pb, U_val):
        b_2 = float(np.linalg.norm(H_A, 2) + np.linalg.norm(H_B, 2)) * 1.05 + abs(U_val) + 0.5
        Vp = U_val * np.exp(-0.5 * (diff_y / 1.5) ** 2)
        st = np.outer(pa.reshape(-1), pb.reshape(-1))
        def H2_act(M_st):
            res = H_A @ M_st + M_st @ H_B.T
            if U_val != 0.0:
                res = (res.reshape(2, n2, 2, n2) + M_st.reshape(2, n2, 2, n2) * Vp[None, :, None, :]).reshape(2 * n2, 2 * n2)
            return res
        for _ in range(80):
            st = cheb_step(H2_act, b_2, st, 4.0)
        st4 = np.abs(st.reshape(2, n2, 2, n2)) ** 2
        pA = np.sum(st4, axis=(0, 2, 3))
        pB = np.sum(st4, axis=(0, 1, 2))
        EA = float(np.real(np.trace(st.conj().T @ (H_A @ st))))
        EB = float(np.real(np.trace(st @ H_B @ st.conj().T)))
        S_ab = vne_from_matrix(st)
        return float(np.sum(pA[outer2_mask])), float(np.sum(pB[outer2_mask])), EA, EB, S_ab

    lines.append("\n3) Two-body collision sweep (equal mass m_A=m_B=0.7; then unequal m_A=0.7, m_B=0.5):")
    tb_rows = []
    pa_eq = chA_eq.packet(idx2_a, sig=4.5, q0=-0.15, band=+1)
    pb_eq = chA_eq.packet(idx2_b, sig=4.5, q0=+0.15, band=+1)
    for U_val in (0.0, 0.25, 0.45, 0.75):
        rA, rB, EA, EB, Sab = run_two_body(H1_eq, H1_eq, pa_eq, pb_eq, U_val)
        tb_rows.append({"case": "equal_0.7_0.7", "U": U_val, "rec_A": rA, "rec_B": rB, "E_A": EA, "E_B": EB, "S_AB": Sab})
        lines.append(f"   eq U={U_val:.2f}: rec_A={rA:.4f}, rec_B={rB:.4f}, E_A={EA:.4f}, E_B={EB:.4f}, S_AB={Sab:.4f}")

    pb_un = chB_un.packet(idx2_b, sig=4.5, q0=+0.15, band=+1)
    for U_val in (0.0, 0.45):
        rA, rB, EA, EB, Sab = run_two_body(H1_eq, H1_un, pa_eq, pb_un, U_val)
        tb_rows.append({"case": "unequal_0.7_0.5", "U": U_val, "rec_A": rA, "rec_B": rB, "E_A": EA, "E_B": EB, "S_AB": Sab})
        lines.append(f"   un U={U_val:.2f}: rec_A={rA:.4f}, rec_B={rB:.4f}, E_A={EA:.4f}, E_B={EB:.4f}, S_AB={Sab:.4f}")

    # ---- 4) Collisional vs non-interacting thermal crowd (n2=64) ----
    qs_th = np.array([-0.5, -0.15, 0.15, 0.5])
    ws_th = np.arccos(np.clip(math.cos(0.7) * np.cos(qs_th), -1.0, 1.0))
    grid_res = {}
    for U_val in (0.0, 0.45):
        mat_recA = np.zeros((len(qs_th), len(qs_th)))
        mat_Sab = np.zeros((len(qs_th), len(qs_th)))
        for ia, qa in enumerate(qs_th):
            pa_q = chA_eq.packet(idx2_a, sig=4.5, q0=float(qa), band=+1)
            for ib, qb in enumerate(qs_th):
                pb_q = chA_eq.packet(idx2_b, sig=4.5, q0=float(qb), band=+1)
                rA, _, _, _, Sab = run_two_body(H1_eq, H1_eq, pa_q, pb_q, U_val)
                mat_recA[ia, ib] = rA
                mat_Sab[ia, ib] = Sab
        grid_res[U_val] = (mat_recA, mat_Sab)

    lines.append("\n4) Thermal crowd (coherent U=0 vs collisional U=0.45 on 2-walker chain):")
    th_rows = []
    w_pair = ws_th[:, None] + ws_th[None, :]
    for T_th in (0.05, 0.15, 0.40):
        wts = np.exp(-w_pair / T_th)
        wts /= np.sum(wts)
        rec_u0 = float(np.sum(wts * grid_res[0.0][0]))
        rec_u45 = float(np.sum(wts * grid_res[0.45][0]))
        sab_u45 = float(np.sum(wts * grid_res[0.45][1]))
        th_rows.append({"T": T_th, "rec_A_U0": rec_u0, "rec_A_U0.45": rec_u45, "mean_Sab_U0.45": sab_u45})
        lines.append(f"   T={T_th:.2f}: U=0 rec_A={rec_u0:.4f} vs U=0.45 collisional rec_A={rec_u45:.4f} (S_AB={sab_u45:.4f})")

    out_text = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_text)
    (OUT_DIR / "results.json").write_text(
        json.dumps({
            "coherent_recovery": rec_coh,
            "register_rows": reg_rows,
            "two_body_rows": tb_rows,
            "thermal_rows": th_rows,
        }, indent=2)
    )
    print(out_text)


if __name__ == "__main__":
    main()
