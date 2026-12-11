import sys
sys.dont_write_bytecode = True

import json
import math
from math import pi, sqrt, log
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
        pk = np.fft.fft(psi, axis=1)
        out = np.einsum("kab,bk->ak", self.Wm, pk)
        return np.fft.ifft(out, axis=1)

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


def setup_chain(M_mass=120.0, m=0.8, x0=300.0, n=1024, left=600):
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
    # Smooth periodic seam on outer 32 sites
    P = 32
    nl, nr = Narr[0], Narr[-1]
    Narr[:P] = nr + (nl - nr) * np.linspace(0.5, 1.0, P)
    Narr[-P:] = nr + (nl - nr) * np.linspace(0.0, 0.5, P)
    ch = Chain(n, m, Narr)
    idx0 = int(round(y0 - ylo))
    idx_turn = int(round(y_turn - ylo))
    b_bound = pi * float(np.max(np.abs(Narr))) * 1.0002
    return ch, yy, y0, y_turn, idx0, idx_turn, b_bound


def main():
    lines = []
    lines.append("B5 DoesMarkingMatterBounce (1D walk H={N,W}/2, M=120, m=0.8)")
    lines.append("=" * 72)

    ch, yy, y0, y_turn, idx0, idx_turn, b_bound = setup_chain(M_mass=120.0, m=0.8, x0=300.0, n=1024, left=420)
    psi0 = ch.packet(idx0, sig=24.0, q0=0.0, band=+1)
    E0 = float(np.real(np.vdot(psi0, ch.H(psi0))))
    # Round-trip duration: T_total = 4000 in Batch 18 B6 for M=120, x0=300, m=0.8!
    # Check outer recovery zone y > y0 - 120 vs trapped zone y < y_turn + 80
    dt = 20.0
    n_ticks_half = 100   # t = 2000 (at bounce)
    n_ticks_full = 200   # t = 4000 (return)
    outer_mask = yy >= (y0 - 120.0)
    near_turn_mask = yy <= (y_turn + 80.0)

    # ---- 1) Coherent elastic packet control ----
    psi = psi0.copy()
    y_min_coh = float("inf")
    for step in range(n_ticks_full):
        psi = cheb_step(ch.H, b_bound, psi, dt)
        prob = np.sum(np.abs(psi) ** 2, axis=0)
        ym = float(np.sum(yy * prob))
        if ym < y_min_coh:
            y_min_coh = ym
    prob_end = np.sum(np.abs(psi) ** 2, axis=0)
    rec_coh = float(np.sum(prob_end[outer_mask]))
    lines.append(
        f"\n1) Coherent elastic control (p_mark=0): y0={y0:.1f}, y_turn_pred={y_turn:.1f}, "
        f"y_min_obs={y_min_coh:.1f}, y_ret={float(np.sum(yy*prob_end)):.1f}, "
        f"outer_recovery={rec_coh:.4f}, E_end/E0={float(np.real(np.vdot(psi, ch.H(psi))))/E0:.4f}"
    )

    # ---- 2a) Stochastic pure-dephasing marking (conserves local density, random phase kick with prob p_mark where u > 0.2) ----
    # Weight marking activation inside field u > 0.20 (N < 0.667, i.e., yy < y_turn + 220)
    strong_zone = ch.N < 0.68
    dephase_rows = []
    for p_mark in (0.05, 0.25, 0.80):
        rng = np.random.default_rng(500 + int(1000 * p_mark))
        n_traj = 8
        recs, trapped, e_ratios = [], [], []
        for _ in range(n_traj):
            ps = psi0.copy()
            for step in range(n_ticks_full):
                ps = cheb_step(ch.H, b_bound, ps, dt)
                if p_mark > 0:
                    # Apply random local phase noise on sites in strong zone with probability p_mark per dt
                    kick = (rng.random(ch.n) < p_mark) & strong_zone
                    if np.any(kick):
                        ph = np.exp(1j * rng.uniform(0.0, 2.0 * pi, size=int(np.sum(kick))))
                        ps[:, kick] *= ph[None, :]
            pr = np.sum(np.abs(ps) ** 2, axis=0)
            recs.append(float(np.sum(pr[outer_mask])))
            trapped.append(float(np.sum(pr[near_turn_mask])))
            e_ratios.append(float(np.real(np.vdot(ps, ch.H(ps)))) / E0)
        dephase_rows.append({
            "p_mark": p_mark,
            "outer_recovery": float(np.mean(recs)),
            "trapped_frac": float(np.mean(trapped)),
            "E_end_over_E0": float(np.mean(e_ratios)),
        })
    lines.append("\n2a) Pure dephasing marking (random local phase kicks in N<0.68):")
    for r in dephase_rows:
        lines.append(
            f"    p_mark={r['p_mark']:.2f}: outer_rec={r['outer_recovery']:.4f}, "
            f"trapped={r['trapped_frac']:.4f}, E_end/E0={r['E_end_over_E0']:.4f}"
        )

    # ---- 2b) Energy-shedding marking (positive-semidefinite H^2 radiative cooling in strong field) ----
    energy_loss_rows = []
    for gamma_rad in (0.005, 0.025, 0.120):
        ps = psi0.copy()
        for step in range(n_ticks_full):
            ps = cheb_step(ch.H, b_bound, ps, dt)
            w_strong = float(np.sum(np.sum(np.abs(ps[:, strong_zone]) ** 2, axis=0)))
            if w_strong > 1e-4:
                eta = gamma_rad * dt * w_strong
                Hps = ch.H(ps)
                H2ps = ch.H(Hps)
                ps = ps - eta * H2ps
                ps /= np.sqrt(np.sum(np.abs(ps) ** 2))
        pr = np.sum(np.abs(ps) ** 2, axis=0)
        E_end = float(np.real(np.vdot(ps, ch.H(ps))))
        energy_loss_rows.append({
            "gamma_rad": gamma_rad,
            "outer_recovery": float(np.sum(pr[outer_mask])),
            "trapped_frac": float(np.sum(pr[near_turn_mask])),
            "E_end_over_E0": E_end / E0,
            "y_mean_end": float(np.sum(yy * pr)),
        })
    lines.append("\n2b) Energy-shedding marking (radiative cooling near turning point):")
    for r in energy_loss_rows:
        lines.append(
            f"    gamma_rad={r['gamma_rad']:.3f}: outer_rec={r['outer_recovery']:.4f}, "
            f"trapped={r['trapped_frac']:.4f}, E_end/E0={r['E_end_over_E0']:.4f}, y_mean={r['y_mean_end']:.1f}"
        )

    # ---- 3) Two interacting walkers on compact 1D chain (n2=64, M2=10, m=0.7, exact Chebyshev in Hilbert space) ----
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
    ch2 = Chain(n2, 0.7, N2)
    idx2_a = int(round(y2_0 - y2_lo))
    idx2_b = idx2_a - 6  # second walker launched slightly ahead so they collide near turnaround!
    pa = ch2.packet(idx2_a, sig=4.5, q0=-0.15, band=+1)
    pb = ch2.packet(idx2_b, sig=4.5, q0=+0.15, band=+1)
    # Build exact 2-particle state psi2 shape (2, n2, 2, n2) -> wait: transpose axes (s1, s2, y1, y2) for fast FFT H1+H2!
    psi2_free = np.einsum("ay,bz->abzy", pa, pb).transpose(0, 1, 3, 2).copy()  # shape (2, 2, n2, n2): indices (s1, s2, y1, y2)
    # Wait: double check einsum: pa[a, y1], pb[b, y2] -> einsum("ay,bz->abyz", pa, pb) is cleaner!
    psi2_0 = np.einsum("ay,bz->abyz", pa, pb).copy()
    W2m = ch2.Wm  # shape (n2, 2, 2)

    def apply_H1(state):
        pk = np.fft.fft(state, axis=2)
        wk = np.einsum("yab,bcyd->acyd", W2m, pk.transpose(2, 0, 1, 3)) # slow if transposed; use einsum cleanly:
        # state shape (2, 2, n2, n2), W2m shape (n2, 2, 2) -> axis 2 is k1
        return None

    def make_H2(U_int):
        def H_2b(st):
            # H1 on (s1, y1): 0.5*(N2[y1] W1 + W1 N2[y1])
            pk1 = np.fft.fft(st, axis=2)
            w1 = np.fft.ifft(np.einsum("xac,cxyb->axyb", W2m, pk1.transpose(0, 2, 1, 3)), axis=1)
            # Let's keep indices ultra simple without transpose mistakes:
            # st shape (s1, s2, y1, y2)
            return w1
        return H_2b

    # Ultra clean 1-body operator matrices on 2*n2 basis! Since 2*n2 = 128, an explicit 128 x 128 Hermitian matrix H_mat makes H1 & H2 exact and trivial!
    I_1 = np.eye(2 * n2, dtype=complex)
    H1_mat = np.empty((2 * n2, 2 * n2), dtype=complex)
    for col in range(2 * n2):
        vec = I_1[:, col].reshape(2, n2)
        H1_mat[:, col] = ch2.H(vec).reshape(2 * n2)
    # Make exact Hermitian just in case of 1e-16 roundoff
    H1_mat = 0.5 * (H1_mat + H1_mat.conj().T)
    b2_bound = float(np.linalg.norm(H1_mat, 2)) * 2.1 + 1.0

    # Two-body contact interaction V_int[i1, i2] = U * exp(-((y1 - y2)/1.5)^2) between (y1, y2)
    diff_y = yy2[:, None] - yy2[None, :]
    two_body_rows = []
    # Initial outer density split at y2_split = y2_lo + (idx2_b - 6)
    split_y2 = yy2[idx2_a - 10]
    outer2_mask = yy2 >= split_y2
    for U_val in (0.0, 0.45):
        V_pair = U_val * np.exp(-0.5 * (diff_y / 1.5) ** 2)
        psi_mat = np.outer(pa.reshape(-1), pb.reshape(-1))  # shape (2*n2, 2*n2)
        def H2_act(M_st, Vp=V_pair):
            # (H1 kron I + I kron H1 + V) acting on flattened (2*n2, 2*n2) matrix:
            # reshape to (2, n2, 2, n2) to apply Vp on (n2, n2)
            res = H1_mat @ M_st + M_st @ H1_mat.T
            if U_val != 0.0:
                res4 = res.reshape(2, n2, 2, n2) + M_st.reshape(2, n2, 2, n2) * Vp[None, :, None, :]
                return res4.reshape(2 * n2, 2 * n2)
            return res

        # Evolve to turnaround & return (n2_steps = 80 with dt = 4.0 -> t = 320)
        st = psi_mat.copy()
        b_tot = b2_bound + abs(U_val) + 0.5
        for _ in range(80):
            st = cheb_step(H2_act, b_tot, st, 4.0)
        # Marginal distributions of particle A and particle B
        st4 = np.abs(st.reshape(2, n2, 2, n2)) ** 2
        pA = np.sum(st4, axis=(0, 2, 3))
        pB = np.sum(st4, axis=(0, 1, 2))
        EA_end = float(np.real(np.trace(st.conj().T @ (H1_mat @ st))))
        EB_end = float(np.real(np.trace(st @ H1_mat @ st.conj().T)))
        two_body_rows.append({
            "U_int": U_val,
            "rec_A": float(np.sum(pA[outer2_mask])),
            "rec_B": float(np.sum(pB[outer2_mask])),
            "EA_end": EA_end,
            "EB_end": EB_end,
            "norm": float(np.sum(st4)),
        })
    lines.append("\n3) Two interacting walkers (n2=64, m=0.7, colliding near turnaround):")
    for r in two_body_rows:
        lines.append(
            f"    U={r['U_int']:.2f}: rec_A={r['rec_A']:.4f}, rec_B={r['rec_B']:.4f}, "
            f"E_A={r['EA_end']:.4f}, E_B={r['EB_end']:.4f}, norm={r['norm']:.6f}"
        )

    # ---- 4) Thermal crowd (Boltzmann ensemble over upper-band q modes around m=0.8) ----
    # Weight Gaussian wavepackets with initial momentum q_i distributed with thermal Boltzmann exp(-w(q)/T)
    qs = np.linspace(-1.2, 1.2, 13)
    w_qs = np.arccos(np.clip(math.cos(0.8) * np.cos(qs), -1.0, 1.0))
    thermal_rows = []
    # Run each q mode once (linearity!), then combine with Boltzmann weights!
    rec_by_q = []
    for q_val in qs:
        pq = ch.packet(idx0, sig=24.0, q0=float(q_val), band=+1)
        for _ in range(n_ticks_full):
            pq = cheb_step(ch.H, b_bound, pq, dt)
        prq = np.sum(np.abs(pq) ** 2, axis=0)
        rec_by_q.append(float(np.sum(prq[outer_mask])))
    rec_by_q = np.array(rec_by_q)
    for T_th in (0.05, 0.15, 0.40):
        weights = np.exp(-w_qs / T_th)
        weights /= np.sum(weights)
        mean_rec = float(np.sum(weights * rec_by_q))
        thermal_rows.append({"T": T_th, "thermal_outer_recovery": mean_rec})
    lines.append("\n4) Thermal crowd (Boltzmann mixture of q modes at T=0.05..0.40, no cooling):")
    for r in thermal_rows:
        lines.append(f"    T={r['T']:.2f}: mean outer recovery = {r['thermal_outer_recovery']:.4f}")

    # ---- 5) Far round-trip return times 2 * 4M ln(1/gap) for electron & proton ----
    # Electron mass from cached S003M.json: 0.51099895069 MeV; Proton & M_Pl & G*Msun/c^3 from memory
    M_Pl_MeV = 1.22089e22       # from memory
    m_e_MeV = 0.51099895069     # cached S003M.json
    m_p_MeV = 938.272088        # from memory
    t_Msun_s = 4.92549e-6       # G M_sun / c^3, from memory
    m_e_ang = m_e_MeV / M_Pl_MeV
    m_p_ang = m_p_MeV / M_Pl_MeV
    scale_rows = []
    for label, mang in (("electron", m_e_ang), ("proton", m_p_ang)):
        gap = 2.0 * mang / pi  # gap = 1 - u_turn = 2*m/pi
        rt_over_M = 8.0 * math.log(1.0 / gap)  # 2 * 4M ln(1/gap)
        rt_Msun_ms = rt_over_M * t_Msun_s * 1e3
        rt_SgrA_s = rt_over_M * (4.0e6 * t_Msun_s)
        scale_rows.append({
            "particle": label,
            "m_over_MPl": mang,
            "gap": gap,
            "round_trip_over_M": rt_over_M,
            "round_trip_1Msun_ms": rt_Msun_ms,
            "round_trip_SgrA_s": rt_SgrA_s,
        })
    lines.append("\n5) Far round-trip return times 2 * 4M ln(1/gap) (from memory constants flagged):")
    for r in scale_rows:
        lines.append(
            f"    {r['particle']:8s}: m={r['m_over_MPl']:.4e}, gap={r['gap']:.4e}, "
            f"Delta t_rt = {r['round_trip_over_M']:.2f} M  ({r['round_trip_1Msun_ms']:.3f} ms at 1 Msun; {r['round_trip_SgrA_s']:.1f} s at 4e6 Msun)"
        )

    out_text = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_text)
    (OUT_DIR / "results.json").write_text(
        json.dumps(
            {
                "coherent_recovery": rec_coh,
                "dephase": dephase_rows,
                "energy_loss": energy_loss_rows,
                "two_body": two_body_rows,
                "thermal_crowd": thermal_rows,
                "physical_scales": scale_rows,
            },
            indent=2,
        )
    )
    print(out_text)


if __name__ == "__main__":
    main()
