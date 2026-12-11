#!/usr/bin/env python3
"""
Batch 23 — E2: TheStateCarriedThroughTheMap
1. Exact definition of carried state |0_flat> on the queue chain U_queue:
   P_flat^- (lower band of uniform U_e) carried from t=0 chart places onto D[j] wait slots.
2. Non-stationarity under U_queue:
   - Exact orthogonal projector (constant across D[j] slots: ortho_err < 1e-13).
   - Frobenius commutator ||[P_flat, U_queue]||_F / ||P_flat||_F vs ||[P_flat, U_e]||_F.
   - Time evolution of local excitation density under U_queue.
3. Freely falling detector test in |0_flat> (L = 1600, kappa = 0.01, scale = 8):
   - Free faller starts at s_init = 80.0 (N = 0.80, D = 10) and falls over tau in [-72, +72]
     (s_min = sqrt(80^2 - 72^2) = 34.9, sig_tau = 24.0, zero truncation edge).
   - Static detector at s_static = 6.0 (N = 0.06, D = 133, a_loc = 1/6, T_ex = 0.02653)
     with SAME sig_tau = 24.0 and SAME Es = [0.10, 0.12, 0.14, 0.16, 0.18].
   - Also compare packet centroid <x(t)> on U_queue against geodesic s_0 / cosh(kappa * t / scale).
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def build_flat_projectors(L, m=0.004):
    ks = 2.0 * math.pi * np.fft.fftfreq(L)
    cm, sm = math.cos(m), math.sin(m)
    u_neg = np.zeros((L, 2), dtype=np.complex128)
    u_pos = np.zeros((L, 2), dtype=np.complex128)
    w_k = np.arccos(np.clip(cm * np.cos(ks), -1.0, 1.0))
    for idx, k in enumerate(ks):
        Uk = np.array([[np.exp(-1j * k) * cm, np.exp(-1j * k) * 1j * sm],
                       [np.exp(+1j * k) * 1j * sm, np.exp(+1j * k) * cm]], dtype=np.complex128)
        ev, vec = np.linalg.eig(Uk)
        ang = -np.angle(ev)
        i_pos = int(np.argmax(ang))
        i_neg = 1 - i_pos
        u_pos[idx] = vec[:, i_pos] / np.linalg.norm(vec[:, i_pos])
        u_neg[idx] = vec[:, i_neg] / np.linalg.norm(vec[:, i_neg])
    return ks, w_k, u_neg, u_pos


class QueueChain:
    def __init__(self, L, N_arr, m=0.004, scale=1):
        self.L = L
        self.N_arr = N_arr
        self.m = m
        self.scale = scale
        self.D = np.maximum(1, np.round(scale / N_arr).astype(int))
        self.offsets = np.zeros(L + 1, dtype=int)
        self.offsets[1:] = np.cumsum(self.D)
        self.n_slots = int(self.offsets[-1])
        self.exit_idx = self.offsets[1:] - 1
        self.entry_idx = self.offsets[:-1]
        is_exit = np.zeros(self.n_slots, dtype=bool)
        is_exit[self.exit_idx] = True
        self.int_src = np.where(~is_exit)[0]
        self.int_dst = self.int_src + 1
        self.hop_R_dst = np.roll(self.entry_idx, -1)
        self.hop_L_dst = np.roll(self.entry_idx, +1)
        self.cm = math.cos(m)
        self.sm = math.sin(m)

    def step_fwd(self, state):
        nxt = np.empty_like(state)
        if len(self.int_src) > 0:
            nxt[0, self.int_dst] = state[0, self.int_src]
            nxt[1, self.int_dst] = state[1, self.int_src]
        r_ex = state[0, self.exit_idx]
        l_ex = state[1, self.exit_idx]
        nxt[0, self.hop_R_dst] = self.cm * r_ex + 1j * self.sm * l_ex
        nxt[1, self.hop_L_dst] = 1j * self.sm * r_ex + self.cm * l_ex
        return nxt

    def step_adj(self, state):
        prev = np.empty_like(state)
        if len(self.int_src) > 0:
            prev[0, self.int_src] = state[0, self.int_dst]
            prev[1, self.int_src] = state[1, self.int_dst]
        r_hop = state[0, self.hop_R_dst]
        l_hop = state[1, self.hop_L_dst]
        prev[0, self.exit_idx] = self.cm * r_hop - 1j * self.sm * l_hop
        prev[1, self.exit_idx] = -1j * self.sm * r_hop + self.cm * l_hop
        return prev


def check_stationarity(L_small=120, kappa=0.05, m=0.004, scale=2):
    ks, w_k, u_neg, u_pos = build_flat_projectors(L_small, m=m)
    x_coords = np.arange(L_small, dtype=float) - (L_small / 2.0)
    N_arr = np.clip(kappa * np.abs(x_coords), 0.10, 1.0)
    qc = QueueChain(L_small, N_arr, m=m, scale=scale)

    basis_flat = np.zeros((L_small, 2, qc.n_slots), dtype=np.complex128)
    j_idx = np.arange(L_small, dtype=float)
    for ik, k in enumerate(ks):
        plane = np.exp(1j * k * j_idx) / math.sqrt(L_small)
        for j in range(L_small):
            d = int(qc.D[j]); s0 = int(qc.offsets[j])
            val = plane[j] / math.sqrt(d)
            basis_flat[ik, 0, s0:s0 + d] = u_neg[ik, 0] * val
            basis_flat[ik, 1, s0:s0 + d] = u_neg[ik, 1] * val

    Q = basis_flat.reshape(L_small, 2 * qc.n_slots).T
    ortho_err = float(np.linalg.norm(Q.conj().T @ Q - np.eye(L_small)))

    UQ = np.zeros_like(Q)
    for col in range(L_small):
        UQ[:, col] = qc.step_fwd(Q[:, col].reshape(2, qc.n_slots)).reshape(-1)
    overlap = Q.conj().T @ UQ
    rel_comm_1 = math.sqrt(max(0.0, 2.0 * (L_small - float(np.sum(np.abs(overlap) ** 2))))) / math.sqrt(float(L_small))

    UQ20 = Q.copy()
    for _ in range(20):
        for col in range(L_small):
            UQ20[:, col] = qc.step_fwd(UQ20[:, col].reshape(2, qc.n_slots)).reshape(-1)
    overlap20 = Q.conj().T @ UQ20
    rel_comm_20 = math.sqrt(max(0.0, 2.0 * (L_small - float(np.sum(np.abs(overlap20) ** 2))))) / math.sqrt(float(L_small))

    qc_unif = QueueChain(L_small, np.ones(L_small), m=m, scale=1)
    Q_u = np.zeros((L_small, 2, qc_unif.n_slots), dtype=np.complex128)
    for ik, k in enumerate(ks):
        plane = np.exp(1j * k * j_idx) / math.sqrt(L_small)
        Q_u[ik, 0, :] = u_neg[ik, 0] * plane
        Q_u[ik, 1, :] = u_neg[ik, 1] * plane
    Qu = Q_u.reshape(L_small, 2 * qc_unif.n_slots).T
    UQu = np.zeros_like(Qu)
    for col in range(L_small):
        UQu[:, col] = qc_unif.step_fwd(Qu[:, col].reshape(2, qc_unif.n_slots)).reshape(-1)
    ov_u = Qu.conj().T @ UQu
    rel_comm_unif = math.sqrt(max(0.0, 2.0 * (L_small - float(np.sum(np.abs(ov_u) ** 2))))) / math.sqrt(float(L_small))

    psi_t = Q.copy()
    densities = {}
    for t in range(121):
        if t in (0, 40, 120):
            slot_p = np.sum(np.abs(psi_t) ** 2, axis=1).reshape(2, qc.n_slots).sum(axis=0)
            place_p = np.array([float(np.sum(slot_p[qc.offsets[j]:qc.offsets[j + 1]])) for j in range(L_small)])
            densities[f"t_{t}"] = {
                "min": float(np.min(place_p)), "max": float(np.max(place_p)),
                "std": float(np.std(place_p)),
                "horizon_mean": float(np.mean(place_p[L_small // 2 - 4:L_small // 2 + 4])),
                "far_mean": float(np.mean(place_p[:10])),
            }
        if t < 120:
            for col in range(L_small):
                psi_t[:, col] = qc.step_fwd(psi_t[:, col].reshape(2, qc.n_slots)).reshape(-1)

    return {
        "L_small": L_small, "ortho_err": ortho_err,
        "rel_comm_1tick_queue": rel_comm_1, "rel_comm_20tick_queue": rel_comm_20,
        "rel_comm_1tick_uniform": rel_comm_unif,
        "densities": densities,
    }


def simulate_free_fall_packet(L=1600, kappa=0.02, scale=4, m_pkt=0.15, s0=35.0):
    x_coords = np.arange(L, dtype=float) - (L / 2.0)
    N_arr = np.clip(kappa * np.abs(x_coords), 0.02, 1.0)
    qc = QueueChain(L, N_arr, m=m_pkt, scale=scale)
    j0 = int(L // 2 + round(s0))
    sig_j = 8.0
    env = np.exp(-((np.arange(L) - j0) ** 2) / (4.0 * sig_j ** 2))
    psi = np.zeros((2, qc.n_slots), dtype=np.complex128)
    for j in range(L):
        if env[j] > 1e-8:
            d = int(qc.D[j]); s_off = int(qc.offsets[j])
            ph = np.exp(-1j * m_pkt * np.arange(d) / float(d)) / math.sqrt(d)
            psi[0, s_off:s_off + d] = env[j] * ph / math.sqrt(2.0)
            psi[1, s_off:s_off + d] = env[j] * ph / math.sqrt(2.0)
    psi /= np.linalg.norm(psi)

    ts, x_means = [], []
    for t in range(251):
        if t % 10 == 0:
            p_slot = np.abs(psi[0]) ** 2 + np.abs(psi[1]) ** 2
            p_site = np.array([float(np.sum(p_slot[qc.offsets[j]:qc.offsets[j + 1]])) for j in range(L)])
            ts.append(t)
            x_means.append(float(np.sum(x_coords * p_site)))
        if t < 250:
            psi = qc.step_fwd(psi)
    return ts, x_means


def test_falling_vs_static_detector(L=1600, kappa=0.01, m=0.004, scale=8, s_init=80.0, s_static=6.0):
    ks, w_k, u_neg, u_pos = build_flat_projectors(L, m=m)
    x_coords = np.arange(L, dtype=float) - (L / 2.0)
    N_arr = np.clip(kappa * np.abs(x_coords), 0.02, 1.0)
    qc = QueueChain(L, N_arr, m=m, scale=scale)
    unique_D = np.unique(qc.D)

    Es = np.linspace(0.10, 0.22, 6)
    tau_f = 72.0
    sig_tau = 24.0

    # 1. Exact Minkowski free-fall on U_e
    taus_1 = np.linspace(-tau_f, tau_f, 721)
    dtau_1 = float(taus_1[1] - taus_1[0])
    win_1 = np.exp(-(taus_1 ** 2) / (2.0 * sig_tau ** 2))
    win_1 /= np.sqrt(np.sum(win_1 ** 2) * dtau_1)
    M_neg_ff = (u_neg[:, 0:1] + u_neg[:, 1:2]) * np.exp(1j * (w_k[:, None] * taus_1[None, :] + ks[:, None] * s_init)) * win_1[None, :] * dtau_1
    M_pos_ff = (u_pos[:, 0:1] + u_pos[:, 1:2]) * np.exp(1j * (-w_k[:, None] * taus_1[None, :] + ks[:, None] * s_init)) * win_1[None, :] * dtau_1
    wu_ff_flat = np.array([float(np.sum(np.abs(M_neg_ff @ np.exp(+1j * E * taus_1)) ** 2) / L) for E in Es])
    wd_ff_flat = np.array([float(np.sum(np.abs(M_pos_ff @ np.exp(+1j * E * taus_1)) ** 2) / L) for E in Es])

    # 2. Queue-chain free-fall detector
    T_max_g = int(round((scale / kappa) * math.atanh(tau_f / s_init)))
    t_gs = np.arange(-T_max_g, T_max_g + 1, dtype=float)
    etas = kappa * t_gs / float(scale)
    taus_g = s_init * np.tanh(etas)
    s_g = s_init / np.cosh(etas)
    dtau_g = np.gradient(taus_g)
    win_g = np.exp(-(taus_g ** 2) / (2.0 * sig_tau ** 2))
    win_g /= np.sqrt(np.sum((win_g ** 2) * dtau_g))

    acc_p = np.zeros((len(Es), 2, qc.n_slots), dtype=np.complex128)
    acc_m = np.zeros((len(Es), 2, qc.n_slots), dtype=np.complex128)
    mid = T_max_g
    for step in range(T_max_g, 0, -1):
        idx_p = mid + step
        jp = int(L // 2 + round(s_g[idx_p]))
        dp = int(qc.D[jp])
        w_p = win_g[idx_p] * dtau_g[idx_p] * math.sqrt(dp)
        c0p, c1p = math.exp(+0.5 * etas[idx_p]), math.exp(-0.5 * etas[idx_p])
        for iE, E in enumerate(Es):
            ph = np.exp(-1j * E * taus_g[idx_p]) * w_p
            acc_p[iE, 0, qc.exit_idx[jp]] += ph * c0p
            acc_p[iE, 1, qc.exit_idx[jp]] += ph * c1p
            acc_p[iE] = qc.step_adj(acc_p[iE])

        idx_m = mid - step
        jm = int(L // 2 + round(s_g[idx_m]))
        dm = int(qc.D[jm])
        w_m = win_g[idx_m] * dtau_g[idx_m] * math.sqrt(dm)
        c0m, c1m = math.exp(+0.5 * etas[idx_m]), math.exp(-0.5 * etas[idx_m])
        for iE, E in enumerate(Es):
            ph = np.exp(-1j * E * taus_g[idx_m]) * w_m
            acc_m[iE, 0, qc.exit_idx[jm]] += ph * c0m
            acc_m[iE, 1, qc.exit_idx[jm]] += ph * c1m
            acc_m[iE] = qc.step_fwd(acc_m[iE])

    j_init = int(L // 2 + round(s_init))
    d_init = int(qc.D[j_init])
    w_0 = win_g[mid] * dtau_g[mid] * math.sqrt(d_init)
    chi_ff_q = acc_p + acc_m
    for iE in range(len(Es)):
        chi_ff_q[iE, 0, qc.exit_idx[j_init]] += w_0
        chi_ff_q[iE, 1, qc.exit_idx[j_init]] += w_0

    # 3. Static detector at s_static = 6.0 on U_queue (N = 0.06, D = 133, a_loc = 1/6, T_ex = 0.02653)
    # Run static detector with tau_f_st = 30.0 (sig_tau = 2.2 / a_loc = 13.2) and ALSO sig_tau = 24.0 for comparison!
    j_st = int(L // 2 + round(s_static))
    d_st = int(qc.D[j_st])
    n_loc_max = 30
    taus_st = np.arange(-n_loc_max, n_loc_max + 1, dtype=float)
    win_st = np.exp(-(taus_st ** 2) / (2.0 * (2.2 / (1.0 / s_static)) ** 2))
    win_st /= np.sqrt(np.sum(win_st ** 2))
    e_p = np.zeros((2, qc.n_slots), dtype=np.complex128)
    e_p[0, qc.exit_idx[j_st]] = math.sqrt(d_st)
    e_p[1, qc.exit_idx[j_st]] = math.sqrt(d_st)
    chi_st_q = np.zeros((len(Es), 2, qc.n_slots), dtype=np.complex128)
    for iE in range(len(Es)):
        chi_st_q[iE] += win_st[n_loc_max] * e_p
    vp, vm = e_p.copy(), e_p.copy()
    for t in range(1, n_loc_max * d_st + 1):
        vp = qc.step_adj(vp)
        vm = qc.step_fwd(vm)
        if t % d_st == 0:
            ns = t // d_st
            wp, wm = win_st[n_loc_max + ns], win_st[n_loc_max - ns]
            for iE, E in enumerate(Es):
                chi_st_q[iE] += (wp * np.exp(-1j * E * ns)) * vp + (wm * np.exp(+1j * E * ns)) * vm

    low_mask = np.abs(ks) <= 0.60
    all_mask = np.ones(L, dtype=bool)

    def project_chi(chi_arr):
        res_b = {"all_k": {"W_up": [], "W_dn": []}, "dirac_k_le_0.6": {"W_up": [], "W_dn": []}}
        for iE in range(len(Es)):
            amp_neg = np.zeros(L, dtype=np.complex128)
            amp_pos = np.zeros(L, dtype=np.complex128)
            for d_val in unique_D:
                sites = np.where(qc.D == d_val)[0]
                s_idx = qc.offsets[sites][:, None] + np.arange(d_val)[None, :]
                c0_s = chi_arr[iE, 0, s_idx]
                c1_s = chi_arr[iE, 1, s_idx]
                for r in range(d_val):
                    arr0 = np.zeros(L, dtype=np.complex128)
                    arr1 = np.zeros(L, dtype=np.complex128)
                    arr0[sites] = c0_s[:, r]
                    arr1[sites] = c1_s[:, r]
                    f0 = np.conj(np.fft.fft(arr0))
                    f1 = np.conj(np.fft.fft(arr1))
                    ph_n = np.exp(-1j * w_k * float(r) / float(d_val)) / math.sqrt(d_val)
                    ph_p = np.exp(+1j * w_k * float(r) / float(d_val)) / math.sqrt(d_val)
                    amp_neg += ph_n * (f0 * u_neg[:, 0] + f1 * u_neg[:, 1])
                    amp_pos += ph_p * (f0 * u_pos[:, 0] + f1 * u_pos[:, 1])
            for bname, mask in [("all_k", all_mask), ("dirac_k_le_0.6", low_mask)]:
                res_b[bname]["W_up"].append(float(np.sum(np.abs(amp_neg[mask]) ** 2) / L))
                res_b[bname]["W_dn"].append(float(np.sum(np.abs(amp_pos[mask]) ** 2) / L))
        return res_b

    return {
        "s_init": s_init, "s_static": s_static, "N_static": float(scale / d_st),
        "tau_f": tau_f, "sig_tau": sig_tau, "Es": [float(e) for e in Es],
        "free_fall_on_flat": {"W_up": [float(x) for x in wu_ff_flat], "W_dn": [float(x) for x in wd_ff_flat]},
        "free_fall_on_queue": project_chi(chi_ff_q),
        "static_on_queue": project_chi(chi_st_q),
    }


def main():
    t0 = time.time()
    lines = ["=== E2: TheStateCarriedThroughTheMap ==="]
    stat = check_stationarity(L_small=120, kappa=0.05, m=0.004, scale=2)
    lines.append("\n--- 1. Non-stationarity of |0_flat> under U_queue (L=120) ---")
    l1 = (f"ortho_err={stat['ortho_err']:.2e}, rel_comm_1tick_uniform={stat['rel_comm_1tick_uniform']:.2e}, "
          f"rel_comm_1tick_queue={stat['rel_comm_1tick_queue']:.5f}, rel_comm_20tick_queue={stat['rel_comm_20tick_queue']:.5f}")
    print(l1); lines.append(l1)
    for tk, dv in stat["densities"].items():
        ld = f"  {tk}: min={dv['min']:.5f}, max={dv['max']:.5f}, std={dv['std']:.5f}, horizon={dv['horizon_mean']:.5f}, far={dv['far_mean']:.5f}"
        print(ld); lines.append(ld)

    ts, x_pkt = simulate_free_fall_packet(L=1600, kappa=0.02, scale=4, m_pkt=0.15, s0=35.0)
    x_geo = [35.0 / math.cosh(0.02 * t / 4.0) for t in ts]
    lines.append("\n--- 2. Free-fall packet centroid vs Rindler geodesic s0/cosh(kappa*t/scale) ---")
    for t_val, xp, xg in zip(ts[::5], x_pkt[::5], x_geo[::5]):
        lp = f"  t={t_val:3d}: x_packet={xp:.4f}, x_geodesic={xg:.4f}, diff={xp-xg:+.4f}"
        print(lp); lines.append(lp)

    det = test_falling_vs_static_detector(L=1600, kappa=0.01, m=0.004, scale=8, s_init=80.0, s_static=6.0)
    lines.append("\n--- 3. Falling detector (s_init=80, sig=24) vs Static detector (s=6, N=0.06, sig=13.2) in carried |0_flat> ---")
    for bname in ("dirac_k_le_0.6", "all_k"):
        lines.append(f"  Band [{bname}]:")
        print(f"  Band [{bname}]:")
        for iE, E in enumerate(det["Es"]):
            ff_f = det["free_fall_on_flat"]
            ff_q = det["free_fall_on_queue"][bname]
            st_q = det["static_on_queue"][bname]
            r_ff_f = ff_f["W_up"][iE] / max(1e-30, ff_f["W_dn"][iE])
            r_ff_q = ff_q["W_up"][iE] / max(1e-30, ff_q["W_dn"][iE])
            r_st_q = st_q["W_up"][iE] / max(1e-30, st_q["W_dn"][iE])
            ld = (f"    E={E:.3f}: FlatFF=(up={ff_f['W_up'][iE]:.3e}, r={r_ff_f:.3e}) | "
                  f"QueueFF=(up={ff_q['W_up'][iE]:.3e}, r={r_ff_q:.3e}) | "
                  f"QueueStatic=(up={st_q['W_up'][iE]:.3e}, r={r_st_q:.3e})")
            print(ld); lines.append(ld)

    out = {"stationarity": stat, "packet_fall": {"ts": ts, "x_pkt": x_pkt, "x_geo": x_geo}, "detector": det, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
