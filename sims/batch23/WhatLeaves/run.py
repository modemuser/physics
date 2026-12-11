#!/usr/bin/env python3
"""
Batch 23 — E4: WhatLeaves ([two-rule comparison])
Measure far outward energy/number flux J_out(t) from a limit in |0_flat>:
  (i)  Static queue chain U_queue (L = 600, n_ticks = 320, far probe x in [70, 90])
       to test whether the t=0 quench transient decays toward 0 at late times.
  (ii) Place-level H_queue(t) = {N(x, t), H_walk}/2 (L = 280, far probe x in [50, 75],
       t = 0..180): compare static N(x) vs dynamically forming N(x, t) ramping from
       uniform N = 1 at t = 0 to N_final(x) over t_ramp = 80.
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
    def __init__(self, L, N_arr, m=0.004, scale=2):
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

    def step_fwd_batch(self, states):
        nxt = np.empty_like(states)
        if len(self.int_src) > 0:
            nxt[:, 0, self.int_dst] = states[:, 0, self.int_src]
            nxt[:, 1, self.int_dst] = states[:, 1, self.int_src]
        r_ex = states[:, 0, self.exit_idx]
        l_ex = states[:, 1, self.exit_idx]
        nxt[:, 0, self.hop_R_dst] = self.cm * r_ex + 1j * self.sm * l_ex
        nxt[:, 1, self.hop_L_dst] = 1j * self.sm * r_ex + self.cm * l_ex
        return nxt


def run_static_queue_flux(L=600, kappa=0.04, m=0.004, scale=2, n_ticks=320):
    ks, w_k, u_neg, u_pos = build_flat_projectors(L, m=m)
    x_coords = np.arange(L, dtype=float) - (L / 2.0)
    N_arr = np.clip(kappa * np.abs(x_coords), 0.05, 1.0)
    qc = QueueChain(L, N_arr, m=m, scale=scale)

    j_idx = np.arange(L, dtype=float)
    states = np.zeros((L, 2, qc.n_slots), dtype=np.complex128)
    for j in range(L):
        d = int(qc.D[j]); s0 = int(qc.offsets[j])
        rs = np.arange(d, dtype=float)
        ph = np.exp(-1j * w_k[:, None] * rs[None, :] / float(d)) / math.sqrt(d)
        plane = np.exp(1j * ks * j_idx[j]) / math.sqrt(L)
        states[:, 0, s0:s0 + d] = (u_neg[:, 0] * plane)[:, None] * ph
        states[:, 1, s0:s0 + d] = (u_neg[:, 1] * plane)[:, None] * ph

    far_sites = np.where((x_coords >= 70.0) & (x_coords <= 90.0))[0]
    far_exit = qc.exit_idx[far_sites]
    dirac_mask = np.abs(ks) <= 0.60

    ts, jN_all, jE_all, jN_dirac, jE_dirac = [], [], [], [], []
    prev_exit = None
    for t in range(n_ticks + 1):
        cur_exit = states[:, :, far_exit]
        if prev_exit is not None and t % scale == 0:
            r_cur, l_cur = cur_exit[:, 0, :], cur_exit[:, 1, :]
            r_prv, l_prv = prev_exit[:, 0, :], prev_exit[:, 1, :]
            jn_k = np.mean(np.abs(r_cur) ** 2 - np.abs(l_cur) ** 2, axis=1) * scale
            je_k = np.mean(-np.imag(np.conj(r_prv) * r_cur - np.conj(l_prv) * l_cur), axis=1) * scale
            ts.append(t)
            jN_all.append(float(np.sum(jn_k)))
            jE_all.append(float(np.sum(je_k)))
            jN_dirac.append(float(np.sum(jn_k[dirac_mask])))
            jE_dirac.append(float(np.sum(je_k[dirac_mask])))
        if t % scale == 0:
            prev_exit = cur_exit.copy()
        if t < n_ticks:
            states = qc.step_fwd_batch(states)

    return {"L": L, "n_ticks": n_ticks, "ts": ts, "jN_all": jN_all, "jE_all": jE_all,
            "jN_dirac": jN_dirac, "jE_dirac": jE_dirac}


def run_hqueue_flux(L=280, kappa=0.04, m=0.004, t_ramp=60.0, n_ticks=180, dynamic=True):
    """
    [two-rule comparison] Place-level unitary U(t) = exp(-i H_queue(t) dt) with dt = 0.5:
      H_queue(t) = 0.5 * (N(x, t) H_walk + H_walk N(x, t)).
    Compare static (N_target from t=0) vs forming limit (N(x, 0)=1 ramping smoothly to N_target).
    """
    ks, w_k, u_neg, u_pos = build_flat_projectors(L, m=m)
    x_coords = np.arange(L, dtype=float) - (L / 2.0)
    N_target = np.clip(kappa * np.abs(x_coords), 0.05, 1.0)

    dim_p = 2 * L
    H_walk = np.zeros((dim_p, dim_p), dtype=np.complex128)
    j_idx = np.arange(L, dtype=float)
    psi = np.zeros((dim_p, L), dtype=np.complex128)  # columns = L occupied modes of |0_flat>
    for ik, k in enumerate(ks):
        plane = np.exp(1j * k * j_idx) / math.sqrt(L)
        vp = np.zeros(dim_p, dtype=np.complex128)
        vn = np.zeros(dim_p, dtype=np.complex128)
        vp[0::2] = u_pos[ik, 0] * plane; vp[1::2] = u_pos[ik, 1] * plane
        vn[0::2] = u_neg[ik, 0] * plane; vn[1::2] = u_neg[ik, 1] * plane
        H_walk += w_k[ik] * np.outer(vp, vp.conj()) - w_k[ik] * np.outer(vn, vn.conj())
        psi[:, ik] = vn

    far_sites = np.where((x_coords >= 50.0) & (x_coords <= 75.0))[0]
    dirac_mask = np.abs(ks) <= 0.60
    dt = 1.0
    ts, jN_all, jE_all, jN_dirac, jE_dirac = [], [], [], [], []
    prev_far = None

    # Precompute static U_static if not dynamic
    U_static = None
    if not dynamic:
        Nd = np.repeat(N_target, 2)
        Hq = 0.5 * (Nd[:, None] * H_walk + H_walk * Nd[None, :])
        Hq = 0.5 * (Hq + Hq.conj().T)
        ev, evec = np.linalg.eigh(Hq)
        U_static = (evec * np.exp(-1j * ev * dt)) @ evec.conj().T

    for t in range(n_ticks + 1):
        cur_r = psi[2 * far_sites, :]     # (n_far, L)
        cur_l = psi[2 * far_sites + 1, :]
        if prev_far is not None:
            pr_r, pr_l = prev_far
            jn_k = np.mean(np.abs(cur_r) ** 2 - np.abs(cur_l) ** 2, axis=0)
            je_k = np.mean(-np.imag(np.conj(pr_r) * cur_r - np.conj(pr_l) * cur_l), axis=0)
            ts.append(t)
            jN_all.append(float(np.sum(jn_k)))
            jE_all.append(float(np.sum(je_k)))
            jN_dirac.append(float(np.sum(jn_k[dirac_mask])))
            jE_dirac.append(float(np.sum(je_k[dirac_mask])))
        prev_far = (cur_r.copy(), cur_l.copy())

        if t < n_ticks:
            if not dynamic:
                psi = U_static @ psi
            else:
                ramp = math.tanh((t + 0.5) / t_ramp)
                N_t = 1.0 - ramp * (1.0 - N_target)
                Nd = np.repeat(N_t, 2)
                Hq = 0.5 * (Nd[:, None] * H_walk + H_walk * Nd[None, :])
                Hq = 0.5 * (Hq + Hq.conj().T)
                ev, evec = np.linalg.eigh(Hq)
                U_t = (evec * np.exp(-1j * ev * dt)) @ evec.conj().T
                psi = U_t @ psi

    return {"L": L, "dynamic": dynamic, "n_ticks": n_ticks, "ts": ts,
            "jN_all": jN_all, "jE_all": jE_all, "jN_dirac": jN_dirac, "jE_dirac": jE_dirac}


def main():
    t0 = time.time()
    lines = ["=== E4: WhatLeaves ([two-rule comparison]) ==="]
    r_q = run_static_queue_flux()
    r_hs = run_hqueue_flux(dynamic=False)
    r_hd = run_hqueue_flux(dynamic=True)

    for label, r in [("Static U_queue (L=600)", r_q),
                     ("Static H_queue (L=280)", r_hs),
                     ("Forming Dynamic H_queue(t) (L=280)", r_hd)]:
        lines.append(f"\n--- {label} ---")
        print(f"\n--- {label} ---")
        ts = np.array(r["ts"])
        jn_d, je_d = np.array(r["jN_dirac"]), np.array(r["jE_dirac"])
        jn_a, je_a = np.array(r["jN_all"]), np.array(r["jE_all"])
        step = max(1, len(ts) // 10)
        for i in range(0, len(ts), step):
            line = (f"  t={ts[i]:3d}: Dirac(jN={jn_d[i]:+.4e}, jE={je_d[i]:+.4e}) | "
                    f"All(jN={jn_a[i]:+.4e}, jE={je_a[i]:+.4e})")
            print(line); lines.append(line)
        peak_i = int(np.argmax(np.abs(je_d)))
        late_mask = ts >= ts[-1] * 0.75
        l_sum = (f"  Peak |jE_dirac|={je_d[peak_i]:+.4e} at t={ts[peak_i]} | "
                 f"Late mean (t>={int(ts[-1]*0.75)}): Dirac(jN={np.mean(jn_d[late_mask]):+.4e}, jE={np.mean(je_d[late_mask]):+.4e}), "
                 f"All(jN={np.mean(jn_a[late_mask]):+.4e}, jE={np.mean(je_a[late_mask]):+.4e})")
        print(l_sum); lines.append(l_sum)

    out = {"static_queue": r_q, "static_hqueue": r_hs, "dynamic_hqueue": r_hd, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
