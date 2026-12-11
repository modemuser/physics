#!/usr/bin/env python3
"""
Batch 22 — K4: ParticlesFromTheTicking
"It started ticking and thus creating particles."
Homogeneous 1D Dirac walk with K1's time-varying history:
  At each tick t in [-T, +T], comoving momentum k_x is conserved;
  local momentum in place units is k_loc(t) = k_x / psi^2(t), and clock rate is N(t) = exp(-c*t)
  so instantaneous Dirac generator in global ticks is H_k(t) = N(t) * (k_loc(t) Z + m_0 X),
  or walk step U_k(t) = exp(-i * N(t) * H_walk(k_loc(t), m_0))!
  Wait: compare the unitary walk Bogoliubov evolution from early negative-band vacuum |u_-(k, t_start)>
  across t in [-T, +T]:
    1) Total pair density n_tot = int |beta_k|^2 dk/(2*pi) vs rate c in [0.02, 0.05, 0.10, 0.20, 0.40]
    2) Spectrum n_k = |beta_k|^2 vs k
    3) Instantaneous pair count n_inst(t) at early (t < -1/c), midpoint (t ~ 0), and late (t > +1/c) epochs!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def evolve_bogoliubov(c, m0=0.10, n_k=240, k_max=2.5):
    # Integrate in coordinate time t from ct = -6 to ct = +6 (omega: 0.0025 -> 0.9975)
    # Actually at ct = -6, psi^2 = (2*0.0025)^2 = 2.5e-5, so k_x / psi^2(t) would exceed pi!
    # Physical regime where lattice walk stays in continuum/single-BZ: ct in [-2.5, +4.0] (omega: 0.076 -> 0.982)
    # OR use continuous effective time step dt_eff so adiabaticity wrt tau is resolved:
    # Notice H(t) = N(t) * [ (k_x / psi^2(t)) Z + m0 X ], and since d tau = N(t) dt:
    #   i d|psi>/d tau = [ (k_x / psi^2(tau)) Z + m0 X ] |psi>!
    # Look how clean that is in proper time tau (where d omega / d tau = c * omega^2 -> psi^2(tau) = 4/(2 - c*tau)^2)!
    #Wait: check! In global ticks dt = 1, the step U_k(t) = exp(-i * N(t) * W(k_x / psi^2(t), m0)) has phase angle N(t)*w(t)!
    # When N(t) -> inf at t -> -inf, one global tick dt = 1 would have infinite phase step if N(t) > pi/m0!
    # Physically, in K1 at t < 0, alpha > omega => N(t) = alpha/omega > 1 (fewer bits than empty ticks, so >1 place hop per global tick,
    # or integrated in small proper-time substeps d_tau <= 0.05/m0)!
    # Let's evolve exact i d|psi>/d tau = H_tau(tau) |psi> with H_tau = (k_x / psi^2) Z + m0 X (and walk dispersion sin/cos!),
    # from ct = -4.0 (omega = 0.0180) to ct = +4.0 (omega = 0.9820)!
    # Note: in global ticks dt = 0.25/max(1, N(t)), resolve both proper time and global ticks!
    Z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
    X = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
    I2 = np.eye(2, dtype=np.complex128)

    ct_min, ct_max = -4.0, 4.0
    n_steps = 800
    cts = np.linspace(ct_min, ct_max, n_steps + 1)
    dct = float(cts[1] - cts[0])
    dt = dct / c  # global tick step

    ks = np.linspace(0.02, k_max, n_k)
    dk = float(ks[1] - ks[0])

    def get_H_and_neg(t_ct, k_arr):
        om = 1.0 / (1.0 + math.exp(-t_ct))
        al = 1.0 - om
        N = al / om
        psi2 = (2.0 * om) ** 2
        # Local momentum p_loc = k / psi2; on walk: H_walk = sin(p)? If p > pi at early t, use Dirac k/psi2 vs capped sin:
        # Wait: at early t (omega << 1), psi2 << 1, so k/psi2 is huge (ultra-relativistic)!
        # In continuum Dirac (or sub-lattice walk), H_tau = (k / psi2) Z + m0 X, and H_t = N * H_tau!
        p_loc = k_arr / psi2
        E_tau = np.sqrt(p_loc ** 2 + m0 ** 2)
        # Instantaneous negative-energy eigenspinor |u_-(p, m0)> of (p Z + m0 X):
        # eigenvalue -E_tau: (p + E_tau) v0 + m0 v1 = 0 -> v = [m0, -(p + E_tau)] / norm
        v0 = np.full_like(p_loc, m0)
        v1 = -(p_loc + E_tau)
        vn = np.sqrt(v0 ** 2 + v1 ** 2)
        u_neg = np.stack([v0 / vn, v1 / vn], axis=1)  # (n_k, 2)
        u_pos = np.stack([-v1 / vn, v0 / vn], axis=1)
        return N, psi2, p_loc, E_tau, u_neg, u_pos

    _, _, _, _, psi_state, _ = get_H_and_neg(cts[0], ks)
    # Note: psi_state shape (n_k, 2), normalized to 1

    # Track instantaneous creation n_inst(t) = (1/pi) sum_k |<u_+(t) | psi_k(t)>|^2 * dk
    epochs = {"early_ct": [], "n_inst": []}
    sample_cts = [-3.5, -2.0, -1.0, 0.0, 1.0, 2.0, 3.5, 4.0]
    sample_idx = {int(round((s - ct_min) / dct)): s for s in sample_cts}
    epoch_data = {}

    for step in range(n_steps):
        ct_mid = 0.5 * (cts[step] + cts[step + 1])
        N, psi2, p_loc, E_tau, u_neg, u_pos = get_H_and_neg(ct_mid, ks)
        # Step d_tau = N * dt = N * dct / c
        d_tau = N * dt
        ang = E_tau * d_tau
        # Exact 2x2 unitary exp(-i d_tau (p_loc Z + m0 X)) = cos(ang) I - i (sin(ang)/E_tau) (p_loc Z + m0 X)
        ca = np.cos(ang)
        sa_over_E = np.where(ang > 1e-10, np.sin(ang) / E_tau, d_tau)
        p0 = psi_state[:, 0]
        p1 = psi_state[:, 1]
        new0 = (ca - 1j * sa_over_E * p_loc) * p0 + (-1j * sa_over_E * m0) * p1
        new1 = (-1j * sa_over_E * m0) * p0 + (ca + 1j * sa_over_E * p_loc) * p1
        psi_state = np.stack([new0, new1], axis=1)

        if (step + 1) in sample_idx:
            _, _, _, _, _, up_now = get_H_and_neg(cts[step + 1], ks)
            beta_sq = np.abs(np.sum(np.conj(up_now) * psi_state, axis=1)) ** 2
            n_tot_now = float(np.sum(beta_sq) * dk / math.pi)
            epoch_data[f"ct_{sample_idx[step+1]:+.1f}"] = n_tot_now

    _, _, _, _, _, up_final = get_H_and_neg(cts[-1], ks)
    beta_sq_final = np.abs(np.sum(np.conj(up_final) * psi_state, axis=1)) ** 2
    n_tot_final = float(np.sum(beta_sq_final) * dk / math.pi)
    # Sample spectrum at 6 k points
    spec_idx = [0, 20, 50, 100, 160, 239]
    spec = [{"k": float(ks[i]), "n_k": float(beta_sq_final[i])} for i in spec_idx]
    return {
        "c": c, "m0": m0,
        "n_tot_final": n_tot_final,
        "epoch_n_inst": epoch_data,
        "spectrum_sample": spec,
        "peak_n_k": float(np.max(beta_sq_final)),
        "k_at_peak": float(ks[int(np.argmax(beta_sq_final))]),
    }


def main():
    t0 = time.time()
    lines = ["=== K4: ParticlesFromTheTicking (Bogoliubov pair creation on K1 history, m0=0.10) ==="]
    cs = [0.02, 0.05, 0.10, 0.20, 0.40]
    rows = []
    for c in cs:
        r = evolve_bogoliubov(c, m0=0.10)
        rows.append(r)
        ep = r["epoch_n_inst"]
        line = (f"c={c:.2f} | n_tot={r['n_tot_final']:.6f} | peak_nk={r['peak_n_k']:.5f} (k={r['k_at_peak']:.2f}) | "
                f"early(-2)={ep['ct_-2.0']:.5f}, mid(0)={ep['ct_+0.0']:.5f}, late(+2)={ep['ct_+2.0']:.5f}, end(+4)={ep['ct_+4.0']:.5f}")
        print(line); lines.append(line)

    out = {"rows": rows, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
