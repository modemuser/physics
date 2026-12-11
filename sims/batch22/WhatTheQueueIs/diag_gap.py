#!/usr/bin/env python3
"""Quick 2-second diagnostic: why did 3a_decomposed_ruler_wait plateau at ~9.2% gap for scale=4,8,16?"""
import math
import numpy as np
from run import build_ruler_map, build_sturmian_delays, DecomposedChain, cry1205_v2, field_N, field_psi2

def diag(S=8, scale=4, sig_x=10.0):
    x_min, x_max, M, m, x0 = 35.0, 220.0, 40.0, 0.05, 120.0
    x_arr, N_arr, psi2_arr, _ = build_ruler_map(x_min, x_max, M, S=S, uniform=False)
    Np = len(x_arr)
    D = build_sturmian_delays(scale / N_arr)
    ch = DecomposedChain(Np, D, m)
    j0 = int(np.argmin(np.abs(x_arr - x0)))
    sig_j = sig_x * S * field_psi2(x0, M)
    avg_D0 = scale / field_N(x0, M)
    psi = ch.make_packet(j0, sig_j, m_eff_local=m, avg_D_local=avg_D0)

    n_t = 2400 * scale
    rec = 80 * scale
    js = np.arange(Np, dtype=float)
    ts, xm, jm, Nm = [], [], [], []
    # Also track energy / band purity via P(j < j0) vs P(j > j0) at final step!
    for t in range(n_t + 1):
        if t % rec == 0:
            P = ch.place_probs(psi)
            ts.append(t)
            jm.append(float(np.sum(js * P)))
            xm.append(float(np.sum(x_arr * P)))
            Nm.append(float(np.sum(N_arr * P)))
            if t == n_t:
                p_right_of_x0 = float(np.sum(P[x_arr > x0]))
                p_left_of_x0 = float(np.sum(P[x_arr <= x0]))
                # Split P into moving-inward (x < x0 - 5) vs moving-outward (x > x0 + 5)
                x_in = float(np.sum(x_arr[x_arr < x0] * P[x_arr < x0]) / max(1e-12, p_left_of_x0))
        if t < n_t:
            psi = ch.step(psi)

    ts = np.array(ts); xm = np.array(xm); jm = np.array(jm); Nm = np.array(Nm)
    vj = np.gradient(jm, ts)
    v_loc = vj / (Nm / float(scale))
    v2_walk = v_loc[-4] ** 2
    v2_pred = cry1205_v2(m, Nm[0], Nm[-4])
    # Also compute v2 using N(x_mean) vs N_mean, and at midpoint vs end!
    N_at_xm = field_N(xm, M)
    v2_pred_x = cry1205_v2(m, N_at_xm[0], N_at_xm[-4])
    # Check packet RMS width in x
    P_end = ch.place_probs(psi)
    sig_x_end = math.sqrt(float(np.sum(((x_arr - xm[-1]) ** 2) * P_end)))
    print(f"S={S:2d} scale={scale:2d} sig_x={sig_x:4.1f} | p_out={p_right_of_x0:.4f} | "
          f"v2_walk={v2_walk:.6f} vs CRY(Nm)={v2_pred:.6f} ({100*(v2_walk/v2_pred-1):+.2f}%) | "
          f"vs CRY(N(xm))={v2_pred_x:.6f} ({100*(v2_walk/v2_pred_x-1):+.2f}%) | sig_x_end={sig_x_end:.2f}")

if __name__ == "__main__":
    diag(S=8, scale=4, sig_x=10.0)
    diag(S=16, scale=4, sig_x=10.0)
    diag(S=8, scale=4, sig_x=2.5)
    diag(S=16, scale=16, sig_x=2.5)
