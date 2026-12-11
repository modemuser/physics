#!/usr/bin/env python3
"""
Batch 22 — Q2: IsTheClockBack (Fixed: active-site deque, ZERO dummy placeholders!)
Zero D[j] array! Live bit-crowd streams b_j(t) in {0, 1} gate advancing events at place j:
  - 2A_det_free / 2A_rnd_free: advance + apply C(m) iff b_j(t) == 0 (free tick, density alpha = 1 - omega).
    Analytic prediction: N_eff = 2 alpha = 1 - u (HALF the gravitational redshift slope of alpha/omega!).
  - 2B_det_quotient / 2B_rnd_quotient: two-rule rate (1/4)*(alpha/omega) driven by deterministic Sturmian
    vs stochastic fluctuating bit crowds.
"""
import json
import math
import time
from collections import deque
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def field_u(x, M):
    return M / (2.0 * np.abs(x))


def field_N(x, M):
    u = field_u(x, M)
    return (1.0 - u) / (1.0 + u)


def field_psi2(x, M):
    u = field_u(x, M)
    return (1.0 + u) ** 2


def field_omega(x, M):
    return 0.5 * (1.0 + field_u(x, M))


def build_ruler_map(x_min, x_max, M, S=8):
    xs_list = []
    x_edges = np.arange(x_min, x_max, 1.0)
    cum = 0.0
    prev_int = 0
    for x in x_edges:
        xc = x + 0.5
        cum += float(S * field_psi2(xc, M))
        cur_int = int(round(cum))
        cnt = max(1, cur_int - prev_int)
        prev_int = cur_int
        for s in range(cnt):
            xs_list.append(x + (s + 0.5) / cnt)
    x_arr = np.array(xs_list, dtype=float)
    return x_arr, field_N(x_arr, M), field_psi2(x_arr, M), field_omega(x_arr, M)


def run_crowd_walk(mode, x_min=35.0, x_max=220.0, M=40.0, S=8, m=0.05, x0=120.0,
                   sig_x=10.0, n_local_events=2400, seed=7):
    x_arr, N_arr, psi2_arr, omega_arr = build_ruler_map(x_min, x_max, M, S=S)
    Np = len(x_arr)
    alpha_arr = 1.0 - omega_arr
    j0 = int(np.argmin(np.abs(x_arr - x0)))
    sig_j = sig_x * S * field_psi2(x0, M)

    rng = np.random.default_rng(seed)

    # Circulating field-crowd bit rings (no D[j]!)
    B_2A = 400
    n_free_2A = np.clip(np.round(B_2A * alpha_arr).astype(int), 1, B_2A - 1)
    B_2B = 400
    n_adv_2B = np.clip(np.round(B_2B * N_arr / 4.0).astype(int), 1, B_2B - 1)

    rings = np.zeros((Np, B_2A), dtype=np.uint8)
    is_det = "det" in mode
    is_2A = mode.startswith("2A")
    counts = n_free_2A if is_2A else n_adv_2B
    for j in range(Np):
        na = counts[j]
        if is_det:
            pos = np.floor(np.arange(na) * B_2A / na).astype(int)
            rings[j, pos] = 1
        else:
            perm = rng.permutation(B_2A)
            rings[j, perm[:na]] = 1

    # Active-site FIFO deques (empty beyond occupied amplitudes -> ZERO dummy wait!)
    Rq = [deque() for _ in range(Np)]
    Lq = [deque() for _ in range(Np)]
    js = np.arange(Np, dtype=float)
    env = np.exp(-((js - j0) ** 2) / (4.0 * sig_j ** 2))
    v0 = 1.0 / math.sqrt(2.0)

    # Seed initial upper-band rest packet directly at slot 0 (or 1..d_seed for energy matching)
    # Using slot 0 only is exact if d_seed=1, or d_seed = round(1/rate0) with phase E0 = m/d_seed:
    rate0 = (alpha_arr[j0] if is_2A else N_arr[j0] / 4.0)
    d_seed = max(1, int(round(1.0 / rate0)))
    E0 = m / float(d_seed)
    active = set()
    norm2 = 0.0
    for j in range(Np):
        if env[j] > 1e-10:
            for s in range(d_seed):
                ph = complex(math.cos(E0 * s), -math.sin(E0 * s))
                a = env[j] * v0 * ph / math.sqrt(d_seed)
                Rq[j].append(a)
                Lq[j].append(a)
                norm2 += 2.0 * (abs(a) ** 2)
            active.add(j)

    inv_nrm = 1.0 / math.sqrt(norm2)
    for j in active:
        Rq[j] = deque(z * inv_nrm for z in Rq[j])
        Lq[j] = deque(z * inv_nrm for z in Lq[j])

    cm, sm = math.cos(m), math.sin(m)
    if is_2A:
        n_ticks = n_local_events * 2
        rec = 160
        eff_N_arr = 2.0 * alpha_arr
        eff_scale = 2.0
    else:
        n_ticks = n_local_events * 4
        rec = 320
        eff_N_arr = N_arr
        eff_scale = 4.0

    ts, xm, jm, Nm_eff, norms, sig_xs = [], [], [], [], [], []
    j_idx = np.arange(Np, dtype=int)

    for t in range(n_ticks + 1):
        if t % rec == 0:
            P = np.zeros(Np, dtype=float)
            for j in active:
                P[j] = sum(abs(z) ** 2 for z in Rq[j]) + sum(abs(z) ** 2 for z in Lq[j])
            nrm = float(np.sum(P))
            norms.append(nrm)
            ts.append(t)
            j_m = float(np.sum(js * P))
            x_m = float(np.sum(x_arr * P))
            jm.append(j_m)
            xm.append(x_m)
            Nm_eff.append(float(np.sum(eff_N_arr * P)))
            sig_xs.append(math.sqrt(float(np.sum(((x_arr - x_m) ** 2) * P))))
        if t < n_ticks:
            if is_det:
                col = t % B_2A
                gate = rings[:, col]
            else:
                # Independent stochastic crowd read per site per tick
                gate = rings[j_idx, rng.integers(0, B_2A, size=Np)]

            # Process only active sites where gate[j] == 1
            to_push_R = []
            to_push_L = []
            next_active = set()
            for j in list(active):
                if gate[j]:
                    r_in = Rq[j].popleft() if Rq[j] else 0.0j
                    l_in = Lq[j].popleft() if Lq[j] else 0.0j
                    if r_in != 0.0j or l_in != 0.0j:
                        r_out = cm * r_in + 1j * sm * l_in
                        l_out = 1j * sm * r_in + cm * l_in
                        if j + 1 < Np:
                            to_push_R.append((j + 1, r_out))
                        else:
                            to_push_L.append((j, r_out))
                        if j - 1 >= 0:
                            to_push_L.append((j - 1, l_out))
                        else:
                            to_push_R.append((j, l_out))
                if Rq[j] or Lq[j]:
                    next_active.add(j)

            for dst, val in to_push_R:
                Rq[dst].append(val)
                next_active.add(dst)
            for dst, val in to_push_L:
                Lq[dst].append(val)
                next_active.add(dst)
            active = next_active

    ts = np.array(ts, dtype=float)
    xm = np.array(xm, dtype=float)
    jm = np.array(jm, dtype=float)
    Nm_eff = np.array(Nm_eff, dtype=float)
    vj = np.gradient(jm, ts)
    v_loc = vj / (Nm_eff / eff_scale)
    v2_walk = float(v_loc[-4] ** 2)

    N_xm_eff = (2.0 * (1.0 - field_omega(xm, M))) if is_2A else field_N(xm, M)
    N_xm_two = field_N(xm, M)

    def cry(N0, N1):
        r = N0 / N1
        return 1.0 - (math.sin(m) ** 2) / (math.sin(m * r) ** 2)

    return {
        "mode": mode,
        "dx": float(xm[-1] - xm[0]),
        "dj": float(jm[-1] - jm[0]),
        "sig_x_0": float(sig_xs[0]),
        "sig_x_end": float(sig_xs[-1]),
        "norm_drift": float(np.max(np.abs(np.array(norms) - 1.0))),
        "v2_walk": v2_walk,
        "v2_pred_Neff_at_xm": cry(N_xm_eff[0], N_xm_eff[-4]),
        "v2_pred_two_rules_at_xm": cry(N_xm_two[0], N_xm_two[-4]),
    }


def main():
    t0 = time.time()
    lines = ["=== Q2: IsTheClockBack (Zero D[j] array; live bit-crowd gating) ==="]
    res_all = {}
    for md in ["2A_det_free", "2A_rnd_free", "2B_det_quotient", "2B_rnd_quotient"]:
        r = run_crowd_walk(md)
        res_all[md] = r
        line = (f"{md:16s} | norm_drift={r['norm_drift']:.1e} | dx={r['dx']:+8.3f} | "
                f"sig_x={r['sig_x_0']:.1f}->{r['sig_x_end']:.1f} | "
                f"v2_walk={r['v2_walk']:.6f} | v2(N_eff)={r['v2_pred_Neff_at_xm']:.6f} | "
                f"v2(alpha/omega)={r['v2_pred_two_rules_at_xm']:.6f}")
        print(line); lines.append(line)

    res_all["elapsed_s"] = time.time() - t0
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(res_all, indent=2))
    print(f"Done in {res_all['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
