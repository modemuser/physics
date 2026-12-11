#!/usr/bin/env python3
"""
Batch 23 — E7: EquivalenceForBodies ([two-rule comparison])
Weight = inertia on the Batch 22 Q1 3a decomposed queue chain (S*psi^2 places per unit x,
Sturmian delays D[j] ~ scale / N[j], positive-energy rest packet (1, -1)/sqrt(2)):
  1. Measure free-fall acceleration a_free (F = 0) for m = 0.05, 0.15, 0.30 at x0 = 100 (u = 0.12)
     and x0 = 72 (u = 0.167) with M = 24.0.
  2. Find the holding kick F_hold (phase exp(+i F_coord * x_j) per global tick) that zeros <x(t)> - x0.
     Compare F_hold_proper = F_hold * scale / N0 against -d(m N)/dx / N0 = m |N'/N|.
  3. Find the flat-space kick F_flat on uniform U_e that gives the matching proper acceleration.
     Check exactness vs O(m^2) (m / tan m) departure!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def build_sturmian(target_arr):
    cum = np.cumsum(target_arr)
    rounded = np.round(cum).astype(int)
    out = np.empty(len(target_arr), dtype=int)
    out[0] = max(1, int(rounded[0]))
    out[1:] = np.maximum(1, np.diff(rounded))
    return out


def build_3a_queue(x_min=45.0, x_max=195.0, M=24.0, S=4, scale=8, m=0.15):
    x_edges = np.arange(x_min, x_max, 1.0)
    xc = x_edges + 0.5
    u_c = M / (2.0 * xc)
    psi2_c = (1.0 + u_c) ** 2
    cnts = build_sturmian(float(S) * psi2_c)
    xs_list = []
    for x, cnt in zip(x_edges, cnts):
        for s in range(cnt):
            xs_list.append(float(x + (s + 0.5) / cnt))
    xs = np.array(xs_list, dtype=float)
    Np = len(xs)
    u = M / (2.0 * xs)
    N_arr = (1.0 - u) / (1.0 + u)
    psi2 = (1.0 + u) ** 2
    D = build_sturmian(float(scale) / N_arr)

    offsets = np.zeros(Np + 1, dtype=int)
    offsets[1:] = np.cumsum(D)
    n_slots = int(offsets[-1])
    exit_idx = offsets[1:] - 1
    entry_idx = offsets[:-1]
    is_exit = np.zeros(n_slots, dtype=bool)
    is_exit[exit_idx] = True
    int_src = np.where(~is_exit)[0]
    int_dst = int_src + 1
    hop_R_dst = np.roll(entry_idx, -1)
    hop_L_dst = np.roll(entry_idx, +1)
    return {
        "Np": Np, "xs": xs, "u": u, "N_arr": N_arr, "psi2": psi2, "D": D,
        "S": S, "scale": scale, "offsets": offsets, "n_slots": n_slots,
        "exit_idx": exit_idx, "int_src": int_src, "int_dst": int_dst,
        "hop_R_dst": hop_R_dst, "hop_L_dst": hop_L_dst,
        "cm": math.cos(m), "sm": math.sin(m),
    }


def make_rest_packet_3a(q, x0=100.0, sig_x=8.0, m=0.15):
    xs, D, offsets, Np = q["xs"], q["D"], q["offsets"], q["Np"]
    j0 = int(np.argmin(np.abs(xs - x0)))
    N0 = float(q["N_arr"][j0])
    D0 = float(q["scale"] / N0)
    E0 = m / D0
    env = np.exp(-((xs - x0) ** 2) / (4.0 * sig_x ** 2))
    psi = np.zeros((2, q["n_slots"]), dtype=np.complex128)
    for j in range(Np):
        if env[j] > 1e-8:
            d = int(D[j]); s0 = int(offsets[j])
            ph = np.exp(+1j * E0 * np.arange(d)) / math.sqrt(d)
            psi[0, s0:s0 + d] = +env[j] * ph / math.sqrt(2.0)
            psi[1, s0:s0 + d] = -env[j] * ph / math.sqrt(2.0)
    psi /= np.linalg.norm(psi)
    return psi


def run_queue_3a(q, psi0, F_coord=0.0, n_ticks=1600):
    psi = psi0.copy()
    xs, D, offsets, Np = q["xs"], q["D"], q["offsets"], q["Np"]
    int_src, int_dst = q["int_src"], q["int_dst"]
    exit_idx, hop_R_dst, hop_L_dst = q["exit_idx"], q["hop_R_dst"], q["hop_L_dst"]
    cm, sm = q["cm"], q["sm"]
    kick_phase = np.exp(1j * F_coord * np.repeat(xs, D)) if F_coord != 0.0 else None

    ts, x_means = [], []
    for t in range(n_ticks + 1):
        if t % 160 == 0:
            p_slot = np.abs(psi[0]) ** 2 + np.abs(psi[1]) ** 2
            p_site = np.array([float(np.sum(p_slot[offsets[j]:offsets[j + 1]])) for j in range(Np)])
            ts.append(t)
            x_means.append(float(np.sum(xs * p_site)))
        if t < n_ticks:
            nxt = np.empty_like(psi)
            if len(int_src) > 0:
                nxt[0, int_dst] = psi[0, int_src]
                nxt[1, int_dst] = psi[1, int_src]
            r_ex = psi[0, exit_idx]
            l_ex = psi[1, exit_idx]
            nxt[0, hop_R_dst] = cm * r_ex + 1j * sm * l_ex
            nxt[1, hop_L_dst] = 1j * sm * r_ex + cm * l_ex
            if kick_phase is not None:
                nxt[0] *= kick_phase
                nxt[1] *= kick_phase
            psi = nxt
    ts = np.array(ts, dtype=float)
    x_means = np.array(x_means, dtype=float)
    coef = np.polyfit(ts, x_means, 2)
    return float(x_means[-1] - x_means[0]), 2.0 * float(coef[0])


def run_flat_walk(L=360, m=0.15, F_flat=0.0, n_steps=200):
    xs = np.arange(L, dtype=float)
    x0 = L / 2.0
    env = np.exp(-((xs - x0) ** 2) / (4.0 * 16.0 ** 2))
    psi = np.zeros((2, L), dtype=np.complex128)
    psi[0] = +env / math.sqrt(2.0); psi[1] = -env / math.sqrt(2.0)
    psi /= np.linalg.norm(psi)
    cm, sm = math.cos(m), math.sin(m)
    kick = np.exp(1j * F_flat * xs)
    ts, x_means = [], []
    for t in range(n_steps + 1):
        if t % 20 == 0:
            p = np.abs(psi[0]) ** 2 + np.abs(psi[1]) ** 2
            ts.append(t); x_means.append(float(np.sum(xs * p)))
        if t < n_steps:
            r0 = cm * psi[0] + 1j * sm * psi[1]
            l0 = 1j * sm * psi[0] + cm * psi[1]
            psi[0] = np.roll(r0, +1) * kick
            psi[1] = np.roll(l0, -1) * kick
    ts = np.array(ts, dtype=float); x_means = np.array(x_means, dtype=float)
    coef = np.polyfit(ts, x_means, 2)
    return float(x_means[-1] - x_means[0]), 2.0 * float(coef[0])


def main():
    t0 = time.time()
    lines = ["=== E7: EquivalenceForBodies ([two-rule comparison]) ==="]
    rows = []
    M = 24.0; S = 4; scale = 8
    for x0 in [110.0, 75.0]:
        u0 = M / (2.0 * x0)
        N0 = (1.0 - u0) / (1.0 + u0)
        psi2_0 = (1.0 + u0) ** 2
        dN_dx = (M / (x0 ** 2)) / ((1.0 + u0) ** 2)
        # In 3a, local proper length ds = psi^2 dx, so local proper gradient of N is (1/psi^2) dN/dx!
        # Wait: in coordinate x, E_coord = m N(x), so F_coord (kick per unit x per global tick) = (m/scale) * dN/dx!
        # Whereas local proper acceleration is a_prop = (1/psi^2) |dN/dx| / N0!
        for m in [0.05, 0.15, 0.30]:
            q = build_3a_queue(x_min=45.0, x_max=195.0, M=M, S=S, scale=scale, m=m)
            psi0 = make_rest_packet_3a(q, x0=x0, sig_x=8.0, m=m)
            F_hold_pred = (m / float(scale)) * dN_dx
            dx_free, a_free_g = run_queue_3a(q, psi0, F_coord=0.0, n_ticks=1600)
            dx_pred, a_pred_g = run_queue_3a(q, psi0, F_coord=F_hold_pred, n_ticks=1600)
            F_hold_num = F_hold_pred * dx_free / (dx_free - dx_pred) if dx_free != dx_pred else F_hold_pred
            dx_check, _ = run_queue_3a(q, psi0, F_coord=F_hold_num, n_ticks=1600)

            # Proper acceleration in local ruler/clock units:
            # 1 local place = 1 / (S psi^2) unit x; 1 local proper tick = (scale / N0) global ticks
            # So dx_local = (S psi^2) dx, dtau = (N0 / scale) dt_global -> a_prop_meas = a_free_g * (S psi^2) * (scale / N0)^2 / S
            # (Note factor S: 1 place of U_e is 1/S unit x -> in U_e units of places: a_prop_places = a_free_g * (S psi2_0) * (scale / N0)^2)
            # Wait: proper force in U_e place units: 1 global tick kick exp(+i F_coord x) over (scale/N0) ticks per crossing
            # gives kick per crossing dk_x = F_coord * scale / N0; per place (dx = 1/(S psi^2)), dk_place = dk_x / (S psi^2)!
            a_prop_meas = abs(a_free_g) * (S * psi2_0) * ((scale / N0) ** 2)
            a_prop_geo = (dN_dx / N0) / (S * psi2_0)
            a_prop_lat = (m / math.tan(m)) * a_prop_geo

            F_flat_pred = math.tan(m) * a_prop_meas
            _, a_flat_meas = run_flat_walk(L=360, m=m, F_flat=F_flat_pred, n_steps=200)
            F_inert_actual = F_flat_pred * (a_prop_meas / a_flat_meas)
            F_inert_geo = math.tan(m) * a_prop_geo
            F_hold_place_num = F_hold_num * (float(scale) / N0) / (float(S) * psi2_0)

            row = {
                "x0": x0, "u0": u0, "N0": N0, "m": m,
                "dx_free": dx_free, "dx_at_F_pred": dx_pred, "dx_at_F_num": dx_check,
                "a_prop_meas": a_prop_meas, "a_prop_lat_pred": a_prop_lat, "a_prop_geo": a_prop_geo,
                "F_hold_place_num": F_hold_place_num, "F_inert_actual": F_inert_actual, "F_inert_geo": F_inert_geo,
                "ratio_W_over_I_actual": F_hold_place_num / F_inert_actual,
                "ratio_W_over_I_geo": F_hold_place_num / F_inert_geo,
                "m_over_tan_m": m / math.tan(m),
            }
            rows.append(row)
            l = (f"x0={x0:5.1f} (u={u0:.3f}), m={m:.2f}: dx_free={dx_free:+.4f}, dx_pred={dx_pred:+.4f}, "
                 f"a_prop={a_prop_meas:.4e} (lat={a_prop_lat:.4e}) | "
                 f"W/I_act={row['ratio_W_over_I_actual']:.4f}, W/I_geo={row['ratio_W_over_I_geo']:.4f} (m/tan m={row['m_over_tan_m']:.4f})")
            print(l); lines.append(l)

    out = {"rows": rows, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
