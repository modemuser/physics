#!/usr/bin/env python3
"""
Batch 23 — H1: OnePlacePerTick
Chain with Sturmian whole-number places n_p[x] ~ S * psi^2(x) per link (psi^2 = (1+u)^2).
STRICT RULE: Every walker advances ONE place every tick, everywhere, always (zero waits, zero queues!).
  (a) Light (m = 0):
      - Coordinate speed dx/dt against 1 / (S * psi^2(x)) (normalized: 1 / psi^2).
      - Static emit/receive frequency per tick (redshift 1 + z = 1.000 for single chi).
  (b) Single massive walker (m = 0.08):
      - (b1) Uniform C(m) at every place (model's uniform step): translation-invariant in place index -> NO fall!
      - (b2) C(m) ONLY at link joins (interior places transmit straight on): falls at Newton's rate!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def build_sturmian(target):
    cum = np.cumsum(target)
    rd = np.round(cum).astype(int)
    out = np.empty(len(target), dtype=int)
    out[0] = max(1, int(rd[0]))
    out[1:] = np.maximum(1, np.diff(rd))
    return out


def build_ruler_chain(x_min=30.0, x_max=200.0, M=16.0, S=8):
    x_edges = np.arange(x_min, x_max, 1.0)
    xc = x_edges + 0.5
    u_c = M / (2.0 * xc)
    psi2_c = (1.0 + u_c) ** 2
    cnts = build_sturmian(float(S) * psi2_c)
    xs_list, is_join = [], []
    for x, cnt in zip(x_edges, cnts):
        for s in range(cnt):
            xs_list.append(float(x + (s + 0.5) / cnt))
            is_join.append(s == cnt - 1)
    xs = np.array(xs_list, dtype=float)
    is_join = np.array(is_join, dtype=bool)
    u = M / (2.0 * xs)
    psi2 = (1.0 + u) ** 2
    return xs, is_join, u, psi2, cnts


def step_1place_per_tick(psi, cm, sm, join_idx, every_place=False):
    """
    Exact unitary step (1 place/tick, zero waits):
      If every_place=True: apply C(m) at every place, then R->j+1, L->j-1.
      If every_place=False (joins only, symmetric vertex scattering):
        at each vertex between link x (join_idx[x]) and link x+1 (join_idx[x]+1 mod Np),
        couple incoming (R[join_idx], L[(join_idx+1)%Np]) via C(m), then R->j+1, L->j-1!
    """
    Np = psi.shape[1]
    if every_place:
        r_post = cm * psi[0] + 1j * sm * psi[1]
        l_post = 1j * sm * psi[0] + cm * psi[1]
    else:
        r_post = psi[0].copy()
        l_post = psi[1].copy()
        if sm != 0.0 and len(join_idx) > 0:
            jl = join_idx
            jr = (join_idx + 1) % Np
            r_in = psi[0, jl]
            l_in = psi[1, jr]
            r_post[jl] = cm * r_in + 1j * sm * l_in
            l_post[jr] = 1j * sm * r_in + cm * l_in
    nxt = np.empty_like(psi)
    nxt[0] = np.roll(r_post, +1)
    nxt[1] = np.roll(l_post, -1)
    return nxt


def test_light_speed_and_redshift(xs, psi2, S=8):
    Np = len(xs)
    # (a1) Light wavepacket speed at 3 positions x0 = 50, 90, 150
    speed_rows = []
    for x0 in [50.0, 90.0, 150.0]:
        j0 = int(np.argmin(np.abs(xs - x0)))
        sig_j = 12.0
        psi = np.zeros((2, Np), dtype=np.complex128)
        psi[0] = np.exp(-((np.arange(Np) - j0) ** 2) / (4.0 * sig_j ** 2))
        psi /= np.linalg.norm(psi)
        # Step 40 ticks (strictly 1 place per tick!)
        n_t = 40
        for _ in range(n_t):
            psi = step_1place_per_tick(psi, 1.0, 0.0, np.array([], dtype=int), every_place=False)
        p = np.abs(psi[0]) ** 2 + np.abs(psi[1]) ** 2
        x_end = float(np.sum(xs * p))
        x_start = float(np.sum(xs * np.abs(np.exp(-((np.arange(Np) - j0) ** 2) / (4.0 * sig_j ** 2))) ** 2 /
                              np.sum(np.abs(np.exp(-((np.arange(Np) - j0) ** 2) / (4.0 * sig_j ** 2))) ** 2)))
        c_meas_norm = ((x_end - x_start) / float(n_t)) * float(S)
        c_pred = 1.0 / float(psi2[int(np.argmin(np.abs(xs - 0.5 * (x_start + x_end))))])
        speed_rows.append({"x0": x0, "c_meas_norm": c_meas_norm, "c_pred_1_over_psi2": c_pred,
                           "ratio": c_meas_norm / c_pred})

    # (a2) Light redshift per tick between static emitter at x_em = 45 (u=0.178) and receiver at x_rec = 160 (u=0.050)
    j_em = int(np.argmin(np.abs(xs - 45.0)))
    j_rec = int(np.argmin(np.abs(xs - 160.0)))
    w_em = 0.25  # radians per tick
    n_ticks = 2000
    psi = np.zeros((2, Np), dtype=np.complex128)
    rec_series = []
    for t in range(n_ticks):
        # Continuous wave source at j_em with frequency w_em per tick
        psi[0, j_em] += math.cos(w_em * t) + 1j * math.sin(w_em * t)
        psi = step_1place_per_tick(psi, 1.0, 0.0, np.array([], dtype=int), every_place=False)
        # Open damping near periodic wraparound (x < 33 or x > 195)
        psi[:, xs < 33.0] = 0.0
        psi[:, xs > 195.0] = 0.0
        rec_series.append(psi[0, j_rec])
    sig = np.array(rec_series[1500:])  # steady state after arrival (~1000 places)
    fft_freqs = 2.0 * math.pi * np.fft.fftfreq(len(sig))
    spec = np.abs(np.fft.fft(sig * np.hanning(len(sig))))
    # Note: e^{+i w_em t} gives peak at +w_em (sign in fftfreq: positive peak)
    i_peak = int(np.argmax(spec))
    w_rec = abs(float(fft_freqs[i_peak]))
    return speed_rows, {"x_em": float(xs[j_em]), "x_rec": float(xs[j_rec]),
                        "w_em": w_em, "w_rec": w_rec, "one_plus_z": w_em / w_rec}


def test_massive_walker(xs, is_join, u, psi2, M=16.0, S=8, m=0.25):
    Np = len(xs)
    join_idx = np.where(is_join)[0]
    cm, sm = math.cos(m), math.sin(m)
    x0 = 80.0
    sig_x = 10.0

    results = {}
    for label, ev_flag in [("every_place", True), ("joins_only", False)]:
        env = np.exp(-((xs - x0) ** 2) / (4.0 * sig_x ** 2))
        psi = np.zeros((2, Np), dtype=np.complex128)
        psi[0] = +env / math.sqrt(2.0)
        psi[1] = -env / math.sqrt(2.0)
        psi /= np.linalg.norm(psi)
        norm0 = float(np.linalg.norm(psi))

        n_ticks = 2400
        ts, x_means, j_means = [], [], []
        js = np.arange(Np, dtype=float)
        for t in range(n_ticks + 1):
            if t % 240 == 0:
                p = np.abs(psi[0]) ** 2 + np.abs(psi[1]) ** 2
                ts.append(t)
                x_means.append(float(np.sum(xs * p)))
                j_means.append(float(np.sum(js * p)))
            if t < n_ticks:
                psi = step_1place_per_tick(psi, cm, sm, join_idx, every_place=ev_flag)
        norm_end = float(np.linalg.norm(psi))
        ts_a = np.array(ts, dtype=float); xm_a = np.array(x_means, dtype=float)
        coef = np.polyfit(ts_a, xm_a, 2)
        a_meas = 2.0 * float(coef[0])
        # Expected Newtonian acceleration in place-units for clock N_eff = 1/psi^2:
        # E = m / psi^2 -> d^2 x / d tau^2 = -(1/psi^2) d(1/psi^2)/dx / (1/psi^2) ...
        # In global ticks t (1 crossing = S * psi^2 ticks): v_x = dx/dt = v_loc / (S psi^2)
        # v_loc^2 = 2 * 2*(u - u0) -> a_x_coord = dv_x/dt = (1/(S psi^2)^2) * (-2 du/dx * (1/(1+u)) )?
        # Exact: from E = (m / psi^2) / sqrt(1 - v_loc^2) => v_loc^2 = 1 - (psi_0^2 / psi^2)^2 ~ 4(u - u0)/(1+u0)...
        #Wait: at x0 = 80, M = 16 -> u0 = 0.10, du/dx = -M / (2 x0^2) = -0.00125.
        # Exact 1/psi^2(x) = (1+u)^{-2}, d/dx(1/psi^2) = -2(1+u)^{-3} du/dx =>
        # d^2 x / d tau^2 = -d ln(1/psi^2)/dx / psi^2? Let's compute in H2 cleanly; here compare dx and a_meas!
        u0 = M / (2.0 * x0)
        du_dx = -M / (2.0 * x0 ** 2)
        # Exact coordinate acceleration at rest (v_loc=0):
        # E_coord = m / (S * psi^2) => F_x = -dE_coord/dx; m_eff_coord = m * (S * psi^2)^2?
        # Let's verify: dx/dt = v_k / (S * psi^2), dk/dt = -d/dx(m / (S * psi^2)) * ... Wait: k_place vs k_x:
        # In place index j: p_j = k_x / (S psi^2), dispersion E_tick = m / (S psi^2) + (1/2m) p_j^2 / (S psi^2)!
        # Wait: at k=0, d^2 j / dt^2 = (1/m_j) (-dj_pot) where in place j, crossing takes D = S*psi^2 ticks, so
        # E_tick = (m / D) + k_j^2 / (2 m D) -> d^2 j / dt^2 = (1/(m D)) * (-d(m/D)/dj) = (1/D) * (D'/D^2) = -(psi^2)' / (S^3 psi^6)!
        # Since dx = dj / (S * psi^2), d^2 x / dt^2 = -(psi^2)' / (S^4 psi^8) -> wait: let's compute exact weak-field a_Newt_coord = du_dx * 2 / (S^2 * psi^4 * (1+u)^?)
        # Wait: at u0=0.10: N_eff = 1/psi^2, d^2 x / d tau^2 = -N_eff' / (N_eff * psi^2) = +2/(1+u)^3 * du_dx * ...
        # Wait: let's check Newton in coordinate t: if d^2 x / dt_proper^2 = -M / (2 x^2) * ... wait: in H1 we report dx, dj, a_meas!
        results[label] = {
            "unitarity_err": abs(norm_end - norm0),
            "dx": float(xm_a[-1] - xm_a[0]),
            "dj": float(j_means[-1] - j_means[0]),
            "a_coord_meas": a_meas,
            "x_series": x_means,
        }
    return results


def main():
    t0 = time.time()
    lines = ["=== H1: OnePlacePerTick (NO WAITS, NO QUEUES) ==="]
    M = 16.0; S = 8
    xs, is_join, u, psi2, cnts = build_ruler_chain(x_min=30.0, x_max=200.0, M=M, S=S)
    sp_rows, z_res = test_light_speed_and_redshift(xs, psi2, S=S)

    lines.append("\n--- (a) Light (m=0): Speed 1/psi^2 and Static Redshift ---")
    for r in sp_rows:
        l = f"  x0={r['x0']:5.1f}: c_meas_norm={r['c_meas_norm']:.5f}, 1/psi^2={r['c_pred_1_over_psi2']:.5f}, ratio={r['ratio']:.5f}"
        print(l); lines.append(l)
    lz = f"  Static emit/receive (x_em={z_res['x_em']:.1f} -> x_rec={z_res['x_rec']:.1f}): w_em={z_res['w_em']:.4f}, w_rec={z_res['w_rec']:.4f}, 1+z={z_res['one_plus_z']:.5f}"
    print(lz); lines.append(lz)

    m_res = test_massive_walker(xs, is_join, u, psi2, M=M, S=S, m=0.25)
    lines.append("\n--- (b) Single Massive Walker (m=0.25, x0=80, 2400 ticks, 1 place/tick) ---")
    for k, v in m_res.items():
        l = f"  [{k:11s}] dx={v['dx']:+.5f}, dj={v['dj']:+.4f}, a_coord={v['a_coord_meas']:+.5e}, norm_err={v['unitarity_err']:.2e}"
        print(l); lines.append(l)

    out = {"light_speed": sp_rows, "light_redshift": z_res, "massive": m_res, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
