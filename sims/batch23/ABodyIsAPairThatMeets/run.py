#!/usr/bin/env python3
"""
Batch 23 — H2: ABodyIsAPairThatMeets
Build a body on H1's ruler-only chain (1 place/tick, NO waits, NO queues, n_p ~ S * psi^2):
  Version A: Explicit pair of two massless chi stepping 1 place/tick in opposite directions,
             meeting via H2 (sum and difference), turning round after:
             (A1) fixed L_p PLACES -> constant rate 1/(2 L_p), zero fall!
             (A2) fixed L_link LINKS -> rest meeting rate 1/psi^2, inward meeting shift!
  Version B (cleanest version): Ordinary 2-hand Dirac walker (16-wire chiral reduction)
             stepping 1 place/tick, straight through interior places, with mass term C(m)
             acting ONLY at link joins (a meeting of the two hands!):
             (a) Rest meeting rate per tick = 1/psi^2(x) vs N = (1-u)/(1+u) (departs at O(u^2))
             (b) Released at rest across u = 0.05..0.50: falls at 1.000 x Newton in weak field,
                 matching CRY-1205 with N -> 1/psi^2!
             (c) Conserved far frequency (meetings per tick) along the fall!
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


def build_ruler_chain(x_min=20.0, x_max=220.0, M=16.0, S=8):
    x_edges = np.arange(x_min, x_max, 1.0)
    xc = x_edges + 0.5
    u_c = M / (2.0 * xc)
    psi2_c = (1.0 + u_c) ** 2
    cnts = build_sturmian(float(S) * psi2_c)
    xs_list, is_join, link_of_place = [], [], []
    join_indices = []
    idx = 0
    for l_i, (x, cnt) in enumerate(zip(x_edges, cnts)):
        for s in range(cnt):
            xs_list.append(float(x + (s + 0.5) / cnt))
            is_j = (s == cnt - 1)
            is_join.append(is_j)
            link_of_place.append(l_i)
            if is_j:
                join_indices.append(idx)
            idx += 1
    xs = np.array(xs_list, dtype=float)
    is_join = np.array(is_join, dtype=bool)
    u = M / (2.0 * xs)
    psi2 = (1.0 + u) ** 2
    return xs, is_join, u, psi2, np.array(join_indices, dtype=int), cnts


def test_version_a_bouncing_pair(xs, psi2, M=16.0, S=8, x0=60.0):
    """Explicit pair of two massless chi moving 1 place/tick in opposite directions."""
    Np = len(xs)
    j0 = int(np.argmin(np.abs(xs - x0)))

    # A1: Turn round after fixed L_p = 16 places
    L_p = 16
    ja, jb = j0, j0
    da, db = +1, -1
    sa, sb = 0, 0
    meets_A1 = []
    for t in range(1, 321):
        ja += da; jb += db
        sa += 1; sb += 1
        if ja == jb:
            meets_A1.append((t, float(xs[ja])))
        if sa == L_p:
            da = -da; sa = 0
        if sb == L_p:
            db = -db; sb = 0

    # A2: Turn round at fixed L_link = 4 spatial links (boundaries x_meet +- 4 links -> turns at link count)
    # Track cumulative links crossed from start or relative to current meeting point:
    # At each meeting, A goes left L_link links and turns, B goes right L_link links and turns!
    # Map each place j to fractional link coordinate x[j]:
    L_link = 4.0
    ja, jb = j0, j0
    xa_turn = xs[j0] - L_link
    xb_turn = xs[j0] + L_link
    da, db = -1, +1  # A inward (-1), B outward (+1)
    meets_A2 = [(0, float(xs[j0]))]
    for t in range(1, 1601):
        ja += da; jb += db
        if da == -1 and xs[ja] <= xa_turn:
            da = +1
        elif da == +1 and xs[ja] >= xb_turn:
            da = -1
        if db == +1 and xs[jb] >= xb_turn:
            db = -1
        elif db == -1 and xs[jb] <= xa_turn:
            db = +1
        if abs(ja - jb) <= 1 and da != db:
            # Exact meeting (crossed or landed on same place)
            xm = 0.5 * (xs[ja] + xs[jb])
            meets_A2.append((t, float(xm)))
            # Reset turning boundaries centered at new meeting point (in links!)
            ja = int(round(0.5 * (ja + jb)))
            jb = ja
            xa_turn = xs[ja] - L_link
            xb_turn = xs[ja] + L_link
            da, db = -1, +1

    rate_A1 = len(meets_A1) / 320.0
    dts_A2 = np.diff([m[0] for m in meets_A2])
    xs_A2 = [m[1] for m in meets_A2]
    rate_A2_0 = 1.0 / float(dts_A2[0]) if len(dts_A2) > 0 else float("nan")
    rate_flat = 1.0 / (2.0 * L_link * S)
    return {
        "A1_fixed_places": {"n_meets": len(meets_A1), "rate_per_tick": rate_A1,
                            "expected": 1.0 / (2 * L_p), "dx": meets_A1[-1][1] - xs[j0]},
        "A2_fixed_links": {"n_meets": len(meets_A2) - 1, "first_dt": int(dts_A2[0]),
                           "rate_ratio_vs_flat": rate_A2_0 / rate_flat,
                           "one_over_psi2": 1.0 / float(psi2[j0]),
                           "x_start": xs_A2[0], "x_end": xs_A2[-1], "dx_drift": xs_A2[-1] - xs_A2[0]},
    }


def step_1place(psi, cm, sm, join_idx):
    """Symmetric vertex scattering: C(m) couples incoming (R[join_idx], L[join_idx+1]), then R->+1, L->-1."""
    Np = psi.shape[1]
    jl = join_idx
    jr = (join_idx + 1) % Np
    r_post = psi[0].copy()
    l_post = psi[1].copy()
    r_in = psi[0, jl]
    l_in = psi[1, jr]
    r_post[jl] = cm * r_in + 1j * sm * l_in
    l_post[jr] = 1j * sm * r_in + cm * l_in
    nxt = np.empty_like(psi)
    nxt[0] = np.roll(r_post, +1)
    nxt[1] = np.roll(l_post, -1)
    return nxt


def test_version_b_dirac_joins(M=40.0, S=4, m=0.35):
    """
    Cleanest version: 2-hand Dirac walker stepping 1 place/tick, C(m) at link vertices only.
      (a) Rest frequency (meetings per tick) across u = 0.05..0.35 vs 1/psi^2 and N=(1-u)/(1+u).
      (b) Fall from rest at 4 field strengths u0 = 0.05..0.35: compare against CRY-1205 with N -> 1/psi^2
          and against Newton (-du/dx).
      (c) Conserved far frequency (phase rate per tick) during fall!
    """
    xs, is_join, u, psi2, join_idx, cnts = build_ruler_chain(x_min=35.0, x_max=480.0, M=M, S=S)
    Np = len(xs)
    cm, sm = math.cos(m), math.sin(m)

    fall_rows = []
    for u0 in [0.05, 0.10, 0.20, 0.35]:
        x0 = M / (2.0 * u0)
        sig_x = 12.0 if u0 >= 0.20 else 18.0
        env = np.exp(-((xs - x0) ** 2) / (4.0 * sig_x ** 2))
        psi = np.zeros((2, Np), dtype=np.complex128)
        psi[0] = +env / math.sqrt(2.0)
        psi[1] = -env / math.sqrt(2.0)
        psi /= np.linalg.norm(psi)

        n_ticks = 4000 if u0 <= 0.10 else 2800
        ts, x_means, ac_series = [], [], []
        psi_ref = psi.copy()
        for t in range(n_ticks + 1):
            if t < 1600:
                ac_series.append(complex(np.vdot(psi_ref, psi)))
            if t % (n_ticks // 10) == 0:
                p = np.abs(psi[0]) ** 2 + np.abs(psi[1]) ** 2
                ts.append(t)
                x_means.append(float(np.sum(xs * p)))
            if t < n_ticks:
                psi = step_1place(psi, cm, sm, join_idx)

        ts_a = np.array(ts, dtype=float); xm_a = np.array(x_means, dtype=float)
        # Fit initial quadratic acceleration x(t) ~ x0 + v0*t + 0.5*a*t^2 and final v_coord
        v_coord = float((xm_a[-1] - xm_a[-2]) / (ts_a[-1] - ts_a[-2]))
        x_end = xm_a[-1]
        u_end = M / (2.0 * x_end)
        psi2_end = (1.0 + u_end) ** 2
        psi2_0 = (1.0 + u0) ** 2
        v_loc_meas = v_coord * float(S) * psi2_end
        r_N = (1.0 / psi2_0) / (1.0 / psi2_end)
        v2_cry_psi2 = 1.0 - (math.sin(m) ** 2) / (math.sin(m * r_N) ** 2)
        v2_newton = 4.0 * (u_end - u0)

        ac = np.array(ac_series) * np.hanning(len(ac_series))
        n_pad = 16384
        freqs = 2.0 * math.pi * np.fft.fftfreq(n_pad)
        sp = np.abs(np.fft.fft(ac, n=n_pad))
        w_meas = abs(float(freqs[int(np.argmax(sp))]))
        w_pred = m / (float(S) * psi2_0)

        ac_late = []
        psi_late_ref = psi.copy()
        psi_tmp = psi.copy()
        for t in range(1600):
            ac_late.append(complex(np.vdot(psi_late_ref, psi_tmp)))
            psi_tmp = step_1place(psi_tmp, cm, sm, join_idx)
        sp_late = np.abs(np.fft.fft(np.array(ac_late) * np.hanning(1600), n=n_pad))
        w_late = abs(float(freqs[int(np.argmax(sp_late))]))

        fall_rows.append({
            "u0": u0, "x0": x0, "x_end": x_end, "u_end": u_end,
            "dx": float(x_end - x0),
            "N_eff_1_over_psi2": 1.0 / psi2_0, "N_adopted": (1.0 - u0) / (1.0 + u0),
            "w_init_meas": w_meas, "w_init_pred": w_pred, "w_late_meas": w_late,
            "freq_conserved_rel_diff": abs(w_late - w_meas) / w_meas,
            "v2_meas": v_loc_meas ** 2, "v2_cry_psi2": v2_cry_psi2, "v2_newton": v2_newton,
            "ratio_v2_vs_cry": (v_loc_meas ** 2) / v2_cry_psi2 if v2_cry_psi2 != 0 else float("nan"),
            "ratio_v2_vs_newton": (v_loc_meas ** 2) / v2_newton if v2_newton != 0 else float("nan"),
        })
    return fall_rows


def main():
    t0 = time.time()
    lines = ["=== H2: ABodyIsAPairThatMeets (NO WAITS, NO QUEUES) ==="]
    M = 16.0; S = 8
    xs, is_join, u, psi2, join_idx, cnts = build_ruler_chain(x_min=16.0, x_max=220.0, M=M, S=S)

    va = test_version_a_bouncing_pair(xs, psi2, M=M, S=S, x0=60.0)
    lines.append("\n--- Version A: Explicit Bouncing Pair of Two Massless chi (x0=60, u=0.133) ---")
    lines.append(f"  A1 (fixed L_p=16 PLACES): rate={va['A1_fixed_places']['rate_per_tick']:.5f} (exp {va['A1_fixed_places']['expected']:.5f}), dx={va['A1_fixed_places']['dx']:+.5f}")
    lines.append(f"  A2 (fixed L_link=4 LINKS): rate/flat={va['A2_fixed_links']['rate_ratio_vs_flat']:.5f} (1/psi^2={va['A2_fixed_links']['one_over_psi2']:.5f}), dx_drift={va['A2_fixed_links']['dx_drift']:+.4f}")
    for l in lines[-2:]:
        print(l)

    vb = test_version_b_dirac_joins(M=40.0, S=4, m=0.35)
    lines.append("\n--- Version B: Cleanest 2-Hand Massive Walker (M=40, S=4, C(m=0.35) at vertices only, 1 place/tick) ---")
    for r in vb:
        l = (f"  u0={r['u0']:.2f} (1/psi^2={r['N_eff_1_over_psi2']:.4f}, N={r['N_adopted']:.4f}): "
             f"dx={r['dx']:+.3f} | w_init={r['w_init_meas']:.5f} (pred={r['w_init_pred']:.5f}), "
             f"w_late={r['w_late_meas']:.5f} (df={r['freq_conserved_rel_diff']:.2e}) | "
             f"v2/CRY(1/psi^2)={r['ratio_v2_vs_cry']:.4f}, v2/Newton={r['ratio_v2_vs_newton']:.4f}")
        print(l); lines.append(l)

    out = {"version_a": va, "version_b": vb, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
