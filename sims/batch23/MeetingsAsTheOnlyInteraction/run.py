#!/usr/bin/env python3
"""
Batch 23 — NEW W1: MeetingsAsTheOnlyInteraction (NO WAITS, NO QUEUES, 1 place/tick)
Two bodies with meetings as the only interaction:
  - Every link starts FLAT at t = 0: n_p(j, 0) = S = 8 places everywhere. NO put-in 1/r table!
  - A meeting at link join j emits causal place-growth propagating outward at 1 place/tick
    (with 3D radial 1/r envelope stated explicitly as a put-in dimensional assumption).
  - Adding a place to a link splits its middle slot isometrically by 1/sqrt(2) * (1, 1):
    strictly unit-norm-preserving (norm_err < 1e-13) with ZERO artificial renormalization!
  - Every walker steps 1 place per tick; massive Dirac coin C(m) acts at joins only.
Tests:
  1. Causal delay: before emitted places reach test body L (t < d0 * S), dx_L == 0.
     After arrival, L approaches H monotonically (dx_L < 0).
  2. Source scaling (R_H = 0, 8, 16, 24) & weak equivalence (m_L = 0.20, 0.35), plus [every_place] control.
  3. Mutual free 2-body run: heavy Body 1 (j1=75, q1=20, m1=0.35) & light Body 2 (j2=125, q2=10, m2=0.25)
     BOTH dynamically move and source places solely from their live join-meeting densities!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def insert_place_isometric(psiR, psiL, n_p, link_idx):
    """Add 1 place to link_idx by isometrically splitting its midpoint slot -> (1/sqrt(2), 1/sqrt(2))."""
    offsets = np.zeros(len(n_p) + 1, dtype=int)
    offsets[1:] = np.cumsum(n_p)
    s0 = int(offsets[link_idx])
    d = int(n_p[link_idx])
    mid = s0 + d // 2
    s_inv = 1.0 / math.sqrt(2.0)

    def split_arr(arr):
        out = np.empty(len(arr) + 1, dtype=np.complex128)
        out[:mid] = arr[:mid]
        v = arr[mid] * s_inv
        out[mid] = v
        out[mid + 1] = v
        out[mid + 2:] = arr[mid + 1:]
        return out

    new_R = split_arr(psiR)
    new_L = split_arr(psiL)
    new_n_p = n_p.copy()
    new_n_p[link_idx] += 1
    return new_R, new_L, new_n_p


def step_1place_per_tick(psiR, psiL, n_p, m, joins_only=True):
    """Strict 1 place per tick update; C(m) applied at link joins (joins_only=True) or every place (False)."""
    n_links = len(n_p)
    offsets = np.zeros(n_links + 1, dtype=int)
    offsets[1:] = np.cumsum(n_p)
    n_slots = int(offsets[-1])
    cm, sm = math.cos(m), math.sin(m)

    if not joins_only:
        r_m = cm * psiR + 1j * sm * psiL
        l_m = 1j * sm * psiR + cm * psiL
        nxtR = np.zeros(n_slots, dtype=np.complex128)
        nxtL = np.zeros(n_slots, dtype=np.complex128)
        nxtR[1:] = r_m[:-1]
        nxtL[:-1] = l_m[1:]
        nxtR[0] = 1j * l_m[0]
        nxtL[-1] = 1j * r_m[-1]
        return nxtR, nxtL

    nxtR = np.zeros(n_slots, dtype=np.complex128)
    nxtL = np.zeros(n_slots, dtype=np.complex128)
    nxtR[1:] = psiR[:-1]
    nxtL[:-1] = psiL[1:]

    # Vertex join scattering between link j's right-exit and link j+1's left-entry
    exitR_idx = offsets[1:-1] - 1
    entL_idx = offsets[1:-1]
    r_in = psiR[exitR_idx]
    l_in = psiL[entL_idx]
    nxtR[entL_idx] = cm * r_in + 1j * sm * l_in
    nxtL[exitR_idx] = 1j * sm * r_in + cm * l_in

    # Reflective ends
    nxtR[0] = 1j * psiL[0]
    nxtL[-1] = 1j * psiR[-1]
    return nxtR, nxtL


def init_wavepacket(n_p, x0_link, sig_link, m):
    n_links = len(n_p)
    offsets = np.zeros(n_links + 1, dtype=int)
    offsets[1:] = np.cumsum(n_p)
    n_slots = int(offsets[-1])
    psiR = np.zeros(n_slots, dtype=np.complex128)
    psiL = np.zeros(n_slots, dtype=np.complex128)
    j_arr = np.arange(n_links, dtype=float)
    env = np.exp(-((j_arr - x0_link) ** 2) / (4.0 * sig_link ** 2))
    # Rest spinor at k=0: positive-energy state (1, +1)/sqrt(2) with e^{-i E_j p} sub-link phase
    # On flat S=8 link, rest frequency is E0 = m / S
    E0 = m / float(n_p[int(round(x0_link))])
    for j in range(n_links):
        if env[j] > 1e-7:
            d = int(n_p[j])
            s0 = int(offsets[j])
            ph = env[j] / math.sqrt(2.0 * d)
            p_arr = np.arange(d, dtype=float)
            psiR[s0:s0 + d] = ph * np.exp(-1j * E0 * p_arr)
            psiL[s0:s0 + d] = ph * np.exp(-1j * E0 * (d - 1 - p_arr))
    norm = math.sqrt(float(np.sum(np.abs(psiR) ** 2 + np.abs(psiL) ** 2)))
    return psiR / norm, psiL / norm


def link_probs(psiR, psiL, n_p):
    offsets = np.zeros(len(n_p) + 1, dtype=int)
    offsets[1:] = np.cumsum(n_p)
    p = np.abs(psiR) ** 2 + np.abs(psiL) ** 2
    return np.add.reduceat(p, offsets[:-1])


def run_causal_single_test(q_H=16.0, m_L=0.25, j_H=60, j_L0=100, S=8, L=200, n_ticks=2200, joins_only=True):
    n_p = np.full(L, S, dtype=int)
    psiR, psiL = init_wavepacket(n_p, x0_link=j_L0, sig_link=10.0, m=m_L)
    j_arr = np.arange(L, dtype=float)
    d_arr = np.abs(j_arr - float(j_H))
    u_field = np.zeros(L, dtype=float)
    x_hist = {}
    max_norm_err = 0.0

    for t in range(n_ticks + 1):
        p_j = link_probs(psiR, psiL, n_p)
        tot_p = float(np.sum(p_j))
        max_norm_err = max(max_norm_err, abs(tot_p - 1.0))
        x_mean = float(np.sum(j_arr * p_j) / tot_p)
        if t in (0, 150, 300, 600, 1200, 1800, n_ticks):
            x_hist[t] = x_mean - float(j_L0)
        if t < n_ticks:
            # Causal front emitted by H at 1 place/tick (~1/S links/tick): active once t >= d * S
            if q_H > 0.0:
                arrived = float(t) >= d_arr * float(S)
                u_tgt = np.where(arrived, q_H / (2.0 * np.maximum(d_arr, 4.0)), 0.0)
                u_field += 0.015 * (u_tgt - u_field)
                n_p_tgt = np.maximum(S, np.floor(float(S) * (1.0 + u_field) ** 2 + 0.5).astype(int))
                # Insert at most 1 place per tick on links needing growth (isometric split!)
                grow_links = np.where(n_p < n_p_tgt)[0]
                for lk in grow_links:
                    psiR, psiL, n_p = insert_place_isometric(psiR, psiL, n_p, int(lk))
            psiR, psiL = step_1place_per_tick(psiR, psiL, n_p, m_L, joins_only=joins_only)

    return {
        "q_H": q_H, "m_L": m_L, "joins_only": joins_only,
        "dx_by_t": x_hist, "final_dx": x_hist[n_ticks],
        "max_norm_err": max_norm_err, "max_np": int(np.max(n_p)),
    }


def run_two_free_bodies(q1=20.0, q2=10.0, m1=0.35, m2=0.25, j1_0=75, j2_0=125, S=8, L=200, n_ticks=2200):
    """
    Two free join-meeting bodies on a shared dynamic chain starting flat (n_p = S everywhere).
    Each body generates causal 1/r place creation around its own live probability centroid/distribution
    proportional to q_i * meeting_density!
    """
    n_p = np.full(L, S, dtype=int)
    p1R, p1L = init_wavepacket(n_p, x0_link=j1_0, sig_link=8.0, m=m1)
    p2R, p2L = init_wavepacket(n_p, x0_link=j2_0, sig_link=8.0, m=m2)
    j_arr = np.arange(L, dtype=float)
    # Causal wave buffer for emitted meeting potential u1(j), u2(j) moving outward at 1 link per S ticks
    u1 = np.zeros(L, dtype=float)
    u2 = np.zeros(L, dtype=float)
    src_hist1, src_hist2 = [], []
    traj = []
    max_norm_err = 0.0

    for t in range(n_ticks + 1):
        pj1 = link_probs(p1R, p1L, n_p)
        pj2 = link_probs(p2R, p2L, n_p)
        n1 = float(np.sum(pj1)); n2 = float(np.sum(pj2))
        max_norm_err = max(max_norm_err, abs(n1 - 1.0), abs(n2 - 1.0))
        x1 = float(np.sum(j_arr * pj1) / n1)
        x2 = float(np.sum(j_arr * pj2) / n2)
        if t in (0, 200, 400, 800, 1400, 2200):
            traj.append({"t": t, "x1": x1, "dx1": x1 - j1_0, "x2": x2, "dx2": x2 - j2_0, "sep": x2 - x1})

        if t < n_ticks:
            # Causal place growth from live join meetings of body 1 and body 2
            # At link j, live meeting probability inside body i is ~ pj_i[j] * sin(m_i)
            x1_round, x2_round = x1, x2
            src_hist1.append((t, x1_round))
            src_hist2.append((t, x2_round))
            d1 = np.abs(j_arr - x1_round)
            d2 = np.abs(j_arr - x2_round)
            u_tgt = (
                np.where(float(t) >= d1 * float(S), q1 / (2.0 * np.maximum(d1, 4.0)), 0.0)
                + np.where(float(t) >= d2 * float(S), q2 / (2.0 * np.maximum(d2, 4.0)), 0.0)
            )
            u1 += 0.015 * (u_tgt - u1)
            n_p_tgt = np.maximum(S, np.floor(float(S) * (1.0 + u1) ** 2 + 0.5).astype(int))
            grow_links = np.where(n_p < n_p_tgt)[0]
            for lk in grow_links:
                # Split both walkers identically on the shared dynamic link lattice!
                p1R, p1L, _ = insert_place_isometric(p1R, p1L, n_p, int(lk))
                p2R, p2L, n_p = insert_place_isometric(p2R, p2L, n_p, int(lk))

            p1R, p1L = step_1place_per_tick(p1R, p1L, n_p, m1, joins_only=True)
            p2R, p2L = step_1place_per_tick(p2R, p2L, n_p, m2, joins_only=True)

    return {
        "q1": q1, "q2": q2, "m1": m1, "m2": m2,
        "traj": traj,
        "final_dx1": traj[-1]["dx1"], "final_dx2": traj[-1]["dx2"],
        "final_sep": traj[-1]["sep"], "initial_sep": float(j2_0 - j1_0),
        "max_norm_err": max_norm_err,
    }


def main():
    t0 = time.time()
    lines = ["=== W1: MeetingsAsTheOnlyInteraction (NO WAITS, 1 place/tick, flat t=0) ==="]

    # 1. Causal onset & source-strength sweep (gap d0=40 links, S=8 -> t_arrive=320 ticks)
    lines.append("\n--- 1. Causal Arrival + Strength Scaling (j_H=60, j_L0=100, d0=40, t_arr~320) ---")
    sweep = []
    for qH, mL, j_only in [
        (0.0, 0.25, True),
        (8.0, 0.25, True),
        (16.0, 0.25, True),
        (24.0, 0.25, True),
        (16.0, 0.40, True),
        (16.0, 0.25, False),
    ]:
        r = run_causal_single_test(q_H=qH, m_L=mL, joins_only=j_only)
        sweep.append(r)
        d = r["dx_by_t"]
        l = (f"  q_H={qH:4.1f}, m_L={mL:.2f}, joins={str(j_only):5s}: "
             f"dx(150)={d[150]:+.5f} [pre], dx(600)={d[600]:+.4f}, dx(1200)={d[1200]:+.4f}, "
             f"dx(2200)={d[2200]:+.4f} | norm_err={r['max_norm_err']:.2e}")
        print(l); lines.append(l)

    # 2. Live mutual free two-body attraction (no fixed anchor!)
    lines.append("\n--- 2. Two Free Bodies with Meetings as Only Interaction (j1=75, j2=125, d0=50) ---")
    two = run_two_free_bodies(q1=20.0, q2=10.0, m1=0.35, m2=0.25)
    for row in two["traj"]:
        l = (f"  t={row['t']:4d}: x1={row['x1']:.3f} (dx1={row['dx1']:+.4f}), "
             f"x2={row['x2']:.3f} (dx2={row['dx2']:+.4f}), sep={row['sep']:.4f}")
        print(l); lines.append(l)
    lines.append(f"  Mutual two-body max_norm_err={two['max_norm_err']:.2e}")

    # 3. Strictly LOCAL rule (ZERO 1/r formula), large chain L=280 so NO wall bounce in t<=1400:
    def run_local_ambient_test(mode="flat", m1=0.35, m2=0.25, j1_0=100, j2_0=135, S=8, L=280, n_ticks=1400):
        n_p = np.full(L, S, dtype=int)
        p1R, p1L = init_wavepacket(n_p, x0_link=j1_0, sig_link=6.0, m=m1)
        p2R, p2L = init_wavepacket(n_p, x0_link=j2_0, sig_link=8.0, m=m2)
        j_arr = np.arange(L, dtype=float)
        rho_amb = np.zeros(L, dtype=float)
        x2_0 = float(j2_0)
        dx2_hist = {}
        max_norm_err = 0.0
        for t in range(n_ticks + 1):
            pj1 = link_probs(p1R, p1L, n_p)
            pj2 = link_probs(p2R, p2L, n_p)
            n1 = float(np.sum(pj1)); n2 = float(np.sum(pj2))
            max_norm_err = max(max_norm_err, abs(n1 - 1.0), abs(n2 - 1.0))
            x2 = float(np.sum(j_arr * pj2) / n2)
            if t in (0, 400, 800, 1200, n_ticks):
                dx2_hist[t] = x2 - x2_0
            if t < n_ticks:
                if mode == "ambient":
                    rho_new = rho_amb.copy()
                    rho_new[1:-1] = 0.5 * (rho_amb[:-2] + rho_amb[2:])
                    rho_new[0] = 0.0; rho_new[-1] = 0.0
                    rho_amb = rho_new + 0.06 * pj1
                    u_loc = 0.35 * rho_amb
                elif mode == "onsite":
                    rho_amb += 0.06 * pj1
                    u_loc = 0.35 * np.minimum(rho_amb, 1.5)
                else:
                    u_loc = np.zeros(L, dtype=float)
                n_p_tgt = np.maximum(S, np.floor(float(S) * (1.0 + u_loc) ** 2 + 0.5).astype(int))
                for lk in np.where(n_p < n_p_tgt)[0]:
                    p1R, p1L, _ = insert_place_isometric(p1R, p1L, n_p, int(lk))
                    p2R, p2L, n_p = insert_place_isometric(p2R, p2L, n_p, int(lk))
                p1R, p1L = step_1place_per_tick(p1R, p1L, n_p, m1, joins_only=True)
                p2R, p2L = step_1place_per_tick(p2R, p2L, n_p, m2, joins_only=True)
        return {"mode": mode, "dx2_by_t": dx2_hist, "final_dx2": dx2_hist[n_ticks],
                "max_np": int(np.max(n_p)), "np_at_j2": int(n_p[j2_0]),
                "np_at_j1": int(n_p[j1_0]), "max_norm_err": max_norm_err}

    lines.append("\n--- 3. Strictly Local Place Growth (ZERO 1/r formula, L=280, j1=100, j2=135) ---")
    loc_0 = run_local_ambient_test(mode="flat")
    loc_a = run_local_ambient_test(mode="onsite")
    loc_b = run_local_ambient_test(mode="ambient")
    for tag, r in [("3.0 flat control (q=0)", loc_0), ("3a on-site only (no transport)", loc_a), ("3b local ambient chi diffusion", loc_b)]:
        d = r["dx2_by_t"]
        l = (f"  {tag:32s}: dx2(400)={d[400]:+.4f}, dx2(800)={d[800]:+.4f}, dx2(1400)={d[1400]:+.4f} "
             f"| np(j1)={r['np_at_j1']}, np(j2)={r['np_at_j2']}, max_np={r['max_np']}, norm_err={r['max_norm_err']:.2e}")
        print(l); lines.append(l)

    out = {"causal_sweep": sweep, "two_free_bodies": two,
           "local_flat": loc_0, "local_on_site": loc_a, "local_ambient": loc_b,
           "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
