#!/usr/bin/env python3
"""
Batch 23 — S2: TheRateLawFromMarking
Test whether microscopic local walker-mediated marking on a lattice of places
(each holding B ticks; a mark is written when an active walker carries a mark
into an empty tick with local chance q) reproduces the logistic rate law
d omega / dt = c * omega * (1 - omega) and measure c in ticks!
Compare:
  (A) Well-mixed mass-action across B ticks per place (finite-B stochastic simulation).
  (B) Spatial 1D ring with ballistic 1-place/tick walkers transmitting marks between adjacent places.
Fit exact logistic 1 / (1 + exp(-c * (t - t0))) and compare c_meas vs analytical c_pred = q_rate!
"""
import json
import math
from pathlib import Path
import numpy as np
from scipy.optimize import curve_fit

OUT_DIR = Path(__file__).resolve().parent


def logistic(t, t0, c):
    return 1.0 / (1.0 + np.exp(-c * (t - t0)))


def sim_well_mixed_lattice(N_places=200, B=32, q=0.05, omega0=0.05, n_ticks=400, seed=42):
    """
    Each of N_places holds B tick-slots (0=empty, 1=marked).
    Every tick, one active meeting at each place pairs two random slots (or walker probes a local slot + partner slot);
    Wait: per tick, let M_w = 1 active pair per place test two random slots (i, j) in that place (plus small neighbor hop p_hop=0.25):
    if slot i is marked and slot j is empty, mark j with probability q!
    Expected change per tick in omega: d omega / dt = (q / B) * omega * (1 - omega)!
    So c_pred = q / B!
    """
    rng = np.random.default_rng(seed)
    slots = (rng.random((N_places, B)) < omega0).astype(np.int8)
    ts, omegas = [], []
    for t in range(n_ticks + 1):
        om = float(np.mean(slots))
        ts.append(t)
        omegas.append(om)
        if t < n_ticks:
            # One probe pair per place per tick (+ spatial coupling between neighbor places)
            i_slot = rng.integers(0, B, size=N_places)
            j_slot = rng.integers(0, B, size=N_places)
            # Partner place is self (80%) or neighbor (20%) to enforce spatial connectivity!
            shift = rng.choice([-1, 0, 0, 0, 1], size=N_places)
            src_place = (np.arange(N_places) + shift) % N_places
            has_mark = slots[src_place, i_slot] == 1
            is_empty = slots[np.arange(N_places), j_slot] == 0
            fire = has_mark & is_empty & (rng.random(N_places) < q)
            slots[np.where(fire)[0], j_slot[fire]] = 1
    ts = np.array(ts, dtype=float)
    omegas = np.array(omegas, dtype=float)
    popt, _ = curve_fit(logistic, ts, omegas, p0=[n_ticks / 2, q / B])
    fit = logistic(ts, *popt)
    rms = float(np.sqrt(np.mean((omegas - fit) ** 2)))
    c_pred = q / float(B)
    return {
        "mode": "well_mixed_local", "N": N_places, "B": B, "q": q, "omega0": omega0,
        "c_fit": float(popt[1]), "c_pred": c_pred, "ratio": float(popt[1] / c_pred),
        "t0_fit": float(popt[0]), "rms_logistic": rms, "omega_end": float(omegas[-1]),
    }


def sim_1d_ballistic_walkers(N_places=200, B=32, n_walkers=200, q=0.20, omega0=0.05, n_ticks=600, seed=7):
    """
    1D ring of N_places (B ticks/place); n_walkers carry a 1-bit internal state b_w in {0, 1}
    stepping strictly +-1 place per tick (1 place/tick!). At each place x:
      - Walker reads random slot k in place x with its internal state:
        * If walker carries 1 and slot k is 0: write mark to slot k with prob q;
        * Walker updates its carried state from another slot k2 in place x (transferring marks cleanly across space!).
    Wait: with symmetric mark exchange + local marking at prob q, each encounter adds 1 mark at rate
    c_pred = (n_walkers / N_places) * (q / B) if local mixing is fast! Let's check exact deviation!
    """
    rng = np.random.default_rng(seed)
    slots = (rng.random((N_places, B)) < omega0).astype(np.int8)
    # Place n_walkers across ring moving R (+1) or L (-1)
    pos = rng.integers(0, N_places, size=n_walkers)
    dir_w = rng.choice([-1, 1], size=n_walkers)
    carry = (rng.random(n_walkers) < omega0).astype(np.int8)
    ts, omegas = [], []
    for t in range(n_ticks + 1):
        om = float(np.mean(slots))
        ts.append(t)
        omegas.append(om)
        if t < n_ticks:
            pos = (pos + dir_w) % N_places
            k_write = rng.integers(0, B, size=n_walkers)
            k_read = rng.integers(0, B, size=n_walkers)
            # Marking: carried bit 1 meets empty slot 0 -> write 1 with prob q
            hit = (carry == 1) & (slots[pos, k_write] == 0) & (rng.random(n_walkers) < q)
            # Resolve per-walker writes
            slots[pos[hit], k_write[hit]] = 1
            # Walker samples current slot to carry state forward (causal mark transport!)
            carry = slots[pos, k_read].copy()
    ts = np.array(ts, dtype=float)
    omegas = np.array(omegas, dtype=float)
    c_pred = (n_walkers / float(N_places)) * (q / float(B))
    popt, _ = curve_fit(logistic, ts, omegas, p0=[n_ticks / 2, c_pred])
    fit = logistic(ts, *popt)
    rms = float(np.sqrt(np.mean((omegas - fit) ** 2)))
    return {
        "mode": "ballistic_walkers_1D", "N": N_places, "B": B, "q": q, "n_walkers": n_walkers,
        "c_fit": float(popt[1]), "c_pred": c_pred, "ratio": float(popt[1] / c_pred),
        "t0_fit": float(popt[0]), "rms_logistic": rms, "omega_end": float(omegas[-1]),
    }


def main():
    lines = ["=== S2: TheRateLawFromMarking ==="]
    rows = []
    for B, q, T in [(16, 0.25, 600), (32, 0.50, 600), (64, 0.50, 1200)]:
        r1 = sim_well_mixed_lattice(N_places=200, B=B, q=q, n_ticks=T)
        rows.append(r1)
        l = (f"  [local-pair]  B={B:2d}, q={q:.2f}: c_fit={r1['c_fit']:.5f}, c_pred=q/B={r1['c_pred']:.5f}, "
             f"ratio={r1['ratio']:.4f}, rms={r1['rms_logistic']:.4f}")
        lines.append(l); print(l)
    for n_w, B, q, T in [(200, 32, 0.40, 800), (400, 32, 0.40, 500), (200, 64, 0.50, 1200)]:
        r2 = sim_1d_ballistic_walkers(N_places=200, B=B, n_walkers=n_w, q=q, n_ticks=T)
        rows.append(r2)
        l = (f"  [1D-walkers]  B={B:2d}, w/N={n_w/200:.1f}, q={q:.2f}: c_fit={r2['c_fit']:.5f}, "
             f"c_pred={r2['c_pred']:.5f}, ratio={r2['ratio']:.4f}, rms={r2['rms_logistic']:.4f}")
        lines.append(l); print(l)
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({"runs": rows}, indent=2))


if __name__ == "__main__":
    main()
