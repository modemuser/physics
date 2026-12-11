"""Run 225 probe: is (F), E[n·pairs] = E[n]·E[pairs], exact under the run-205 rules?

Runs the unchanged run-205 world (holondeck/pyblocks/gravity205.py) and records, per cell, in
10 blocks (for error bars):
  - f = E[n] E[P] / E[n P]  (n = node count at merge time, P = C(walkers, 2) pairs)
  - equal-time joint occupancy: factorial moments, tick-heat product, neighbour covariance
  - lagged pair statistics Cov(P_s, P_{s+j}) and Cov(H_s, P_{s+j}) for j = 1..6
    (H = heat pairs). The exactness argument predicts Cov(H_s, P_{s+j}) = theta^2 Cov(P_s, P_{s+j})
    when motion ignores type (theta = heat fraction), even though Cov(P_s, P_{s+j}) != 0.

Usage: python3 probe.py <label> k=<k> heat_speed=<s> steps=<N> [L=25]
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gravity205 import Gravity205  # noqa: E402

HERE = Path(__file__).resolve().parent
J = 6
NB = 10


def return_probs(jmax=J):
    """p_j: probability that a 6-neighbour walker is back at its start after j steps (Z^3)."""
    size = 2 * jmax + 3
    c = size // 2
    p = np.zeros((size,) * 3)
    p[c, c, c] = 1.0
    out = []
    for _ in range(jmax):
        q = np.zeros_like(p)
        for ax in range(3):
            q += np.roll(p, 1, ax) + np.roll(p, -1, ax)
        p = q / 6
        out.append(float(p[c, c, c]))
    return out


def run(label, k=0.3, heat_speed=1.0, steps=20000, L=25, settle=700, seed=225):
    w = Gravity205(L=L, k=k, heat_speed=heat_speed, seed=seed, t_settle=10**9)
    N = w.N
    t0 = time.time()
    for s in range(settle):
        w.step()
        if s == 199:
            per = (time.time() - t0) / 200
            print(f"[{label}] base step {per*1000:.1f} ms", flush=True)
    names = ["n", "P", "nP", "H", "t", "h", "t2", "h2", "th", "t3", "a_nb", "a"] + \
            [f"PP{j}" for j in range(1, J + 1)] + [f"HP{j}" for j in range(1, J + 1)]
    acc = {nm: np.zeros((NB, N)) for nm in names}
    ringP = [None] * J
    ringH = [None] * J
    per_block = steps // NB
    L3 = (L, L, L)
    tstart = time.time()
    for s in range(steps):
        b = min(s // per_block, NB - 1)
        n_before = w.n.mean(axis=0).astype(float)
        # step, but we need n at merge time: gravity205 merges after occupancy within step();
        # its _npall uses n before the pair events, which is what we record via w._npall.
        w.step()
        tc = w.tc.astype(float)
        hc = w.hc.astype(float)
        a = tc + hc
        P = w.p_all.astype(float)
        H = w.p_hh.astype(float)
        nm = w._npall / np.maximum(P, 1)   # n at merge time (mean over axes); valid where P > 0
        nm = np.where(P > 0, nm, n_before)
        A = acc
        A["n"][b] += nm
        A["P"][b] += P
        A["nP"][b] += w._npall
        A["H"][b] += H
        A["t"][b] += tc
        A["h"][b] += hc
        A["t2"][b] += tc * (tc - 1) / 2
        A["h2"][b] += hc * (hc - 1) / 2
        A["th"][b] += tc * hc
        A["t3"][b] += tc * (tc - 1) * (tc - 2)
        a3 = a.reshape(L3)
        nb = np.zeros(L3)
        nb[:-1] = a3[:-1] * a3[1:]
        A["a_nb"][b] += nb.ravel()
        A["a"][b] += a
        for j in range(1, J + 1):
            if ringP[j - 1] is not None:
                A[f"PP{j}"][b] += ringP[j - 1] * P
                A[f"HP{j}"][b] += ringH[j - 1] * P
        ringP = [P] + ringP[:-1]
        ringH = [H] + ringH[:-1]
        if s == 299:
            per = (time.time() - tstart) / 300
            print(f"[{label}] {per*1000:.1f} ms/step with probes -> ETA {per*steps/60:.1f} min",
                  flush=True)
    secs = time.time() - t0
    # ---- analysis
    cnt = per_block
    R = np.rint(w.r).astype(int)
    off = ~w.matter_flat
    shells = list(range(1, w.c - 1))
    pj = return_probs()

    tot = {nm: acc[nm].sum(axis=0) for nm in names}
    ALL = {nm: tot[nm] / (cnt * NB) for nm in names}
    JK = [{nm: (tot[nm] - acc[nm][bb]) / (cnt * (NB - 1)) for nm in names} for bb in range(NB)]

    def jack(fun, m):
        """Whole-run estimate, bias-corrected by the jackknife over NB blocks, and its error.
        (Per-block ratios of means are biased at short block length: bug found in the smoke test.)"""
        full = fun(ALL, m)
        loo = np.array([fun(JK[bb], m) for bb in range(NB)])
        est = NB * full - (NB - 1) * loo.mean()
        err = math.sqrt((NB - 1) / NB * ((loo - loo.mean()) ** 2).sum())
        return float(est), float(err)

    def shell_stat(fun):
        rows = []
        for r in shells:
            m = (R == r) & off
            if not m.any():
                continue
            e, er = jack(fun, m)
            rows.append((r, e, er))
        return rows

    def f_fun(d, m):
        return (d["n"][m] * d["P"][m]).sum() / d["nP"][m].sum()

    def U_fun(d, m):
        T, Hh = d["t"][m].sum(), d["h"][m].sum()
        return 2 * (Hh - T) / (Hh + T)

    def fact_t2(d, m):
        return d["t2"][m].sum() / (0.5 * (d["t"][m] ** 2).sum())

    def fact_h2(d, m):
        return d["h2"][m].sum() / (0.5 * (d["h"][m] ** 2).sum())

    def th_fun(d, m):
        return d["th"][m].sum() / (d["t"][m] * d["h"][m]).sum()

    def t3_fun(d, m):
        return d["t3"][m].sum() / (d["t"][m] ** 3).sum()

    def nb_fun(d, m):
        mm = m.reshape(L3).copy()
        mm[-1] = False
        mm = mm.ravel()
        a3 = d["a"].reshape(L3)
        prod = np.zeros(L3)
        prod[:-1] = a3[:-1] * a3[1:]
        return (d["a_nb"][mm].sum() - prod.ravel()[mm].sum()) / d["a"][mm].sum()

    out = dict(label=label, k=k, heat_speed=heat_speed, L=L, steps=steps, seconds=secs,
               ms_per_step=1000 * secs / (steps + settle), floor=w.events["floor"],
               ledger_ok=w.checks()["ledger_ok"], return_probs=pj)
    stats = dict(f=shell_stat(f_fun), U=shell_stat(U_fun), fact_t2=shell_stat(fact_t2),
                 fact_h2=shell_stat(fact_h2), th=shell_stat(th_fun), t3=shell_stat(t3_fun),
                 nb_cov_rel=shell_stat(nb_fun))
    # lagged pair covariances (whole-run means), in shells
    for j in range(1, J + 1):
        def cpp(d, m, j=j):
            return (d[f"PP{j}"][m] - d["P"][m] ** 2).sum() / m.sum()

        def zres(d, m, j=j):
            th2 = d["H"][m] / np.maximum(d["P"][m], 1e-12)
            cov_hp = d[f"HP{j}"][m] - d["H"][m] * d["P"][m]
            cov_pp = d[f"PP{j}"][m] - d["P"][m] ** 2
            return (cov_hp - th2 * cov_pp).sum() / m.sum()
        stats[f"covPP{j}"] = shell_stat(cpp)
        stats[f"covZP{j}"] = shell_stat(zres)
    # global f (all off-matter cells r >= 2), with block error
    allm = off & (R >= 2) & (R <= w.c - 2)
    out["f_global"] = jack(f_fun, allm)
    out["stats"] = stats
    (HERE / "results" / f"{label}.json").write_text(json.dumps(out, indent=1))
    live_p = HERE / "results" / "live.json"
    try:
        live = json.loads(live_p.read_text())
    except Exception:
        live = {"run": 225, "runs": {}}
    live["runs"][label] = out
    live["updated"] = time.strftime("%H:%M:%S")
    live_p.write_text(json.dumps(live, indent=1))
    print(f"[{label}] done in {secs:.0f}s; f_global = {out['f_global'][0]:.6f} ± {out['f_global'][1]:.6f}",
          flush=True)


if __name__ == "__main__":
    label = sys.argv[1]
    kw = {}
    for a in sys.argv[2:]:
        k_, v = a.split("=")
        kw[k_] = float(v) if "." in v else int(v)
    run(label, **kw)
