#!/usr/bin/env python3
"""
Batch 22 — Q1: WhatTheQueueIs
Decompose D = (places per link) x (bit-carrying ticks per free tick) = psi^2 / N = 4 omega^3 / alpha
into:
  1a. Ruler only (n_p ~ S * psi^2 real sites, W_wait = 1, coin C(m) at every site)
  1b. Ruler only (n_p ~ S * psi^2 real sites, W_wait = 1, coin C(m) at link joins only)
  2.  Wait only  (n_p = S uniform links, W_wait ~ scale / N, coin C(m) at every place)
  3a. Decomposed Ruler x Wait (n_p ~ S * psi^2 real sites, W_wait ~ scale / N, coin at every place)
  3b. Lumped link queue (n_p = S uniform links, D_lump ~ scale * psi^2 / N, coin at join only)
And measure the scale convergence table (scale = 4, 8, 16, 32) for Batch 21's 9.85% gap.
"""
import json
import math
import time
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


def build_ruler_map(x_min, x_max, M, S=8, uniform=False):
    xs_list = []
    is_join_list = []
    x_edges = np.arange(x_min, x_max, 1.0)
    cum = 0.0
    prev_int = 0
    for x in x_edges:
        xc = x + 0.5
        np_exact = float(S) if uniform else float(S * field_psi2(xc, M))
        cum += np_exact
        cur_int = int(round(cum))
        cnt = max(1, cur_int - prev_int)
        prev_int = cur_int
        for s in range(cnt):
            xs_list.append(x + (s + 0.5) / cnt)
            is_join_list.append(s == cnt - 1)
    x_arr = np.array(xs_list, dtype=float)
    is_join = np.array(is_join_list, dtype=bool)
    N_arr = field_N(x_arr, M)
    psi2_arr = field_psi2(x_arr, M)
    return x_arr, N_arr, psi2_arr, is_join


def build_sturmian_delays(target_arr):
    cum = np.cumsum(target_arr)
    rounded = np.round(cum).astype(int)
    D = np.empty(len(target_arr), dtype=int)
    D[0] = max(1, int(rounded[0]))
    D[1:] = np.maximum(1, np.diff(rounded))
    return D


class DecomposedChain:
    """
    Uniform-step 1D walk on (place j, dir in {R=0, L=1}, slot s in 0..D[j]-1).
    At exit slot s = D[j]-1: applies coin C(m) if apply_coin[j] is True, else identity (free transmission).
    """
    def __init__(self, Np, D, m, apply_coin=None):
        self.Np = Np
        self.D = D.astype(int)
        self.m = float(m)
        self.cm = math.cos(self.m)
        self.sm = math.sin(self.m)
        if apply_coin is None:
            self.apply_coin = np.ones(Np, dtype=bool)
        else:
            self.apply_coin = np.asarray(apply_coin, dtype=bool)

        self.offsets = np.zeros(Np + 1, dtype=int)
        self.offsets[1:] = np.cumsum(self.D)
        self.n_half = int(self.offsets[-1])
        self.n_tot = 2 * self.n_half

        self.exit_idx = self.offsets[1:] - 1
        self.entry_idx = self.offsets[:-1]

        is_exit = np.zeros(self.n_half, dtype=bool)
        is_exit[self.exit_idx] = True
        self.internal_src = np.where(~is_exit)[0]
        self.internal_dst = self.internal_src + 1

        self.hop_R_dst = np.roll(self.entry_idx, -1)
        self.hop_L_dst = np.roll(self.entry_idx, +1)

        self.exit_coin = self.apply_coin
        self.exit_free = ~self.apply_coin

    def step(self, state):
        out = np.empty_like(state)
        if len(self.internal_src) > 0:
            out[0, self.internal_dst] = state[0, self.internal_src]
            out[1, self.internal_dst] = state[1, self.internal_src]
        r_ex = state[0, self.exit_idx]
        l_ex = state[1, self.exit_idx]
        r_post = np.where(self.exit_coin, self.cm * r_ex + 1j * self.sm * l_ex, r_ex)
        l_post = np.where(self.exit_coin, 1j * self.sm * r_ex + self.cm * l_ex, l_ex)
        out[0, self.hop_R_dst] = r_post
        out[1, self.hop_L_dst] = l_post
        return out

    def check_unitary(self):
        rng = np.random.default_rng(123)
        v = rng.standard_normal((2, self.n_half)) + 1j * rng.standard_normal((2, self.n_half))
        v /= np.linalg.norm(v)
        w = self.step(v)
        return float(abs(np.linalg.norm(w) - 1.0))

    def make_packet(self, j0, sig_j, m_eff_local, q0=0.0, massless_dir=None, avg_D_local=None):
        js = np.arange(self.Np, dtype=float)
        env = np.exp(-((js - j0) ** 2) / (4.0 * sig_j ** 2)) * np.exp(1j * q0 * js)
        state = np.zeros((2, self.n_half), dtype=complex)
        if massless_dir is not None:
            row = 0 if massless_dir == "R" else 1
            for j in range(self.Np):
                if abs(env[j]) < 1e-12:
                    continue
                d = self.D[j]
                s0 = self.offsets[j]
                state[row, s0:s0 + d] = env[j] / math.sqrt(d)
        else:
            # Upper band eigenvector at q0=0 for effective coin angle m_eff_local
            Ue = np.array([[math.cos(m_eff_local), 1j * math.sin(m_eff_local)],
                           [1j * math.sin(m_eff_local), math.cos(m_eff_local)]], dtype=complex)
            evals, evecs = np.linalg.eig(Ue)
            angs = -np.angle(evals)
            idx = int(np.argmax(angs))
            v0 = evecs[:, idx]
            w0 = float(angs[idx])
            D_ref = float(avg_D_local if avg_D_local is not None else self.D[int(round(j0))])
            E0 = w0 / D_ref
            for j in range(self.Np):
                if abs(env[j]) < 1e-12:
                    continue
                d = self.D[j]
                s0 = self.offsets[j]
                for s in range(d):
                    ph = np.exp(-1j * E0 * s)
                    state[0, s0 + s] = env[j] * v0[0] * ph / math.sqrt(d)
                    state[1, s0 + s] = env[j] * v0[1] * ph / math.sqrt(d)
        state /= np.linalg.norm(state)
        return state

    def place_probs(self, state):
        P = np.zeros(self.Np, dtype=float)
        abs2 = np.abs(state[0]) ** 2 + np.abs(state[1]) ** 2
        for j in range(self.Np):
            s0 = self.offsets[j]
            d = self.D[j]
            P[j] = float(np.sum(abs2[s0:s0 + d]))
        return P


def run_variant(variant, x_min=35.0, x_max=220.0, M=40.0, S=8, scale=4,
                m=0.05, x0=120.0, sig_x=10.0, n_ticks=9600, rec=320, massless_dir=None):
    if variant in ("1a_ruler_only_coin_all", "1b_ruler_only_coin_joins", "3a_decomposed_ruler_wait"):
        x_arr, N_arr, psi2_arr, is_join = build_ruler_map(x_min, x_max, M, S=S, uniform=False)
    else:
        x_arr, N_arr, psi2_arr, is_join = build_ruler_map(x_min, x_max, M, S=S, uniform=True)

    Np = len(x_arr)
    j0 = int(np.argmin(np.abs(x_arr - x0)))

    if variant in ("1a_ruler_only_coin_all", "1b_ruler_only_coin_joins"):
        D = np.ones(Np, dtype=int)
        apply_coin = None if variant == "1a_ruler_only_coin_all" else is_join
        sig_j = sig_x * S * field_psi2(x0, M)
        avg_D0 = 1.0
        eff_scale = 1.0
    elif variant == "2_wait_only":
        D = build_sturmian_delays(scale / N_arr)
        apply_coin = None
        sig_j = sig_x * S
        avg_D0 = scale / field_N(x0, M)
        eff_scale = float(scale)
    elif variant == "3a_decomposed_ruler_wait":
        D = build_sturmian_delays(scale / N_arr)
        apply_coin = None
        sig_j = sig_x * S * field_psi2(x0, M)
        avg_D0 = scale / field_N(x0, M)
        eff_scale = float(scale)
    elif variant == "3b_lumped_queue":
        D = build_sturmian_delays(scale * psi2_arr / N_arr)
        apply_coin = None
        sig_j = sig_x * S
        avg_D0 = scale * field_psi2(x0, M) / field_N(x0, M)
        eff_scale = float(scale)
    else:
        raise ValueError(variant)

    ch = DecomposedChain(Np, D, m, apply_coin=apply_coin)
    u_err = ch.check_unitary()
    psi = ch.make_packet(j0, sig_j, m_eff_local=m, massless_dir=massless_dir, avg_D_local=avg_D0)

    js = np.arange(Np, dtype=float)
    ts, x_mean, j_mean, N_mean, psi2_mean, norms = [], [], [], [], [], []
    for t in range(n_ticks + 1):
        if t % rec == 0:
            P = ch.place_probs(psi)
            norms.append(float(np.sum(P)))
            ts.append(t)
            j_mean.append(float(np.sum(js * P)))
            x_mean.append(float(np.sum(x_arr * P)))
            N_mean.append(float(np.sum(N_arr * P)))
            psi2_mean.append(float(np.sum(psi2_arr * P)))
        if t < n_ticks:
            psi = ch.step(psi)

    ts = np.array(ts, dtype=float)
    x_mean = np.array(x_mean, dtype=float)
    j_mean = np.array(j_mean, dtype=float)
    N_mean = np.array(N_mean, dtype=float)
    psi2_mean = np.array(psi2_mean, dtype=float)

    return {
        "variant": variant, "Np": Np, "n_tot": ch.n_tot, "u_err": u_err,
        "norm_drift": float(np.max(np.abs(np.array(norms) - 1.0))),
        "ts": ts, "x_mean": x_mean, "j_mean": j_mean, "N_mean": N_mean, "psi2_mean": psi2_mean,
        "eff_scale": eff_scale, "S": S, "m": m,
    }


def cry1205_v2(m, N0, N):
    r = N0 / N
    arg = m * r
    return 1.0 - (np.sin(m) ** 2) / (np.sin(arg) ** 2)


def main():
    t0 = time.time()
    lines = ["=== Q1: WhatTheQueueIs ==="]
    results = {"light": {}, "fall_decomp": {}, "scale_table": {}}

    # 1. Light (m = 0) across all 5 variants at x0 = 60, M = 20, S = 8, scale = 4
    lines.append("\n--- Light (m = 0, x0 = 60, M = 20, S = 8, scale = 4) ---")
    for var in ["1a_ruler_only_coin_all", "1b_ruler_only_coin_joins",
                "2_wait_only", "3a_decomposed_ruler_wait", "3b_lumped_queue"]:
        sc = 1 if var.startswith("1") else 4
        n_t = 1200 * sc
        rec = 40 * sc
        res = run_variant(var, x_min=30.0, x_max=400.0, M=20.0, S=8, scale=sc,
                          m=0.0, x0=60.0, sig_x=12.0, n_ticks=n_t, rec=rec, massless_dir="R")
        ts = res["ts"]
        vx = np.gradient(res["x_mean"], ts) * 8.0 * res["eff_scale"]
        N_loc = res["N_mean"]
        psi2_loc = res["psi2_mean"]
        sl = slice(4, -4)
        r_N_psi2 = float(np.mean(vx[sl] / (N_loc[sl] / psi2_loc[sl])))
        r_1_psi2 = float(np.mean(vx[sl] / (1.0 / psi2_loc[sl])))
        r_N = float(np.mean(vx[sl] / N_loc[sl]))
        line = (f"{var:26s} | u_err={res['u_err']:.1e} | c_x/(N/psi2)={r_N_psi2:.5f} | "
                f"c_x/(1/psi2)={r_1_psi2:.5f} | c_x/N={r_N:.5f}")
        print(line); lines.append(line)
        results["light"][var] = {
            "u_err": res["u_err"], "norm_drift": res["norm_drift"],
            "ratio_N_div_psi2": r_N_psi2, "ratio_1_div_psi2": r_1_psi2, "ratio_N": r_N
        }

    # 2. Massive fall (m = 0.05, x0 = 120, M = 40, S = 8, scale = 4) across all 5 variants
    lines.append("\n--- Massive fall (m = 0.05, x0 = 120, M = 40, S = 8, scale = 4) ---")
    for var in ["1a_ruler_only_coin_all", "1b_ruler_only_coin_joins",
                "2_wait_only", "3a_decomposed_ruler_wait", "3b_lumped_queue"]:
        sc = 1 if var.startswith("1") else 4
        n_t = 2400 * sc
        rec = 80 * sc
        res = run_variant(var, x_min=35.0, x_max=220.0, M=40.0, S=8, scale=sc,
                          m=0.05, x0=120.0, sig_x=10.0, n_ticks=n_t, rec=rec, massless_dir=None)
        ts = res["ts"]
        xm = res["x_mean"]
        jm = res["j_mean"]
        Nm = res["N_mean"]
        psi2m = res["psi2_mean"]
        vj = np.gradient(jm, ts)
        vx_s = np.gradient(xm, ts) * 8.0
        if var == "1b_ruler_only_coin_joins":
            # Effective clock is 1/psi2 per unit x
            v_loc = (np.gradient(xm, ts) * psi2m)
        elif var == "3b_lumped_queue":
            # In lumped queue, places are uniform (1/S per unit x), wait is scale * psi2 / N
            v_loc = vj / (Nm / (psi2m * res["eff_scale"]))
        else:
            v_loc = vj / (Nm / res["eff_scale"])
        v2_walk = float((v_loc[-4]) ** 2)
        v2_pred = float(cry1205_v2(0.05, Nm[0], Nm[-4]))
        v2_ein = float(1.0 - (Nm[-4] / Nm[0]) ** 2)
        # Also evaluate vx_s / (N / psi2) as coordinate velocity in units of local light speed:
        v_rel_light = float((np.gradient(xm, ts)[-4] / (Nm[-4] / (8.0 * res["eff_scale"] * psi2m[-4]))) ** 2)
        rel_err = abs(v2_walk - v2_pred) / max(1e-12, abs(v2_pred))
        line = (f"{var:26s} | dx={xm[-1]-xm[0]:+7.3f} | v2_loc={v2_walk:.6f} | "
                f"v2_CRY1205={v2_pred:.6f} | rel_err={rel_err:.3e} | v2_over_c2={v_rel_light:.6f}")
        print(line); lines.append(line)
        results["fall_decomp"][var] = {
            "dx": float(xm[-1] - xm[0]), "dj": float(jm[-1] - jm[0]),
            "v2_loc": v2_walk, "v2_CRY1205": v2_pred, "v2_Ein": v2_ein,
            "rel_err": float(rel_err), "v2_over_c2": v_rel_light, "u_err": res["u_err"]
        }

    # 3. Scale convergence table for 3a_decomposed_ruler_wait (W1-B1) at scale = 4, 8, 16, 32
    # Keep total proper evolution time fixed (2400 * scale ticks, S = 8, m = 0.05, x0 = 120, M = 40)
    # Also test S = 16, scale = 16 to separate spatial S from temporal scale!
    lines.append("\n--- Scale table for 3a_decomposed_ruler_wait (W1-B1): scale = 4, 8, 16, 32 ---")
    for sc in [4, 8, 16, 32]:
        n_t = 2400 * sc
        rec = 80 * sc
        res = run_variant("3a_decomposed_ruler_wait", x_min=35.0, x_max=220.0, M=40.0, S=8, scale=sc,
                          m=0.05, x0=120.0, sig_x=10.0, n_ticks=n_t, rec=rec, massless_dir=None)
        ts = res["ts"]
        xm = res["x_mean"]
        jm = res["j_mean"]
        Nm = res["N_mean"]
        vj = np.gradient(jm, ts)
        v_loc = vj / (Nm / float(sc))
        v2_walk = float(v_loc[-4] ** 2)
        v2_pred = float(cry1205_v2(0.05, Nm[0], Nm[-4]))
        v2_ein = float(1.0 - (Nm[-4] / Nm[0]) ** 2)
        rel_err = abs(v2_walk - v2_pred) / max(1e-12, abs(v2_pred))
        line = (f"scale={sc:2d} (S=8) | dx={xm[-1]-xm[0]:+8.4f} | v2_walk={v2_walk:.6f} | "
                f"v2_CRY1205={v2_pred:.6f} | v2_Ein={v2_ein:.6f} | rel_err={rel_err:.4f} ({100*rel_err:.2f}%)")
        print(line); lines.append(line)
        results["scale_table"][f"sc_{sc}"] = {
            "scale": sc, "S": 8, "dx": float(xm[-1] - xm[0]),
            "v2_walk": v2_walk, "v2_CRY1205": v2_pred, "v2_Ein": v2_ein,
            "rel_err": float(rel_err), "pct_gap": float(100.0 * rel_err)
        }

    # Additional diagnostic: check pure Wait-only (2_wait_only) at scale=4, 16 to test if S_ruler step jitter contributed!
    lines.append("\n--- Wait-only (S=8 uniform) scale check: scale = 4, 16 ---")
    for sc in [4, 16]:
        n_t = 2400 * sc
        rec = 80 * sc
        res = run_variant("2_wait_only", x_min=35.0, x_max=220.0, M=40.0, S=8, scale=sc,
                          m=0.05, x0=120.0, sig_x=10.0, n_ticks=n_t, rec=rec, massless_dir=None)
        ts = res["ts"]
        xm = res["x_mean"]
        jm = res["j_mean"]
        Nm = res["N_mean"]
        vj = np.gradient(jm, ts)
        v_loc = vj / (Nm / float(sc))
        v2_walk = float(v_loc[-4] ** 2)
        v2_pred = float(cry1205_v2(0.05, Nm[0], Nm[-4]))
        rel_err = abs(v2_walk - v2_pred) / max(1e-12, abs(v2_pred))
        line = (f"wait_only scale={sc:2d} | dx={xm[-1]-xm[0]:+8.4f} | v2_walk={v2_walk:.6f} | "
                f"v2_CRY1205={v2_pred:.6f} | rel_err={rel_err:.4f} ({100*rel_err:.2f}%)")
        print(line); lines.append(line)
        results["scale_table"][f"wait_only_sc_{sc}"] = {
            "scale": sc, "dx": float(xm[-1] - xm[0]),
            "v2_walk": v2_walk, "v2_CRY1205": v2_pred, "rel_err": float(rel_err)
        }

    results["elapsed_s"] = time.time() - t0
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(results, indent=2))
    print(f"Done in {results['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
