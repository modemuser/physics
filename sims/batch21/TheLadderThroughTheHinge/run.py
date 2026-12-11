#!/usr/bin/env python3
"""
Batch 21 — G1: TheLadderThroughTheHinge
Tests m_k proportional to exp(c n_k) with ONE c per fermion kind and n_k
drawn from E8 small-integer sets against PDG 2026 values (sims/run1877/pdg_raw.json),
compares fitted c to named hinge scales, transfers to quarks, and runs a
100,000-trial random null test.
"""
import itertools
import json
import math
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[3]
OUT_DIR = Path(__file__).resolve().parent


def load_pdg_2026():
    raw = json.loads((ROOT / "sims/run1877/pdg_raw.json").read_text())
    scales = {"MeV": 1.0, "GeV": 1000.0}
    names = {
        "S003M": "e", "S004M": "mu", "S035M": "tau",
        "Q001M": "d", "Q002M": "u", "Q003M": "s",
        "Q004M": "c", "Q005M": "b", "Q007TP": "t",
    }
    out = {}
    for code, sym in names.items():
        obj = json.loads(raw[code])
        v = obj["pdg_values"][0]
        sc = scales[v["unit"]]
        err = 0.5 * (abs(v["error_positive"]) + abs(v["error_negative"]))
        out[sym] = (float(v["value"]) * sc, float(err) * sc, obj.get("edition", "?"))
    return out


# Exact E8 matrix, W, theta, seeds23 from Lean modules
E8 = np.array([
    [2, 0, -1, 0, 0, 0, 0, 0],
    [0, 2, 0, -1, 0, 0, 0, 0],
    [-1, 0, 2, -1, 0, 0, 0, 0],
    [0, -1, -1, 2, -1, 0, 0, 0],
    [0, 0, 0, -1, 2, -1, 0, 0],
    [0, 0, 0, 0, -1, 2, -1, 0],
    [0, 0, 0, 0, 0, -1, 2, -1],
    [0, 0, 0, 0, 0, 0, -1, 2],
], dtype=np.int64)

W = np.array([
    [0, -1, -2, 1, 1, 0, 0, 0],
    [0, -3, -2, 2, 1, 0, 0, 0],
    [1, -3, -4, 3, 1, 0, 0, 0],
    [0, -5, -5, 5, 1, 0, 0, 0],
    [0, -4, -4, 4, 0, 1, 0, 0],
    [0, -3, -3, 3, 0, 0, 1, 0],
    [0, -2, -2, 2, 0, 0, 0, 1],
    [0, -1, -1, 1, 0, 0, 0, 0],
], dtype=np.int64)

THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)

SEEDS23 = [
    ([-1, -2, -2, -3, -2, -2, -1, -1], 2),
    ([-1, -1, -2, -2, -1, -1, -1, 0], 3),
    ([1, 1, 2, 2, 1, 1, 1, 0], 3),
    ([-1, -1, -2, -2, -2, -1, 0, 0], 5),
    ([0, -1, -1, -1, -1, 0, 0, 0], 5),
    ([0, 0, 0, -1, 0, 0, 0, 0], 5),
    ([0, 0, 0, 1, 0, 0, 0, 0], 5),
    ([0, 1, 1, 1, 1, 0, 0, 0], 5),
    ([1, 1, 2, 2, 2, 1, 0, 0], 5),
    ([0, 0, 0, -1, -1, 0, 0, 0], 6),
    ([0, 0, 0, 1, 1, 0, 0, 0], 6),
    ([-1, -2, -2, -3, -2, -1, 0, 0], 10),
    ([-1, -1, -1, -1, -1, -1, 0, 0], 10),
    ([0, -1, 0, 0, 0, 0, 0, 0], 10),
    ([0, 1, 0, 0, 0, 0, 0, 0], 10),
    ([-1, -1, -2, -2, -1, 0, 0, 0], 15),
    ([-1, -1, -1, -1, -1, 0, 0, 0], 15),
    ([1, 0, 0, 0, 0, 0, 0, 0], 15),
    ([-1, 0, -1, 0, 0, 0, 0, 0], 15),
    ([-1, 0, 0, 0, 0, 0, 0, 0], 15),
    ([1, 0, 1, 0, 0, 0, 0, 0], 15),
    ([-1, -1, -1, -1, 0, 0, 0, 0], 30),
    ([0, -1, -1, -1, 0, 0, 0, 0], 30),
]


def coxeter_perron(n: int) -> float:
    C = np.zeros((n, n), dtype=float)
    np.fill_diagonal(C, 2.0)
    for i, j in [(0, 2), (1, 3), (2, 3)] + [(k, k + 1) for k in range(3, n - 1)]:
        C[i, j] = -1.0
        C[j, i] = -1.0
    M = np.eye(n)
    for i in range(n):
        S = np.eye(n)
        S[i, :] -= C[i, :]
        M = S @ M
    return float(np.max(np.abs(np.linalg.eigvals(M))))


def eval_triple(n1, n2, n3, R1_obs, R2_obs, sig_R1, sig_R2):
    d1 = n2 - n1
    d2 = n3 - n2
    if d1 <= 0 or d2 <= 0:
        return None
    # Least-squares log-space c fitting both gaps from n1:
    # R1 ~ c d1, R2 ~ c d2, Rtot ~ c (d1 + d2) -> c = (d1*R1 + d2*R2)/(d1^2 + d2^2) (or matching R1 exactly: c_R1 = R1/d1)
    c_ls = (d1 * R1_obs + (d1 + d2) * (R1_obs + R2_obs)) / (d1 * d1 + (d1 + d2) ** 2)
    c_exact1 = R1_obs / d1
    pred_R2 = c_exact1 * d2
    rel_err_ratio = (d2 / d1 - (R2_obs / R1_obs)) / (R2_obs / R1_obs)
    tau_sig_away = (pred_R2 - R2_obs) / sig_R2
    # Maximum relative mass residual after optimal c_ls (with m_1 free):
    pred_r1_ls = c_ls * d1
    pred_r2_ls = c_ls * d2
    max_log_err = max(abs(pred_r1_ls - R1_obs), abs(pred_r2_ls - R2_obs))
    z_max = max(abs(pred_r1_ls - R1_obs) / sig_R1, abs(pred_r2_ls - R2_obs) / sig_R2)
    return {
        "triple": (int(n1), int(n2), int(n3)),
        "gaps": (int(d1), int(d2)),
        "gap_ratio": float(d2 / d1),
        "rel_err_ratio": float(rel_err_ratio),
        "c_exact_R1": float(c_exact1),
        "c_ls": float(c_ls),
        "tau_sig_away": float(tau_sig_away),
        "max_mass_rel_err": float(math.expm1(max_log_err)),
        "z_max": float(z_max),
    }


def main():
    lines = []
    def log(s=""):
        print(s, flush=True)
        lines.append(s)

    pdg = load_pdg_2026()
    me, sig_e, ed = pdg["e"]
    mmu, sig_mu, _ = pdg["mu"]
    mtau, sig_tau, _ = pdg["tau"]
    md, sig_d, _ = pdg["d"]
    ms, sig_s, _ = pdg["s"]
    mb, sig_b, _ = pdg["b"]
    mu, sig_u, _ = pdg["u"]
    mc, sig_c, _ = pdg["c"]
    mt, sig_t, _ = pdg["t"]

    R1_lep = math.log(mmu / me)
    R2_lep = math.log(mtau / mmu)
    sig_R1_lep = math.hypot(sig_mu / mmu, sig_e / me)
    sig_R2_lep = math.hypot(sig_tau / mtau, sig_mu / mmu)
    ratio_lep = R2_lep / R1_lep
    sig_ratio_lep = ratio_lep * math.hypot(sig_R1_lep / R1_lep, sig_R2_lep / R2_lep)

    R1_dn, R2_dn = math.log(ms / md), math.log(mb / ms)
    R1_up, R2_up = math.log(mc / mu), math.log(mt / mc)

    log(f"=== G1: TheLadderThroughTheHinge (PDG edition {ed}) ===")
    log(f"Charged leptons (MeV): e={me:.8f}, mu={mmu:.7f}, tau={mtau:.5f} +- {sig_tau:.5f}")
    log(f"  ln(mu/e) = {R1_lep:.8f} +- {sig_R1_lep:.2e}")
    log(f"  ln(tau/mu) = {R2_lep:.8f} +- {sig_R2_lep:.2e}")
    log(f"  Gap ratio R2/R1 = {ratio_lep:.8f} +- {sig_ratio_lep:.2e}  ({sig_ratio_lep/ratio_lep*100:.4f}%)")
    log(f"Down quarks: ln(s/d)={R1_dn:.5f}, ln(b/s)={R2_dn:.5f}, ratio={R2_dn/R1_dn:.5f}")
    log(f"Up   quarks: ln(c/u)={R1_up:.5f}, ln(t/c)={R2_up:.5f}, ratio={R2_up/R1_up:.5f}")

    # 1. Named E8 integer triples
    log("\n--- 1. Named E8 integer triples against charged leptons ---")
    named = [
        ("Rungs (1, 3, 5)", (1, 3, 5)),
        ("Return times (8, 9, 10)", (8, 9, 10)),
        ("Frames/day subset (2, 3, 5)", (2, 3, 5)),
        ("Frames/day subset (3, 5, 10)", (3, 5, 10)),
        ("Frames/day subset (5, 15, 30)", (5, 15, 30)),
        ("Frames/day subset (6, 15, 30)", (6, 15, 30)),
        ("Frames/day subset (10, 15, 30)", (10, 15, 30)),
    ]
    named_res = []
    for label, tr in named:
        r = eval_triple(*tr, R1_lep, R2_lep, sig_R1_lep, sig_R2_lep)
        r["label"] = label
        named_res.append(r)
        log(f"  {label:32s}: d2/d1={r['gap_ratio']:.4f}, rel_err={r['rel_err_ratio']*100:+7.2f}%, tau_sig={r['tau_sig_away']:+.1e}, c_R1={r['c_exact_R1']:.6f}")

    # E8 exponents {1, 7, 11, 13, 17, 19, 23, 29}: all 56 triples
    e8_exps = [1, 7, 11, 13, 17, 19, 23, 29]
    exp_triples = [eval_triple(*tr, R1_lep, R2_lep, sig_R1_lep, sig_R2_lep) for tr in itertools.combinations(e8_exps, 3)]
    exp_triples.sort(key=lambda x: abs(x["rel_err_ratio"]))
    log("\n--- 2. Best 5 of C(8,3)=56 triples from E8 exponents {1,7,11,13,17,19,23,29} ---")
    for r in exp_triples[:5]:
        log(f"  {str(r['triple']):14s} gaps={str(r['gaps']):8s} d2/d1={r['gap_ratio']:.5f} rel_err={r['rel_err_ratio']*100:+6.2f}% tau_sig={r['tau_sig_away']:+.1e} c={r['c_exact_R1']:.6f}")

    # Ring lengths & empty-tick / non-empty counts per distinct orbit length from the 23 rings
    ring_lens = [2, 3, 5, 6, 10, 15, 30]
    ring_triples = [eval_triple(*tr, R1_lep, R2_lep, sig_R1_lep, sig_R2_lep) for tr in itertools.combinations(ring_lens, 3)]
    ring_triples.sort(key=lambda x: abs(x["rel_err_ratio"]))
    log("\n--- 3. Best 3 of C(7,3)=35 triples from W-ring lengths {2,3,5,6,10,15,30} ---")
    for r in ring_triples[:3]:
        log(f"  {str(r['triple']):14s} gaps={str(r['gaps']):8s} d2/d1={r['gap_ratio']:.5f} rel_err={r['rel_err_ratio']*100:+6.2f}% c={r['c_exact_R1']:.6f}")

    # 4. Exhaustive search over ALL small-integer triples 0 <= n1 < n2 < n3 <= 30 (day levels)
    all30 = [eval_triple(*tr, R1_lep, R2_lep, sig_R1_lep, sig_R2_lep) for tr in itertools.combinations(range(31), 3)]
    all30.sort(key=lambda x: abs(x["tau_sig_away"]))
    seen_gaps = set()
    top_gaps = []
    for r in all30:
        if r["gaps"] not in seen_gaps:
            seen_gaps.add(r["gaps"])
            top_gaps.append(r)
        if len(top_gaps) >= 8:
            break
    log("\n--- 4. Best gap pairs (d1, d2) from all small integers 0 <= n1 < n2 < n3 <= 30 ---")
    for r in top_gaps:
        log(f"  gaps={str(r['gaps']):8s} ex={str(r['triple']):12s} d2/d1={r['gap_ratio']:.6f} rel_err={r['rel_err_ratio']*100:+7.4f}% tau_sig={r['tau_sig_away']:+8.1f} c_R1={r['c_exact_R1']:.6f}")

    # Check if ANY gap pair with d1 + d2 <= 30 falls within 3 sigma!
    within_3sig_30 = [r for r in all30 if abs(r["tau_sig_away"]) <= 3.0]
    within_5sig_30 = [r for r in all30 if abs(r["tau_sig_away"]) <= 5.0]
    log(f"Total triples in [0..30] (C(31,3)={len(all30)}): within 3 sigma = {len(within_3sig_30)}, within 5 sigma = {len(within_5sig_30)}")

    # 5. Compare fitted c values against named hinge scales
    # Collect hinge scales: ln(rho_n), 2*pi/30, whole-frame 19/40 |2 phi|, and 22 interior ring heights |2 phi|
    hinge_scales = [
        ("ln(rho_E10)", math.log(coxeter_perron(10))),
        ("ln(rho_E11)", math.log(coxeter_perron(11))),
        ("ln(rho_E12)", math.log(coxeter_perron(12))),
        ("ln(rho_E13)", math.log(coxeter_perron(13))),
        ("ln(plastic)", math.log((1 + (1 + 23/27*0)**0) if False else float([x.real for x in np.roots([1,0,-1,-1]) if abs(x.imag)<1e-12 and x.real>0][0]))),
        ("2*pi/30 (tick step)", 2.0 * math.pi / 30.0),
        ("|2 phi| whole plain (21/40, 19/40)", abs(math.log(21 / 19))),
    ]
    # Add distinct |2 phi| from the 22 interior rings (omega_plain & omega_ms)
    seen_phi_val = set()
    for idx, (s_list, L) in enumerate(SEEDS23):
        if idx == 0:
            continue
        cur = np.array(s_list, dtype=np.int64)
        gs = []
        for _ in range(L):
            gval = int((W @ cur) @ (E8 @ THETA))
            gs.append(gval)
            cur = W @ cur
        non_empty = sum(1 for x in gs if x != 0)
        ms_num = sum(x * x for x in gs)
        for tag, num, den in [("plain", non_empty, L), ("ms", ms_num, L)]:
            # Note ms can exceed L? Only on theta rings of L=30, sum g^2 = 38 > 30! For 20 rings num < den -> inside Hinge
            if 0 < num < den:
                val = abs(math.log((den - num) / num))
                key = round(val, 6)
                if key not in seen_phi_val:
                    seen_phi_val.add(key)
                    hinge_scales.append((f"|2 phi| ring L={L} ({tag} {num}/{den})", val))

    c_best17 = R1_lep / 17.0
    c_best19 = R1_lep / 19.0
    c_e8 = exp_triples[0]["c_exact_R1"]
    log(f"\n--- 5. Named hinge scales vs candidate c values (c_17={c_best17:.6f}, c_19={c_best19:.6f}, c_E8_1_19_29={c_e8:.6f}) ---")
    for name, val in hinge_scales:
        rel17 = (val - c_best17) / c_best17 * 100 if val > 0 else 999.0
        rel19 = (val - c_best19) / c_best19 * 100 if val > 0 else 999.0
        log(f"  {name:42s}: {val:.6f}  (vs c_17: {rel17:+6.2f}%, vs c_19: {rel19:+6.2f}%)")

    # 6. Quark transfer with best lepton triples (0, 17, 26) and (1, 19, 29) + own quark fits
    log("\n--- 6. Quark transfer & independent quark fits in [0..30] ---")
    for qname, r1, r2, sig_r2 in [
        ("Down (d, s, b)", R1_dn, R2_dn, math.hypot(sig_b / mb, sig_s / ms)),
        ("Up   (u, c, t)", R1_up, R2_up, math.hypot(sig_t / mt, sig_c / mc)),
    ]:
        t17 = eval_triple(0, 17, 26, r1, r2, 0.02, sig_r2)
        te8 = eval_triple(1, 19, 29, r1, r2, 0.02, sig_r2)
        qall = sorted(
            [eval_triple(*tr, r1, r2, 0.02, sig_r2) for tr in itertools.combinations(range(31), 3)],
            key=lambda x: abs(x["rel_err_ratio"]),
        )
        log(f"  {qname}:")
        log(f"    Lepton gaps (17, 9):    rel_err_ratio={t17['rel_err_ratio']*100:+6.1f}%, c_R1={t17['c_exact_R1']:.5f}")
        log(f"    E8 exp (1, 19, 29):     rel_err_ratio={te8['rel_err_ratio']*100:+6.1f}%, c_R1={te8['c_exact_R1']:.5f}")
        log(f"    Own best [0..30]:       {qall[0]['triple']} gaps={qall[0]['gaps']} d2/d1={qall[0]['gap_ratio']:.5f} (rel_err={qall[0]['rel_err_ratio']*100:+.4f}%, c={qall[0]['c_exact_R1']:.5f})")

    # 7. 100,000-trial random Monte Carlo null over small integer triples 0 <= n1 < n2 < n3 <= 30
    rng = np.random.default_rng(20261206)
    n_trials = 100_000
    # Draw 3 distinct integers from 0..30 without replacement
    # Vectorized: random noise argsort per row is too heavy for 100k x 31? 3.1M floats = 24 MB, super fast (<0.15s)!
    scores = rng.random((n_trials, 31))
    triples = np.sort(np.argpartition(scores, 3, axis=1)[:, :3], axis=1)
    d1 = (triples[:, 1] - triples[:, 0]).astype(np.float64)
    d2 = (triples[:, 2] - triples[:, 1]).astype(np.float64)
    rat = d2 / d1
    rel_err = np.abs(rat - ratio_lep) / ratio_lep
    tau_z = np.abs(rat * R1_lep - R2_lep) / sig_R2_lep

    p_1sig = float(np.mean(tau_z <= 1.0))
    p_3sig = float(np.mean(tau_z <= 3.0))
    p_5sig = float(np.mean(tau_z <= 5.0))
    p_01pct = float(np.mean(rel_err <= 0.001))
    p_1pct = float(np.mean(rel_err <= 0.01))
    p_5pct = float(np.mean(rel_err <= 0.05))
    log(f"\n--- 7. 100,000-trial random null (0 <= n1 < n2 < n3 <= 30) against charged-lepton ratio {ratio_lep:.6f} ---")
    log(f"  Within 1 sigma (|z|<=1):     {p_1sig:.6e}")
    log(f"  Within 3 sigma (|z|<=3):     {p_3sig:.6e}")
    log(f"  Within 5 sigma (|z|<=5):     {p_5sig:.6e}  (hits = {int(np.sum(tau_z <= 5.0))})")
    log(f"  Within 0.1%:                 {p_01pct:.6e}")
    log(f"  Within 1.0% (CRY-1253 lvl):  {p_1pct:.5f}")
    log(f"  Within 5.0% (E8 exp lvl):    {p_5pct:.5f}")

    OUT_DIR.joinpath("out.txt").write_text("\n".join(lines) + "\n")
    res_obj = {
        "pdg_edition": ed,
        "lepton_log_ratios": {"R1": R1_lep, "R2": R2_lep, "ratio": ratio_lep, "sig_ratio": sig_ratio_lep},
        "named_triples": named_res,
        "best_e8_exp": exp_triples[:5],
        "best_ring_len": ring_triples[:3],
        "best_all30_gaps": top_gaps,
        "within_3sig_30": len(within_3sig_30),
        "within_5sig_30": len(within_5sig_30),
        "hinge_scales": [{"name": n, "val": v} for n, v in hinge_scales],
        "null_100k": {
            "p_1sig": p_1sig, "p_3sig": p_3sig, "p_5sig": p_5sig,
            "p_01pct": p_01pct, "p_1pct": p_1pct, "p_5pct": p_5pct,
        },
    }
    OUT_DIR.joinpath("results.json").write_text(json.dumps(res_obj, indent=2) + "\n")


if __name__ == "__main__":
    main()
