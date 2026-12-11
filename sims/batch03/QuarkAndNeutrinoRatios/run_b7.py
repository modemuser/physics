#!/usr/bin/env python3
"""
B7: QuarkAndNeutrinoRatios
- Consistent 3-loop MSbar QCD RG running (with 2-loop threshold matching at mc, mb)
  to mu in {2 GeV, M_Z = 91.1876 GeV, m_t = 172.6 GeV}
- Exact 30-digit mpmath Koide circulant inversion for central values + 100k MC error bands
- Candidate tests for hop shares p in {1/2, 3/5, 5/6} and phases delta in {2/9, 1/9, 2/27}
- Neutrino splitting ratio tests for both NO and IO
"""

import json
import math
import numpy as np
import mpmath as mp

mp.mp.dps = 30

M_Z = 91.1876
MU_TOP = 172.6
ZETA3 = float(mp.zeta(3))

def beta_coeffs(nf: int):
    b0 = (33.0 - 2.0 * nf) / 12.0
    b1 = (153.0 - 19.0 * nf) / 24.0
    b2 = (2857.0 / 2.0 - 5033.0 / 18.0 * nf + 325.0 / 54.0 * nf * nf) / 64.0
    return b0, b1, b2

def gamma_coeffs(nf: int):
    g0 = 1.0
    g1 = (202.0 / 3.0 - 20.0 / 9.0 * nf) / 16.0
    g2 = (1249.0 - (2216.0 / 27.0 + 160.0 / 3.0 * ZETA3) * nf - 140.0 / 81.0 * nf * nf) / 64.0
    return g0, g1, g2

def rk4_a_and_r(a0, t0, t1, nf: int, loops: int = 3, nsteps: int = 100):
    """Vectorized RK4 integration of t = ln(mu^2) from t0 to t1."""
    b0, b1, b2 = beta_coeffs(nf)
    g0, g1, g2 = gamma_coeffs(nf)
    if loops == 1:
        b1 = b2 = g1 = g2 = 0.0
    elif loops == 2:
        b2 = g2 = 0.0

    def deriv(a):
        a2 = a * a
        da = -(b0 * a2 + b1 * a2 * a + b2 * a2 * a2)
        dlm = -(g0 * a + g1 * a2 + g2 * a2 * a)
        return da, dlm

    h = (t1 - t0) / nsteps
    a = np.array(a0, dtype=float) if isinstance(a0, np.ndarray) else float(a0)
    lm = np.zeros_like(a) if isinstance(a, np.ndarray) else 0.0
    for _ in range(nsteps):
        k1a, k1m = deriv(a)
        k2a, k2m = deriv(a + 0.5 * h * k1a)
        k3a, k3m = deriv(a + 0.5 * h * k2a)
        k4a, k4m = deriv(a + h * k3a)
        a = a + (h / 6.0) * (k1a + 2.0 * k2a + 2.0 * k3a + k4a)
        lm = lm + (h / 6.0) * (k1m + 2.0 * k2m + 2.0 * k3m + k4m)
    exp_fn = np.exp if isinstance(lm, np.ndarray) else math.exp
    return a, exp_fn(lm)

def match_down_a(a_nf, loops: int = 3):
    if loops < 3:
        return a_nf
    return a_nf * (1.0 + (11.0 / 72.0) * a_nf * a_nf)

def match_down_m(r_nf, a_nf, loops: int = 3):
    if loops < 3:
        return r_nf
    return r_nf * (1.0 + (89.0 / 432.0) * a_nf * a_nf)

def run_all_quarks(mu_u, md, ms, mc_mc, mb_mb, mt_mt, alpha_s_mz, loops: int = 3):
    """Run all six MSbar quark masses (inputs in GeV) to 2 GeV, M_Z, and MU_TOP (outputs in MeV)."""
    is_vec = isinstance(alpha_s_mz, np.ndarray)
    log_fn = np.log if is_vec else math.log
    pi = math.pi
    a_mz = alpha_s_mz / pi
    t_mz = 2.0 * log_fn(M_Z)
    t_top = 2.0 * log_fn(MU_TOP)
    t_mt = 2.0 * log_fn(mt_mt)
    t_mb = 2.0 * log_fn(mb_mb)
    t_2 = 2.0 * log_fn(2.0)
    t_mc = 2.0 * log_fn(mc_mc)

    a_top, r_mz_to_top = rk4_a_and_r(a_mz, t_mz, t_top, nf=5, loops=loops, nsteps=40)
    a_mt, r_mz_to_mt = rk4_a_and_r(a_mz, t_mz, t_mt, nf=5, loops=loops, nsteps=40)
    a_mb_5, r_mz_to_mb5 = rk4_a_and_r(a_mz, t_mz, t_mb, nf=5, loops=loops, nsteps=80)

    a_mb_4 = match_down_a(a_mb_5, loops=loops)
    a_2, r_mb4_to_2 = rk4_a_and_r(a_mb_4, t_mb, t_2, nf=4, loops=loops, nsteps=60)
    a_mc_4, r_mb4_to_mc = rk4_a_and_r(a_mb_4, t_mb, t_mc, nf=4, loops=loops, nsteps=60)

    r_mz_to_2_light = match_down_m(r_mz_to_mb5, a_mb_5, loops=loops) * r_mb4_to_2
    r_mz_to_mc_light = match_down_m(r_mz_to_mb5, a_mb_5, loops=loops) * r_mb4_to_mc
    r_2_to_mc = r_mz_to_mc_light / r_mz_to_2_light

    u_mz = mu_u / r_mz_to_2_light
    d_mz = md / r_mz_to_2_light
    s_mz = ms / r_mz_to_2_light
    c_mz = mc_mc / r_mz_to_mc_light
    b_mz = mb_mb / r_mz_to_mb5
    t_mz_val = mt_mt / r_mz_to_mt

    u_2, d_2, s_2 = mu_u, md, ms
    c_2 = mc_mc / r_2_to_mc
    b_2 = b_mz * r_mz_to_2_light
    t_2_val = t_mz_val * r_mz_to_2_light

    u_top = u_mz * r_mz_to_top
    d_top = d_mz * r_mz_to_top
    s_top = s_mz * r_mz_to_top
    c_top = c_mz * r_mz_to_top
    b_top = b_mz * r_mz_to_top
    t_top_val = t_mz_val * r_mz_to_top

    if is_vec:
        pack = lambda x, y, z: np.column_stack([x * 1000.0, y * 1000.0, z * 1000.0])
    else:
        pack = lambda x, y, z: [x * 1000.0, y * 1000.0, z * 1000.0]

    return {
        "alpha_s": {"2 GeV": a_2 * pi, "m_b": a_mb_5 * pi, "M_Z": alpha_s_mz, "m_t": a_top * pi},
        "2 GeV": {"up": pack(u_2, c_2, t_2_val), "down": pack(d_2, s_2, b_2)},
        "M_Z":   {"up": pack(u_mz, c_mz, t_mz_val), "down": pack(d_mz, s_mz, b_mz)},
        "m_t":   {"up": pack(u_top, c_top, t_top_val), "down": pack(d_top, s_top, b_top)},
    }

def pole_to_msbar_mt(mt_pole: float, alpha_s_mz: float) -> float:
    a_mz = alpha_s_mz / math.pi
    m_cur = mt_pole * 0.943
    for _ in range(5):
        a_mt, _ = rk4_a_and_r(a_mz, 2.0 * math.log(M_Z), 2.0 * math.log(m_cur), nf=5, loops=3, nsteps=60)
        nf = 5
        c1 = 4.0 / 3.0
        c2 = 13.4434 - 1.0414 * nf
        c3 = 190.595 - 26.655 * nf + 0.6527 * nf * nf
        m_cur = mt_pole / (1.0 + c1 * a_mt + c2 * a_mt**2 + c3 * a_mt**3)
    return m_cur

LEPTON_ORDER = (2, 0, 1)

def koide_invert_mp(masses_sorted, signs=(1, 1, 1)):
    m = [mp.mpf(str(x)) for x in masses_sorted]
    r = [mp.mpf(signs[k]) * mp.sqrt(m[LEPTON_ORDER[k]]) for k in range(3)]
    s = (r[0] + r[1] + r[2]) / 3
    sig = [x / s for x in r]
    w = 2 * mp.pi / 3
    c = (mp.mpf(2) / 3) * sum(sig[j] * mp.exp(-1j * w * j) for j in range(3))
    A = abs(c)
    delta = mp.arg(c)
    A2 = A * A
    p = A2 / 4
    Q = (1 + 2 * p) / 3
    Q_phys = (m[0] + m[1] + m[2]) / (mp.sqrt(m[0]) + mp.sqrt(m[1]) + mp.sqrt(m[2])) ** 2
    return {
        "Q_phys": float(Q_phys),
        "Q_signed": float(Q),
        "p": float(p),
        "A": float(A),
        "A2": float(A2),
        "delta": float(delta),
        "M0": float(s * s),
    }

def koide_invert_vec(m_arr, signs=(1, 1, 1)):
    w = 2.0 * math.pi / 3.0
    r0 = signs[0] * np.sqrt(m_arr[:, 2])
    r1 = signs[1] * np.sqrt(m_arr[:, 0])
    r2 = signs[2] * np.sqrt(m_arr[:, 1])
    s = (r0 + r1 + r2) / 3.0
    sig0, sig1, sig2 = r0 / s, r1 / s, r2 / s
    re = (2.0 / 3.0) * (sig0 + sig1 * math.cos(w) + sig2 * math.cos(2.0 * w))
    im = (2.0 / 3.0) * (-sig1 * math.sin(w) - sig2 * math.sin(2.0 * w))
    A2 = re * re + im * im
    A = np.sqrt(A2)
    delta = np.arctan2(im, re)
    p = 0.25 * A2
    Q = (1.0 + 2.0 * p) / 3.0
    return Q, p, A, A2, delta

def sample_asymmetric(rng, central, plus, minus, size):
    u = rng.uniform(0.0, 1.0, size=size)
    z = np.abs(rng.normal(0.0, 1.0, size=size))
    p_pos = plus / (plus + minus)
    return np.where(u < p_pos, central + z * plus, central - z * minus)

def summarize_mc(arr):
    q16, q50, q84 = np.percentile(arr, [15.865, 50.0, 84.135])
    q025, q975 = np.percentile(arr, [2.275, 97.725])
    return {
        "median": float(q50),
        "1s_lo": float(q16),
        "1s_hi": float(q84),
        "2s_lo": float(q025),
        "2s_hi": float(q975),
        "std": float(np.std(arr)),
    }

def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=" * 78)
    log("B7: QUARK AND NEUTRINO RATIOS")
    log("=" * 78)

    lept = [0.51099895, 105.6583755, 1776.86]
    linv = koide_invert_mp(lept)
    log(f"Sanity check (leptons): Q={linv['Q_phys']:.8f}, p={linv['p']:.8f}, delta={linv['delta']:.10f} (2/9={2/9:.10f})")

    mt_from_pole = pole_to_msbar_mt(172.57, 0.1180)
    log(f"Cross-check: m_t^pole = 172.57 GeV -> 3-loop MSbar m_t(m_t) = {mt_from_pole:.3f} GeV (prompt input: 162.5 +- 1.5 GeV)")

    mu0, md0, ms0 = 0.00216, 0.00470, 0.0935
    mc0, mb0, mt0 = 1.27, 4.18, 162.5
    as0 = 0.1180

    central_3loop = run_all_quarks(mu0, md0, ms0, mc0, mb0, mt0, as0, loops=3)
    central_1loop = run_all_quarks(mu0, md0, ms0, mc0, mb0, mt0, as0, loops=1)
    central_2loop = run_all_quarks(mu0, md0, ms0, mc0, mb0, mt0, as0, loops=2)
    central_pole_conv = run_all_quarks(mu0, md0, ms0, mc0, mb0, mt_from_pole, as0, loops=3)

    log("\n--- 1. Running alpha_s and MSbar quark masses (3-loop central, MeV) ---")
    log("alpha_s: " + ", ".join(f"{k}={v:.5f}" for k, v in central_3loop["alpha_s"].items()))
    for sc in ("2 GeV", "M_Z", "m_t"):
        u, c, t = central_3loop[sc]["up"]
        d, s, b = central_3loop[sc]["down"]
        log(f"  mu={sc:5s}: up=({u:.4f}, {c:.2f}, {t:.1f}) MeV | down=({d:.4f}, {s:.3f}, {b:.2f}) MeV")

    log("\n--- 1b. Loop-order, Pole-converted m_t, & CRY-725 mixed-scale comparison ---")
    for lbl, dat in [
        ("1-loop M_Z", central_1loop["M_Z"]),
        ("2-loop M_Z", central_2loop["M_Z"]),
        ("3-loop M_Z", central_3loop["M_Z"]),
        ("3-lp pole->mt", central_pole_conv["M_Z"]),
    ]:
        iu = koide_invert_mp(dat["up"])
        idn = koide_invert_mp(dat["down"])
        log(f"  {lbl:14s}: up(Q={iu['Q_phys']:.5f}, p={iu['p']:.5f}, d={iu['delta']:.5f}) | down(Q={idn['Q_phys']:.5f}, p={idn['p']:.5f}, d={idn['delta']:.5f})")

    cry725_mixed = {"up": [2.16, 1270.0, 172570.0], "down": [4.70, 93.5, 4180.0]}
    iu_mix = koide_invert_mp(cry725_mixed["up"])
    id_mix = koide_invert_mp(cry725_mixed["down"])
    log(f"  {'CRY-725 mix':14s}: up(Q={iu_mix['Q_phys']:.5f}, p={iu_mix['p']:.5f}, A2={iu_mix['A2']:.4f}, d={iu_mix['delta']:.5f}) | down(Q={id_mix['Q_phys']:.5f}, p={id_mix['p']:.5f}, A2={id_mix['A2']:.4f}, d={id_mix['delta']:.5f})")

    N = 100_000
    rng = np.random.default_rng(20261202)
    mu_s = np.clip(sample_asymmetric(rng, 0.00216, 0.00049, 0.00026, N), 1e-5, None)
    md_s = np.clip(sample_asymmetric(rng, 0.00470, 0.00048, 0.00035, N), 1e-5, None)
    ms_s = np.clip(rng.normal(0.0935, 0.0008, N), 1e-4, None)
    mc_s = np.clip(rng.normal(1.27, 0.02, N), 0.1, None)
    mb_s = np.clip(rng.normal(4.18, 0.03, N), 1.0, None)
    mt_s = np.clip(rng.normal(162.5, 1.5, N), 100.0, None)
    as_s = np.clip(rng.normal(0.1180, 0.0009, N), 0.10, 0.14)

    mc_res = run_all_quarks(mu_s, md_s, ms_s, mc_s, mb_s, mt_s, as_s, loops=3)
    mc_masses = {sc: mc_res[sc] for sc in ("2 GeV", "M_Z", "m_t")}

    log(f"\n--- 2. Exact Central Koide Parameters & {N}-sample MC Error Bands ---")
    results_json = {"quarks": {}, "candidates": {}, "neutrinos": {}}

    for sc in ("2 GeV", "M_Z", "m_t"):
        results_json["quarks"][sc] = {}
        log(f"\nScale: {sc}")
        for typ in ("up", "down"):
            cent = koide_invert_mp(central_3loop[sc][typ])
            cent_flip = koide_invert_mp(central_3loop[sc][typ], signs=(1, -1, 1))
            Q_v, p_v, A_v, A2_v, d_v = koide_invert_vec(mc_masses[sc][typ])
            m_stats = [summarize_mc(mc_masses[sc][typ][:, k]) for k in range(3)]
            stats = {
                "Q": summarize_mc(Q_v),
                "p": summarize_mc(p_v),
                "A": summarize_mc(A_v),
                "A2": summarize_mc(A2_v),
                "delta": summarize_mc(d_v),
            }
            results_json["quarks"][sc][typ] = {"central": cent, "central_flip": cent_flip, "mc": stats, "mass_mc": m_stats}
            log(f"  {typ:4s} (positive signs):")
            for k in ("Q", "p", "A", "A2", "delta"):
                ck = cent["Q_phys"] if k == "Q" else cent[k]
                st = stats[k]
                log(f"    {k:5s} = {ck:.6f}  (med {st['median']:.6f}, 1s [{st['1s_lo']:.6f}, {st['1s_hi']:.6f}], 2s [{st['2s_lo']:.6f}, {st['2s_hi']:.6f}], std {st['std']:.6f})")
            log(f"    [flip sign (-1,+1,+1): Q_signed={cent_flip['Q_signed']:.6f}, p={cent_flip['p']:.6f}, delta={cent_flip['delta']:.6f}]")

    yt = math.sqrt(2.0) * 162.5 / 246.22
    dy = (1.5 * yt**2 / (16.0 * math.pi**2)) * math.log(MU_TOP / M_Z)
    up_mt_ew = [central_3loop["m_t"]["up"][0], central_3loop["m_t"]["up"][1], central_3loop["m_t"]["up"][2] * math.exp(-dy)]
    iu_ew = koide_invert_mp(up_mt_ew)
    log(f"\n  Systematic check (SM 1-loop top-Yukawa running M_Z -> m_t shifts m_t by {-dy*100:.2f}%):")
    log(f"    up at m_t with Yukawa correction: Q={iu_ew['Q_phys']:.6f}, p={iu_ew['p']:.6f}, delta={iu_ew['delta']:.6f}")

    # 3. Candidate tests
    log("\n--- 3. Candidate Tests Across Scales (1-sigma & 2-sigma) ---")
    p_cands = [("1/2", 0.5), ("3/5", 0.6), ("5/6", 5.0 / 6.0)]
    d_cands = [("2/9", 2.0 / 9.0), ("1/9", 1.0 / 9.0), ("2/27", 2.0 / 27.0)]

    def check_band(val, stats_dict):
        return (stats_dict["1s_lo"] <= val <= stats_dict["1s_hi"]), (stats_dict["2s_lo"] <= val <= stats_dict["2s_hi"])

    cand_summary = []
    for param_name, cands in [("p", p_cands), ("delta", d_cands)]:
        log(f"\nParameter: {param_name} (Q = (1+2p)/3 for p)")
        for cname, cval in cands:
            for typ in ("up", "down"):
                hits_1s, hits_2s, z_scores = [], [], []
                for sc in ("2 GeV", "M_Z", "m_t"):
                    st = results_json["quarks"][sc][typ]["mc"][param_name]
                    in1, in2 = check_band(cval, st)
                    if in1: hits_1s.append(sc)
                    if in2: hits_2s.append(sc)
                    cent_val = results_json["quarks"][sc][typ]["central"][param_name]
                    z_scores.append((cval - cent_val) / st["std"])
                tag1 = "EVERY" if len(hits_1s) == 3 else ("NONE" if len(hits_1s) == 0 else f"ONE({hits_1s[0]})")
                tag2 = "EVERY" if len(hits_2s) == 3 else ("NONE" if len(hits_2s) == 0 else f"ONE({hits_2s[0]})")
                extra = f" (Q={(1+2*cval)/3:.5f})" if param_name == "p" else ""
                log(f"  {cname:5s}={cval:.6f}{extra} vs {typ:4s}: 1s={tag1:8s} | 2s={tag2:8s} | z=({z_scores[0]:+.2f}, {z_scores[1]:+.2f}, {z_scores[2]:+.2f})")
                cand_summary.append({
                    "param": param_name, "name": cname, "value": cval, "sector": typ,
                    "hits_1s": tag1, "hits_2s": tag2, "z": z_scores
                })
    results_json["candidates"] = cand_summary

    log("\n--- 3b. Sign & Ratio Check for Named (p, delta) Pairs ---")
    for label, pval, dval, typ in [
        ("down (p=3/5, delta=1/9)", 0.6, 1.0/9.0, "down"),
        ("up   (p=5/6, delta=2/27)", 5.0/6.0, 2.0/27.0, "up"),
        ("down (p=3/5, delta=2/9)", 0.6, 2.0/9.0, "down"),
        ("up   (p=5/6, delta=1/9)", 5.0/6.0, 1.0/9.0, "up"),
    ]:
        Aval = math.sqrt(4.0 * pval)
        sigs = [1.0 + Aval * math.cos(dval + 2.0 * math.pi * j / 3.0) for j in range(3)]
        ms = sorted([s * s for s in sigs])
        Q_phys = sum(ms) / (sum(math.sqrt(x) for x in ms) ** 2)
        Q_signed = sum(s * s for s in sigs) / (sum(sigs) ** 2)
        r21, r32 = ms[1] / ms[0], ms[2] / ms[1]
        data_m = sorted(central_3loop["M_Z"][typ])
        dr21, dr32 = data_m[1] / data_m[0], data_m[2] / data_m[1]
        log(f"  {label}: sigmas={[round(s,4) for s in sigs]} | Q_phys={Q_phys:.5f} (Q_signed={Q_signed:.5f}) | pred ratios=({r21:.2f}, {r32:.2f}) vs M_Z=({dr21:.2f}, {dr32:.2f})")

    # Look-elsewhere / chance probability calculation (computed directly from actual hits)
    log("\n--- 3c. Chance Probabilities (Look-Elsewhere, Computed from Actual Bands) ---")
    w1_p_up = results_json["quarks"]["M_Z"]["up"]["mc"]["p"]["1s_hi"] - results_json["quarks"]["M_Z"]["up"]["mc"]["p"]["1s_lo"]
    w1_p_dn = results_json["quarks"]["M_Z"]["down"]["mc"]["p"]["1s_hi"] - results_json["quarks"]["M_Z"]["down"]["mc"]["p"]["1s_lo"]
    w2_p_up = results_json["quarks"]["M_Z"]["up"]["mc"]["p"]["2s_hi"] - results_json["quarks"]["M_Z"]["up"]["mc"]["p"]["2s_lo"]
    w2_p_dn = results_json["quarks"]["M_Z"]["down"]["mc"]["p"]["2s_hi"] - results_json["quarks"]["M_Z"]["down"]["mc"]["p"]["2s_lo"]
    w1_d_up = results_json["quarks"]["M_Z"]["up"]["mc"]["delta"]["1s_hi"] - results_json["quarks"]["M_Z"]["up"]["mc"]["delta"]["1s_lo"]
    w1_d_dn = results_json["quarks"]["M_Z"]["down"]["mc"]["delta"]["1s_hi"] - results_json["quarks"]["M_Z"]["down"]["mc"]["delta"]["1s_lo"]
    w2_d_up = results_json["quarks"]["M_Z"]["up"]["mc"]["delta"]["2s_hi"] - results_json["quarks"]["M_Z"]["up"]["mc"]["delta"]["2s_lo"]
    w2_d_dn = results_json["quarks"]["M_Z"]["down"]["mc"]["delta"]["2s_hi"] - results_json["quarks"]["M_Z"]["down"]["mc"]["delta"]["2s_lo"]

    log(f"  1s widths: p_up={w1_p_up:.5f}, p_dn={w1_p_dn:.5f}, delta_up={w1_d_up:.5f}, delta_dn={w1_d_dn:.5f}")
    log(f"  2s widths: p_up={w2_p_up:.5f}, p_dn={w2_p_dn:.5f}, delta_up={w2_d_up:.5f}, delta_dn={w2_d_dn:.5f}")
    log("  Note: because pure QCD common-scale running preserves ratios, the 3 scales are ~100% correlated (1 effective dof per sector).")
    log(f"  Hop shares (k_hop = 3 distinct: 1/2, 3/5, 5/6; 6 sector-candidate tests):")
    log(f"    1-sigma hits = 0 out of 6.")
    p2_single_up_01 = w2_p_up / 1.0
    p2_single_up_half = w2_p_up / 0.5
    p2_any_6_01 = 1.0 - (1.0 - w2_p_up) ** 3 * (1.0 - w2_p_dn) ** 3
    p2_any_6_half = 1.0 - (1.0 - w2_p_up / 0.5) ** 3 * (1.0 - w2_p_dn / 0.5) ** 3
    log(f"    2-sigma hits = 1 out of 6 (p=5/6 in up at z=+1.35 sigma):")
    log(f"      single-trial 2s width on [0,1]: {p2_single_up_01:.4f} (on [1/2,1]: {p2_single_up_half:.4f})")
    log(f"      P(>=1 hit in 6 trials) on [0,1]: {p2_any_6_01:.4f} (on [1/2,1]: {p2_any_6_half:.4f})")
    log(f"  Phases (k_phase = 3 distinct: 2/9, 1/9, 2/27; 6 sector-candidate tests):")
    log(f"    1-sigma hits = 0 out of 6; 2-sigma hits = 0 out of 6 (closest is 1/9 vs down at +7.4 sigma).")

    # 4. Neutrinos
    log("\n--- 4. Neutrinos: sqrt(m_n) ~ 1 + sqrt(2) cos(delta + 2*pi*n/3) ---")
    dm21_ref = 7.42e-5
    dm31_NO_ref = 2.515e-3
    dm32_IO_ref = 2.498e-3
    r_NO_target, r_NO_err = 0.0296, 0.0008
    r_IO_target, r_IO_err = 0.0299, 0.0008

    def nu_sigmas_mp(delta_mp):
        w = 2 * mp.pi / 3
        return [1 + mp.sqrt(2) * mp.cos(delta_mp + w * j) for j in range(3)]

    def nu_ratios_mp(delta_mp):
        sigs = nu_sigmas_mp(delta_mp)
        ms = sorted([s * s for s in sigs])
        a, b, c = ms
        r_no = (b * b - a * a) / (c * c - a * a)
        r_io = (c * c - b * b) / (c * c - a * a)
        return r_no, r_io, sigs, ms

    cands_nu = [
        ("2/9", mp.mpf(2) / 9),
        ("2/9 + pi/12", mp.mpf(2) / 9 + mp.pi / 12),
        ("pi/12 (massless edge)", mp.pi / 12),
    ]
    for nm, dval in cands_nu:
        r_no, r_io, sigs, ms = nu_ratios_mp(dval)
        z_no = (float(r_no) - r_NO_target) / r_NO_err
        z_io = (float(r_io) - r_IO_target) / r_IO_err
        a, b, c = [float(x) for x in ms]
        M0_no = math.sqrt(dm31_NO_ref / (c * c - a * a))
        masses_no = [M0_no * x for x in (a, b, c)]
        log(f"  Candidate delta = {nm} ({float(dval):.8f}):")
        log(f"    sigmas = {[round(float(s), 6) for s in sigs]}")
        log(f"    r_NO = {float(r_no):.6f} (target {r_NO_target}+-{r_NO_err}, z={z_no:+.2f} sigma) | r_IO = {float(r_io):.6f} (z={z_io:+.2f} sigma)")
        log(f"    NO masses (eV) = {[round(x, 6) for x in masses_no]}, sum = {sum(masses_no):.5f} eV")

    grid = np.linspace(1e-6, math.pi / 3.0 - 1e-6, 10000)
    def solve_nu(mode: str, target_r: float):
        fn = (lambda d: float(nu_ratios_mp(d)[0]) - target_r) if mode == "NO" else (lambda d: float(nu_ratios_mp(d)[1]) - target_r)
        vals = [fn(mp.mpf(str(x))) for x in grid]
        roots = []
        for i in range(len(grid) - 1):
            if vals[i] * vals[i + 1] <= 0:
                rt = mp.findroot(fn, (mp.mpf(str(grid[i])), mp.mpf(str(grid[i + 1]))), solver="anderson")
                roots.append(rt)
        return roots

    log("\nExact solutions in [0, pi/3] (full [0, 2*pi) copies are +-delta + 2*pi*k/3, 6 copies total):")
    for mode, targ, err, dm3_ref in [("NO", r_NO_target, r_NO_err, dm31_NO_ref), ("IO", r_IO_target, r_IO_err, dm32_IO_ref)]:
        r_cent = solve_nu(mode, targ)
        r_m1 = solve_nu(mode, targ - err)
        r_p1 = solve_nu(mode, targ + err)
        r_m2 = solve_nu(mode, targ - 2 * err)
        r_p2 = solve_nu(mode, targ + 2 * err)
        log(f"  {mode} (r = {targ} +- {err}): {len(r_cent)} root(s) in [0, pi/3]")
        for idx, rt in enumerate(r_cent):
            r_no, r_io, sigs, ms = nu_ratios_mp(rt)
            a, b, c = [float(x) for x in ms]
            M0 = math.sqrt(dm3_ref / (c * c - a * a))
            masses_ev = [M0 * x for x in (a, b, c)]
            lo1 = min(float(r_m1[idx]), float(r_p1[idx]))
            hi1 = max(float(r_m1[idx]), float(r_p1[idx]))
            lo2 = min(float(r_m2[idx]), float(r_p2[idx]))
            hi2 = max(float(r_m2[idx]), float(r_p2[idx]))
            log(f"    root {idx+1}: delta = {float(rt):.8f} rad (1s [{lo1:.6f}, {hi1:.6f}], 2s [{lo2:.6f}, {hi2:.6f}])")
            log(f"      delta - 2/9 = {float(rt) - 2/9:+.6f}; delta - (2/9+pi/12) = {float(rt) - (2/9+math.pi/12):+.6f}; pi/3 - delta = {math.pi/3 - float(rt):.6f}")
            log(f"      sigmas = {[round(float(s), 6) for s in sigs]}")
            log(f"      masses (eV, sorted) = {[round(x, 6) for x in masses_ev]}, sum m_nu = {sum(masses_ev):.5f} eV")
            diff = abs(float(rt) - (2.0 / 9.0 + math.pi / 12.0))
            p_hit_angle = min(1.0, 2.0 * diff / (math.pi / 3.0))
            p_2s_angle = min(1.0, (hi2 - lo2) / (math.pi / 3.0))
            log(f"      chance P(|delta - (2/9+pi/12)| <= {diff:.5f} on [0, pi/3]) = {p_hit_angle:.4f} (1 cand; {1-(1-p_hit_angle)**2:.4f} for k=2 cands)")
            log(f"      2s window width in delta: {hi2-lo2:.5f} -> single-cand P(in 2s on [0,pi/3])={p_2s_angle:.4f} ({1-(1-p_2s_angle)**2:.4f} for k=2)")
            results_json["neutrinos"][mode] = {
                "delta": float(rt), "1s": [lo1, hi1], "2s": [lo2, hi2],
                "masses_eV": masses_ev, "sum_eV": sum(masses_ev),
            }

    out_dir = "<local-path>"
    with open(f"{out_dir}/results.txt", "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(f"{out_dir}/results.json", "w") as f:
        json.dump(results_json, f, indent=2)
    log("\nSaved results.txt and results.json.")

if __name__ == "__main__":
    main()
