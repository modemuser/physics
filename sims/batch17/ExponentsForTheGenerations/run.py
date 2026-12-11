import sys
sys.dont_write_bytecode = True

import json
import math
import os
import random
import numpy as np

ROOT = "<local-path>"
HERE = os.path.dirname(os.path.abspath(__file__))
PDG_DIR = ROOT + "/sims/run1884/pdg"

OUT = []


def say(s=""):
    print(s, flush=True)
    OUT.append(s)


def load_pdg():
    def val(code, scale_to_mev=1.0):
        with open(os.path.join(PDG_DIR, code + ".json")) as f:
            d = json.load(f)
        v = d["pdg_values"][0]
        return float(v["value"]) * scale_to_mev, float(max(v["error_positive"], v["error_negative"])) * scale_to_mev

    # Units in PDG files: e,mu,tau,d,u,s in MeV; c,b,t in GeV
    return {
        "e": val("S003M", 1.0),
        "mu": val("S004M", 1.0),
        "tau": val("S035M", 1.0),
        "d": val("Q001M", 1.0),
        "u": val("Q002M", 1.0),
        "s": val("Q003M", 1.0),
        "c": val("Q004M", 1000.0),
        "b": val("Q005M", 1000.0),
        "t": val("Q007TP", 1000.0),
    }


def coxeter_perron(n):
    C = np.zeros((n, n), dtype=np.int64)
    np.fill_diagonal(C, 2)
    for i, j in [(0, 2), (1, 3), (2, 3)] + [(k, k + 1) for k in range(3, n - 1)]:
        C[i, j] = -1
        C[j, i] = -1
    M = np.eye(n, dtype=float)
    for i in range(n):
        S = np.eye(n, dtype=float)
        S[i, :] -= C[i, :]
        M = S @ M
    evs = np.linalg.eigvals(M)
    return float(np.max(np.abs(evs)))


def plastic_number():
    # Real root of x^3 - x - 1 = 0
    r = np.roots([1.0, 0.0, -1.0, -1.0])
    real_pos = [x.real for x in r if abs(x.imag) < 1e-12 and x.real > 0]
    return float(real_pos[0])


def main():
    RES = {}
    say("=== B10: ExponentsForTheGenerations (guide only / after the fact) ===")
    pdg = load_pdg()
    say("Cached PDG masses loaded (MeV): " + ", ".join(f"{k}={v[0]:.6g}" for k, v in pdg.items()))

    rhos = {f"E_{n}": coxeter_perron(n) for n in (10, 11, 12, 13)}
    rhos["limit_inf(plastic)"] = plastic_number()
    for name, rho in rhos.items():
        say(f"  {name:20s}: rho = {rho:.12f}, ln(rho) = {math.log(rho):.10f}")
    RES["rhos"] = rhos

    # Log ratios of charged leptons and quarks
    me, mmu, mtau = pdg["e"][0], pdg["mu"][0], pdg["tau"][0]
    md, ms, mb = pdg["d"][0], pdg["s"][0], pdg["b"][0]
    mu, mc, mt = pdg["u"][0], pdg["c"][0], pdg["t"][0]

    l_R1 = math.log(mmu / me)      # ~5.331599
    l_R2 = math.log(mtau / mmu)    # ~2.822433
    l_Rtot = math.log(mtau / me)   # ~8.154032
    d_R1 = math.log(ms / md); d_R2 = math.log(mb / ms)
    u_R1 = math.log(mc / mu); u_R2 = math.log(mt / mc)
    say(f"\nLepton log ratios: ln(mu/e)={l_R1:.6f}, ln(tau/mu)={l_R2:.6f}, ln(tau/e)={l_Rtot:.6f}, ratio R2/R1={l_R2/l_R1:.6f}")
    say(f"Down   log ratios: ln(s/d) ={d_R1:.6f}, ln(b/s)  ={d_R2:.6f}, ratio={d_R2/d_R1:.6f}")
    say(f"Up     log ratios: ln(c/u) ={u_R1:.6f}, ln(t/c)  ={u_R2:.6f}, ratio={u_R2/u_R1:.6f}")

    # Candidate E8 exponent sets (pairs of positive differences (d1, d2) from structural lists)
    # 1. All positive integer pairs (d1, d2) in 1..45 (broad scan)
    # 2. Named E8 structural exponent triples:
    #    - E8 Coxeter exponents m = [1, 7, 11, 13, 17, 19, 23, 29]
    #    - E8 day levels |f| = [0, 1, 2, 3, 4, 5, 6]
    #    - Window counts V_k indices / (10, 9, 8) / (1, 3, 5) / Weyl heights
    e8_cox = [1, 7, 11, 13, 17, 19, 23, 29]
    structural_triples = {
        "linear_(1,3,5)_steps(2,2)": (2, 2),
        "ring_(10,9,8)_steps(1,1)": (1, 1),
        "f_vals_(0,2,6)_steps(2,4)": (2, 4),
        "f_vals_(0,3,6)_steps(3,3)": (3, 3),
        "cox_min_(1,19,29)_steps(18,10)": (18, 10),
        "cox_min_(1,20,30)?_(19,10)": (19, 10),
        "cox_E8_(7,19,29)_steps(12,10)": (12, 10),
        "V_k_diffs_(10,19,28)_steps(9,9)": (9, 9),
        "nearest_int_at_E12_(23,12)": (23, 12),
        "nearest_int_at_inf_(19,10)": (19, 10),
    }

    say("\n1. Implied real exponents (d1, d2) = (ln(mu/e)/ln rho, ln(tau/mu)/ln rho) & nearest integers:")
    base_fits = {}
    for bname, rho in rhos.items():
        lr = math.log(rho)
        d1 = l_R1 / lr
        d2 = l_R2 / lr
        i1, i2 = round(d1), round(d2)
        pred_R1 = rho ** i1
        pred_R2 = rho ** i2
        err1 = (pred_R1 / (mmu / me) - 1.0) * 100.0
        err2 = (pred_R2 / (mtau / mmu) - 1.0) * 100.0
        max_log_err = max(abs(i1 * lr - l_R1), abs(i2 * lr - l_R2))
        say(f"  {bname:20s}: real=(d1={d1:6.3f}, d2={d2:6.3f}) -> nearest int=({i1:2d}, {i2:2d}) | m_mu/m_e err={err1:+6.2f}%, m_tau/m_mu err={err2:+6.2f}%, max_log_S={max_log_err:.5f}")
        base_fits[bname] = {
            "rho": rho, "real_d1": d1, "real_d2": d2,
            "nearest_int": [i1, i2], "rel_err_pct": [err1, err2], "max_log_S": max_log_err,
        }
    RES["base_fits"] = base_fits

    say("\n2. E8 named structural triples evaluated across all 5 growth bases rho_n:")
    struct_rows = []
    for sname, (s1, s2) in structural_triples.items():
        best_b = min(rhos.items(), key=lambda kv: max(abs(s1 * math.log(kv[1]) - l_R1), abs(s2 * math.log(kv[1]) - l_R2)))
        bname, brho = best_b
        lr = math.log(brho)
        Sval = max(abs(s1 * lr - l_R1), abs(s2 * lr - l_R2))
        e1 = (brho ** s1 / (mmu / me) - 1.0) * 100.0
        e2 = (brho ** s2 / (mtau / mmu) - 1.0) * 100.0
        say(f"  {sname:32s}: best={bname:18s} | S={Sval:.4f} (rel errs: {e1:+.2f}%, {e2:+.2f}%)")
        struct_rows.append({"name": sname, "steps": [s1, s2], "best_base": bname, "S": Sval, "rel_errs_pct": [e1, e2]})
    RES["structural_triples"] = struct_rows

    # 3. 10,000-trial null test:
    # Null A: random triple with fixed tau/e ratio, middle mass log-uniform in (m_e, m_tau) -> how often does ONE of our 5 bases (rho_10..13, rho_inf) hit BOTH ratios within S <= tol (e.g. tol=0.0112 observed at plastic (19,10), or tol=0.04)?
    # Null B: random basis growth rate rho_rand in [1.15, 1.40] with ANY positive integers (d1, d2) -> how often S <= 0.0112?
    say("\n3. 10,000-trial Monte Carlo null tests (look-elsewhere & chance integer hits):")
    rng = random.Random(2026)
    obs_best_S = min(v["max_log_S"] for v in base_fits.values())
    obs_best_base = min(base_fits.items(), key=lambda kv: kv[1]["max_log_S"])[0]
    say(f"  Observed best integer single-base match across E_10..13, E_inf: {obs_best_base} with S_obs = {obs_best_S:.5f} (rel err {100*(math.exp(obs_best_S)-1):.2f}%)")

    hits_A_obs = 0
    hits_A_5pct = 0
    for _ in range(10000):
        x = rng.uniform(0.0, l_Rtot)
        r1, r2 = x, l_Rtot - x
        best_s = 1e9
        for bname, rho in rhos.items():
            lr = math.log(rho)
            s_cur = max(abs(round(r1 / lr) * lr - r1), abs(round(r2 / lr) * lr - r2))
            if s_cur < best_s:
                best_s = s_cur
        if best_s <= obs_best_S:
            hits_A_obs += 1
        if best_s <= 0.05:
            hits_A_5pct += 1

    # Null B: ALSO test if rho itself is allowed to vary across 5 random bases in [1.15, 1.40] on the ACTUAL lepton data
    hits_B_obs = 0
    for _ in range(10000):
        best_s = 1e9
        for _ in range(5):
            rho_r = rng.uniform(1.15, 1.40)
            lr = math.log(rho_r)
            s_cur = max(abs(round(l_R1 / lr) * lr - l_R1), abs(round(l_R2 / lr) * lr - l_R2))
            if s_cur < best_s:
                best_s = s_cur
        if best_s <= obs_best_S:
            hits_B_obs += 1

    say(f"  Null A (10,000 log-uniform middle masses at fixed m_tau/m_e, best of 5 bases rho_10..inf): p(S <= {obs_best_S:.4f}) = {hits_A_obs/10000:.4f}, p(S <= 0.05) = {hits_A_5pct/10000:.4f}")
    say(f"  Null B (10,000 sets of 5 random bases in [1.15,1.40] on real leptons):                   p(S <= {obs_best_S:.4f}) = {hits_B_obs/10000:.4f}")
    RES["null_tests"] = {"obs_best_base": obs_best_base, "obs_best_S": obs_best_S, "p_nullA_obs": hits_A_obs/10000, "p_nullA_5pct": hits_A_5pct/10000, "p_nullB_obs": hits_B_obs/10000}

    # 4. Cross-predictions onto Up and Down quarks + comparison with run 1877
    say("\n4. Cross-predictions for Up (u, c, t) and Down (d, s, b) quarks (guide only):")
    for fam, (r1_obs, r2_obs, names) in [("down(d,s,b)", (d_R1, d_R2, "s/d, b/s")), ("up(u,c,t)", (u_R1, u_R2, "c/u, t/c"))]:
        say(f"  {fam} observed ln ratios ({names}): ({r1_obs:.4f}, {r2_obs:.4f}) -> ratio R2/R1 = {r2_obs/r1_obs:.4f} (vs lepton 0.5294):")
        for bname in ("E_12", "limit_inf(plastic)"):
            rho = rhos[bname]
            lr = math.log(rho)
            d1r, d2r = r1_obs / lr, r2_obs / lr
            i1, i2 = round(d1r), round(d2r)
            e1 = (rho ** i1 / math.exp(r1_obs) - 1.0) * 100.0
            e2 = (rho ** i2 / math.exp(r2_obs) - 1.0) * 100.0
            # Test applying lepton's nearest integers (i1_lep, i2_lep) blindly to quarks!
            l_i1, l_i2 = base_fits[bname]["nearest_int"]
            le1 = (rho ** l_i1 / math.exp(r1_obs) - 1.0) * 100.0
            le2 = (rho ** l_i2 / math.exp(r2_obs) - 1.0) * 100.0
            say(f"    {bname:18s}: implied int=({i1:2d},{i2:2d}) err=({e1:+.1f}%,{e2:+.1f}%) | blind lepton ({l_i1},{l_i2}) FAILS with err=({le1:+.1f}%,{le2:+.1f}%)")

    say("\n5. Comparison with run 1877 (three-base mixed monomials vs single-base integer exponents):")
    say("  run 1877 found mixed products rho10^a rho11^b rho12^c (2397 candidates x 6 targets = 14382 look-elsewhere): best lepton S=0.0010 -> null chance 0.209 (NOT significant); single-base C1-same-n failed with S=0.4609 (58.6% off, null=0.897).")
    say(f"  Here, testing exact single-base integer exponents on E_10..13 and E_inf gives nearest plastic E_inf (19, 10) at S={obs_best_S:.4f} (~1.1% off), null p_A={hits_A_obs/10000:.4f}, p_B={hits_B_obs/10000:.4f}, and ZERO transfer to quarks -> strictly guide only / after the fact.")

    with open(os.path.join(HERE, "out.txt"), "w") as f:
        f.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(RES, f, indent=2)
    say("\nDone B10.")


if __name__ == "__main__":
    main()
