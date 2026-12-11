#!/usr/bin/env python3
"""B14 FiveGenerationsAgainstNature: Pre-registered observable target list (Z width N_nu, alpha_s running / asymptotic freedom, direct collider limits marked known/PDG)."""
import json, math, sys
from fractions import Fraction as Fr
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True); OUT.append(s)

# 1. Local PDG value recorded in notes/HOLLOW-DIAMONDS.md line 334:
N_nu_pdg = 2.9963
sigma_N_nu = 0.0074
sigma_excl_5gen = (5.0 - N_nu_pdg) / sigma_N_nu
say("=== 1. Z-Boson Invisible Width (Light Neutrinos N_nu) ===")
say(f"Local repo PDG record (notes/HOLLOW-DIAMONDS.md L334): N_nu = {N_nu_pdg} +- {sigma_N_nu}")
say(f"For N_gen = 5 with light left-handed nu_4, nu_5 (m_nu < m_Z/2 ~ 45.6 GeV):")
say(f"  Predicted N_nu = 5 -> excluded by ({5.0} - {N_nu_pdg}) / {sigma_N_nu} = {sigma_excl_5gen:.1f} sigma!")
say(f"  Mass bound on extra sequential neutrinos: m_nu4, m_nu5 > m_Z / 2 ~ 45.6 GeV (if Dirac/Majorana invisible; LEP-2 direct m_nu > ~90.3 GeV stable / ~80.5 GeV unstable, known/PDG).")
RES["Z_width"] = dict(N_nu_obs=N_nu_pdg, N_nu_err=sigma_N_nu, pred_5gen=5, exclusion_sigma=sigma_excl_5gen)

# 2. 1-loop & 2-loop gauge beta coefficients (SU(3) x SU(2) x U(1)_GUT) with n_H = 1 Higgs doublet:
# Formula: b_3 = 11 - (4/3) N_gen - (1/3) n_extra_5bar_chiral - (2/3) n_extra_VL5
#          b_2 = 22/3 - (4/3) N_gen - (1/3) n_extra_5bar_chiral - (2/3) n_extra_VL5 - (1/6) n_H
#          b_1 = -(4/3) N_gen - (1/3) n_extra_5bar_chiral - (2/3) n_extra_VL5 - (1/10) n_H  (with standard -beta = b_i / (16 pi^2))
# Note convention sign: d(alpha_i^{-1}) / d(ln mu) = b_i / (2 pi) in GUT normalization:
# Wait: for QCD d(alpha_s^{-1})/d(ln mu) = (11 - 2/3 n_f)/(2 pi) > 0 means asymptotic freedom!
# Standard SM (N_gen = 3, n_H = 1): b_3 = +7, b_2 = +19/6, b_1 = -41/10!
say("\n=== 2. Gauge Coupling Running (SU(3)_c, SU(2)_L, U(1)_Y) & Asymptotic Freedom ===")
scenarios = [
    ("Standard Model (3 gens, n_H=1)", 3, 0, 0),
    ("4 generations (n_H=1)", 4, 0, 0),
    ("5 generations (CRY-1111 tens+5bars, n_H=1)", 5, 0, 0),
    ("5 gens + 5 chiral 5bar (if no conjugates)", 5, 5, 0),
    ("5 gens + 5 vector-like (5 + 5bar) [E8 full 10 pairs]", 5, 0, 5),
]
M_Z = 91.1876       # (known/PDG, GeV)
alpha_s_MZ = 0.1180 # +- 0.0009 (known/PDG)
alpha_em_MZ = 1.0 / 127.95 # (known/PDG)
s2_MZ = 0.2312      # (known/PDG)
a1_inv_MZ = (3.0 / 5.0) * (1.0 - s2_MZ) / alpha_em_MZ
a2_inv_MZ = s2_MZ / alpha_em_MZ
a3_inv_MZ = 1.0 / alpha_s_MZ

beta_rows = []
for nm, ng, n5c, n5vl in scenarios:
    # Effective Dirac quark flavors n_f = 2*ng + 0.5*n5c + 1*n5vl:
    nf = Fr(2 * ng) + Fr(n5c, 2) + Fr(n5vl)
    b3 = Fr(11) - Fr(2, 3) * nf # d(a3^-1)/d(ln mu) * (2 pi) -> >0 means asymptotic freedom
    b2 = Fr(22, 3) - Fr(4, 3) * ng - Fr(1, 3) * n5c - Fr(2, 3) * n5vl - Fr(1, 6)
    b1 = -Fr(4, 3) * ng - Fr(1, 3) * n5c - Fr(2, 3) * n5vl - Fr(1, 10)
    # 1-loop Landau pole scale where alpha_i^{-1}(mu) = 0 (for b_i < 0):
    def landau(a_inv, b):
        bf = float(b)
        if bf >= 0: return "None (AF)"
        ln_ratio = 2.0 * math.pi * a_inv / (-bf)
        mu = M_Z * math.exp(ln_ratio) if ln_ratio < 100 else float("inf")
        return f"{mu:.2e} GeV" if mu < 1e40 else f">10^{ln_ratio/math.log(10):.1f} M_Z"
    # Running alpha_s at 1 TeV if new states light at M_Z:
    a3_1TeV = 1.0 / (a3_inv_MZ + float(b3) / (2.0 * math.pi) * math.log(1000.0 / M_Z))
    say(f"  {nm:54s}: n_f={str(nf):4s}, b=(b1={str(b1):7s}, b2={str(b2):6s}, b3={str(b3):5s}), "
        f"AF? {b3 > 0}, a_s(1 TeV)={a3_1TeV:.4f}, Landau_U1={landau(a1_inv_MZ, b1)}, Landau_SU2={landau(a2_inv_MZ, b2)}")
    beta_rows.append(dict(name=nm, nf=str(nf), b1=str(b1), b2=str(b2), b3=str(b3), AF=(b3 > 0), a_s_1TeV=a3_1TeV))
RES["beta_scenarios"] = beta_rows

# 3. Direct & Indirect Collider Exclusion Summary (marked known/PDG where from memory):
say("\n=== 3. Target Mass-Bound Summary (PDG / Collider Facts Marked Known-PDG) ===")
targets = [
    ("Z invisible width N_nu", "N_nu = 2.9963 +- 0.0074 (local repo PDG 2024)", "m_{nu4,5} > 45.6 GeV (Dirac/invisible)"),
    ("LEP-2 direct heavy lepton search", "m_{L+-} > 100.8 GeV, m_{nu4} > 80.5-90.3 GeV (known/PDG)", "m_{L4,5} > ~100 GeV"),
    ("Higgs gg -> H & H -> gamma gamma rate", "N_gen=4 sequential chiral quarks enhance gg->H by ~9x vs 1.0x obs (known/PDG)", "Excludes sequential chiral 4th/5th-gen quarks with Yukawa-generated masses"),
    ("Electroweak precision (S, T parameters)", "Each degenerate chiral gen gives Delta S ~ 2/(3 pi) ~ +0.21; two extra gens give +0.42 (known/PDG)", "Strongly disfavored (>5 sigma for degenerate light doublets)"),
    ("LHC direct VLQ (d-type in extra 5+5bar)", "m_{VLQ B} >~ 1.3 - 1.5 TeV depending on BR (known/PDG)", "m_{d_extra} >~ 1.3 - 1.5 TeV"),
    ("alpha_s(Q) running (1 GeV - 2 TeV)", "alpha_s(M_Z) = 0.1180 +- 0.0009; SM b_3 = +7 gives logarithmic decrease matching jet/DIS data (known/PDG)", "Light colored states shifting b_3 from +7 to +1 excluded below TeV scale"),
]
for obs, val, bnd in targets:
    say(f"  - {obs:38s}: {val} => {bnd}")
RES["targets"] = targets

json.dump(RES, open(HERE / "results.json", "w"), indent=1, default=str)
(HERE / "out.txt").write_text("\n".join(OUT))
