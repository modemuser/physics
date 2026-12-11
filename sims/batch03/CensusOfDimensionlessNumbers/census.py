#!/usr/bin/env python3
"""
Pure-census verification script for Batch 3 Queue Item A1:
CensusOfDimensionlessNumbers.

Parses registry/results/*.jsonl and registry/headlines.json, verifies every
cited record ID and headline ID exists, extracts exact statuses and Lean/target
backing, runs keyword cross-checks across the registry, and emits the
35-row dimensionless constants census to results.txt and results.json.

No new physics computations or parameter fitting are performed.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[3]
RESULTS_DIR = ROOT / "registry" / "results"
HEADLINES_PATH = ROOT / "registry" / "headlines.json"
OUT_DIR = Path(__file__).resolve().parent


def load_registry() -> tuple[dict[str, dict[str, Any]], dict[str, list[dict[str, Any]]]]:
    records: dict[str, dict[str, Any]] = {}
    by_file: dict[str, list[dict[str, Any]]] = {}
    for path in sorted(RESULTS_DIR.glob("*.jsonl")):
        rows: list[dict[str, Any]] = []
        with path.open("r", encoding="utf-8") as f:
            for line_no, line in enumerate(f, start=1):
                line = line.strip()
                if not line:
                    continue
                obj = json.loads(line)
                obj["_source_file"] = path.name
                obj["_line_no"] = line_no
                rid = obj["id"]
                if rid in records:
                    raise ValueError(f"Duplicate record ID {rid} in {path.name}:{line_no}")
                records[rid] = obj
                rows.append(obj)
        by_file[path.name] = rows
    return records, by_file


def load_headlines() -> dict[str, dict[str, Any]]:
    with HEADLINES_PATH.open("r", encoding="utf-8") as f:
        data = json.load(f)
    if isinstance(data, dict) and "headlines" in data:
        items = data["headlines"]
    elif isinstance(data, list):
        items = data
    else:
        raise ValueError("Unexpected headlines.json schema")
    return {item["id"]: item for item in items}


def build_census_entries() -> list[dict[str, Any]]:
    return [
        # --- 1. Gauge couplings (3) ---
        {
            "row": 1,
            "category": "Gauge couplings",
            "symbol": "alpha_EM",
            "name": "Fine-structure constant",
            "measured": "alpha_EM^-1(0) = 137.035999(1); alpha_EM^-1(M_Z) = 127.95(2) (from memory, to be checked)",
            "records": ["CRY-152", "CRY-506", "CRY-402", "CRY-582", "MAT-081", "MAT-114"],
            "headlines": ["HL-39"],
            "formula": "Tree GUT relation alpha_EM(M_GUT) = (3/8)*alpha_GUT; 1-loop b_EM = 11/3; RG scaling degeneracy alpha_0 -> c*alpha_0 leaves sin^2(theta_W) invariant. Blind scan in CRY-402 (128, 133) ruled statistical coincidence (p ~ 10%).",
            "standing": "Lean (Targets/parked) for b_EM & RG degeneracy; computed for blind scan; open for value",
            "verdict": "OUT OF REACH",
            "missing": "Lattice/UV coupling alpha_0 (alpha_GUT) and dynamical hierarchy scale M_GUT / m_e.",
        },
        {
            "row": 2,
            "category": "Gauge couplings",
            "symbol": "sin^2(theta_W)",
            "name": "Weak mixing angle",
            "measured": "0.23122(4) at M_Z (MS-bar, from memory, to be checked)",
            "records": ["CRY-344", "CRY-010", "CRY-624", "CRY-308", "CRY-435", "CRY-436", "CRY-457", "CRY-402", "CRY-642", "CRY-206", "CRY-438", "MAT-056"],
            "headlines": ["HL-07", "HL-09"],
            "formula": "Tree: ||h_T3L||^2 / ||h_Q||^2 = (1/2)/(4/3) = 3/8 (0.375), k_Y = 5/3 (det E4 / det E3 = 5/6); 1-loop E8 betas (41/10, -19/6, -7) give sin^2(theta_W)(M_Z) = 0.20756 (3.974-decade unification failure); QCD-pole invariant 23/134.",
            "standing": "Lean for tree 3/8 & 1-loop E8 betas; computed for RG; a reading for g_i^2 ||h_i||^2 = const (CRY-206)",
            "verdict": "DIFFERENT (tree 3/8 & 1-step SM 0.2076) / OUT OF REACH (low-energy)",
            "missing": "Dynamical unification/running scale M_GUT / M_Z, UV alpha_GUT, and QFT 1-loop beta derivation.",
        },
        {
            "row": 3,
            "category": "Gauge couplings",
            "symbol": "alpha_s",
            "name": "Strong coupling constant",
            "measured": "0.1180(9) at M_Z (from memory, to be checked)",
            "records": ["CRY-345", "CRY-155", "CRY-435", "CRY-436", "CRY-402", "CRY-582"],
            "headlines": ["HL-07"],
            "formula": "1-loop QCD beta b_0 = 11 - 4*N_gen/3 = 7 (> 0 asymptotic freedom); 1-step SM RG gives alpha_s(M_Z) = 0.07114 (-39.7%). No formula for alpha_0 or Lambda_QCD / M_Pl.",
            "standing": "Lean for b_0 = 7 (Physics/StrongForce); computed for 1-step RG; open for value",
            "verdict": "OUT OF REACH",
            "missing": "UV gauge coupling alpha_0 and dynamical QCD confinement scale Lambda_QCD.",
        },
        # --- 2. Quark mass ratios (6) ---
        {
            "row": 4,
            "category": "Quark mass ratios",
            "symbol": "m_u / m_d",
            "name": "Up quark mass ratio (m_u)",
            "measured": "m_u/m_d ~ 0.46(5) (m_u(2 GeV) ~ 2.16(50) MeV; from memory, to be checked)",
            "records": ["CRY-348", "CRY-403", "CRY-406", "CRY-408", "CRY-436", "CRY-470", "CRY-581", "CRY-725", "CRY-728"],
            "headlines": ["HL-39"],
            "formula": "Bare E8 skew Yukawas give (0, M, M). 2-step E8 & Z_5 FN texture Y_u ~ (eps^4, eps^2, 1) (CRY-470, shape only). Koide-quark scan p = 5/6, delta = 2/27 gives (57, 186) vs (589, 136), fails (CRY-728).",
            "standing": "Lean for skew (0,M,M) & FN shapes (Targets/parked); computed for negative Koide/2-step scans; open",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical Yukawa eigenvalues, up/down sector hierarchy eps, and quark mass mechanism.",
        },
        {
            "row": 5,
            "category": "Quark mass ratios",
            "symbol": "m_d / m_s",
            "name": "Down quark mass ratio (m_d)",
            "measured": "m_d/m_s ~ 0.050(5) (m_d(2 GeV) ~ 4.70(50) MeV; from memory, to be checked)",
            "records": ["CRY-348", "CRY-403", "CRY-406", "CRY-408", "CRY-436", "CRY-470", "CRY-581", "CRY-725", "CRY-728"],
            "headlines": ["HL-39"],
            "formula": "Bare E8 skew Yukawas give (0, M, M). Z_5 FN texture Y_d ~ (eps^2, eps, 1) (shape only). Koide-quark scan p = 3/5, delta = 1/9 gives (21.7, 44.9) at chance level (CRY-728).",
            "standing": "Lean for skew (0,M,M) & FN shapes (Targets/parked); computed for chance-level Koide scan; open",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical Yukawa eigenvalues and Froggatt-Nielsen expansion parameter eps.",
        },
        {
            "row": 6,
            "category": "Quark mass ratios",
            "symbol": "m_s / m_c",
            "name": "Strange quark mass ratio (m_s)",
            "measured": "m_s/m_c ~ 0.074(7) (m_s(2 GeV) ~ 93.5(8) MeV; from memory, to be checked)",
            "records": ["CRY-348", "CRY-403", "CRY-406", "CRY-408", "CRY-436", "CRY-470", "CRY-581", "CRY-728"],
            "headlines": ["HL-39"],
            "formula": "Bare E8 gives (0, M, M); GJ -3 in E_10 (126bar, 10) gives relative y_e/y_d = -3 (CRY-464), no strange mass ratio.",
            "standing": "Lean for skew (0,M,M) & GJ -3 shape; computed for 2-step E8/Koide scans; open",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical quark Yukawa eigenvalues and EWSB VEVs (v_u / v_d).",
        },
        {
            "row": 7,
            "category": "Quark mass ratios",
            "symbol": "m_c / m_b",
            "name": "Charm quark mass ratio (m_c)",
            "measured": "m_c/m_b ~ 0.304(6) (m_c(m_c) ~ 1.27(2) GeV; from memory, to be checked)",
            "records": ["CRY-348", "CRY-403", "CRY-406", "CRY-408", "CRY-470", "CRY-581", "CRY-728"],
            "headlines": ["HL-39"],
            "formula": "Bare E8 gives (0, M, M); 2-step E8 B5 gives u 1:2.27:4.62 (CRY-406), far from charm/top.",
            "standing": "Lean for skew (0,M,M) & FN shapes (Targets/parked); computed for 2-step scans; open",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical up-type Yukawa hierarchy mechanism.",
        },
        {
            "row": 8,
            "category": "Quark mass ratios",
            "symbol": "m_b / m_t",
            "name": "Bottom quark mass ratio (m_b)",
            "measured": "m_b/m_t ~ 0.0242(3) (m_b(m_b) ~ 4.18(3) GeV; from memory, to be checked)",
            "records": ["CRY-348", "CRY-403", "CRY-406", "CRY-408", "CRY-464", "CRY-470", "CRY-581", "CRY-728"],
            "headlines": ["HL-39"],
            "formula": "Bare E8 gives (0, M, M); 2-step E8 B5 gives d 1:6.29:7.80 (CRY-406); no m_b/m_t ratio.",
            "standing": "Lean for skew (0,M,M) & FN shapes (Targets/parked); computed for 2-step scans; open",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical down-type Yukawa eigenvalues and tan(beta) / EWSB mechanism.",
        },
        {
            "row": 9,
            "category": "Quark mass ratios",
            "symbol": "m_t / v_EW",
            "name": "Top quark mass ratio (m_t)",
            "measured": "m_t/v_EW ~ 0.701(2) (y_t ~ 0.992(3), m_t(pole) ~ 172.7(4) GeV; from memory, to be checked)",
            "records": ["CRY-348", "CRY-353", "CRY-403", "CRY-406", "CRY-457", "CRY-470", "CRY-581"],
            "headlines": ["HL-39"],
            "formula": "No top Yukawa y_t derived; CRY-457 notes 1-loop CW quartic theorem explicitly assumes y_t = 0.",
            "standing": "Lean for skew (0,M,M) & FN shapes (Targets/parked); open for y_t value",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical top Yukawa coupling y_t and EWSB scale v_EW.",
        },
        # --- 3. Charged-lepton mass ratios (3) ---
        {
            "row": 10,
            "category": "Charged-lepton mass ratios",
            "symbol": "m_e / m_p",
            "name": "Electron-to-proton mass ratio",
            "measured": "5.44617021e-4 (1 / 1836.1526734(1); from memory, to be checked)",
            "records": ["CRY-346", "CRY-582", "CRY-155"],
            "headlines": [],
            "formula": "None. Requires both fermion Yukawa mass mechanism for m_e and dynamical QCD bound-state scale Lambda_QCD for m_p.",
            "standing": "Open (no formula)",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical QCD confinement scale Lambda_QCD / M_Pl and electron Yukawa scale.",
        },
        {
            "row": 11,
            "category": "Charged-lepton mass ratios",
            "symbol": "m_mu / m_e",
            "name": "Muon-to-electron mass ratio",
            "measured": "206.768283(5) (from memory, to be checked)",
            "records": ["CRY-347", "CRY-635", "CRY-664", "CRY-731", "CRY-708", "CRY-703", "CRY-706", "CRY-709", "CRY-725", "CRY-648", "CRY-702", "CRY-704", "CRY-710", "CRY-716", "CRY-403", "CRY-581", "CRY-360"],
            "headlines": ["HL-26", "HL-27", "HL-37", "HL-39"],
            "formula": "Koide triangle m_j proportional to (1 + A cos(delta + 2*pi*j/3))^2 with Q = (1 + 2*sin^2(theta_B))/3 = 2/3 at hop share p = 1/2 (A = sqrt(2)) and delta = 2/9 rad gives m_mu/m_e = 206.7703 (1.0e-5 above PDG; E8 share product 2/3 * 1/3 = 2/9 in Lean, phase reading put in; bare E8 gives 0:M:M). Coxeter volume scan Vp_20/Vp_11 = 16625/80 = 207.8125 (+0.5%, scan).",
            "standing": "Lean for triangle Koide Q=2/3 (Physics/Masses/KoideFromEvents) & share product 2/9 (Physics/Masses/FamilyStepShares); a reading for delta=2/9 rad, A=sqrt(2), m=sigma^2; computed for ratios",
            "verdict": "FALLS OUT GIVEN delta = 2/9 and amplitude sqrt2 (a reading)",
            "missing": "Note: 206.7703 is 1.0e-5 off the 2e-8 muonium measurement; without the reading delta=2/9, A=sqrt(2), E8 gives (0,M,M) (DIFFERENT).",
        },
        {
            "row": 12,
            "category": "Charged-lepton mass ratios",
            "symbol": "m_tau / m_e",
            "name": "Tau-to-electron mass ratio",
            "measured": "3477.2(2) (m_tau/m_mu = 16.817(1); from memory, to be checked)",
            "records": ["CRY-347", "CRY-635", "CRY-664", "CRY-731", "CRY-708", "CRY-703", "CRY-706", "CRY-710", "CRY-716", "CRY-403", "CRY-581"],
            "headlines": ["HL-26", "HL-27", "HL-37", "HL-39"],
            "formula": "Koide triangle with A = sqrt(2), delta = 2/9 gives m_tau/m_e = 3477.47 (m_tau/m_mu = 16.8180; m_tau = 1776.969 MeV, within 0.4-0.9 sigma of measured tau). Coxeter volume scan Vp_28/Vp_11 = 278208/80 = 17388/5 = 3477.6 (3.7e-5 from Koide).",
            "standing": "Lean for triangle Koide Q=2/3 & share product 2/9; a reading for delta=2/9 rad, A=sqrt(2), m=sigma^2; computed for ratios",
            "verdict": "FALLS OUT GIVEN delta = 2/9 and amplitude sqrt2 (a reading)",
            "missing": "Deriving delta = 2/9 rad, A = sqrt(2), and the triangle coupling from the walk/E8; bare E8 gives (0,M,M).",
        },
        # --- 4. Electroweak & Higgs ratios (3) ---
        {
            "row": 13,
            "category": "Electroweak / Higgs ratios",
            "symbol": "m_W / m_Z",
            "name": "W-to-Z boson mass ratio",
            "measured": "0.88145(13) (from m_W ~ 80.37(1) GeV, m_Z ~ 91.188(2) GeV; from memory, to be checked)",
            "records": ["CRY-352", "CRY-435", "CRY-436", "CRY-457", "CRY-402", "CRY-438", "CRY-156"],
            "headlines": ["HL-07"],
            "formula": "Tree-level E8 Chevalley EWSB on higgs24 gives custodial rho = 1 and m_W/m_Z = cos(theta_W)_tree = sqrt(5/8) = 0.790569 at g'^2/g^2 = 3/5 (-10.3% vs measured).",
            "standing": "Lean (Physics/HiggsAndPhoton, Reached/Photon) for tree sqrt(5/8) & rho=1; computed (CRY-402); open (CRY-352)",
            "verdict": "DIFFERENT (tree sqrt(5/8) = 0.7906) / OUT OF REACH (low-energy)",
            "missing": "Dynamical EWSB (v != 0) and RG running of sin^2(theta_W) from M_GUT to M_Z.",
        },
        {
            "row": 14,
            "category": "Electroweak / Higgs ratios",
            "symbol": "m_H / m_Z",
            "name": "Higgs-to-Z boson mass ratio",
            "measured": "1.3736(15) (from m_H ~ 125.25(17) GeV, m_Z ~ 91.188 GeV; from memory, to be checked)",
            "records": ["CRY-352", "CRY-457", "CRY-156", "CRY-402", "CRY-438"],
            "headlines": [],
            "formula": "Tree-level E8 1-plane YM quartic lambda = g^2/2 gives m_H^2/m_W^2 = 4, m_H^2/m_Z^2 = 5/2 (m_H/m_Z = sqrt(5/2) = 1.5811); 4/5 Cartan-share reading gives m_H/m_Z = 1. CRY-402 blind hit 18/13 = 1.3846 ruled coincidence.",
            "standing": "Lean for E8 1-plane YM quartic tree ratio (Physics/HiggsAndPhoton); computed for blind scan; open (CRY-352)",
            "verdict": "DIFFERENT (tree 1.581 or 1.0) / OUT OF REACH (low-energy)",
            "missing": "Dynamical EWSB potential past V_YM >= 0 no-go and loop running of lambda(mu) with y_t != 0.",
        },
        {
            "row": 15,
            "category": "Electroweak / Higgs ratios",
            "symbol": "lambda_H",
            "name": "Higgs quartic self-coupling",
            "measured": "~0.129(1) (from m_H^2 / (2 v_EW^2); from memory, to be checked)",
            "records": ["CRY-353", "CRY-457", "CRY-156", "CRY-467"],
            "headlines": [],
            "formula": "Tree E8 1-plane YM gives V_YM = (1/2) g^2 |H|^4 >= 0 (lambda_tree = g^2/2 or g^2/5 Cartan share, with V=0 <-> H=0 no-go); 1-loop y_t = 0 CW running stays strictly positive on [0, 1/7].",
            "standing": "Lean for V_YM >= 0 & y_t=0 CW barrier (Physics/HiggsAndPhoton, WeinbergAngle); open for value",
            "verdict": "OUT OF REACH",
            "missing": "UV gauge coupling g^2, dynamical EWSB mechanism, and y_t != 0 RG running.",
        },
        # --- 5. CKM parameters (4) ---
        {
            "row": 16,
            "category": "CKM parameters",
            "symbol": "theta_12^CKM",
            "name": "CKM Cabibbo angle",
            "measured": "sin(theta_12) ~ 0.2250(7) (~13.0 deg; from memory, to be checked)",
            "records": ["CRY-350", "CRY-157", "CRY-403", "CRY-406", "CRY-470"],
            "headlines": ["HL-39"],
            "formula": "KM counting gives 3 angles + 1 phase at N_gen = 3 (CRY-157, Targets). Z_6xZ_7 FN matrix fnMatZ7 & Z_5 FN shapes (CRY-470, Targets); aligned h_u, h_d give I_3, T_bip/T_hub give O(1) mixing with O(2) ambiguity (CRY-403).",
            "standing": "Lean (Targets/parked) for KM count & FN matrix shape; computed for O(1) misalignment tests; open",
            "verdict": "OUT OF REACH",
            "missing": "Zero-parameter up/down Yukawa misalignment and FN expansion parameter eps.",
        },
        {
            "row": 17,
            "category": "CKM parameters",
            "symbol": "theta_23^CKM",
            "name": "CKM 2-3 mixing angle",
            "measured": "sin(theta_23) ~ 0.0418(8) (~2.4 deg; from memory, to be checked)",
            "records": ["CRY-350", "CRY-157", "CRY-403", "CRY-406", "CRY-470"],
            "headlines": ["HL-39"],
            "formula": "Texture shapes only (Z_6xZ_7 FN / Z_5 FN, CRY-470); bare E8 (0, M, M) leaves rows 1-2 ambiguous up to O(2) rotation (CRY-403).",
            "standing": "Lean (Targets/parked) for FN texture shapes; computed for 2-step O(1) mixing; open",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical up/down mass-basis misalignment and non-degenerate 2-3 mass splitting.",
        },
        {
            "row": 18,
            "category": "CKM parameters",
            "symbol": "theta_13^CKM",
            "name": "CKM 1-3 mixing angle",
            "measured": "sin(theta_13) ~ 0.0037(2) (~0.21 deg; from memory, to be checked)",
            "records": ["CRY-350", "CRY-157", "CRY-403", "CRY-406", "CRY-470"],
            "headlines": ["HL-39"],
            "formula": "Texture shapes only (CRY-470); no quantitative prediction for |V_ub|.",
            "standing": "Lean (Targets/parked) for FN texture shapes; open for value",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical 1-3 Yukawa hierarchy and up/down basis misalignment.",
        },
        {
            "row": 19,
            "category": "CKM parameters",
            "symbol": "delta_CP^CKM",
            "name": "CKM CP-violating phase",
            "measured": "~1.14(4) rad (~65(2) deg; J_CKM ~ 3.1(2)e-5; from memory, to be checked)",
            "records": ["CRY-350", "CRY-157", "CRY-461", "CRY-467", "CRY-138", "CRY-506", "CRY-524"],
            "headlines": [],
            "formula": "KM counting proves 1 CP phase at N_gen = 3 (CRY-157); 1-step skew J_CP = 0 no-go vs 1+2-step w_0*CP Nelson-Barr J_CP != 0 witnesses on Gaussian/Z_5/Z_30 VEVs (CRY-461, CRY-467). No value for delta_CP^CKM.",
            "standing": "Lean for KM 1-phase threshold & J_CP != 0 witnesses (Physics/Particles/Z5Z6OrbifoldAndNelsonBarrCP); open for value",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical Higgs/flavon VEV phases and quark mass eigenvalues.",
        },
        # --- 6. Strong CP (1) ---
        {
            "row": 20,
            "category": "Strong CP",
            "symbol": "theta_QCD",
            "name": "Strong CP topological angle",
            "measured": "< 1e-10 (from neutron EDM bound, from memory, to be checked)",
            "records": ["CRY-355", "CRY-435", "CRY-436", "CRY-461", "CRY-521", "CRY-138"],
            "headlines": ["HL-07"],
            "formula": "Three Lean structures: (1) Chevalley reality involution gives real Yukawas with arg det(Y_u Y_d) in {0, pi} (CRY-436); (2) unique U(1)_{v5} PQ anomaly A_3 = 6, E/N = 8/3 on 3 copies (CRY-436, CRY-461); (3) discrete Vafa-Witten Z(theta) < Z(0) & Wilson-Dirac det > 0, plus Z_6xZ_7 W(SU(5)') Nelson-Barr no-go (CRY-521).",
            "standing": "Lean for Chevalley reality, U(1)_{v5} PQ, discrete Vafa-Witten, and NB no-go; open (CRY-355)",
            "verdict": "LEAD",
            "missing": "PQ quality / global vs gauged U(1)_{v5} resolution, 2-step det(Y_u Y_d) < 0 (arg=pi) sign, and continuum B_{mu nu}.",
        },
        # --- 7. Neutrino mass ratios & PMNS (6) ---
        {
            "row": 21,
            "category": "Neutrinos & PMNS",
            "symbol": "Delta m^2_21 / |Delta m^2_31|",
            "name": "Neutrino mass-squared splitting ratio",
            "measured": "~0.0295(15) (from 7.4e-5 / 2.51e-3 eV^2; from memory, to be checked)",
            "records": ["CRY-349", "CRY-157", "CRY-403", "CRY-406", "CRY-470", "CRY-725"],
            "headlines": [],
            "formula": "Type-I seesaw |lam_-| -> m_D^2 / M_R (CRY-157, Targets); no 126 in E8 (CRY-403), 126bar in E10 (CRY-406); Z_5 5bar-anarchy O(eps^0) M_nu (CRY-470). Koide at delta = 2/9 gives 0.0035 vs ~0.030 (CRY-725).",
            "standing": "Lean (Targets/parked) for seesaw & anarchy shapes; computed (CRY-406, CRY-725); open",
            "verdict": "OUT OF REACH (Koide delta=2/9 is DIFFERENT: 0.0035)",
            "missing": "Forced Majorana M_R spectrum and Dirac neutrino Yukawas.",
        },
        {
            "row": 22,
            "category": "Neutrinos & PMNS",
            "symbol": "m_nu / m_e",
            "name": "Absolute neutrino mass scale ratio",
            "measured": "~1e-7 (from sqrt(|Delta m^2_31|) ~ 0.050 eV; sum m_nu < 0.12 eV; from memory, to be checked)",
            "records": ["CRY-349", "CRY-157", "CRY-406", "CRY-470"],
            "headlines": [],
            "formula": "Type-I seesaw scaling m_D^2 / M_R (CRY-157, Targets) and E10 (126bar, 10) channel (CRY-406, CRY-464); no scale M_R or m_D derived.",
            "standing": "Lean (Targets/parked) for seesaw scaling; computed for E10 126bar existence; open",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical seesaw scale M_R / M_Pl and Dirac neutrino Yukawa scale.",
        },
        {
            "row": 23,
            "category": "Neutrinos & PMNS",
            "symbol": "theta_12^PMNS",
            "name": "PMNS solar mixing angle",
            "measured": "sin^2(theta_12) ~ 0.307(13) (~33.6 deg; from memory, to be checked)",
            "records": ["CRY-351", "CRY-470", "CRY-157", "CRY-403", "CRY-406", "CRY-725"],
            "headlines": [],
            "formula": "Universal Abelian seesaw no-go vs Z_5 SU(5) 5bar-anarchy Takagi witness U_PMNS_wit (|U_ij| >= 1/3, CRY-470, Targets); qualitative O(1) mixing only.",
            "standing": "Lean (Targets/parked) for Abelian seesaw no-go & anarchy witness; open (CRY-351)",
            "verdict": "OUT OF REACH",
            "missing": "Zero-parameter charged-lepton vs neutrino Yukawa diagonalization.",
        },
        {
            "row": 24,
            "category": "Neutrinos & PMNS",
            "symbol": "theta_23^PMNS",
            "name": "PMNS atmospheric mixing angle",
            "measured": "sin^2(theta_23) ~ 0.55(3) (~48 deg; from memory, to be checked)",
            "records": ["CRY-351", "CRY-470", "CRY-157", "CRY-403", "CRY-406"],
            "headlines": [],
            "formula": "Z_5 5bar-anarchy gives generic O(1) mixing (CRY-470, Targets); no specific prediction for theta_23.",
            "standing": "Lean (Targets/parked) for anarchy witness; open (CRY-351)",
            "verdict": "OUT OF REACH",
            "missing": "Zero-parameter neutrino and charged-lepton mass matrices.",
        },
        {
            "row": 25,
            "category": "Neutrinos & PMNS",
            "symbol": "theta_13^PMNS",
            "name": "PMNS reactor mixing angle",
            "measured": "sin^2(theta_13) ~ 0.0220(7) (~8.5 deg; from memory, to be checked)",
            "records": ["CRY-351", "CRY-470", "CRY-157", "CRY-403", "CRY-406"],
            "headlines": [],
            "formula": "Z_5 5bar-anarchy witness gives |U_e3| >= 1/3 (larger than 0.15) as an existence witness only; no derived theta_13.",
            "standing": "Lean (Targets/parked) for anarchy witness; open (CRY-351)",
            "verdict": "OUT OF REACH",
            "missing": "Zero-parameter lepton mixing mechanism.",
        },
        {
            "row": 26,
            "category": "Neutrinos & PMNS",
            "symbol": "delta_CP^PMNS",
            "name": "PMNS leptonic CP phase",
            "measured": "~195(30) deg (normal ordering, weakly constrained; from memory, to be checked)",
            "records": ["CRY-351", "CRY-470", "CRY-157", "CRY-138", "CRY-467"],
            "headlines": [],
            "formula": "Z_5 5bar-anarchy witness gives J = 16/225 != 0 (CRY-470, Targets); w_0*CP leptogenesis gives high-scale CP asymmetry (CRY-467); no low-energy delta_CP^PMNS value.",
            "standing": "Lean (Targets/parked) for J = 16/225 witness; open (CRY-351)",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical lepton Yukawa and Majorana phase structure.",
        },
        # --- 8. Discrete SM structure (2) ---
        {
            "row": 27,
            "category": "Discrete SM structure",
            "symbol": "N_gen",
            "name": "Number of fermion generations",
            "measured": "3 (exact integer; N_nu = 2.984(8) from Z width; from memory, to be checked)",
            "records": ["CRY-358", "CRY-213", "CRY-216", "CRY-809", "CRY-435", "CRY-436", "CRY-457", "CRY-461", "CRY-470", "CRY-403", "CRY-633"],
            "headlines": ["HL-08", "HL-09", "HL-39"],
            "formula": "E8 (16, 4) + (16bar, 4bar) splits 3 + 1 identically under omega_6 (v[5] = +1,+1,+1,-3), E_6 x A_2^{(7,8)}, s_7 s_8 3-cycle, and E_{13} Phi_8 (CRY-809, CRY-436); affine E9 Z_5 / Z_6 orbifolds isolate copyList3 (CRY-461). Bare E8 still holds 4th copy and mirrors.",
            "standing": "Lean for 3+1 structural splits (Physics/Particles/ThreeAndTheFourth, Physics/Particles/ThreeFamiliesCount, Physics/Particles/ThreeGenerations) & Z_5/Z_6 orbifolds; open for dynamical 3-vs-4 selection",
            "verdict": "LEAD",
            "missing": "Dynamical selection of chiral Z_5/Z_6 over Z_3/N=4, removal of 4th copy (or mass > m_Z/2), and dynamical chirality (16 vs 16bar).",
        },
        {
            "row": 28,
            "category": "Discrete SM structure",
            "symbol": "Q (in thirds)",
            "name": "Standard Model electric charges",
            "measured": "{0, +-1/3, +-2/3, +-1} (exact quantization; from memory, to be checked)",
            "records": ["CRY-013", "CRY-625", "CRY-028", "CRY-764", "CRY-011", "CRY-012", "CRY-628", "CRY-808", "CRY-503", "MAT-055"],
            "headlines": ["HL-06", "HL-07"],
            "formula": "On slab 6's 16 even sign choices (Physics/Particles/Sixteen.up_bijOn), Q = T_{3L} + Y gives {0 (x2), +-2/3 (x3), +-1/3 (x3), +-1 (x1)} and all 24 anomaly sums vanish (sixteen_sums); colour + mirror-symmetric spectrum forces Q (CRY-764).",
            "standing": "Lean (Physics/Particles/Sixteen, Physics/E8/Hub, Physics/Particles/ChargesForcedOnTheSixteen)",
            "verdict": "FALLS OUT GIVEN CRY-013 (names assumed)",
            "missing": "Put-in: E8 & node order (CRY-026), colour/weak/LH conventions (CRY-027, CRY-028, CRY-205, CRY-013), and overall charge sign.",
        },
        # --- 9. Gravity (3) ---
        {
            "row": 29,
            "category": "Gravity",
            "symbol": "alpha_G",
            "name": "Gravitational coupling (G m_p^2 / hbar c)",
            "measured": "~5.9061(1)e-39 (from memory, to be checked)",
            "records": ["CRY-354", "CRY-582", "CRY-346", "CRY-634", "STA-064", "STA-065", "WAL-058", "QUA-081"],
            "headlines": [],
            "formula": "In lattice units (hbar=c=1), CRY-582 gives G = 24/(pi^2 (3 G_0 - 1)) = 0.76478 axis-steps^2 (G_0 = Gamma(1/4)^4/(4 pi^3) = 1.393204) under 2 untested assumptions (passive mass = nu; 3rd law up to q(pi/2)=1), giving G * nu_max^2 = 1.887 at the maximal body. No formula for proton mass angle nu_p.",
            "standing": "Computed for lattice G in steps (under 2 untested assumptions, CRY-582); open (CRY-354) for alpha_G",
            "verdict": "OUT OF REACH",
            "missing": "Proton mass angle nu_p in lattice/Planck units (requires QCD confinement scale & quark masses) and verification of G = 0.7648.",
        },
        {
            "row": 30,
            "category": "Gravity",
            "symbol": "m_e / M_Pl",
            "name": "Electron-to-Planck mass ratio",
            "measured": "~4.1854(1)e-23 (M_Pl = sqrt(hbar c/G) ~ 1.2209e19 GeV; from memory, to be checked)",
            "records": ["CRY-354", "CRY-346", "CRY-582", "CRY-634", "STA-065", "WAL-058"],
            "headlines": [],
            "formula": "CRY-582 gives l_Pl = sqrt(G) = 0.87452 axis-steps (M_Pl = 1.1435 steps^-1) conditionally; no formula fixes the electron mass angle nu_e.",
            "standing": "Computed for M_Pl in steps (conditional, CRY-582); open for m_e / M_Pl",
            "verdict": "OUT OF REACH",
            "missing": "Electron mass angle nu_e (both EWSB scale v_EW/M_Pl and electron Yukawa y_e).",
        },
        {
            "row": 31,
            "category": "Gravity",
            "symbol": "v_EW / M_Pl",
            "name": "Electroweak-to-Planck hierarchy",
            "measured": "~2.017(1)e-17 (v_EW ~ 246.22 GeV; from memory, to be checked)",
            "records": ["CRY-353", "CRY-457", "CRY-467", "CRY-470", "CRY-582"],
            "headlines": [],
            "formula": "Z_6xZ_6 1-loop betas give dimensional transmutation form exp(-2*pi/(7*alpha_0)) with alpha_0 unfixed; Z_30 Hosotani minimum gives m_W/M_c = 3/8 (O(1), no exponential hierarchy, CRY-467).",
            "standing": "Lean for Z_30 Hosotani 3/8 & DW45 algebraic escape (CRY-467, Targets/CRY-470); open (CRY-353)",
            "verdict": "OUT OF REACH",
            "missing": "UV gauge coupling alpha_0 (to fix exp(-2*pi/(7*alpha_0))) or dynamical hierarchy mechanism.",
        },
        # --- 10. Cosmology (4) ---
        {
            "row": 32,
            "category": "Cosmology",
            "symbol": "Lambda l_Pl^2",
            "name": "Cosmological constant in Planck units",
            "measured": "~2.89(6)e-122 (from Omega_Lambda ~ 0.685, H_0 ~ 67.4 km/s/Mpc; from memory, to be checked)",
            "records": ["CRY-356", "CRY-134", "CRY-464", "CRY-582", "CRY-583", "BOT-118", "COS-041", "COS-124"],
            "headlines": [],
            "formula": "Unimodular 4x4 trace-free decoupling leaves Lambda_int unfixed (CRY-134, CRY-464); CRY-582/583 note Lambda*(c*age)^2 ~ O(1) with age ~ 2^202 ticks as a guide only, and CRY-583 finds no tower rule gives exponential growth ending in a power law.",
            "standing": "Lean for unimodular decoupling leaving Lambda_int free (CRY-464); computed negative growth test (CRY-583); open (CRY-356)",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical vacuum energy mechanism and cosmological tick count / expansion history.",
        },
        {
            "row": 33,
            "category": "Cosmology",
            "symbol": "eta_B",
            "name": "Baryon-to-photon ratio",
            "measured": "~6.12(4)e-10 (Planck BBN/CMB; from memory, to be checked)",
            "records": ["CRY-357", "CRY-138", "CRY-461", "CRY-467"],
            "headlines": [],
            "formula": "6x6 sphaleron equilibrium B/(B-L) = (8*N_g + 4*N_H)/(22*N_g + 13*N_H) = 28/79 at (3,1) (CRY-138, Targets); 1+2-step w_0*CP leptogenesis gives crvEpsilon < 0 existence witnesses (CRY-467). No value for eta_B.",
            "standing": "Lean (Targets/parked) for 28/79 sphaleron ratio; Lean for crvEpsilon < 0 witnesses (CRY-467); open (CRY-357)",
            "verdict": "OUT OF REACH",
            "missing": "Dynamical leptogenesis mass scales (M_1, m_tilde_1), reheating temperature, and cosmological dilution.",
        },
        {
            "row": 34,
            "category": "Cosmology",
            "symbol": "Omega_DM / Omega_b",
            "name": "Dark-matter-to-baryon density ratio",
            "measured": "~5.36(8) (Omega_c h^2 ~ 0.120, Omega_b h^2 ~ 0.0224; from memory, to be checked)",
            "records": ["CRY-357", "CRY-135", "CRY-461", "CRY-467", "CRY-587", "CRY-213"],
            "headlines": [],
            "formula": "Candidates formalized: Z_5 hidden SU(5)' & E10 alpha_9 stable DM (CRY-467), Z_5 PQ axion (E/N = 8/3, cold dust scaling sin(mt)/(mt), CRY-135, CRY-461), 48 leftover E8 multiplets (CRY-213), frozen sector hunch (CRY-587). No abundance ratio computed.",
            "standing": "Lean for alpha_9 stability & axion cold-dust scaling (CRY-467, Targets/CRY-135); open (CRY-357)",
            "verdict": "OUT OF REACH",
            "missing": "Dark matter mass, initial misalignment/freeze-out couplings, and dynamical eta_B.",
        },
        {
            "row": 35,
            "category": "Cosmology",
            "symbol": "n_s",
            "name": "Primordial scalar spectral index",
            "measured": "~0.965(4) (Planck; from memory, to be checked)",
            "records": ["CRY-141", "CRY-509", "CRY-491", "CRY-583", "COS-023", "COS-029"],
            "headlines": [],
            "formula": "None. CRY-509 explicitly lists (n_s, r) in Limits as uncomputed; toy EscA & exactFLRWScalarV reach N_e >= 60 in Targets (CRY-141), while CRY-583 finds no tower rule gives inflation ending in a power law.",
            "standing": "Lean (Targets/parked) for toy N_e >= 60 only; n_s itself uncomputed",
            "verdict": "NOT DONE",
            "missing": "Tower-derived inflaton potential, cosmological perturbations, and slow-roll (n_s, r) calculation.",
        },
    ]


def verify_and_run() -> dict[str, Any]:
    records, by_file = load_registry()
    headlines = load_headlines()
    entries = build_census_entries()

    # 1. Verify all cited records and headlines exist
    missing_records: list[tuple[int, str]] = []
    missing_headlines: list[tuple[int, str]] = []
    for entry in entries:
        verified_recs = []
        for rid in entry["records"]:
            if rid not in records:
                missing_records.append((entry["row"], rid))
            else:
                r = records[rid]
                verified_recs.append(
                    {
                        "id": rid,
                        "file": r["_source_file"],
                        "status": r.get("status"),
                        "kind": r.get("kind"),
                        "has_lean": bool(r.get("lean")),
                        "has_target_lean": bool(r.get("target_lean")),
                        "lean_count": len(r.get("lean", [])),
                        "target_lean_count": len(r.get("target_lean", [])),
                        "title": r.get("title", ""),
                    }
                )
        entry["verified_records"] = verified_recs

        verified_hls = []
        for hid in entry["headlines"]:
            if hid not in headlines:
                missing_headlines.append((entry["row"], hid))
            else:
                h = headlines[hid]
                verified_hls.append({"id": hid, "title": h.get("title", ""), "standing": h.get("standing", "")})
        entry["verified_headlines"] = verified_hls

    if missing_records or missing_headlines:
        raise RuntimeError(f"Missing IDs! records={missing_records}, headlines={missing_headlines}")

    # 2. Check CRY-344..CRY-358 + CRY-152 physical constants rung completeness
    summit_ids = ["CRY-152"] + [f"CRY-{n}" for n in range(344, 359)]
    summit_status = {}
    cited_all = {rid for e in entries for rid in e["records"]}
    for sid in summit_ids:
        r = records[sid]
        summit_status[sid] = {
            "status": r.get("status"),
            "kind": r.get("kind"),
            "name": r.get("name"),
            "cited_in_census": sid in cited_all,
        }

    # 3. Keyword cross-check across all jsonl files to catch any missed constants records
    keyword_patterns = {
        "sin^2_theta_W": r"sin\^2\s*\(?theta_W\)?",
        "alpha_s": r"alpha_s",
        "alpha_G": r"alpha_G",
        "theta_QCD": r"theta_QCD",
        "eta_B": r"eta_B",
        "Omega_DM": r"Omega_DM",
        "spectral_index_n_s": r"spectral index|\bn_s\b",
        "Koide": r"\bKoide\b",
        "m_W_over_m_Z": r"m_W\s*/\s*m_Z",
        "m_H_over_m_Z": r"m_H\s*/\s*m_Z",
        "lambda_H": r"lambda_H",
        "CKM": r"\bCKM\b",
        "PMNS": r"\bPMNS\b",
    }
    kw_hits: dict[str, list[str]] = {}
    for kname, pat in keyword_patterns.items():
        rx = re.compile(pat)
        hits = []
        for rid, r in records.items():
            blob = " ".join(str(r.get(field, "")) for field in ("title", "statement", "open", "name"))
            if rx.search(blob):
                hits.append(rid)
        kw_hits[kname] = sorted(hits)

    # 4. Verdict summary counts
    verdict_counts: dict[str, int] = {}
    for e in entries:
        v = e["verdict"]
        verdict_counts[v] = verdict_counts.get(v, 0) + 1

    output = {
        "total_registry_records": len(records),
        "records_by_file": {k: len(v) for k, v in by_file.items()},
        "total_headlines": len(headlines),
        "total_census_rows": len(entries),
        "verdict_counts": verdict_counts,
        "summit_status_CRY152_and_344_to_358": summit_status,
        "keyword_cross_check_hits": kw_hits,
        "entries": entries,
    }
    return output


def format_txt(data: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append("=" * 90)
    lines.append("CENSUS OF DIMENSIONLESS NUMBERS (Batch 3 / A1)")
    lines.append("=" * 90)
    lines.append(f"Registry records parsed: {data['total_registry_records']} across {len(data['records_by_file'])} files")
    lines.append(f"Headlines parsed:        {data['total_headlines']}")
    lines.append(f"Distinct constant rows:  {data['total_census_rows']}")
    lines.append("")
    lines.append("Physical-constant summit records (CRY-152, CRY-344..358):")
    for sid, info in data["summit_status_CRY152_and_344_to_358"].items():
        lines.append(f"  {sid}: status={info['status']}, kind={info['kind']}, cited={info['cited_in_census']} | {info['name']}")
    lines.append("")
    lines.append("Verdict summary counts:")
    for v, c in sorted(data["verdict_counts"].items()):
        lines.append(f"  {c:2d}  {v}")
    lines.append("")
    lines.append("-" * 90)
    lines.append("FULL 35-ROW TABLE")
    lines.append("-" * 90)
    for e in data["entries"]:
        rec_tags = ", ".join(
            f"{vr['id']}[{vr['status']}{'/Lean' if vr['has_lean'] else ''}{'/Tgt' if vr['has_target_lean'] else ''}]"
            for vr in e["verified_records"]
        )
        hl_tags = ", ".join(e["headlines"]) if e["headlines"] else "none"
        lines.append(f"[{e['row']:02d}] {e['category']} | {e['symbol']} ({e['name']})")
        lines.append(f"     Measured: {e['measured']}")
        lines.append(f"     Records:  {rec_tags} | Headlines: {hl_tags}")
        lines.append(f"     Formula:  {e['formula']}")
        lines.append(f"     Standing: {e['standing']}")
        lines.append(f"     Verdict:  {e['verdict']}")
        lines.append(f"     Missing:  {e['missing']}")
        lines.append("")
    lines.append("-" * 90)
    lines.append("KEYWORD CROSS-CHECK HITS IN REGISTRY")
    lines.append("-" * 90)
    for k, hits in data["keyword_cross_check_hits"].items():
        lines.append(f"  {k}: {len(hits)} records -> {', '.join(hits)}")
    return "\n".join(lines) + "\n"


def main() -> None:
    data = verify_and_run()
    txt = format_txt(data)
    (OUT_DIR / "results.txt").write_text(txt, encoding="utf-8")
    (OUT_DIR / "results.json").write_text(json.dumps(data, indent=2), encoding="utf-8")
    print(txt)


if __name__ == "__main__":
    main()
