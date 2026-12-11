#!/usr/bin/env python3
"""Read-only verification script for Batch 3 B8 (StrongAndCosmic).

Checks:
1. Exact status/open_class of cited registry records in registry/results/*.jsonl.
2. Exact rational/closed-form identities already recorded in those entries.
3. Exact Lean theorem names and line numbers in AtlasE8ToE12FormsAndThetaQCDNoGo.lean
   and StrongCP.lean.
"""

from __future__ import annotations

import glob
import json
import re
from fractions import Fraction
from pathlib import Path

from mpmath import mp

mp.dps = 30

ROOT = Path(__file__).resolve().parents[3]
OUT_TXT = Path(__file__).resolve().parent / "results.txt"

CITED_IDS = [
    "CRY-345", "CRY-346", "CRY-355", "CRY-356", "CRY-357",
    "CRY-134", "CRY-135", "CRY-138", "CRY-152", "CRY-155",
    "CRY-156", "CRY-157", "CRY-229", "CRY-243", "CRY-245",
    "CRY-402", "CRY-406", "CRY-435", "CRY-436", "CRY-460",
    "CRY-461", "CRY-464", "CRY-467", "CRY-506", "CRY-521",
    "CRY-522", "CRY-523", "CRY-582", "CRY-583", "CRY-642",
]


def load_registry() -> dict[str, dict]:
    records: dict[str, dict] = {}
    for path in sorted(glob.glob(str(ROOT / "registry" / "results" / "*.jsonl"))):
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                records[rec["id"]] = rec
    return records


def verify_lean_symbols(rel_path: str, symbols: list[str]) -> dict[str, int | None]:
    text = (ROOT / rel_path).read_text(encoding="utf-8").splitlines()
    found: dict[str, int | None] = {sym: None for sym in symbols}
    for idx, line in enumerate(text, 1):
        for sym in symbols:
            if found[sym] is None and re.search(rf"\b(?:theorem|def)\s+{re.escape(sym)}\b", line):
                found[sym] = idx
    return found


def main() -> None:
    lines: list[str] = []
    lines.append("=== B8 StrongAndCosmic Registry & Closed-Form Verification ===")
    lines.append("")

    records = load_registry()
    lines.append(f"Total registry records loaded: {len(records)}")
    lines.append("")
    lines.append("--- 1. Registry Record Statuses ---")
    for cid in CITED_IDS:
        rec = records.get(cid)
        if rec is None:
            lines.append(f"{cid}: MISSING")
            continue
        status = rec.get("status", "?")
        oc = rec.get("open_class", "-")
        title = rec.get("title", rec.get("name", ""))
        if len(title) > 100:
            title = title[:97] + "..."
        lines.append(f"{cid} | status={status} | open_class={oc} | {title}")

    lines.append("")
    lines.append("--- 2. Exact Rational Formulas Already in Cited Records ---")
    b0_qcd = Fraction(11, 3) * 3 - Fraction(2, 3) * 6
    b1 = Fraction(41, 10)
    b2 = Fraction(-19, 6)
    b3 = Fraction(-7, 1)
    B_ratio = (b2 - b3) / (b1 - b2)
    assert b0_qcd == 7
    assert b3 == -b0_qcd
    assert B_ratio == Fraction(115, 218)
    lines.append(f"QCD 1-loop (CRY-155, CRY-435, CRY-436): b0_qcd(3, 6) = {b0_qcd}, b_3 = {b3}, B = (b2-b3)/(b1-b2) = {B_ratio}")

    a_em_v5 = Fraction(16, 1)
    a_3_v5 = Fraction(6, 1)
    e_over_n = a_em_v5 / a_3_v5
    assert e_over_n == Fraction(8, 3)
    lines.append(f"U(1)_v5 PQ anomaly (CRY-435, CRY-436, CRY-461): A_EM = {a_em_v5}, A_3 = {a_3_v5}, E/N = {e_over_n}")

    w_gsm_order = 12
    w_su5p_order = 120
    prod_order = w_gsm_order * w_su5p_order
    assert prod_order == 1440
    lines.append(f"Nelson-Barr Weyl check (CRY-521): |W(G_SM)| = {w_gsm_order}, |W(SU(5)')| = {w_su5p_order}, product = {prod_order}")

    def sphaleron(ng: int, nh: int) -> Fraction:
        return Fraction(8 * ng + 4 * nh, 22 * ng + 13 * nh)

    s_31 = sphaleron(3, 1)
    s_32 = sphaleron(3, 2)
    s_34 = sphaleron(3, 4)
    assert s_31 == Fraction(28, 79)
    assert s_32 == Fraction(8, 23)
    assert s_34 == Fraction(20, 59)
    lines.append(f"6x6 sphaleron B/(B-L) (CRY-138): (3,1)={s_31}, (3,2)={s_32}, (3,4)={s_34}")

    su5p_beta0 = -Fraction(11, 3) * 5
    assert su5p_beta0 == Fraction(-55, 3)
    lines.append(f"Hidden SU(5)' pure-gauge beta (CRY-135, CRY-467): b0 = {su5p_beta0}")

    jarlskog_wit = Fraction(16, 225)
    lines.append(f"Anarchy Jarlskog witness (CRY-157, CRY-506): J = {jarlskog_wit}")

    lines.append("")
    lines.append("--- 3. High-Precision Values from CRY-582 & CRY-583 (mp.dps = 30) ---")
    G0 = mp.gamma(mp.mpf(1) / 4) ** 4 / (4 * mp.pi ** 3)
    G_lat = mp.mpf(24) / (mp.pi ** 2 * (3 * G0 - 1))
    l_P = mp.sqrt(G_lat)
    g_nu_max_sq = G_lat * (mp.pi / 2) ** 2
    lines.append(f"G0 = {mp.nstr(G0, 16)}")
    lines.append(f"G_lattice (CRY-582 candidate d) = {mp.nstr(G_lat, 16)} axis-steps^2")
    lines.append(f"l_P = sqrt(G_lattice) = {mp.nstr(l_P, 16)} axis-steps (tick = {mp.nstr(1/l_P, 16)} t_P)")
    lines.append(f"G * (pi/2)^2 = 6/(3*G0 - 1) = {mp.nstr(g_nu_max_sq, 16)}")

    age_ticks = mp.mpf(2) ** 202
    efolds_age = 202 * mp.log(2)
    lines.append(f"2^202 (CRY-582, CRY-583 guide) = {mp.nstr(age_ticks, 12)} (log10 = {mp.nstr(mp.log10(age_ticks), 10)}, e-folds = {mp.nstr(efolds_age, 10)})")

    def p_lehmer(x: mp.mpf) -> mp.mpf:
        return x**10 + x**9 - x**7 - x**6 - x**5 - x**4 - x**3 + x + 1

    lam_lo = mp.mpf("1.17628")
    lam_hi = mp.mpf("1.17629")
    lam_root = mp.findroot(p_lehmer, mp.mpf("1.1762808"))
    assert p_lehmer(lam_lo) < 0 < p_lehmer(lam_hi)
    lines.append(f"P_Lehmer(1.17628) = {mp.nstr(p_lehmer(lam_lo), 8)}, P_Lehmer(1.17629) = {mp.nstr(p_lehmer(lam_hi), 8)}, root = {mp.nstr(lam_root, 16)}")

    lines.append("")
    lines.append("--- 4. Verified Lean Theorem Line Numbers ---")
    atlas_syms = [
        "discVafaWittenZ",
        "discrete_vafa_witten_unique_theta_zero",
        "wilson_dirac_det_pos",
        "fcc12_parity_involution",
        "wA4_120",
        "wGSM_12",
        "wZ7Grade",
        "W_SU5p_no_Z6xZ7_nelson_barr_involution",
    ]
    atlas_found = verify_lean_symbols("Physics/Billiard/AtlasE8ToE12FormsAndThetaQCDNoGo.lean", atlas_syms)
    for k, v in atlas_found.items():
        assert v is not None, f"Missing {k} in AtlasE8ToE12FormsAndThetaQCDNoGo.lean"
        lines.append(f"AtlasE8ToE12FormsAndThetaQCDNoGo.lean:{v} {k}")

    strongcp_syms = [
        "chevalley_involution_universal",
        "real_mass_det_theta_zero",
        "E8_PQ_higgs_triple_props",
        "U1_v5_PQ_uniqueness",
        "StrongCP_RealChevalleyCP_And_UniqueU1v5_PecceiQuinn",
    ]
    strongcp_found = verify_lean_symbols("Physics/Particles/StrongCP.lean", strongcp_syms)
    for k, v in strongcp_found.items():
        assert v is not None, f"Missing {k} in StrongCP.lean"
        lines.append(f"StrongCP.lean:{v} {k}")

    report = "\n".join(lines) + "\n"
    OUT_TXT.write_text(report, encoding="utf-8")
    print(report, end="")


if __name__ == "__main__":
    main()
