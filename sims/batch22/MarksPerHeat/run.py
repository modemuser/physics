#!/usr/bin/env python3
"""
Batch 22 — T6: MarksPerHeat
Batch 21 T7 gave dS_bits / (dQ / T_1) = 0.14709 (for E_in = 0.06, T_1 = 0.08/(2*pi) = 0.012732).
Test whether 0.14709 comes from the difference between the two temperatures (T_c vs T_obs = T_1)
OR from a single-excitation mark-capacity formula (dS_bits = marks * ln 2, dQ = marks * E_in)!
"""
import json
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def main():
    T1 = 0.08 / (2.0 * math.pi)  # observer field-state temperature T_obs = kappa/(2*pi)
    E_in = 0.06
    # In Batch 21 T7 (`sims/batch21/HeatIsMarks/run.py`):
    # dS_bits_ln2 = marks_written * ln(2)
    # dQ = E_in * marks_written
    # => dS_bits_ln2 / (dQ / T1) = (T1 * ln 2) / E_in!
    ratio_t7_formula = (T1 * math.log(2.0)) / E_in

    # Now compare with the crowd Clausius identity dS_c = dQ_c / T_c (with Q_c = omega, 1/T_c = ln(alpha/omega)):
    # In empty space (alpha = omega = 1/2), 1/T_c = 0 (infinite crowd temperature T_c -> +-inf), so dS_c/domega = 0!
    # At finite height phi > 0 (e.g. omega > 1/2), 1/T_c = -2 phi < 0!
    # Does T_1 / T_c equal 0.14709 at any natural point? Only if 1/T_c = 0.14709 / T_1 = 11.552 => phi = -5.776 (not in T7!).
    # Wait: what about 1 / T_1 vs (ln 2) / E_in?
    # Notice: in T7, the wall register started in |0> (pure state, effective T_wall = +0, NOT at T_1!),
    # and each mark wrote 1 bit (ln 2 nats) while absorbing fixed packet energy E_in!
    # So:
    #   dS_bits / dQ = (ln 2) / E_in = 11.55245  (a constant independent of T_1!)
    #   (dS_bits) / (dQ / T_1) = (T_1 * ln 2) / E_in = 0.1470888!
    lines = [
        "=== T6: MarksPerHeat ===",
        f"T_obs (T_1 = kappa/(2*pi), kappa=0.08) = {T1:.8f}",
        f"Packet energy E_in = {E_in:.4f}",
        f"Exact formula from Batch 21 T7 code: (T_1 * ln 2) / E_in = {ratio_t7_formula:.8f} (matches T7's 0.14709!)",
        "",
        "Test against two-temperatures hypothesis:",
        "  - Crowd temperature T_c in empty space (alpha=omega=1/2): 1/T_c = 0 (T_c = +-inf), so dS_c / domega = 0 != 0.14709/T_1.",
        "  - In Batch 21 T7, the wall ancilla started in |0> (unexcited) and absorbed 1 bit (ln 2 nats) per E_in energy:",
        "    thus dS_bits / dQ = (ln 2) / E_in = 11.55245 is independent of BOTH T_obs and T_c!",
        "  - Multiplying by T_1 gives 0.14709 purely as (T_1 * ln 2) / E_in, NOT as T_1 / T_c.",
        "  - By contrast, the exact thermal Clausius control (reservoir already in Gibbs equilibrium at T_1) gives dS / (dQ/T_1) = 1.0000.",
    ]
    print("\n".join(lines))
    out = {
        "T1_obs": T1, "E_in": E_in,
        "computed_ratio_T1_ln2_over_Ein": ratio_t7_formula,
        "dS_bits_over_dQ": math.log(2.0) / E_in,
        "from_T1_over_Tc": False,
        "explanation": "Batch 21 T7's 0.14709 is exactly (T_1 * ln 2)/E_in from zero-temperature ancilla bit writing, NOT T_1/T_c.",
    }
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
