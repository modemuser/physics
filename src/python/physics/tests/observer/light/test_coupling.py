"""Tests for physics.observer.light.coupling: exact candidate meeting rates (run 2277).

Run: .venv/bin/python -m physics.tests.observer.light.test_coupling
"""
from __future__ import annotations

from physics import config
from physics.observer.light import coupling

SLOW: list[str] = []


def test_alpha_candidates_exact_values() -> None:
    """Exact candidate meeting rates (run 2277): lambda_12 is the largest eigenvalue modulus of the E12 = T(2, 3, 9)
    Coxeter element from e12_coxeter_stretch() (computed from the 12x12 Cartan matrix in float64, hence the 1e-8
    tolerance); C1, C2 and k_meet_chi0 are exact Fraction counts over the 10 left electrons (e_L) and 5 right
    electrons (-chi)."""
    res = coupling.run_alpha_candidates()
    assert abs(float(res["lambda_12"]) - 1.2612309611) < 1e-8
    e_l = res["left_electron_eL"]
    e_r = res["right_electron_neg_chi"]
    assert e_l["root_count"] == 10
    assert e_r["root_count"] == 5
    assert e_l["all_equal_C1"] and e_l["all_equal_C2"] and e_l["all_equal_C3"]
    assert e_r["all_equal_C1"] and e_r["all_equal_C2"] and e_r["all_equal_C3"]
    assert e_l["sample"]["C1_exact"] == "3/16"
    assert e_l["sample"]["C2_exact"] == "0"
    assert e_l["sample"]["k_meet_chi0"] == 18
    assert e_r["sample"]["C1_exact"] == "0"
    assert e_r["sample"]["C2_exact"] == "0"
    assert e_r["sample"]["k_meet_chi0"] == 24


def test_alpha_guide_is_the_ledger_value() -> None:
    """The guide alpha is the ledger's alpha_em and the exact count 3/16 is read against it: C1 / alpha = 25.6942498...
    Pinned to 1e-6 (1 per cent on alpha_em moves alpha^-1 by 1.4 and C1/alpha by 0.26)."""
    res = coupling.run_alpha_candidates()
    assert abs(float(res["alpha_guide"]) * float(res["alpha_guide_inv"]) - 1.0) < 1e-12
    assert abs(float(res["alpha_guide_inv"]) - 1 / config.get("alpha_em")) < 1e-9
    assert abs(float(res["left_electron_eL"]["sample"]["C1_over_guide"]) - 25.694249828249998) < 1e-6


def run() -> None:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name)


if __name__ == "__main__":
    run()
