"""Tests for physics.light.coupling: exact candidate meeting rates (run 2277).

Run: .venv/bin/python -m physics.tests.test_coupling
"""
from __future__ import annotations

from physics.light import coupling

SLOW: list[str] = []


def test_alpha_candidates_exact_values() -> None:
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


def run() -> None:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name)


if __name__ == "__main__":
    run()
