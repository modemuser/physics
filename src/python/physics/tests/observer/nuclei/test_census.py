"""Tests for physics.observer.nuclei.census: CRY-1872/1873 objects under physics.observer.light (run 2279).

Run: .venv/bin/python -m physics.tests.observer.nuclei.test_census
"""
from __future__ import annotations

from physics.observer.nuclei import census as light_nucleus

SLOW: list[str] = []


def test_nucleus_lit_dark_and_transitions() -> None:
    res = light_nucleus.run_light_nucleus_audit()
    c = res["census"]
    assert c["five_places"]["lit"] == 5 and c["five_places"]["dark"] == 0
    assert c["movers"]["lit"] == 0 and c["movers"]["dark"] == 20
    assert c["changer_U2"]["lit"] == 1
    assert c["proton_like"]["lit"] == 10 and c["proton_like"]["dark"] == 0
    assert c["neutron_like"]["lit"] == 0 and c["neutron_like"]["dark"] == 10
    assert c["electron_like"]["lit"] == 10 and c["neutrino_like"]["dark"] == 10
    assert res["closed_four_count"] == 30
    assert res["closed_four_total_charges"] == {"2": 30}
    assert res["diagonal_light_pairs"]["state_changes_among_closed_fours"] == 0
    assert res["single_light_ends"]["closed_four_to_closed_four"] == 0
    assert res["glued_pairs_movers"]["chi_u2_root_count"] == 0
    assert res["glued_pairs_movers"]["single_member_f4_to_f4"] == 0
    assert res["glued_pairs_movers"]["two_member_simultaneous_m_and_neg_m_f4_to_f4"] == 120


def run() -> None:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name)


if __name__ == "__main__":
    run()
