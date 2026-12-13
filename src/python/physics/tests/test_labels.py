"""Labels on the machine's outputs, and the dials (physics.labels, 13 Dec)."""
from __future__ import annotations

import sys

from physics import config
from physics import labels as L
from physics.matter import seesaws as S

SLOW: list[str] = []


def test_nucleus_labels_name_the_machines_outputs() -> None:
    """a label is a name on an output: lithium-7 is (7, 3); helium-4's spin is 0, the deuteron's 1"""
    assert L.nucleus("lithium-7") == L.NucleusLabel("lithium-7", 7, 3)
    assert L.nucleus("helium-4").spin() == 0.0 and L.nucleus("deuteron").spin() == 1.0
    assert L.nucleus_name(3, 1) == "triton" and L.nucleus_name(8, 4) == "beryllium-8"


def test_the_deuteron_grain_is_a_body() -> None:
    """the deuteron's grain is one root, the place, and arrives through the screen as a body (CRY-NEW-188)"""
    k, l = S.deuterons()[0]
    assert L.DEUTERON_GRAIN(k, l) == S.place(k, l)
    assert {L.DEUTERON_GRAIN.arrives_as(k, l) for k, l in S.deuterons()} == {"body"}


def test_readings_are_the_measured_reals() -> None:
    assert [r.name for r in L.readings()] == config.measured_reals()


def test_the_walks_scale_is_moved_by_no_setting() -> None:
    """kappa = m c^2/ℸ comes from the day, not a setting; the spin share and the chart's numbers are dials"""
    d = L.dials()
    assert all("walk scale" not in v for v in d.values())
    assert d["nucleon_spin_split"] == ["pull a pair, triton"]
    assert set(n for n, v in d.items() if "chart, carbon-12" in v) == {"helium4_binding", "chart_pair", "chart_count"}


def main() -> int:
    for t in (test_nucleus_labels_name_the_machines_outputs, test_the_deuteron_grain_is_a_body,
              test_readings_are_the_measured_reals, test_the_walks_scale_is_moved_by_no_setting):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
