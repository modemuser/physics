"""A few nucleons walking on the raster (matter.few_body): experiments reproducing runs 2363, 2364 and 2366."""
from __future__ import annotations

import sys

from physics.matter import few_body as F


def test_two_nucleons_bind_above_the_threshold() -> None:
    """run 2363: the deuteron's threshold x_c = 0.706 (ball R2 = 162)"""
    assert abs(F.threshold(R2=162) - 0.706) < 0.002


def test_the_walk_is_the_free_spread() -> None:
    """with no pull the lowest level of two nucleons tends to zero from above as the ball grows"""
    assert 0 < -F.gain(2, 0.0, 50) < -F.gain(2, 0.0, 18)


def test_light_nuclei_with_the_day_and_w_layer() -> None:
    """run 2364: with the seesaws' ground pulls (54 w deuteron, 30.52 w the rest), x_d = 2: t/d 1.20, He-4/d 3.24"""
    from physics.matter import seesaws
    b = F.light_nuclei(2.0, pull=lambda A, Z: seesaws.ground_pull(A, Z)[0])
    assert abs(b["triton"] / b["deuteron"] - 1.203) < 0.005 and abs(b["helium-4"] / b["deuteron"] - 3.241) < 0.005


def test_light_nuclei_with_su4_exact() -> None:
    """run 2366: every pair pulls the SU(4) mean 30 w; x = 2: t/d 3.85, He-4/d 8.98"""
    b = F.light_nuclei(2.0, pull=lambda A, Z: 30.0)
    assert abs(b["triton"] / b["deuteron"] - 3.85) < 0.01 and abs(b["helium-4"] / b["deuteron"] - 8.98) < 0.01


def test_light_nuclei_with_a_quarter_of_the_spin_split() -> None:
    """run 2367: pull = 30 (1 - s) + s (the day's ground pull), s = 1/4; the deuteron at 1.244 x_c (x_d = 0.88):
    t/d 3.76, He-4/d 12.61 (the table: 3.81, 12.72), the spin-zero pair loose (27/36 of the deuteron's pull, below x_c)"""
    from physics.matter import seesaws
    b = F.light_nuclei(0.88)
    assert abs(b["triton"] / b["deuteron"] - 3.76) < 0.01 and abs(b["helium-4"] / b["deuteron"] - 12.61) < 0.02
    assert 0.88 * seesaws.pull_per_pair(2, 2) / seesaws.pull_per_pair(2, 1) < F.threshold(R2=162)


def test_electrons_cannot_merge() -> None:
    """run 2360: deuterium (a place and an electron) on 13 places, kernels free: B by kappa 3.0759, 2.8495, 2.6283;
    with mu = 1/2 on the neutrino part and the rest and the electron 1836 times lighter: 1.0984, 0.7454"""
    s = F.region(2)
    assert [round(F.binding(s, "he", k, 1, (0, 0, 0)), 4) for k in (0, 1, 4)] == [3.0759, 2.8495, 2.6283]
    assert [round(F.binding(s, "he", k, 1836, (0, 0.5, 0.5)), 4) for k in (0, 1)] == [1.0984, 0.7454]


def main() -> int:
    for t in (test_two_nucleons_bind_above_the_threshold, test_the_walk_is_the_free_spread,
              test_light_nuclei_with_the_day_and_w_layer, test_light_nuclei_with_su4_exact, test_light_nuclei_with_a_quarter_of_the_spin_split,
              test_electrons_cannot_merge):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
