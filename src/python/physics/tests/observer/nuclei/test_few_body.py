"""A few nucleons walking on the raster (observer.nuclei.few_body): experiments reproducing runs 2363, 2364 and 2366."""
from __future__ import annotations

import sys

import numpy as np

from physics import config
from physics.observer import si
from physics.observer.nuclei import few_body as F

# measured, passed in here only: the nucleons' mean rest energy m c^2 (CODATA 2022, MeV) and hbar c (MeV fm)
M_N = F.nucleon_rest_energy()
HBAR_C = si.hbar_c("MeV", "fm")
B_D = config.get("deuteron_binding")   # the deuteron's binding (IAEA, data.iaea), the setting observer.nuclei.chart reads


# Two deuteron strengths, two readings, kept apart on purpose (shake 2 found them as two bare literals, 13 Dec):
X_D_FROM_BINDING = 0.88   # runs 2367 to 2370: kappa set by the deuteron's binding B_D at this strength
X_D_AT_THE_SCALE = 7 / 8  # run 2371: kappa = m c^2/24 fixed by the walk; 7/8 the strength there (run 2388: 0.908 at m c^2/ℸ)

def test_two_nucleons_bind_above_the_threshold() -> None:
    """run 2363: the deuteron's threshold x_c = 0.706 (ball R2 = 162)"""
    assert abs(F.threshold(R2=162) - 0.706) < 0.002


def test_the_walk_is_the_free_spread() -> None:
    """with no pull the lowest level of two nucleons tends to zero from above as the ball grows"""
    assert 0 < -F.gain(2, 0.0, 50) < -F.gain(2, 0.0, 18)


def test_light_nuclei_with_the_day_and_w_layer() -> None:
    """run 2364: with the seesaws' ground pulls (54 w deuteron, 30.52 w the rest), x_d = 2: t/d 1.20, He-4/d 3.24"""
    from physics.observer.nuclei import spin_isospin
    b = F.light_nuclei(2.0, pull=lambda A, Z: spin_isospin.ground_pull(A, Z)[0])
    assert abs(b["triton"] / b["deuteron"] - 1.203) < 0.005 and abs(b["helium-4"] / b["deuteron"] - 3.241) < 0.005


def test_light_nuclei_with_su4_exact() -> None:
    """run 2366: every pair pulls the SU(4) mean 30 w; x = 2: t/d 3.85, He-4/d 8.98"""
    b = F.light_nuclei(2.0, pull=lambda A, Z: 30.0)
    assert abs(b["triton"] / b["deuteron"] - 3.85) < 0.01 and abs(b["helium-4"] / b["deuteron"] - 8.98) < 0.01


def test_light_nuclei_with_a_quarter_of_the_spin_split() -> None:
    """run 2367: pull = 30 (1 - s) + s (the day's ground pull), s = 1/4; the deuteron at 1.244 x_c (x_d = 0.88):
    t/d 3.76, He-4/d 12.61 (the table: 3.81, 12.72), the spin-zero pair loose (27/36 of the deuteron's pull, below x_c)"""
    from physics.observer.nuclei import spin_isospin
    b = F.light_nuclei(X_D_FROM_BINDING)
    assert abs(b["triton"] / b["deuteron"] - 3.76) < 0.01 and abs(b["helium-4"] / b["deuteron"] - 12.61) < 0.02
    assert X_D_FROM_BINDING * spin_isospin.pull_per_pair(2, 2) / spin_isospin.pull_per_pair(2, 1) < F.threshold(R2=162)


def test_light_between_the_protons_of_helium_3() -> None:
    """run 2368: with kappa from the deuteron (B_d from the IAEA table at x_d = 0.88) and m c^2 = M_N (CODATA, measured, passed in
    here, never inside the package), the raster unit is 1.267 fm and the light of helium-3's proton pair is 0.655 MeV:
    helium-3 7.700 MeV against the triton's 8.355 (the table: 7.718, 8.482)"""
    from physics import config
    from physics.observer.nuclei import spin_isospin
    x = {A: X_D_FROM_BINDING * spin_isospin.pull_per_pair(A, Z) / spin_isospin.pull_per_pair(2, 1) for A, Z in ((2, 1), (3, 1))}
    kappa = B_D / F.gain(2, x[2], 98)
    assert abs(np.sqrt(3 * HBAR_C ** 2 / (2 * M_N * kappa)) - 1.267) < 0.001
    light = F.light_per_unit(float(config.get("alpha_em")), M_N / kappa) * F.mean_inverse_distance(3, x[3], 32) * kappa
    assert abs(light - 0.655) < 0.002
    assert abs(F.gain(3, x[3], 32) * kappa - light - 7.700) < 0.005


def test_scattering_lengths() -> None:
    """run 2370: at the deuteron's pull x = 0.88 the scattering length is 4.301 u (5.45 fm with u = 1.267 fm; measured
    5.42); the open threshold, where 1/a crosses zero, lies between x = 0.64 and 0.66 (not the ball's 0.707)"""
    assert abs(F.scattering_length(X_D_FROM_BINDING, 400) - 4.301) < 0.002
    assert F.scattering_length(0.64, 400) < 0 < F.scattering_length(0.66, 400)


def test_the_deuteron_spreads_as_its_pull_weakens() -> None:
    """run 2370 (few_body.rms_distance): the two nucleons' rms distance sqrt<|r_12|^2> in units of u, in a ball of
    R2 = 98: 2.87 u at the deuteron's pull x = 0.88 (3.63 fm with u = 1.267 fm), larger toward the threshold (3.61 u
    at x = 0.75), both well inside the ball."""
    near, far = F.rms_distance(2, X_D_FROM_BINDING, 98), F.rms_distance(2, 0.75, 98)
    assert abs(near - 2.868) < 0.002
    assert near < far < np.sqrt(98) / 2


def test_the_scale_without_the_deuterons_pin() -> None:
    """run 2371: kappa = m c^2/24 (u = 6 hbar/(m c), passed as per=24; the package now uses the day, m c^2/ℸ): at x_d = 0.875 with s = 1/4 the deuteron
    binds 2.196 MeV, the triton 8.334, helium-3 7.688 (measured 2.225, 8.482, 7.718)"""
    from physics import config
    from physics.observer.nuclei import spin_isospin
    kappa, n = F.walk_scale(M_N, per=24)
    assert abs(kappa - M_N / 24) < 1e-12 and n == 6
    assert F.walk_scale(M_N) == (M_N / 30, float(np.sqrt(45)))   # the day (CRY-NEW-174)
    x = {A: X_D_AT_THE_SCALE * spin_isospin.pull_per_pair(A, Z) / spin_isospin.pull_per_pair(2, 1) for A, Z in ((2, 1), (3, 1))}
    assert abs(F.gain(2, x[2], 400) * kappa - 2.196) < 0.002
    bt = F.gain(3, x[3], 50) * kappa
    light = F.light_per_unit(float(config.get("alpha_em")), M_N / kappa) * F.mean_inverse_distance(3, x[3], 50) * kappa
    assert abs(bt - 8.334) < 0.003 and abs(bt - light - 7.688) < 0.003


def test_electrons_cannot_merge() -> None:
    """run 2360: deuterium (a place and an electron) on 13 places, kernels free: B by kappa 3.0759, 2.8495, 2.6283;
    with mu = 1/2 on the neutrino part and the rest and the electron 1836 times lighter: 1.0984, 0.7454"""
    s = F.region(2)
    assert [round(F.binding(s, "he", k, 1, (0, 0, 0)), 4) for k in (0, 1, 4)] == [3.0759, 2.8495, 2.6283]
    assert [round(F.binding(s, "he", k, 1836, (0, 0.5, 0.5)), 4) for k in (0, 1)] == [1.0984, 0.7454]


def main() -> int:
    for t in (test_two_nucleons_bind_above_the_threshold, test_the_walk_is_the_free_spread,
              test_light_nuclei_with_the_day_and_w_layer, test_light_nuclei_with_su4_exact, test_light_nuclei_with_a_quarter_of_the_spin_split,
              test_light_between_the_protons_of_helium_3, test_scattering_lengths, test_the_deuteron_spreads_as_its_pull_weakens,
              test_the_scale_without_the_deuterons_pin,
              test_electrons_cannot_merge):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
