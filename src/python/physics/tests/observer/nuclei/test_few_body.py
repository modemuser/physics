"""A few nucleons walking on the raster (observer.nuclei.few_body): experiments reproducing runs 2363, 2364 and 2366."""
from __future__ import annotations

import sys

import numpy as np

from physics import config
from physics.observer import si
from physics.observer.nuclei import few_body as F
from physics.tests.targets import expected_failure, run_module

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


# The light nuclei's target (16 Dec): the tolerance is the package's other light-nucleus target's, 2 per cent a binding
# (test_bbn_targets: the deuteron, the triton and helium-3 from the package's own scale). The bindings are read in balls
# one step past light_nuclei's defaults (98, 32, 8), because the defaults have not settled: the next ball raises the
# deuteron 1.2, the triton 2.1 and helium-4 6.4 per cent, more than the tolerance (helium-4 a further 4.1 per cent at
# R2 = 18), so an agreement in the default balls is the small balls', not the solver's answer.
# tolerance: 0.02 (2%), matching test_bbn_targets and smaller than the finite-ball step (2.1% to 6.4%; IAEA error < 2e-7)
LIGHT_TOLERANCE = 0.02
BALLS_PAST_THE_DEFAULTS = {"deuteron": (2, 162), "helium-4": (4, 12), "triton": (3, 50)}


@expected_failure("the ratios are the table's within 2 per cent only in the default balls (98, 32, 8): t/d 3.76, "
                  "He-4/d 12.61; the bindings have not settled there (the next balls raise the deuteron 1.2, the triton "
                  "2.1, helium-4 6.4 per cent, and helium-4 4.1 more at R2 = 18); in the balls (162, 50, 12) He-4/d is "
                  "13.25, 4.2 per cent above the table's 12.72 (t/d 3.79), and it still rises with the ball")
def test_light_nuclei_with_a_quarter_of_the_spin_split() -> None:
    """Target (IAEA ground states, data.iaea): with a quarter of the day's spin split around the SU(4) mean (ansatz
    nucleon_spin_split; run 2367: pull = 30 (1 - s) + s (the day's ground pull), s = 1/4) and the deuteron at
    x_d = 0.88 = 1.244 x_c, the triton's and helium-4's bindings over the deuteron's are the table's (3.81, 12.72) within
    2 per cent each, the bindings read in balls past the defaults (above). Helium-4 first: it fails fast."""
    from physics.data import iaea
    from physics.observer.nuclei import spin_isospin
    pull = {A: spin_isospin.pull_per_pair(A, Z) for A, Z in ((2, 1), (3, 1), (4, 2))}
    b = {name: F.gain(A, X_D_FROM_BINDING * pull[A] / pull[2], r2) for name, (A, r2) in BALLS_PAST_THE_DEFAULTS.items()
         if name != "triton"}
    measured = {"deuteron": iaea.binding(1, 1), "triton": iaea.binding(1, 2), "helium-4": iaea.binding(2, 2)}
    he4 = b["helium-4"] / b["deuteron"]
    assert abs(he4 / (measured["helium-4"] / measured["deuteron"]) - 1) < LIGHT_TOLERANCE, he4
    A, r2 = BALLS_PAST_THE_DEFAULTS["triton"]
    t = F.gain(A, X_D_FROM_BINDING * pull[A] / pull[2], r2) / b["deuteron"]
    assert abs(t / (measured["triton"] / measured["deuteron"]) - 1) < LIGHT_TOLERANCE, t


def test_the_quarter_split_in_the_default_balls() -> None:
    """Guard (the package's own numbers, run 2367): with s = 1/4 and x_d = 0.88, light_nuclei in its default balls
    (98, 32, 8) gives t/d 3.76, He-4/d 12.61, and the spin-zero pair is loose (27/36 of the deuteron's pull, below
    x_c). These are not a hit: the balls have not settled (the target above)."""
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
    assert F.walk_scale(M_N) == (M_N / 30, float(np.sqrt(45)))   # the day (ONE-174)
    x = {A: X_D_AT_THE_SCALE * spin_isospin.pull_per_pair(A, Z) / spin_isospin.pull_per_pair(2, 1) for A, Z in ((2, 1), (3, 1))}
    assert abs(F.gain(2, x[2], 400) * kappa - 2.196) < 0.002
    bt = F.gain(3, x[3], 50) * kappa
    light = F.light_per_unit(float(config.get("alpha_em")), M_N / kappa) * F.mean_inverse_distance(3, x[3], 50) * kappa
    assert abs(bt - 8.334) < 0.003 and abs(bt - light - 7.688) < 0.003


def test_electrons_cannot_merge() -> None:
    """run 2360: deuterium (a place and an electron) on 13 places, kernels free: B by kappa 3.0759, 2.8495, 2.6283;
    with mu = 1/2 on the neutrino part and the rest and the measured proton-electron mass ratio (CODATA): 1.0984, 0.7454"""
    from physics.data import codata
    s = F.region(2)
    r_mp_me = codata.value("proton-electron mass ratio")[0]
    mu_run2360 = (0, 0.5, 0.5)   # floated 8 Dec parameter probed in run 2360 (few_body.binding takes mu explicitly)
    assert [round(F.binding(s, "he", k, 1, (0, 0, 0)), 4) for k in (0, 1, 4)] == [3.0759, 2.8495, 2.6283]
    assert [round(F.binding(s, "he", k, r_mp_me, mu_run2360), 4) for k in (0, 1)] == [1.0984, 0.7454]


def test_octahedral_symmetry_reduces_the_ball_hamiltonian_exactly() -> None:
    """Guard: the 48-element octahedral group O_h preserves the FCC neighbour list NB and every ball(R2). On (2, 18),
    (3, 8), (3, 18), and (4, 8), the sum of orbit sizes equals the full state count, T_red is symmetric, and gain,
    mean_inverse_distance, rms_distance, and scattering_length match the full-space operators to 1e-11."""
    ops = F._oh_group()
    assert len(ops) == 48
    nb_set = set(F.NB)
    for op in ops:
        assert {F._apply_oh(op, d) for d in F.NB} == nb_set
    for A, R2, x in ((2, 18, 0.88), (3, 8, 1.0), (3, 18, 1.0), (4, 8, 1.0)):
        T_full, _P_full = F.hamiltonian(A, R2)
        T_red, _P_red, sizes, _reps = F.hamiltonian_reduced(A, R2)
        assert int(sizes.sum()) == T_full.shape[0], (A, R2)
        assert abs(T_red - T_red.T).max() < 1e-14, (A, R2)
        g_full, v_full = F.ground(A, x, R2)
        g_red, v_red = F.ground_reduced(A, x, R2)
        assert abs(g_red - g_full) < 1e-11, (A, R2, g_red, g_full)
        # Compare mean_inverse_distance and rms_distance against full space
        inv_full = F.inverse_distances(A, R2)
        mid_full = float((v_full ** 2) @ inv_full.mean(axis=1))
        rms_full = float(np.sqrt((v_full ** 2) @ (1.0 / inv_full ** 2).mean(axis=1)))
        inv_red = F.inverse_distances_reduced(A, R2)
        mid_red = float((v_red ** 2) @ inv_red.mean(axis=1))
        rms_red = float(np.sqrt((v_red ** 2) @ (1.0 / inv_red ** 2).mean(axis=1)))
        assert abs(mid_red - mid_full) < 1e-11, (A, R2, mid_red, mid_full)
        assert abs(rms_red - rms_full) < 1e-11, (A, R2, rms_red, rms_full)
    # Scattering length: reduced O_h wedge vs full ball at R2 = 100
    assert abs(F.scattering_length(0.88, 100) - F._scattering_length_full(0.88, 100)) < 1e-11


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
