"""Energy and mass by the machine's own clocks, and each way counts half (run 2941). An EQUATION chapter, written first.

The owner's aim: energy and matter, and how they add up in the particles, in terms of the machine alone: ticks, the clocks of
2, 3 and 5 and the steady part. The machine has no electric charge. Energy had that form (ONE-560); mass stood in mirrors.
And the parts of the equation that go there and back were a sum in one place, a mean in another.

Targets, established physics: photon and gluons are massless (Glashow 1961, Weinberg 1967); m_W^2/m_Z^2 = 5/8 where sin^2 is
3/8 (Georgi, Glashow 1974); a state keeps its size (Born 1926).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
TOL = 1e-7


def _m():
    return importlib.import_module("physics.observer.particles.by_the_clocks")


def _h():
    return importlib.import_module("physics.observer.particles.each_way_half")


def _f():
    from physics.observer.particles import one_formula as F
    return F


# ---- mass in ticks ------------------------------------------------------------------------------------------------------

def test_the_twenty_mirrors_are_ticks_of_the_second_loop() -> None:
    """five rounds of eight, and the day's own mirrors one round of thirty"""
    m = _m()
    assert m.rounds_of_the_twenty() == (8,) * 5
    assert m.rounds_of_the_day() == (30,)


def test_energy_and_mass_are_one_count_over_two_loops() -> None:
    """the squared products with the loop's ticks' mirrors: on all 240 roots"""
    m = _m()
    assert m.energy_is_the_count_over_the_day() and m.mass_is_the_count_over_the_second_loop()


# ---- by the clocks ------------------------------------------------------------------------------------------------------
# w, c, r the parts of a state on the clocks of two, three and five, s the steady part; w and s with their signs

def test_energy_is_every_clocks_turns_in_a_frame() -> None:
    """E = 30 (w^2/2 + c^2/3 + r^2/5 + s^2/30), even less odd ticks p = 2 sqrt15 w s (ONE-560)"""
    m = _m()
    assert m.weights_of_energy() == {"two": 15, "three": 10, "five": 6, "steady": 1}
    assert m.energy_error() < TOL and m.momentum_error() < TOL


def test_each_kind_of_tick_is_one_square_of_two_and_steady() -> None:
    """E +- p = 10 c^2 + 6 r^2 + (sqrt15 w +- s)^2: the clock of two turns over from tick to tick, the steady part does not"""
    assert _m().sides_error() < TOL


def test_mass_by_the_clocks() -> None:
    """8 r^2 + (sqrt5 w + sqrt3 s)^2 on every root, nothing of the clock of three; of an X's pair the mirrors move one, the
    other has its mass from the turn T (all_mirrors, charge_turn)"""
    m = _m()
    assert m.mass_error() < TOL
    assert m.count_of_name("gluon") == {0} and m.count_of_name("X") == {0, 10} and m.count_of_name("W") == {10}


def test_target_photon_and_gluons_are_massless_by_the_clocks() -> None:
    c = _m().carriers_by_the_clocks()
    assert c["photon"] == c["gluon"] == 0 < c["W"] < c["Z"]


def test_target_w_to_z_and_the_angle_by_the_clocks() -> None:
    """the massless direction is where sqrt5 w = -sqrt3 s: its part on the clock of two is 3 of 8"""
    m = _m()
    c = m.carriers_by_the_clocks()
    assert c["W"] / c["Z"] == Fraction(5, 8) and m.photon_on_the_clock_of_two() == Fraction(3, 8)
    f = _f().carrier_masses()
    assert all(abs(f[n] ** 2 - float(c[n])) < TOL for n in ("photon", "gluon", "W", "Z"))


def test_energy_is_no_part_of_mass() -> None:
    """a gluon has the energy 20 and no mass"""
    m = _m()
    assert m.energies("gluon") == {20} and m.count_of_name("gluon") == {0}


def test_a_state_in_a_ticks_own_mirror_is_turned_right_over() -> None:
    """two quarter turns, four squared: only so is the energy a sum over the clocks; the mean over
    the mirror's turn gives two"""
    m = _m()
    assert m.where_the_turn_disagrees() == (60, {2})
    assert not m.the_turns_mean_is_a_sum_over_clocks()


# ---- each way counts half -----------------------------------------------------------------------------------------------

def test_a_state_of_one_generation_keeps_its_size_at_one_half() -> None:
    """the splitting alone; joined again a way counts a quarter in C (test_split_and_join, run 2946). Half of it stays
    with half the mirror, a quarter goes a generation on and a quarter back"""
    h = _h()
    for s in ("leptons", "down"):
        assert h.stays_and_goes(s) == (Fraction(1, 2), Fraction(1, 2)), s


def test_only_the_weight_one_half_does_that_and_the_mirror_has_it() -> None:
    h = _h()
    assert h.weight_that_keeps_a_state() == Fraction(1, 2) == h.weight_in_the_mirror()


def test_matter_is_an_eighth_as_heavy_as_with_one_over_root_two_a_way() -> None:
    from physics.observer.particles import mirror_both_ways as MB
    h = _h()
    for s in SECTORS:
        assert max(abs(64 * x - y) for x, y in zip(h.masses_squared(s), MB.masses_squared(s))) < TOL, s


def test_target_left_and_right_half_have_one_mass() -> None:
    h = _h()
    for s in SECTORS:
        assert max(abs(x - y) for x, y in zip(h.masses_squared(s, 0), h.masses_squared(s, 1))) < TOL, s


def test_the_equation_uses_it() -> None:
    h, f = _h(), _f()
    for s in SECTORS:
        assert max(abs(x * x - y) for x, y in zip(f.masses(s), h.masses_squared(s))) < TOL, s


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
