"""The electron's frames placed on the walk (run 2860): the chapter, written first.

The placement: the machine's tick, acting on the links, gives each frame's landing a period (1 or 2 ticks); a frame is
placed on the walk's states that come back after the same number of steps (phase 0 or pi per step at rest). Put in,
counted: the walk's step keeps step in parity with the machine's tick. Target for the atom: the electron placed
this way holds one spin-one-half doublet, so level n holds 2 n^2 (Pauli 1925).
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.atoms.placement")


def test_the_left_electron_and_the_neutrino_come_back_every_second_tick_the_right_electron_every_tick() -> None:
    """On the links every left electron's landing and every neutrino's has period 2 under the tick (they swap); every
    right electron's landing, two frames e + nu, has period 1."""
    m = _module()
    assert m.landing_periods() == {"left electron": {2}, "neutrino": {2}, "right electron": {1}}


def test_the_walk_at_rest_has_five_states_at_phase_zero_and_three_at_phase_pi_a_hand() -> None:
    """One hand's tick at rest: eigenvalue +1 five times, -1 three times; the mass keeps the two sectors apart."""
    m = _module()
    assert m.sectors_at_rest() == {0: 5, 1: 3}
    assert m.mass_keeps_sectors() < 1e-12


def test_the_pi_sector_is_spin_one() -> None:
    """The walk's own generators on the phase-pi sector (built as on the phase-zero pocket, from the tick's change with
    momentum) give J^2 = 1/2 on all three states: S^2/4 with S = 1, helicities +1, 0, -1 at pi - theta, pi, pi + theta."""
    m = _module()
    assert m.pi_sector_spin() == [0.5, 0.5, 0.5]
    assert abs(m.pi_sector_spin_value() - 1) < 1e-9


def test_one_frame_lands_on_spin_one_two_frames_on_spin_half_twice() -> None:
    """Placed by its period, the left electron (one frame, period 2) lands on the spin-one sector, two states at positive
    energy (helicities +-1); the right electron (two frames, period 1) on the spin-one-half sector, both copies, four."""
    m = _module()
    spin, n = m.placed("left electron")
    assert abs(spin - 1) < 1e-9 and n == 2
    assert m.placed("right electron") == (0.5, 4)


def test_with_mass_the_pi_sector_holds_one_copy() -> None:
    """At small momentum the massive phase-pi states at +-(pi - Theta), cos Theta = cos m cos theta, two each: read
    every second step, one massive copy with the theta law."""
    m = _module()
    assert m.pi_sector_massive_counts() == (2, 2)


def _count() -> str:
    m = _module()
    return (f"placed by its period, the electron's one frame (left, period 2) lands on the walk's spin-one band "
            f"(helicities +1, 0, -1: light's), and its two frames (right, e + nu, period 1) on the spin-one-half "
            f"sector with both copies, {m.placed('right electron')[1]} states: neither is one doublet")


@expected_failure(_count)
def test_target_the_placed_electron_holds_one_doublet_two_n_squared() -> None:
    """The electron's frames, placed by their period, land on exactly one spin-one-half doublet at positive energy:
    level n holds 2, 8, 18, 32 states."""
    m = _module()
    assert m.placed_electron_states() == 2, _count()
    assert [m.states_with_placement(n) for n in range(1, 5)] == [2, 8, 18, 32]


def test_the_placement_counts_its_put_in() -> None:
    m = _module()
    assert m.PUT_IN == ("the walk's step keeps step in parity with the machine's tick",)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
