"""The quarks' phase from the colour-singlet object (run 2892): the chapter, written first.

ONE-627: on the lifted wheel any real cycle-invariant block leaves the ratio of the two lighter masses to the phase
alone; the down quarks' m_s/m_d needs the phase in [0.1551, 0.1577], the up quarks' m_t/m_c in [0.2139, 0.2217]
(lifted_wheel at r = 1). ONE-624 took the phase as the side product of one coloured pair. A mass term is a colour
singlet; the electrons' pair is one (no colour). The same object as a singlet: a generation's left and right roots
of all colours fused, the phase its side product (1 - u^2)/4.

Facts: the singlet's sides for each sector, the same for every generation (leptons 9 : 18, down 105 : 114,
up 15 : 60); for the leptons it is the pair itself (2/9, Koide stays).
Targets: the phase each quark sector needs on the lifted wheel (PDG via quark_angle at one scale, windows of
phase_power): the down quarks' m_s/m_d, the up quarks' m_t/m_c.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.singlet_phase")


def test_the_singlets_sides() -> None:
    m = _m()
    assert m.singlet() == {"leptons": ((9, 18), Fraction(2, 9)), "down": ((105, 114), Fraction(1330, 5329)),
                           "up": ((15, 60), Fraction(4, 25))}


def test_guard_the_leptons_keep_two_ninths() -> None:
    assert _m().singlet()["leptons"][1] == Fraction(2, 9)


@expected_failure(lambda: _m().report("down"))
def test_target_the_down_quarks_m_s_over_m_d_from_the_singlets_phase() -> None:
    m = _m()
    assert m.hits("down"), m.report("down")


@expected_failure(lambda: _m().report("up"))
def test_target_the_up_quarks_m_t_over_m_c_from_the_singlets_phase() -> None:
    m = _m()
    assert m.hits("up"), m.report("up")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
