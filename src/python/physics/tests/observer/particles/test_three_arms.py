"""Proton and neutron as a join of three arms, the three colours (run 2969). An EQUATION chapter, written first; the
owner's: look for the three-way scattering, put it in, and do not forget the neutron.

Targets: the quarks' charges 2/3 and -1/3 (Gell-Mann 1964) in uud and udd; a neutron's decay into a proton and an electron
keeps charge and colour; no quark is seen alone, so a nucleon has no colour.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module

THREE = range(3)


def _m():
    return importlib.import_module("physics.observer.particles.three_arms")


def _times(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in THREE) for j in THREE) for i in THREE)


def _one_less_twice(a):
    return tuple(tuple(int(i == j) - 2 * a[i][j] for j in THREE) for i in THREE)


def test_a_down_quark_is_an_up_quarks_mark_and_an_electron() -> None:
    """on the three ticks, the generations' part left out: a mark of 2 at the colour's tick"""
    m = _m()
    assert m.on_three_ticks("leptons") == {(1, 1, 1)}
    assert m.on_three_ticks("up") == {(-2, 0, 0), (0, -2, 0), (0, 0, -2)}
    assert m.on_three_ticks("down") == {(-1, 1, 1), (1, -1, 1), (1, 1, -1)}


def test_target_nucleons_are_three_marks_and_electrons() -> None:
    """uud and udd: one mark in each colour, and one electron or two; so charges one and nought, and no colour"""
    m = _m()
    assert m.made_of("proton") == {(3, 1)} and m.made_of("neutron") == {(3, 2)}
    assert m.whole_on_three_ticks("proton") == {(-1, -1, -1)} and m.whole_on_three_ticks("neutron") == {(0, 0, 0)}


def test_target_a_neutron_decays_into_a_proton_and_an_electron() -> None:
    assert _m().left_of_the_decay() == {(0, 0, 0)}


def test_target_the_protons_charges_are_the_rule_for_three_arms() -> None:
    """a row for each colour the down quark can have, a column for each colour: 2/3 J - 1, the net's scattering rule"""
    m = _m()
    assert m.table("proton") == m.scattering(3) and _times(m.table("proton"), m.table("proton")) == m.scattering(1, 3)


def test_target_the_neutrons_charges_are_what_the_mean_leaves() -> None:
    """a row for each colour the up quark can have: 1 - J/3, which done twice is done once"""
    n = _m().table("neutron")
    assert n == tuple(tuple(int(i == j) - _m().mean()[i][j] for j in THREE) for i in THREE) and _times(n, n) == n


def test_the_protons_rule_is_the_mirror_made_of_the_neutrons() -> None:
    assert _m().table("proton") == _one_less_twice(_m().table("neutron"))


def test_the_rule_is_no_symmetry_of_e8() -> None:
    """it would keep the charge and turn colour over"""
    assert _m().roots_without_an_image() == 162


def test_what_the_join_takes() -> None:
    """squares over the second loop, the three quarks' less the whole's: a proton's join takes colour only; a neutron's the
    same colour, and all the steady part its quarks have"""
    m = _m()
    assert m.join_takes("proton") == {(0, 64)} and m.join_takes("neutron") == {(16, 64)}


def test_only_in_the_proton_the_shares_add_up_to_the_whole() -> None:
    assert _m().shares_add_up() == ("proton",)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
