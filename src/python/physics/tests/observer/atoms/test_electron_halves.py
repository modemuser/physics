"""The electron's two halves (run 2856): the chapter, written first.

The seesaw's electron and neutrino as the two halves of an electron, the map between the machine's four links and the
net's four links, and the charge the links read on a walker. Targets: the Higgs-type relation of the electron's two
hands (Weinberg 1967: the electron's mass joins the left doublet (nu, e) to e_R), the left lepton doublet's
hypercharge -1/2 and its two charges 0 and -1 (Glashow 1961; Gell-Mann 1956, Nishijima 1955: Q = T_3 + Y), and, for
the atom, one doublet of the walk the electron and the other the neutrino.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _module():
    return importlib.import_module("physics.observer.atoms.electron_halves")


def test_target_a_right_electron_is_an_electron_and_a_neutrino() -> None:
    """On every one of the thirty pairs of disjoint slots the seesaw's right electron is the electron on one slot plus
    the neutrino on the other, with charges -1 = -1 + 0: the electron's two hands are joined by a neutrino."""
    m = _module()
    pairs = m.right_electron_as_halves()
    assert len(pairs) == 30
    assert all(ok for ok, _ in pairs.values())
    assert {charges for _, charges in pairs.values()} == {(Fraction(-1), Fraction(-1), Fraction(0))}


def test_the_three_partners_are_the_three_disjoint_slots() -> None:
    """A left electron's three right partners (the switches, ONE-580) are its slot's three disjoint slots: the three
    places its neutrino half can sit."""
    m = _module()
    assert m.partners_are_disjoint_slots()


def test_target_the_machines_links_are_the_nets_null_links() -> None:
    """The machine's link form sum c_i d_i - (sum c)(sum d) on the four unit links equals the spacetime product
    of the net's four forward links a (1, d_i / sqrt 3), with a^2 = 3/4 and d_i the net's forward directions, exactly;
    every one of the 24 orders of the four links keeps both, so the map is forced up to the net's own symmetry."""
    m = _module()
    assert m.link_gram_matches_net() == Fraction(3, 4)
    assert m.orders_keeping_both() == 24


def test_the_electron_lands_forward_on_link_four_and_the_neutrino_backward() -> None:
    """The left charged lepton's landing (0, 0, 0, 1) is link four forward; the neutrino's (1, 1, 1, -1) is twice
    link four backward, the backward link being the forward one reflected through the net's time N = (1, 1, 1, 1):
    the doublet's two members are the two directions of one link."""
    m = _module()
    assert m.backward(3) == (Fraction(1, 2),) * 3 + (Fraction(-1, 2),)
    assert m.lepton_landings() == {"electron": (0, 0, 0, 1), "neutrino": (1, 1, 1, -1)}


def test_target_the_charge_on_the_links_of_a_walker_is_minus_one_half_less_half_its_speed_along_link_four() -> None:
    """A walker with velocity v, read on the links per unit link energy, carries Q = -(1 + v . d_4)/2: -1 moving at
    light speed along link four (the electron's landing), 0 against it (the neutrino's), -1/2 at rest: the left lepton
    doublet's hypercharge, its members' charges 0 and -1 (Q = T_3 + Y with T_3 = -v . d_4 / 2)."""
    m = _module()
    assert m.charge_of_velocity((0, 0, 0)) == Fraction(-1, 2)
    d4 = m.FORWARD_UNIT[3]
    assert m.charge_of_velocity(d4) == -1
    assert m.charge_of_velocity(tuple(-x for x in d4)) == 0


def test_the_walks_two_doublets_both_read_minus_one_half_at_rest() -> None:
    """Both massive branches of the walk (omega and theta, ONE-589) have group velocity going to zero at rest, so both
    read Q -> -1/2 on the links: the walk's two doublets sit halfway between electron and neutrino."""
    m = _module()
    for branch in ("omega", "theta"):
        assert abs(m.doublet_charge_near_rest(branch) + 0.5) < 1e-3


def _halves() -> str:
    m = _module()
    got = {b: round(m.doublet_charge_near_rest(b), 4) for b in ("omega", "theta")}
    return (f"the walk's two doublets read {got} on the links near rest: both the doublet's hypercharge -1/2; "
            "the links see T_3 only as speed along link four, which is zero at rest, so they do not tell the "
            "electron's doublet from the neutrino's")


@expected_failure(_halves)
def test_target_one_doublet_of_the_walk_is_the_electron_and_the_other_the_neutrino() -> None:
    """For the atom: of the walk's two doublets (ONE-589) one carries charge -1 (the electron) and the other 0 (the
    neutrino), so only one binds and level n holds 2 n^2 (Pauli 1925)."""
    m = _module()
    readings = sorted(round(m.doublet_charge_near_rest(b), 6) for b in ("omega", "theta"))
    assert readings == [-1.0, 0.0], _halves()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
