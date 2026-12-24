"""The atom on the stack (run 2846; observer.atoms.on_the_stack).

A proton, a neutron and an electron are each one frame of the stack: the nucleons as the sums of their three
quarks (observer.particles.hand_pairing.nucleon_sums), the electron as a left-handed charged lepton root. Targets
are established: the free neutron decays to a proton, an electron and an antineutrino, keeping charge; hydrogen is
neutral and colourless; an electron and a proton stay together by passing light between them; hydrogen's states
form Rydberg's ladder.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.observer.atoms import on_the_stack as A
from physics.modem.stack import halves_apart as HA
from physics.modem.stack import halves_charge as HC
from physics.observer.dictionary import sorts
from physics.modem.stack import own_turn as OT
from physics.modem.stack import photon_passed as PP
from physics.modem.stack import ring_five as RF
from physics.tests.targets import expected_failure, run_module

ROOTS = set(HC.roots())
ZERO = (0,) * 8


def test_the_nucleons_are_frames_of_light_s_kinds() -> None:
    """Every proton the dictionary builds adds to one root: a left-handed charged lepton frame of charge +1, going
    3 levels a day; all ten such frames occur, each the opposite of one electron. Every neutron adds to a
    neutrino frame going 3 levels a day. The electron goes -3. The nucleons are made of the frames light's halves
    are made of."""
    protons, neutrons, electrons = A.protons(), A.neutrons(), A.electrons()
    assert len(protons) == len(neutrons) == len(electrons) == 10
    assert sorted(protons) == sorted(tuple(-x for x in e) for e in electrons)
    for p in protons:
        assert sorts.NAMES[HC.sort_of(p)] == "left-handed charged lepton" and HC.product(HC.charge_thrice(), p) == 3
        assert OT.levels_a_day(p) == 3
    for n in neutrons:
        assert sorts.NAMES[HC.sort_of(n)] == "neutrino" and OT.levels_a_day(n) == 3
    assert {OT.levels_a_day(e) for e in electrons} == {-3}


def test_target_the_free_neutron_decays_to_a_proton_an_electron_and_a_neutrino() -> None:
    """Target (established: n -> p + e + antineutrino, charge kept). For a neutron, a proton and an electron, the
    rest n - p - e is a root in 310 of the 1000 choices, and then always a neutrino frame (charge 0, 3 levels a
    day: what the electron takes down the stack it brings back up). Every neutron has such a decay."""
    rests = Counter()
    for n in A.neutrons():
        found = 0
        for p in A.protons():
            for e in A.electrons():
                x = A.decay_rest(n, p, e)
                if x in ROOTS:
                    rests[(sorts.NAMES[HC.sort_of(x)], OT.levels_a_day(x), HC.product(HC.charge_thrice(), x))] += 1
                    found += 1
        assert found
    assert rests == {("neutrino", 3, 0): 310}


def test_target_hydrogen_is_neutral_and_one_tenth_of_it_is_a_half_of_light() -> None:
    """Target (established: hydrogen is neutral and colourless). A proton and an electron add to nothing (10 of
    100), a neutral ring root carrying one corner to another (60), or a colourless chargeless vector of length
    squared 4 (30) (as ONE-556). When they add to nothing the two are a frame and its opposite: a half of light,
    whose day is thirty zeros."""
    kinds = Counter()
    for p in A.protons():
        for e in A.electrons():
            h = A.hydrogen(p, e)
            assert HC.product(HC.charge_thrice(), h) == 0 and len(set(RF.address(h)[:3])) == 1
            kinds["nothing" if h == ZERO else (sorts.NAMES[HC.sort_of(h)] if h in ROOTS else HC.product(h, h))] += 1
    assert kinds == {"nothing": 10, "neutral ring root": 60, 4: 30}


def test_alone_the_electron_and_the_proton_drift_apart_six_levels_a_day() -> None:
    """Left alone, the proton goes 3 levels up the stack a day and the electron 3 down: their gap grows by six
    every day and never comes back."""
    for p in A.protons()[::3]:
        for e in A.electrons()[::3]:
            gaps = A.gaps(p, e, 300)
            assert all(gaps[30 * (d + 1)] - gaps[30 * d] == 6 for d in range(10))


def test_target_light_from_the_proton_to_the_electron_holds_the_atom() -> None:
    """Target (established: hydrogen is held by light passing between electron and proton). A photon of three
    levels passed from the proton to the electron once a day brings both back: the same two frames at the same
    levels every day, for every proton and electron. Three levels a day is one level every turn of the
    electron's own clock (ten ticks)."""
    for p in A.protons():
        for e in A.electrons():
            assert A.held_a_day(p, e) == ((p, 0), (e, 0))
    e = A.electrons()[0]
    assert OT.period(e) == 10 and 30 // OT.period(e) == abs(OT.levels_a_day(e))


def _no_ladder() -> str:
    return ("held by light the atom is the same two frames at any gap: every whole number of levels can be held, "
            "and nothing in the levels singles out a ladder; how often the two sit at one level in a day depends "
            "on the gap's parity and on the pair, with no 1 / n^2 in it")


@expected_failure(_no_ladder)
def test_target_the_held_atom_s_states_are_rydberg_s_ladder() -> None:
    """Target (established: hydrogen's states have energies -R / n^2): the gaps at which the atom can be held
    form a ladder whose spacing falls as 1 / n^2."""
    p, e = A.protons()[0], A.electrons()[0]
    assert A.ladder(p, e) is not None, _no_ladder()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
