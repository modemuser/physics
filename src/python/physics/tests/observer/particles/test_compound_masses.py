"""The charged-lepton masses as a composite (run 2880): the chapter, written first.

Koide's form sqrt m_k = M (1 + sqrt2 cos(delta + k turn/3)) is several pieces composed, each with its own source:
the count three (the switches: a left electron's three partners, ONE-611, ONE-613); the wheel's cycle with equal hops
(the labels' S3 on the partners, the tick giving only its sense, ONE-612); the amplitude sqrt2 (the event of two's half
share, koide_table, CRY-664); the phase delta (the fused pair's side product 2/9 rad, ONE-375), whose sign needs a
reading that tells P from P^-1; and the square, which blows the small ladder of sqrt m (steps 14 and 4.1) up to the
masses (207 and 16.8). Each piece is tested alone, then their composition.

Targets (PDG, data.pdg S003, S004, S035): m_mu/m_e and m_tau/m_mu.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.compound_masses")


def test_the_wheel_at_zero_phase_has_the_brackets_shape() -> None:
    """With the phase off the wheel gives two equal values and one apart; the bracket on three of reading A's
    families gives (l, l, 0) for any doublet values (ONE-614): both one equal pair."""
    m = _m()
    assert m.equal_pairs(m.wheel(0)) == 1
    assert all(m.equal_pairs(m.bracket_three(seed)) == 1 for seed in range(10))


def test_a_mirror_symmetric_reading_switches_the_phase_off() -> None:
    """The mirror carries P to P^-1, so the wheel at delta to the wheel at -delta; their average has arg c = 0."""
    m = _m()
    assert abs(m.mirror_averaged_phase(Fraction(2, 9))) < 1e-12


def test_a_whole_turn_round_the_loop_leaves_the_shape() -> None:
    """The tick's loop round the three partners lasts one day (ONE-612): a phase that is a fraction of a turn, a
    multiple of turn/3, only renames k; the wheel at turn/3 has the zero-phase shape."""
    m = _m()
    assert m.equal_pairs(m.wheel_turns(Fraction(1, 3))) == 1


def test_the_partners_are_equally_far_apart() -> None:
    """Equal hops: the three partners' Gram is 2 on the diagonal and 1 off it, for every left electron."""
    m = _m()
    assert all(m.partner_gram(a) == ((2, 1, 1), (1, 2, 1), (1, 1, 2)) for a in m.electrons())


def test_the_amplitude_is_the_event_of_twos_half_share() -> None:
    m = _m()
    assert m.amplitude_squared() == Fraction(1, 2) and abs(m.koide_q(m.wheel(Fraction(2, 9))) - 2 / 3) < 1e-12


def test_the_tick_gives_the_phase_its_sign() -> None:
    """The first return of the ring step goes round the partners one way: P or P^-1 for each left electron.
    Found: P^-1 for all ten (a single sense, as an arrow should)."""
    m = _m()
    assert {m.arrow_sign(a) for a in m.electrons()} == {-1}


def test_target_the_composition_gives_the_lepton_ratios() -> None:
    """Target (PDG): m_mu/m_e and m_tau/m_mu within 1e-4, the pieces each from its own source: three partners, the
    cycle P with the tick's sense, amplitude^2 the half share, the phase the side product 2/9 with the tick's sign,
    and the square."""
    m = _m()
    assert m.composed_ratio_miss() < 1e-4


def _phase() -> str:
    return _m().why_not_the_partners_phase()


def test_two_halves_in_one_sense_give_the_square() -> None:
    """The square read as the electron's two halves (the owner's picture; a guess at what the square means): each half
    turns the wheel T, the mass is M = T_1 T_2^dagger. Same sense: T T^dagger, the masses |lambda_k|^2, Koide's
    square."""
    m = _m()
    same = m.halves_mass(Fraction(2, 9), -1, -1)
    assert all(abs(x - y * y) < 1e-12 for x, y in zip(same, m.wheel(Fraction(2, 9))))


def test_a_mirrored_half_gives_two_plus_one() -> None:
    """Opposite senses: T T-bar, the masses lambda_k lambda_-k: one equal pair, the bracket's shape again."""
    m = _m()
    assert m.equal_pairs(m.halves_mass(Fraction(2, 9), 1, -1)) == 1


def test_the_conjugate_half_runs_in_the_same_sense() -> None:
    """The second half (the CP images of the partners) goes round in the first half's sense, P^-1, for all ten: the
    tick is linear (W(-x) = -W(x)), so CP keeps the sense; a parity mirror would reverse it."""
    m = _m()
    assert {m.half_senses(a) for a in m.electrons()} == {(-1, -1)}


def test_target_the_square_is_the_two_halves() -> None:
    """Target: the square from the machine: the masses of the two halves, each half's sense read on the switches,
    equal the wheel's squares, and give PDG's m_mu/m_e and m_tau/m_mu within 1e-4."""
    m = _m()
    assert m.square_from_the_hands() and m.halves_ratio_miss() < 1e-4


@expected_failure(_phase)
def test_target_the_phase_from_the_switches_own_reading() -> None:
    """Target: the phase 2/9 rad read on the switches themselves (the side product of the partners' own sides), not
    the joined Dirac pairs' census."""
    m = _m()
    assert m.phase_read_on_the_partners() == Fraction(2, 9), _phase()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
