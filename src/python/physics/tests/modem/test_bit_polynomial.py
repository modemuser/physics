"""A root's thirty bits as a polynomial (run 2809).

    P_a(z) = sum_(t<30) g_t(a) z^t

P(1) is the day sum, P(-1) the wave of period two; on the circle |z| = 1 it is the modem's carriers; at |z| = 1/2 each
tick weighs half the one before (halvings). Target: the charged leptons' masses from their left and right patterns at
one z the machine has.
"""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.data import pdg
from physics.modem import bit_polynomial as BP
from physics.observer.particles import lepton_patterns as LP
from physics.modem import day_sums
from physics.modem.readout import bits
from physics.math.e8 import ROOTS
from physics.tests.targets import expected_failure, run_module


def test_the_polynomial_at_one_and_at_minus_one() -> None:
    for a in ROOTS[::7]:
        assert BP.value(a, Fraction(1)) == day_sums.day_sum(a)
        assert BP.value(a, Fraction(-1)) == day_sums.alternating_sum(a)


def test_the_right_handed_charged_leptons_are_one_pattern_a_tick_apart() -> None:
    """tau, muon, electron: a bit every fifth tick, from tick 0, 1, 2: P_mu = z P_tau, P_e = z^2 P_tau, and
    P_tau(z) = (1 - z^30)/(1 - z^5); at z = 1/2 the three are 32/31, 16/31, 8/31 less a part in 2^30"""
    e, mu, tau = (LP.pattern(name, -1) for name in ("e", "mu", "tau"))
    assert tau == tuple(int(t % 5 == 0) for t in range(30))
    assert mu == (0,) + tau[:-1] and e == (0, 0) + tau[:-2]
    z = Fraction(1, 2)
    assert BP.of_pattern(tau, z) == (1 - z ** 30) / (1 - z ** 5)
    assert BP.of_pattern(mu, z) == z * BP.of_pattern(tau, z) and BP.of_pattern(e, z) == z * z * BP.of_pattern(tau, z)


def test_the_left_handed_charged_leptons_are_not_one_pattern_delayed() -> None:
    e, mu, tau = (LP.pattern(name, +1) for name in ("e", "mu", "tau"))
    assert BP.is_a_delay_of(tau, mu) and not BP.is_a_delay_of(e, mu) and not BP.is_a_delay_of(e, tau)


def test_left_and_right_meet_on_three_ticks_a_day_four_ticks_apart_between_generations() -> None:
    """the ticks on which a lepton's left and right patterns both carry a bit: three a day, ten ticks apart; the
    electron's from tick 2, the muon's from 6, the tau's from 0: one pattern delayed four ticks from generation to
    generation round the day, so the first meetings are 0, 2, 6: steps of two and of four ticks"""
    meet = {n: tuple(t for t, (a, b) in enumerate(zip(LP.pattern(n, +1), LP.pattern(n, -1))) if a and b)
            for n in ("e", "mu", "tau")}
    assert meet == {"e": (2, 12, 22), "mu": (6, 16, 26), "tau": (0, 10, 20)}


def _measured() -> tuple[float, float]:
    m = [pdg.mass(i).value for i in ("S003", "S004", "S035")]
    return m[1] / m[0], m[2] / m[1]


def _best() -> str:
    mu_e, tau_mu = _measured()
    rule, z, got = LP.nearest_rule_at_a_z_of_the_machine(mu_e, tau_mu)
    return (f"run 2809: of the rules tried at the machine's own z (size 1/2 or 1; angles 0, the half turn, a third, a "
            f"fifth, a tick, 2/9 of a turn, 2/9 radian), the nearest is '{rule}' at z = {z}: muon/electron {got[0]:.3f} "
            f"and tau/muon {got[1]:.3f} against {mu_e:.3f} and {tau_mu:.3f}")


@expected_failure(_best())
def test_target_the_charged_leptons_mass_ratios_from_their_bits_at_one_z() -> None:
    """Target (PDG, data.pdg): muon/electron and tau/muon from the left and right patterns of the three charged
    leptons, by one rule at one z of the machine, each within one per cent"""
    mu_e, tau_mu = _measured()
    rule, z, got = LP.nearest_rule_at_a_z_of_the_machine(mu_e, tau_mu)
    assert abs(got[0] / mu_e - 1) < 0.01 and abs(got[1] / tau_mu - 1) < 0.01


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
