"""The lift of the lightest mode (run 2891): the chapter, written first.

ONE-626: both quark sectors miss in the lightest mode on the lifted wheel (the up quark massless, the down quark about
three times too light), a near-cancellation no dressing of order one undoes. Built here: one field of E8,
Phi = E_h + sum over colours of S_c (the Higgs vector of lifted_wheel and the coloured field the cycle keeps,
colour_cube, each S_c = sum w (E_k + E_-k), unit weights as in the Tits lift), acting as the group element
exp(ad Phi). The mass block is the left-to-right block of exp(ad Phi) on one colour, times the wheel
W = 1 + c P + conj(c) P^-1 at the electrons' phase 2/9. Third order holds the loop on either leg and the new path
Q_i -> d-bar_j -> Q-bar_j -> d_m with the Higgs inside the loop; all orders are kept.

Facts: the block is cycle-invariant, so the ratio of the two lighter wheel modes is the phase's alone (the down's
m_s/m_d, the up's m_t/m_c); the block is colour-blind (the three colour blocks agree up to sign); for the leptons it is the Yukawa itself
(no coloured field, (ad E_h)^2 vanishes on L), so Koide stays (a guard).
Targets (PDG via quark_angle at one scale, windows of phase_power): the down quarks' m_s/m_d and m_b/m_s; the up
quarks' m_c/m_u and m_t/m_c.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.group_lift")


def test_the_block_is_colour_blind() -> None:
    m = _m()
    assert m.colour_blocks_agree("down") and m.colour_blocks_agree("up")


def test_guard_the_leptons_block_is_the_yukawa_and_koide_stays() -> None:
    m = _m()
    assert m.lepton_block_is_the_yukawa()
    assert m.lepton_ratio_miss() < 1e-4


def test_the_block_is_cycle_invariant_and_keeps_the_lighter_ratio() -> None:
    """a real cycle-invariant block a + b P + c P^-1 gives the two lighter wheel modes (P's eigenvalues omega and
    conj(omega)) complex-conjugate factors of one modulus: their ratio is the phase's alone"""
    m = _m()
    assert m.block_is_cycle_invariant("down") and m.block_is_cycle_invariant("up")
    assert abs(m.ratios("down")[0] / m.bare_ratios()[0] - 1) < 1e-9
    assert abs(m.ratios("up")[1] / m.bare_ratios()[0] - 1) < 1e-9


@expected_failure(lambda: _m().report("down"))
def test_target_the_down_quarks() -> None:
    m = _m()
    assert m.hits("down"), m.report("down")


@expected_failure(lambda: _m().report("up"))
def test_target_the_up_quarks() -> None:
    m = _m()
    assert m.hits("up"), m.report("up")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
