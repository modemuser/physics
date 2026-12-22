"""The generation wheel built in E8 with its signs (run 2887): the chapter, written first.

Run 2886 (ONE-622) read Koide's wheel as T = (the joining) + c P + conj(c) P^-1 with the joinings as 0/1. Here every
piece is taken from E8's signed bracket (math.e8.bracket). The generation cycle P = s_(L1 - L2) s_(L2 - L3), the
reflections in the differences of the generations' left doublets, is lifted into the algebra by Tits's
n_a = exp(ad E_a) exp(ad E_-a) exp(ad E_a) (the bracket's convention [E_a, E_-a] = -H_a), an automorphism carrying
E_b to +- E_(s_a b). A sector's mass matrix from its left generations to its right ones:

    M = Y (1 + c P_L + conj(c) P_L^-1),   Y = ad H restricted,  |c|^2 = 1/2 (the half share),  arg c = the switch's
                                                                  side product of the sector,

with H the sector's Higgs: the one doublet root the electrons and the down quarks join their generations through
(L0 on the set-aside pair), and for the up quarks the P-invariant vector in the span of the doublet roots they join
their generations through. The masses are the squares of M's singular values (the two halves).

Facts: each lift is an automorphism and carries root vectors to signed root vectors of the reflected roots; P keeps
the electrons' Higgs root and carries generations to generations; the sign sigma = P_lift^3 on the left generations
(+1 leaves Koide's phase, -1 shifts it by a sixth of a turn).
Targets (PDG; quarks via quark_angle, windows of phase_power): the leptons' m_mu/m_e and m_tau/m_mu within 1e-4; the
down quarks' and the up quarks' m_2/m_1 and m_3/m_2.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.lifted_wheel")


def test_each_lift_is_an_automorphism_carrying_roots_to_reflected_roots() -> None:
    m = _m()
    for a in m.cycle_roots():
        assert m.lift_is_automorphism(a), a
        assert m.lift_carries_roots(a), a


def test_the_cycle_keeps_the_electrons_higgs_and_carries_generations_round() -> None:
    m = _m()
    assert m.cycle_keeps_higgs()
    for name in ("L", "e", "Q", "u", "d"):
        assert m.cycle_carries_generations(name), name


def test_the_sign_of_the_lifted_cycle_cubed_is_one_number() -> None:
    m = _m()
    assert m.sigma() in (1, -1)


def test_the_up_higgs_is_kept_and_kills_the_cycles_fixed_mode() -> None:
    """A fact of the construction: the up quarks' P-invariant Higgs exists, and its Yukawa's null vector is the
    generation mode the lifted cycle keeps (Koide's heaviest mode for the leptons): one up quark massless."""
    m = _m()
    assert m.higgs_sign("up") == 1
    assert m.up_null_is_the_kept_mode()


def test_target_the_leptons_from_the_lifted_wheel() -> None:
    """Target (PDG): m_mu/m_e and m_tau/m_mu within 1e-4."""
    assert _m().lepton_ratio_miss() < 1e-4, _m().report("leptons")


def _r(sector: str):
    return lambda: _m().report(sector)


@expected_failure(_r("down"))
def test_target_the_down_quarks_from_the_lifted_wheel() -> None:
    m = _m()
    assert m.hits("down"), m.report("down")


@expected_failure(_r("up"))
def test_target_the_up_quarks_from_the_lifted_wheel() -> None:
    m = _m()
    assert m.hits("up"), m.report("up")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
