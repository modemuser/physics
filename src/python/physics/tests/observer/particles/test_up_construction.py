"""The up quark, constructed (run 2886): the chapter, written first.

Why Koide's form holds for the leptons, piece by piece (ONE-615, ONE-616): the generation wheel is the circulant
T = d 1 + c P + conj(c) P^-1 on the three generations; the diagonal is the joining (a right electron joins its own
generation's left electron: the identity, ONE-614), the hops c come from the name-keeping cycle P of the generations,
|c|^2 = 1/2 the event of two's half share, arg c the switch's side product, and the mass is the square (two halves).

The up quark's pieces: its joining is J - I on the generations (ONE-614), and since u and Q both sit on single ring
places its joining is J - I on all five places; the generation cycle fixes the set-aside places 0 and 4. Built:
  A  on the generations: T = J_join + c P + conj(c) P^-1, J_join = I (leptons, down) or J - I (up);
  B  on the five places (up only, the one square place-by-place sector): T = (J - I)_5 + c P + conj(c) P^-1, P the
     generation cycle fixing 0 and 4; the up quarks are the three values whose vectors lie mostly on the generation
     places, the other two reported as what they are.
  C  added after reading the signed joins (E8's bracket, generations.lepton_coupling): the electrons and the down
     quarks join their generations through ONE doublet root, the neutral L on the set-aside pair {0, 4}; the up
     quarks take its conjugate, L-bar on {0, 4} (the Standard Model's conjugate Higgs), which joins only the
     set-aside places (Q_0 with u_4, Q_4 with u_0): the up's joining on the generations is zero, T = c P + conj(c)
     P^-1, Koide's wheel with no centre. A and B sum the ten roots the up joins through with every vev one, which
     is a choice; C makes none.
The phase is each sector's switch side product (2/9; 650/2601; 546/2209), r from the half share; the masses
|lambda^2 + kappa lambda^3|, kappa = triality^2 (ONE-618), lambda the values of T.

Targets (PDG; quarks via quark_angle, windows of phase_power): the leptons' ratios within 1e-4 (A with the identity
is Koide's form); the up quarks' m_c/m_u and m_t/m_c from A; from B; with B, no light state beyond the three.
Facts: the joinings are I and J - I; A with the identity is the electron's circulant of compound_masses.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.up_construction")


def test_a_with_the_identity_is_the_electrons_circulant() -> None:
    import numpy as np
    from physics.observer.particles import compound_masses as CM
    m = _m()
    assert np.allclose(m.generation_wheel("leptons"), CM._circulant(m.phase("leptons")))


def test_the_five_place_up_joining_is_every_other_place() -> None:
    import numpy as np
    m = _m()
    assert np.array_equal(m.five_place_joining(), np.ones((5, 5)) - np.eye(5))


def test_target_the_leptons_from_construction_a() -> None:
    """Target (PDG): m_mu/m_e and m_tau/m_mu within 1e-4."""
    assert _m().lepton_ratio_miss() < 1e-4


def _r(which: str):
    return lambda: _m().report(which)


@expected_failure(_r("A"))
def test_target_the_up_quarks_from_construction_a() -> None:
    m = _m()
    assert m.hits("A"), m.report("A")


@expected_failure(_r("B"))
def test_target_the_up_quarks_from_construction_b() -> None:
    m = _m()
    assert m.hits("B"), m.report("B")


@expected_failure(_r("B"))
def test_target_no_light_state_beyond_the_three_up_quarks() -> None:
    """Target (no new particles): with B, the two states beyond the three are heavier than the top."""
    m = _m()
    assert m.extra_heavier_than_top(), m.report("B")


def test_the_electron_and_the_down_join_their_generations_through_one_doublet_root() -> None:
    m = _m()
    assert m.doublet_roots("leptons") == m.doublet_roots("down") == {("L", "0", (0, 4))}


def test_the_conjugate_doublet_joins_only_the_set_aside_places() -> None:
    m = _m()
    assert m.conjugate_joins() == {(0, 4), (4, 0)}


@expected_failure(_r("C"))
def test_target_the_up_quarks_from_construction_c() -> None:
    m = _m()
    assert m.hits("C"), m.report("C")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
