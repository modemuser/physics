"""The icosahedral honeycomb {3,5,3} in E10's lattice (run 2734, CRY-NEW-530).

The modem's part of tests/math/e8/test_honeycomb_in_e10.py (18 Dec: math reads nothing of physics, and a test that reads
the modem stands under tests/modem); the math stays in tests/math/e8/test_honeycomb_in_e10.py."""
from __future__ import annotations

import sys

from physics.math import alphabet
from physics.math.e8 import honeycomb as H
from physics.modem.projection import screen_turns as ST
from physics.tests.targets import expected_failure, run_module
from physics.tests.math.e8.test_honeycomb_in_e10 import HONEYCOMB


def test_the_layered_screen_admits_the_fifth_turn() -> None:
    """Fact (run 2729; de Bruijn): the screen's module (sum n_j s_j, exact in Q(phi) in the basis (s_0, s_1)) is kept
    by the fifth turn: sin^2(turn/5) det g = (2 + phi)/4 det g is a square in Q(phi), g the screen's Gram; the turn's
    matrix in that basis has entries in Q(phi) and maps s_j to s_(j+-1)."""
    assert ST.screen_admits_turn(5)
    R = ST.screen_turn_matrix(5)
    assert R is not None and ST.screen_turn_permutes_shadows(R)


@expected_failure("the {3,5,3} boundary pattern has twenty exact three-fold centres (the seed icosahedron's group "
                  "keeps every ring), but the layered screen admits no third turn: 3/4 det g is not a square in "
                  "Q(phi) (its norm is not a rational square), so no patch of three or more screen points is "
                  "three-fold symmetric (a third turn would need zeta_3 in Q(zeta_5)); the five-fold points agree")
def test_target_the_353_boundary_quasicrystal_is_the_layered_screen() -> None:
    """Target (the brief; BDF sec. VIII 'Penrose-like'): the {3,5,3} honeycomb's boundary quasicrystal is run 2729's
    layered screen (Penrose's vertex set): the screen admits every local turn of the boundary pattern, the fifth and
    the third."""
    assert H.ring_kept_by(HONEYCOMB, H.ring_tiles(HONEYCOMB, layers=1), (0,))
    assert ST.screen_admits_turn(5) and ST.screen_admits_turn(3)


def test_one_layer_is_four_inflations_of_the_screen_in_count() -> None:
    """Target (BDF sec. VIII; Nemeth 2017; run 2729): the {3,5,3} rings grow by phi^8 a layer (rings 92, 4412, 207362:
    ratio within 1e-3); the screen's Sigma acts on the screen plane as phi (its eigenvalue there, x^2 = x + 1) and
    multiplies the count of a two-dimensional pattern by phi^2; so one layer's count factor phi^8 is Sigma^4 in
    count (phi^4 in length), and lambda(Sigma)^8 = phi^8 as numbers (the brief's phi^8 = Sigma^8, as eigenvalues)."""
    lam = ST.sigma_on_screen()
    phi = alphabet.phi()
    assert abs(lam - phi) < 1e-12
    count = lam ** 2
    rings = H.ring_counts_from_bulk(HONEYCOMB, layers=3)
    assert abs(rings[-1] / rings[-2] / count ** 4 - 1) < 1e-3
    assert abs(lam ** 8 - phi ** 8) < 1e-9


@expected_failure("a layer of {3,5,3} vertex completion multiplies the boundary count by phi^8, and Sigma^8 multiplies "
                  "the screen's count by phi^16 (Sigma stretches the plane by phi, the count by phi^2): one layer is "
                  "Sigma^4, not Sigma^8; phi^8 = lambda(Sigma)^8 holds only as eigenvalues")
def test_target_one_layer_is_sigma_to_the_eighth_in_count() -> None:
    """Target (the brief: 'its inflation phi^8 relates to the screen's Sigma as phi^8 = Sigma^8'), read on the
    patterns: one layer of the {3,5,3} boundary multiplies its count as Sigma^8 multiplies the screen's."""
    lam = ST.sigma_on_screen()
    rings = H.ring_counts_from_bulk(HONEYCOMB, layers=3)
    assert abs(rings[-1] / rings[-2] / (lam ** 2) ** 8 - 1) < 1e-3


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
