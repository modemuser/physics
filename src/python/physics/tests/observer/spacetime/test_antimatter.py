"""Does antimatter fall? (run 2800). The chapter, targets first, each with its source:

    (a) ALPHA-g: antihydrogen released from a magnetic trap falls towards the Earth with
        (0.75 +- 0.13 (statistical + systematic) +- 0.16 (simulation)) g; no gravity has probability 2.9e-4 and
        repulsive gravity of 1 g is ruled out (Anderson et al., Nature 621, 716 (2023),
        doi:10.1038/s41586-023-06527-1; physics.data.published)             test_antihydrogen_falls_as_alpha_g_measured
                                                                            test_no_gravity_and_repulsion_are_not_the_packages
    (b) The weak equivalence principle (Einstein 1907, 1915; in the package CRY-769 for every mass): the acceleration
        does not depend on what falls, so the antiparticle's is the particle's      test_both_fall_alike_at_every_mass
    (c) CPT: a particle and its antiparticle have the same mass (Lueders 1954, Pauli 1955; on the screen ONE-446):
        the walk's phases come in pairs +-omega at every momentum                   test_every_phase_has_its_opposite

Facts of the package:
    a packet at rest falls with a = g N m / tan m on either branch (the walk's own weight; -> g N for small m,
    matching gravity.walk_fall_speed_sq's 1 - m^2/3)                                test_the_walks_weight
    the conjugate root's mass angle, -m, gives the same phases                      test_the_conjugate_has_the_same_shell
"""
from __future__ import annotations

import math
import sys

from physics.data import published
from physics.observer.spacetime import antimatter as A
from physics.tests.targets import run_module

MASSES = (0.2, 0.5, 0.9)          # mass angles a tick; a known particle's is tiny, these show the walk's own correction


def test_every_phase_has_its_opposite() -> None:
    for m in MASSES:
        for k in ((0.0, 0.0, 0.0), (0.3, 0.1, -0.2), (1.1, 0.7, 0.4)):
            plus, minus = A.branch_phases(k, m)
            assert len(plus) == len(minus) > 0
            assert all(abs(p + q) < 1e-10 for p, q in zip(sorted(plus), sorted(minus, reverse=True))), (m, k)


def test_the_conjugate_has_the_same_shell() -> None:
    for m in MASSES:
        for k in ((0.0, 0.0, 0.0), (0.3, 0.1, -0.2)):
            assert A.shell_distance(k, m) < 1e-10, (m, k)


def test_both_fall_alike_at_every_mass() -> None:
    for m in MASSES:
        matter, anti = A.drop(m, +1), A.drop(m, -1)
        assert matter.acceleration < 0 and anti.acceleration < 0, (m, matter.acceleration, anti.acceleration)
        assert abs(anti.acceleration / matter.acceleration - 1) < 1e-6, (m, anti.acceleration / matter.acceleration)


def test_the_walks_weight() -> None:
    for m in MASSES:
        for branch in (+1, -1):
            d = A.drop(m, branch)
            assert abs(d.acceleration / (-d.g * d.clock * m / math.tan(m)) - 1) < 1e-2, (m, branch, d.acceleration)   # the packet's spread of momenta


def test_antihydrogen_falls_as_alpha_g_measured() -> None:
    row = published.row("alphag_antihydrogen_acceleration")
    sim = published.value("alphag_antihydrogen_simulation_error")
    sigma = math.hypot(float(row.err_plus or 0), sim)
    ours = A.antimatter_over_matter(A.ELECTRON_SIZED)
    assert abs(ours - row.value) < 2 * sigma, (ours, row.value, sigma)


def test_no_gravity_and_repulsion_are_not_the_packages() -> None:
    ours = A.antimatter_over_matter(A.ELECTRON_SIZED)       # the source rules out -1 g and gives 0 g a chance of 2.9e-4
    assert abs(ours) > 0.5 and abs(ours + 1) > 1.5, ours                # neither 0 g nor -1 g


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
