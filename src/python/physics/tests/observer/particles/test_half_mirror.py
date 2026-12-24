"""Where the generations' sqrt2 comes from (run 2918). An EQUATION chapter, written first; no mass ratio in it.

A mirror S is a quarter turn, half of it an eighth turn. Half a mirror and one step of the generations, each there and
back, each counted once:

    sqrt2 C_S = (S^1/2 + S^-1/2) + (e^(i delta) P + e^(-i delta) P^-1)

Targets, established physics: every charged fermion has a mass; a particle and its antiparticle have one mass;
m_W = m_Z cos(theta_W).
"""
from __future__ import annotations

import importlib
import math
import sys

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
ANGLES = (0.0, 0.2, 1.0, 2.5)


def _m():
    return importlib.import_module("physics.observer.particles.half_mirror")


def test_half_a_mirror_there_and_back() -> None:
    """2 on what the mirror leaves, sqrt2 on what it moves, nought on what it reverses; half and half is the mirror"""
    m = _m()
    assert m.there_and_back() == {0: 2.0, 1: round(2 ** 0.5, 9), 2: 0.0}
    assert m.two_halves_make_the_mirror()


def test_on_all_charged_matter_it_is_the_equations_c() -> None:
    """what comes to its other half was moved by the mirror, and there half a mirror there and back is sqrt2"""
    m = _m()
    assert all(m.against_the_equation(s, d) < 1e-9 for s in SECTORS for d in ANGLES)


def test_target_every_charged_fermion_has_a_mass() -> None:
    m = _m()
    assert all(min(m.masses_squared(s, d)) > 1e-9 for s in SECTORS for d in (0.2, 1.0))


def test_target_particle_and_antiparticle() -> None:
    m = _m()
    assert all(abs(a - b) < 1e-9 for s in SECTORS for d in ANGLES
               for a, b in zip(m.masses_squared(s, d), m.masses_squared(s, d, True)))


def test_target_w_and_z_keep_c_off_the_carriers() -> None:
    """with C on them too m_W = m_Z cos(theta_W) fails at every angle the charges can give, nought to a quarter; it
    would hold at cos(delta) = -sqrt2/4 alone"""
    m = _m()
    assert m.w_over_z_miss(None) < 1e-9
    assert min(m.w_over_z_miss(k / 160) for k in range(41)) > 1e-1
    assert m.w_over_z_miss(math.acos(-math.sqrt(2) / 4)) < 1e-9


def test_target_the_neutrinos() -> None:
    """a mirror reverses them, so here C_S is another than C: all three have a mass, neutrino and antineutrino the same"""
    m = _m()
    for d in (0.0, 0.1, 0.2, 0.25):
        a, b = m.neutrinos_squared(d), m.neutrinos_squared(d, True)
        assert min(a) > 1e-9 and max(abs(x - y) for x, y in zip(a, b)) < 1e-9


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
