"""Coulomb from the net: relativity falls out of the walk, and what the net's core costs at the real alpha (run 2536).

The atom on the net (observer.atoms.on_the_net, run 1933) binds a walker of mass angle m to a heavy place by -g K(r), K the net's
own Green function (K -> 1/(pi r); Gauss's pi/2 through every shell, run 2534). The 1/r is the net's; g stands for alpha.

The walk's dispersion, cos(omega + m) = cos m cos qx cos qy cos qz, expanded along a link direction:

    omega = q^2/(2 t) - q^4 (1/(24 t) + 1/(8 t^3)) + O(q^6),    t = tan m.

So the slow mass is M = t, light runs at c = 1 step a tick (the -q^4/(8 M^3 c^2) of relativity), the electron's reduced
Compton length is lambda_C = 1/t steps, alpha = g/pi, and a_B = lambda_C/alpha = 1/(t alpha). The rest of the q^4 is
the net's own (the cubic net's anisotropy), as is the core of K where it leaves 1/(pi r).

The ground on the net lies deeper than Bohr's by delta_1s = E_1s/E1c - 1 -> C(m)/a_B^2, with

    C(m) = 5/(4 t^2) + C_lat,

the first term relativity (<q^4> = 5/a_B^4 in the 1s: the spinless relativistic 5 alpha^2/4, Klein and Gordon's), the
second the net's, the same at every m. At the real alpha

    delta_1s = 5 alpha^2/4 + C_lat alpha^2 tan^2 m:

relativity's share is fixed; the net's falls with the step. Hydrogen's s levels, met by the lens plus Lamb to half a per
cent of the 1s Lamb shift (runs 2458, 2467; CRY-NEW-259), bound the net's share, hence tan m: a step is at most a
small fraction of the electron's reduced Compton length.
"""
from __future__ import annotations

import math

from physics.math import alphabet
from physics.data import codata
from physics.observer.atoms import lamb, on_the_net


def slow_mass(m: float) -> float:
    """M = tan m: the walk's dispersion is q^2/(2 tan m) at small q"""
    return math.tan(m)


def dispersion_along_a_link_direction(q: float, m: float) -> float:
    """omega(q, 0, 0) = arccos(cos m cos q) - m: the walk's own dispersion along x"""
    return math.acos(math.cos(m) * math.cos(q)) - m


def dispersion_series(q: float, m: float) -> float:
    """q^2/(2t) - q^4 (1/(24 t) + 1/(8 t^3)): the walk's dispersion to fourth order along x"""
    t = math.tan(m)
    return q * q / (2 * t) - q ** 4 * (1 / (24 * t) + 1 / (8 * t ** 3))


def compton_length(m: float) -> float:
    """lambda_C = 1/(M c) = 1/tan m steps (c = 1 step a tick)"""
    return 1.0 / math.tan(m)


def box_for(a_B: float) -> int:
    """a box of side 10 a_B (even, at least 48): the 1s has fallen by e^-5 at its edge"""
    return max(48, 2 * round(5 * a_B))


def core_shift(a_B: float, m: float, L: int | None = None) -> float:
    """delta_1s = E_1s/E1c - 1 on the net, the walker bound by -g K(r) with g = pi/(tan m a_B): the 1s solved once per
    orbit of the cube's 48 symmetries (on_the_net.net_ground; core_shift_by_places is the whole box's solve)"""
    side = box_for(a_B) if L is None else L
    return on_the_net.net_ground(side, a_B, m) - 1.0


def core_shift_by_places(a_B: float, m: float, L: int | None = None) -> float:
    """delta_1s from net_atom's solve over every place of the box: the check of core_shift on a small box"""
    side = box_for(a_B) if L is None else L
    return on_the_net.net_atom(L=side, a_B=a_B, m=m, k=2, potential="kernel")[0][0] - 1.0


def relativistic_part(m: float) -> float:
    """C_rel = 5/(4 tan^2 m) = (5/4) lambda_C^2: the 1s's <q^4> = 5/a_B^4 through relativity's -q^4/(8 M^3)"""
    return 1.25 / math.tan(m) ** 2


def lattice_part(a_B: float, m: float) -> float:
    """C_lat read at one Bohr radius: a_B^2 delta_1s - C_rel"""
    return a_B * a_B * core_shift(a_B, m) - relativistic_part(m)


def net_share_at(alpha: float, m: float, C_lat: float) -> float:
    """C_lat alpha^2 tan^2 m = C_lat (alpha/lambda_C)^2: the net's own share of the 1s at the real alpha"""
    return C_lat * (alpha / compton_length(m)) ** 2


def allowed_share(alpha: float, part_of_lamb: float = 0.005) -> float:
    """what hydrogen's s levels leave room for: part_of_lamb of the 1s Lamb shift, over the Rydberg (m = mu = 1)"""
    return part_of_lamb * lamb.lamb_shift_s(1, 1, alpha, 1.0, 1.0) / (alpha * alpha / 2)


def largest_tan_m(alpha: float, C_lat: float, part_of_lamb: float = 0.005) -> float:
    """the largest tan m with the net's share within the allowed: tan^2 m = allowed/(C_lat alpha^2)"""
    return math.sqrt(allowed_share(alpha, part_of_lamb) / (abs(C_lat) * alpha * alpha))


def largest_step_m(alpha: float, C_lat: float, part_of_lamb: float = 0.005) -> float:
    """the longest step in metres: tan m times the electron's reduced Compton length (CODATA)"""
    return largest_tan_m(alpha, C_lat, part_of_lamb) * codata.value("reduced Compton wavelength")[0]


# ------------------------------------------------------------------------------------------------------------------
# The 1s on the walk with two chiralities (run 2537): observer.quantum.spin's no-pair 16-component walk (runs 2230, 2265) on
# the same Green kernel. Its momentum ball leaves a cutoff error falling as 1/(q_c a_B)^2; the limit, over m, is
#     delta_1s = delta_0 + C_spin alpha^2 tan^2 m,   delta_0 = Brown and Ravenhall's no-pair Dirac 1s.

BOX_1S = 14.0   # Bohr radii: the 1s outside R = 7 a_B weighs e^-14 (1 + 14 + 98) ~ 1e-4, costing ~3e-5 of the Rydberg;
               # run 2265's 22 a_B was for the 2s and 2p. q_c a_B = 2 pi n_max / BOX_1S, so n_max = 22 reaches 9.9.


def spin_walk_1s(alpha: float, m: float, n_max: int, box: float = BOX_1S) -> float:
    """delta_1s = E_1s/E1c - 1 on the two-chirality walk, a box of `box` Bohr radii, a momentum ball of n_max shells.

    Solved in the 1s's own mirror sector (+,+,+), its lowest root only, preconditioned by the free walk's resolvent
    (observer.quantum.spin.solve_walk_1s, run 2593); the full two-sector solve (solve_walk_fine_structure) gives the same E_1s
    and tests/observer/quantum/test_spin.py compares them."""
    from physics.observer.quantum import spin
    L = spin._choose_box(alpha, m, box)
    e_1s = spin.solve_walk_1s(alpha, m, L, n_max=n_max, way="V")
    return e_1s / (-math.tan(m) * alpha * alpha / 2) - 1.0


def cutoff_limit(alpha: float, m: float, n_maxs: tuple[int, int] = (19, 22)) -> float:
    """delta_1s with the momentum cutoff removed: linear in x = 1/(q_c a_B)^2, q_c a_B = 2 pi n_max / BOX_1S, to x = 0"""
    full_turn = alphabet.turn()
    x = [(BOX_1S / (full_turn * n)) ** 2 for n in n_maxs]
    y = [spin_walk_1s(alpha, m, n) for n in n_maxs]
    slope = (y[1] - y[0]) / (x[1] - x[0])
    return y[1] - slope * x[1]


def brown_ravenhall_1s(alpha: float) -> float:
    """Brown and Ravenhall's no-pair Dirac 1s as delta = E/E1c - 1 (observer.quantum.spin's quadrature)"""
    from physics.observer.quantum import spin
    return spin.brown_ravenhall_levels(alpha, 1.0)["e_1s"] / (-alpha * alpha / 2) - 1.0


def dirac_1s(alpha: float) -> float:
    """Dirac's 1s as delta = E/E1c - 1: (1 - sqrt(1 - alpha^2))/(alpha^2/2) - 1 = alpha^2/4 + ..."""
    return (1 - math.sqrt(1 - alpha * alpha)) / (alpha * alpha / 2) - 1.0


def klein_gordon_1s(alpha: float) -> float:
    """Klein and Gordon's 1s as delta: E = M (1 + alpha^2/(1/2 + sqrt(1/4 - alpha^2))^2)^(-1/2); 5 alpha^2/4 + ..."""
    e = (1 + alpha * alpha / (0.5 + math.sqrt(0.25 - alpha * alpha)) ** 2) ** -0.5
    return (1 - e) / (alpha * alpha / 2) - 1.0
