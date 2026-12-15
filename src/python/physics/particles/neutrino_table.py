"""The neutrinos' table: Koide's table (particles.koide_table) at the neutrinos' own pairs.

The Dirac table. quark_angle's labels pair each doublet with a singlet (DOUBLET, SINGLET) and have none for the
neutrino. The package's own mass tables (masses.mass_tables) name it: ring|L0, the twenty ring roots as the
right-handed rows and the ten neutral L roots as the columns (the ring orbits are the right-handed neutrino's partners
in the seesaw, masses.ring_orbits).

The rule, applied unchanged (hand_pairing, fixed on the leptons): the joined pairs are the non-zero entries of the
lifted day's Dirac block; each pair fused into one vector has a side |u|, and the phase is the side product
delta = sigma_e sigma_o = (1 - u^2)/4, read in the unit config.get("family_phase_unit") names. On ring|L0 the day
joins 60 pairs, each a Yukawa vertex (b - a a standing root), each with the leptons' entry size, each sharing a ring
place (no joined lepton pair does), all fused to |u| = 1/13: delta_nu = 42/169 rad, against the leptons' 2/9 (a shift
of 40/1521).

The table is the one koide_table builds (config.get("family_root_table"), the three events of two round the family
cycle) at delta_nu:

    T = 1 + s (u P + conj(u) P^-1),   s = 1/sqrt2,   u = spiral(delta/turn),
    sqrt m_k = 1 + sqrt2 cos(delta + k turn/3),   Q = 2/3 for every delta.

The masses are then a function of delta alone (the scale is not fixed here), and so is the splitting ratio
Delta m^2_21/|Delta m^2_32| with the ordering the spectrum has: normal when the smaller splitting is the lower pair.
On the fundamental domain [0, turn/6] (a turn of the phase by turn/3 relabels the families, a reflection flips its
sign) the ordering is normal below one phase (ordering_flip) and inverted above it; the ratio rises from 0 on the
normal branch and falls to 0 on the inverted one, so each measured ratio is reached at one phase on each branch
(phases_reaching): a fact about the function, not adopted.

Brannen (2006) wrote the neutrinos in Koide's form with Q = 2/3 and the leptons' phase shifted by pi/12
(brannen_phase): a published relative, set beside the package's phase, not used by the table.

Side: this module reads masses, hand_pairing and koide_table (application side); it is an application, like
koide_table, and needs its line in physics.sides.SIDES.
"""
from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics import alphabet, config
from physics import particles as P
from physics.particles import hand_pairing as HP
from physics.particles import koide_table as K
from physics.particles import masses as Ms
from physics.particles import measured as PM
from physics.particles import quark_angle as QA

TABLE = "ring|L0"                                   # masses.mass_tables: the neutrinos' Dirac table
ORDERINGS = ("normal", "inverted")


# ---- the Dirac table and hand_pairing's rule on it -------------------------------------------------------------------

def dirac_table() -> tuple[list[P.Particle], list[P.Particle]]:
    """(rows, columns) = (the right-handed ring roots, the neutral L roots)."""
    return Ms.mass_tables()[TABLE]


def singlet_name() -> str:
    (name,) = {p.name for p in dirac_table()[0]}
    return name


def doublet_name() -> str:
    (name,) = {p.name for p in dirac_table()[1]}
    return name


@lru_cache(maxsize=1)
def _entries() -> dict[tuple, float]:
    rows, cols = dirac_table()
    B = Ms.block(Ms.standing_day(Ms.standing_higgs()), rows, cols)
    return {(a.root, b.root): float(B[i, j]) for i, b in enumerate(rows) for j, a in enumerate(cols)}


def joined_pairs() -> frozenset:
    """(doublet root, singlet root) with a non-zero entry in the lifted day's block (hand_pairing.joined_pairs)."""
    return frozenset(k for k, v in _entries().items() if abs(v) > HP.ENTRY_TOL)


def vertex_pairs() -> frozenset:
    """The pairs whose difference b - a is a standing root: the Yukawa vertex a + h = b."""
    st = frozenset(Ms.standing_higgs())
    return frozenset(k for k in _entries() if tuple(y - x for x, y in zip(*k)) in st)


def entry_sizes() -> set[int]:
    return {round(abs(v)) for v in _entries().values() if abs(v) > HP.ENTRY_TOL}


def joined_pairs_share_a_place() -> set[bool]:
    """For each joined pair, whether its two roots share a ring place."""
    return {bool(set(P.particle(a).places) & set(P.particle(b).places)) for a, b in joined_pairs()}


def rule_u() -> frozenset:
    """|u| of the joined pairs fused (hand_pairing.fused_u)."""
    return frozenset(HP.fused_u(a, b) for a, b in joined_pairs())


def phase() -> Fraction:
    """delta_nu = sigma_e sigma_o, the side product at the joined pairs' side |u| (one |u|, so one phase), in the
    unit's number."""
    (d,) = {QA.side_product(u) for u in rule_u()}
    return d


# ---- the table -------------------------------------------------------------------------------------------------------

def table(delta: Fraction | None = None) -> sp.Matrix:
    """koide_table's table law (config family_root_table) at delta (the neutrinos' phase by default), read in the unit
    config family_phase_unit names."""
    d = phase() if delta is None else delta
    exact = K.PHASE_UNITS[config.get("family_phase_unit")](sp.Rational(d.numerator, d.denominator))
    return K.TABLE_LAWS[config.get("family_root_table")](exact)


def root_masses(delta: Fraction | None = None) -> NDArray[np.float64]:
    """The table's eigenvalues (sqrt m, signed), ascending."""
    return np.sort(np.linalg.eigvalsh(np.array(table(delta).evalf().tolist(), dtype=complex)))


def masses(delta: Fraction | None = None) -> NDArray[np.float64]:
    """The squares, ascending, in the table's scale."""
    return np.sort(root_masses(delta) ** 2)


def brannen(delta: Fraction | None = None) -> tuple[float, float, float]:
    """(A, r, delta) of the table's eigenvalues in quark_angle's form."""
    return QA.koide_parameters(list(root_masses(delta)))


def masses_of_phase(delta: float) -> NDArray[np.float64]:
    """The events table's masses at any delta (radians): (1 + sqrt2 cos(delta + k turn/3))^2, ascending; the closed
    form of the circulant 1 + s (u P + conj(u) P^-1)."""
    s = float(K.half_share())
    return np.sort(np.linalg.eigvalsh(K.circulant_numeric(1, s * alphabet.spiral(delta / alphabet.turn()))) ** 2)


# ---- the ordering and the splitting ratio ----------------------------------------------------------------------------

def _gaps(m: Sequence[float]) -> tuple[float, float]:
    """(lower, upper) differences of the squared masses, the masses ascending."""
    q = np.sort(np.asarray(m, dtype=float)) ** 2
    return float(q[1] - q[0]), float(q[2] - q[1])


def ordering(m: Sequence[float]) -> str:
    """'normal' when the smaller splitting (Delta m^2_21) is the lower pair, 'inverted' when it is the upper."""
    lo, hi = _gaps(m)
    return ORDERINGS[0] if lo < hi else ORDERINGS[1]


def splittings(m: Sequence[float]) -> tuple[float, float]:
    """(Delta m^2_21, |Delta m^2_32|) in the PDG's labels for the ordering the masses have."""
    lo, hi = _gaps(m)
    return (lo, hi) if ordering(m) == ORDERINGS[0] else (hi, hi + lo)


def splitting_ratio(m: Sequence[float]) -> float:
    d21, d32 = splittings(m)
    return d21 / d32


def ratio_of_phase(delta: float) -> float:
    return splitting_ratio(masses_of_phase(delta))


def ordering_of_phase(delta: float) -> str:
    return ordering(masses_of_phase(delta))


def fundamental_domain() -> tuple[float, float]:
    """[0, turn/6]: turn/3 relabels the families, delta -> -delta reflects."""
    return 0.0, alphabet.turn() / 6


def _bisect(f, a: float, b: float, tol: float = 1e-15) -> float:
    fa = f(a)
    while b - a > tol:
        c = (a + b) / 2
        if (f(c) > 0) == (fa > 0):
            a, fa = c, f(c)
        else:
            b = c
    return (a + b) / 2


def ordering_flip() -> float:
    """The phase on the fundamental domain where the two splittings are equal: normal below, inverted above."""
    lo, hi = fundamental_domain()
    return _bisect(lambda d: (lambda g: g[0] - g[1])(_gaps(masses_of_phase(d))), lo, hi)


def phases_reaching(R: float, which: str) -> tuple[float, ...]:
    """The phases on the branch of the given ordering at which the splitting ratio equals R (the ratio is monotone on
    each branch, so none or one)."""
    lo, hi = fundamental_domain()
    flip = ordering_flip()
    a, b = (lo, flip) if which == ORDERINGS[0] else (flip, hi)
    f = lambda d: ratio_of_phase(d) - R
    if (f(a) > 0) == (f(b) > 0):
        return ()
    return (_bisect(f, a, b),)


# ---- the measured ratio and the published relative -------------------------------------------------------------------

def measured_ratio(which: str) -> tuple[float, float]:
    """(Delta m^2_21/|Delta m^2_32|, its error) of the PDG's fit for the given ordering (particles.measured.pmns), the
    errors the larger side of each, added in quadrature."""
    p = PM.pmns(which)
    d21, d32 = p["dm2_21"], p["dm2_32"]
    R = d21.value / abs(d32.value)
    rel = lambda m: max(m.error_positive, m.error_negative) / abs(m.value)
    return R, R * math.hypot(rel(d21), rel(d32))


def brannen_phase() -> float:
    """Brannen (2006): the neutrinos' phase is the leptons' plus pi/12, here the package's lepton phase plus
    half_turn/12. A published relative, not used by the table."""
    return float(K.phase("leptons")) + alphabet.half_turn() / 12
