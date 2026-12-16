"""The families' phase rule read in each of a root's two pairs of counts (exploring; tests/observer/particles/test_phase_pairs.py).

The rule (observer.particles.hand_pairing, fixed on the leptons; koide_table, neutrino_table, colour_table apply it). Each pair
(a, b) the lifted day's Dirac block joins is fused into one vector a + b, and the phase is the product of two shares
at the fused |u|,

    delta = (1 - u^2)/4.

The fused vector has two pairs of whole counts over a day (modem.demodulation.two_pairs, CRY-NEW-433):

    the sides  (E_e, E_o):  u_s = (E_e - E_o)/(E_e + E_o),  delta = sigma_e sigma_o   (the package's rule);
    the ticks  (E, Q):      u = (Q - E)/DAY,                 delta = alpha omega = E Q/DAY^2,

tied by E_e + E_o = Q + sum_t (g_t^2 - 1) and E_e - E_o = f s_2/(DAY/2). This module computes both on the same joined
pairs for the four sectors and carries each through what the package already builds from a phase: the neutrinos'
splitting ratio (neutrino_table), the quarks' (delta, r) with hand_pairing's two amplitude laws and colour_table's
three rules per family step, and the colour singlet's masses (colour_table's four tables). No new number enters: the
pair is the only thing that changes. The leptons are held at the sides (their phase is the sides' 2/9).

A guide, not a rule: nothing in the package reads this module. Comparisons with measured values are in the test.

Side: an application (reads particles and the modem).
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np
import sympy as sp

from physics.modem.demodulation import two_pairs as TP
from physics.observer.particles import colour_table as CT
from physics.observer.particles import hand_pairing as HP
from physics.observer.particles import koide_table as K
from physics.observer.particles import neutrino_table as N
from physics.observer.particles import quark_angle as QA

PAIRS = TP.PAIRS                                     # ("ticks", "sides")
SECTORS = ("leptons", "neutrinos", "down", "up")
QUARKS = CT.QUARKS
HELD = {"leptons": "sides"}                          # the leptons' phase stays the sides' (2/9)
SINGLET_VIEW = CT.VIEWS[0]                           # "singlet": the colour singlet, an invariant subspace


# ---- the joined pairs and their two pairs of counts -------------------------------------------------------------------

def joined_pairs(sector: str) -> frozenset:
    """(doublet root, singlet root) joined by the lifted day: hand_pairing's for leptons and quarks, neutrino_table's
    (ring|L0) for the neutrinos."""
    return N.joined_pairs() if sector == "neutrinos" else HP.joined_pairs(sector)


def fused(sector: str) -> frozenset:
    """Each joined pair fused into one vector a + b."""
    return frozenset(TP.fused(a, b) for a, b in joined_pairs(sector))


def counts(sector: str, pair: str) -> frozenset:
    """The pair of counts of the fused vectors: (E, Q) for the ticks, (E_e, E_o) for the sides."""
    get = TP.ticks if pair == "ticks" else TP.sides
    return frozenset(get(v) for v in fused(sector))


def _shares(sector: str, pair: str) -> frozenset:
    get = TP.tick_shares if pair == "ticks" else TP.side_shares
    return frozenset(get(v) for v in fused(sector))


def u(sector: str, pair: str) -> Fraction:
    """|u| of the fused joined pairs in the pair (one value a sector)."""
    (x,) = {abs(a - b) for a, b in _shares(sector, pair)}
    return x


def phase(sector: str, pair: str) -> Fraction:
    """The share product at the fused joined pairs: sigma_e sigma_o (sides) or alpha omega (ticks), in radians."""
    (x,) = {a * b for a, b in _shares(sector, pair)}
    return x


def held_phase(sector: str, pair: str) -> Fraction:
    """The phase a reading in the pair gives the sector, the leptons held at the sides."""
    return phase(sector, HELD.get(sector, pair))


def phase_table() -> dict[str, dict[str, Fraction]]:
    """sector -> pair -> share product."""
    return {s: {p: phase(s, p) for p in PAIRS} for s in SECTORS}


# ---- what each reading gives: the neutrinos ----------------------------------------------------------------------------

def neutrino_reading(pair: str) -> dict:
    """The neutrinos' table (neutrino_table, the events table at delta) at the pair's phase: the ordering and the
    ratio Delta m^2_21/|Delta m^2_32|."""
    d = held_phase("neutrinos", pair)
    m = N.masses(d)
    return {"delta": d, "ordering": N.ordering(m), "ratio": N.splitting_ratio(m)}


# ---- what each reading gives: the quarks -------------------------------------------------------------------------------

def rule_factor(sector: str, rule: str) -> Fraction:
    """colour_table's phase per family step over the sector's phase: 1 (tick), 1/clocks advanced (shared), rolling
    steps of one family loop over the orbit (rolling). Pair-blind: the package's own factors."""
    return CT.phase(sector, rule) / K.phase(sector)


def _ascending_ratios(m) -> tuple[float, float]:
    """(m2/m1, m3/m2) of three masses."""
    a, b, c = sorted(m)
    return b / a, c / b


def quark_reading(sector: str, pair: str, rule: str, law: str) -> dict:
    """The phase of the pair times the colour rule's factor, r^2 by hand_pairing's amplitude law at the pair's |u|
    (triangle: 1; shares: the larger share over twice the smaller), Q = (1 + r^2)/3, and the mass ratios
    (m2/m1, m3/m2) of Koide's form at (delta, r)."""
    d = held_phase(sector, pair) * rule_factor(sector, rule)
    r2 = HP.r_squared(u(sector, pair), law)
    r = math.sqrt(r2)
    lo, mid = HP.form_ratios(float(d), r)
    return {"delta": d, "r_squared": r2, "r": r, "Q": QA.q_of_r(r), "ratios": (mid / lo, 1 / mid)}


def colour_singlet_reading(sector: str, pair: str, name: str, rule: str) -> dict:
    """colour_table's table (name) at the pair's phase per family step, on the colour singlet: (m2/m1, m3/m2), Q, r and
    the Brannen phase of its spectrum."""
    d = held_phase(sector, pair) * rule_factor(sector, rule)
    T = CT.effective(CT.table_at(sector, name, sp.Rational(d.numerator, d.denominator)), sector, SINGLET_VIEW)
    lam = np.sort(np.linalg.eigvalsh(np.array(T.evalf().tolist(), dtype=complex)))
    m = lam ** 2
    _, r, delta = QA.koide_parameters(list(lam))
    return {"delta_in": d, "ratios": _ascending_ratios(m), "Q": float(np.sum(m) / np.sum(lam) ** 2), "r": r,
            "delta": delta}
