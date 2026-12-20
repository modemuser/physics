"""Particle Data Group, the PDG API (edition 2026) and the Review of Particle Physics (2024): the measured particles.

The PDG's summary values, every particle and property the PDG API lists (`registry/data/pdg_summaries.csv`, fetched by
`registry/data/fetch_pdg.py`). The mirror of `physics.data.nist` (NIST) and `physics.data.iaea` (IAEA): measured values
are the screen's targets, never inputs to the machine.

    summaries()      every row as the PDG gives it (particle id, property id, description, value, errors, unit, limit)
    value(pdgid)     one property by its PDG id (e.g. 'S016M', the proton's mass), as a Measured
    mass(particle)   a particle's mass by its PDG particle id (e.g. 'S016'), in MeV whatever unit the PDG uses
    limit(pdgid)     a limit printed only as text ('> 5150'), its bound as the value (the Z' limits, node S056)
    values(pdgid)    every PDG value of a property with the PDG's comment ('Assuming normal ordering'), for the nodes
                     fetched whole (`registry/data/pdg_all_values.csv`, fetch_pdg.py --all-values)
    pmns(ordering)   the neutrino mixing (node S067): sin^2 of the three angles, the two splittings, the CP phase, for
                     the 'normal' or 'inverted' mass ordering
    ckm()            the CKM magnitudes the summary tables carry on their own, as a 3 x 3 matrix (None where absent)

Not in the PDG's REST service (summary tables and listings; run 2574 probed the node ids S000 to S180 and Q000 to
Q140 one by one, and A to Z with 000 and 001): the other seven CKM
magnitudes, the Wolfenstein parameters, the Jarlskog invariant, alpha_s(M_Z) and alpha(M_Z). They are in the PDG's
review, which the service does not serve.

From the review (run 2580): the 2024 Review of Particle Physics (Particle Data Group, Phys. Rev. D 110,
030001 (2024)), its tables taken by hand into `registry/data/pdg_review_2024.csv`, one row a number with the review,
section, equation, page and the sentence it is printed in:

    review_rows()        every row as written (value and errors as printed, with their power of ten)
    review_row(name)     one row, with its source
    review(name)         one quantity as a Measured (pdgid = the row's name): the CKM review's global fit and direct
                         determinations, the Wolfenstein parameters and J; alpha_s(M_Z), the electroweak review's
                         G_F, 1/alpha(M_Z) and sin^2 theta_W in their schemes
    ckm_review(which)    the nine |V_ij| as a 3 x 3 matrix, rows u, c, t and columns d, s, b: 'fit', the global fit of
                         the CKM review (12.27), or 'direct', the determinations (12.7)-(12.15)
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from dataclasses import dataclass
from functools import lru_cache
from typing import Any

from physics.math import units
from physics.frozen import freeze

BORROWED_LAWS: tuple[str, ...] = ()

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'registry', 'data', 'pdg_summaries.csv'))
MASS_PROPERTY = {'Q007': 'Q007TP'}    # the top quark: the PDG's mass from direct measurements (no plain 'M' property)
ALL_VALUES = os.path.join(os.path.dirname(DATA), 'pdg_all_values.csv')
TO_MEV = {u + 'eV': units.PREFIX[u] / units.PREFIX['M'] for u in ('', 'k', 'M', 'G', 'T')}   # decimal prefixes (physics.math.units)


@dataclass(frozen=True)
class Measured:
    pdgid: str
    description: str
    value: float
    error_positive: float | None
    error_negative: float | None
    unit: str
    is_limit: bool
    text: str


def _num(x: str) -> float | None:
    return float(x) if x not in ('', 'None') else None


@lru_cache(maxsize=1)
def summaries() -> tuple[Mapping[str, Any], ...]:
    """Every row of the table; 'is_limit' as a bool."""
    with open(DATA, newline='') as f:
        rows = list(csv.DictReader(f))
    for r in rows:
        r['is_limit'] = r['is_limit'] == 'True'
    return freeze(rows)


@lru_cache(maxsize=None)
def value(pdgid: str) -> Measured:
    """One property by its PDG id."""
    for r in summaries():
        if r['pdgid'] == pdgid:
            return Measured(pdgid, r['description'], float(r['value']), _num(r['error_positive']),
                            _num(r['error_negative']), r['unit'], r['is_limit'], r['value_text'])
    raise KeyError(pdgid)


@lru_cache(maxsize=None)
def limit(pdgid: str) -> Measured:
    """A limit the summary table prints only as text ('> 5150', 'OUR LIMIT'): its bound as the value, is_limit True,
    no errors (run 2744; the Z' limits of node S056)."""
    for r in summaries():
        if r['pdgid'] == pdgid:
            if not r['is_limit']:
                raise ValueError(f"{pdgid} is not a limit")
            text = r['value_text'].replace(' ', '')
            bound = float(r['value']) if r['value'] else float(text.lstrip('<>').replace('E', 'e'))
            return Measured(pdgid, r['description'], bound, None, None, r['unit'], True, r['value_text'])
    raise KeyError(pdgid)


def mass(particle: str) -> Measured:
    """A particle's mass in MeV, by its PDG particle id ('S016' the proton). Uses the property '<id>M'."""
    m = value(MASS_PROPERTY.get(particle, particle + 'M'))
    k = TO_MEV[m.unit]
    scale = lambda e: None if e is None else e * k
    return Measured(m.pdgid, m.description, m.value * k, scale(m.error_positive), scale(m.error_negative), 'MeV',
                    m.is_limit, m.text)


PMNS = {"sin2_theta12": "S067P12", "sin2_theta23": "S067P23", "sin2_theta13": "S067P13",
        "dm2_21": "S067DM3", "dm2_32": "S067DM1", "delta_cp": "S067DEL"}
CKM_FLAVOURS = (("u", "c", "t"), ("d", "s", "b"))         # rows the up type, columns the down type
CKM = {("c", "b"): "S052A00",     # |V(cb)| from B_s -> D_s*- mu+ nu_mu, node S052 (V(cb) and V(ub) CKM matrix elements)
       ("t", "b"): "Q007A02"}     # |f(LV) V(tb)| from single top, node Q007 (the top); f(LV) = 1 in the standard model


@lru_cache(maxsize=1)
def _all_values() -> tuple[Mapping[str, str], ...]:
    with open(ALL_VALUES, newline='') as f:
        return freeze(tuple(csv.DictReader(f)))


@lru_cache(maxsize=None)
def values(pdgid: str) -> tuple[tuple[str, Measured], ...]:
    """Every PDG value of one property, in the PDG's order, each with the PDG's comment ('' when it has none); for the
    nodes fetched whole (fetch_pdg.ALL_VALUES_NODES). The first is the summary table's value(pdgid)."""
    out = tuple((r['comment'], Measured(pdgid, r['description'], float(r['value']), _num(r['error_positive']),
                                        _num(r['error_negative']), r['unit'], r['is_limit'] == 'True', r['value_text']))
                for r in _all_values() if r['pdgid'] == pdgid)
    if not out:
        raise KeyError(pdgid)
    return out


def pmns(ordering: str) -> dict[str, Measured]:
    """The neutrino mixing, node S067 ('Neutrino Mixing'): sin^2(theta_12) S067P12, sin^2(theta_23) S067P23,
    sin^2(theta_13) S067P13, Delta m^2_21 S067DM3 and Delta m^2_32 S067DM1 (eV^2), the CP phase delta S067DEL (in units
    of pi rad); as the PDG gives them. theta_23 and Delta m^2_32 are fitted once per mass ordering: `ordering` is
    'normal' or 'inverted', the value whose PDG comment names it (Delta m^2_32 then has the ordering's sign)."""
    if ordering not in ('normal', 'inverted'):
        raise ValueError(ordering)
    def pick(pdgid: str) -> Measured:
        vs = values(pdgid)
        if len(vs) == 1:
            return vs[0][1]
        (m,) = [m for c, m in vs if ordering in c]
        return m
    return {k: pick(i) for k, i in PMNS.items()}


def ckm() -> list[list[Measured | None]]:
    """|V_ij|, rows u, c, t and columns d, s, b, where the PDG summary tables carry the magnitude on its own:
    |V_cb| S052A00 (from B_s -> D_s* mu nu, node S052) and |V_tb| Q007A02 (the top's |f_LV V_tb|, node Q007, read with
    f_LV = 1). The rest is None: the summary tables carry them only times a form factor (f_+(0)|V_cd|, f_+(0)|V_cs| in
    the D nodes, |V_cb| F(1) and G(1) in S052), and the global values are in the PDG's review, not in its REST service."""
    ups, downs = CKM_FLAVOURS
    return [[value(CKM[u, d]) if (u, d) in CKM else None for d in downs] for u in ups]


# -- the PDG review (run 2580) ----------------------------------------------------------------------------------------

REVIEW = os.path.join(os.path.dirname(DATA), 'pdg_review_2024.csv')
REVIEW_EDITION = '2024'      # the Review of Particle Physics, Phys. Rev. D 110, 030001 (2024)
CKM_REVIEW = ('fit', 'direct')


@lru_cache(maxsize=1)
def review_rows() -> tuple[Mapping[str, str], ...]:
    """Every row of registry/data/pdg_review_2024.csv as written: name, quantity, kind (global fit, direct, chronons
    average, electroweak fit, ...), scheme (MS-bar, on-shell, effective, or ''), value, error_positive, error_negative
    (the digits as printed), power_of_ten, unit, review, section, equation, page, where (the sentence), edition."""
    with open(REVIEW, newline='') as f:
        return freeze(tuple(csv.DictReader(f)))


def review_row(name: str) -> Mapping[str, str]:
    """One row of the review table, with its source (review, section, equation, page, where)."""
    for r in review_rows():
        if r['name'] == name:
            return r
    raise KeyError(name)


@lru_cache(maxsize=None)
def review(name: str) -> Measured:
    """One quantity of the 2024 Review by its row name ('V_us_fit', 'lambda', 'alpha_s_mz', 'inverse_alpha_msbar_mz',
    ...): the printed digits times the printed power of ten, both errors likewise; pdgid is the row's name, description
    the quantity, text the printed value with its review, section, equation and page."""
    r = review_row(name)
    scaled = lambda x: float(f"{x}e{r['power_of_ten']}")
    power = '' if r['power_of_ten'] == '0' else f" x 10^{r['power_of_ten']}"
    eq = f", eq. ({r['equation']})" if r['equation'] else ''
    text = (f"{r['value']} +{r['error_positive']} -{r['error_negative']}{power} "
            f"({r['review']}, sec. {r['section']}{eq}, p. {r['page']}, RPP {r['edition']})")
    return Measured(name, r['quantity'], scaled(r['value']), scaled(r['error_positive']), scaled(r['error_negative']),
                    r['unit'], False, text)


def ckm_review(which: str = 'fit') -> list[list[Measured]]:
    """|V_ij| from the 2024 Review's 'CKM quark-mixing matrix' (sec. 12), rows u, c, t and columns d, s, b: 'fit' the
    global fit in the Standard Model (sec. 12.4, eq. 12.27, three-generation unitarity imposed), 'direct' the
    determinations of sec. 12.2 one magnitude at a time (eqs. 12.7 to 12.13 and 12.15, no unitarity imposed)."""
    if which not in CKM_REVIEW:
        raise ValueError(which)
    ups, downs = CKM_FLAVOURS
    return [[review(f'V_{u}{d}_{which}') for d in downs] for u in ups]
