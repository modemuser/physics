"""The package against the Particle Data Group: the ONE list of comparisons (run 2566), the particles' counterpart of
the NIST view of the atoms and the IAEA chart of the nuclei.

A comparison exists in one place, `COMPARISONS` below; the tests that compare with the PDG assert through it
(`row(key).within`), and the site reads `sheets/pdg.json`, written from it. Each comparison names
    key, name, law       a short key, a plain name, the law as a short LaTeX formula
    predict              a callable into the package that gives the prediction (never a typed value)
    pdg, measure         the PDG ids read from data.pdg, and how the measured side is made of them
    tolerance            within n sigma, within a relative bound, above a lower limit, or a target row: a measured
                         value the package does not reach yet, with its reason; the row still shows the number, and
                         its agreement (within the PDG's error, or above its limit) is a test marked an expected
                         failure (tests/observer/particles/test_pdg_views.py), never a band pinned round the miss
    tests                the tests that assert through the row ('path/test_file.py::test_name' under physics.tests)
    covers               the headline PDG ids the row predicts (HEADLINE, the coverage)

    rows()        every comparison evaluated: predicted, measured, error, pull, relative error, status
    row(key)      one of them
    coverage()    the headline PDG quantities covered by a row, and the ones missing
    no_pdg_value()  what the package predicts but the PDG table has no row for (alpha_s(M_Z), alpha(M_Z))
    to_json()     the status data for the site, shaped like the NIST data (chart, title, counts, coverage, rows)

Status of a row: 'within error' when |pull| <= 1, 'within 1%' when |rel| <= 1/100, 'within limit' when a prediction
lies above a lower limit, else 'off'. Target rows are kept and shown (in the JSON as 'off', with their reason).
"""
from __future__ import annotations

import json
import math
import os
import statistics
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Any, Callable

from physics.math import alphabet
from physics.observer import quantum, si
from physics.data import codata
from physics.modem import projection
from physics.modem.translation import unification
from physics.observer.nuclei import few_body, nucleon_views
from physics.observer.particles import hadrons, kinematics, koide_table, masses
from physics.data import pdg as PM

BORROWED_LAWS: tuple[str, ...] = ()

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", "..", "..", ".."))
JSON_PATH = os.path.join(ROOT, "sheets", "pdg.json")
TITLE = "PDG particles, couplings, and masses"
ONE_PER_CENT = 1 / 100

# The headline quantities of the PDG summary tables, by their ids in registry/data/pdg_summaries.csv. alpha_s(M_Z),
# alpha(M_Z) and the CKM matrix are headline quantities too, but the table has no row for them (see no_pdg_value()).
HEADLINE: dict[str, str] = {
    "S003M": "electron mass", "S004M": "muon mass", "S035M": "tau mass",
    "Q002M": "u-quark mass", "Q001M": "d-quark mass", "Q003M": "s-quark mass",
    "Q004M": "c-quark mass", "Q005M": "b-quark mass", "Q007TP": "t-quark mass",
    "S043M": "W mass", "S044M": "Z mass", "S126M": "Higgs mass", "S043MR": "W/Z mass ratio",
    "S044SEF": "sin^2 theta_eff", "Q007TQ": "t-quark charge",
    "S016M": "proton mass", "S017M": "neutron mass", "S008M": "charged pion mass", "S009M": "neutral pion mass",
    "S067P12": "sin^2 theta_12", "S067P23": "sin^2 theta_23", "S067P13": "sin^2 theta_13",
}
# What stays missing and why (run 2568: the package searched for a law that computes each with the current settings).
MISSING_REASON: dict[str, str] = {
    "S003M": "the unit: the package gives mass ratios, the electron's mass sets the scale",
    "Q003M": "no mass law for the second family: the bare seesaw gives one mass per name, the same for all three "
             "families (kinematics.matter_seesaw_table); the standing doublets give lepton = down with three masses by "
             "ring mode (masses.masses_by_mode) and name no family by a mode; no quark angle like Koide's 2/9",
    "Q004M": "no mass law for the second family: the bare seesaw is the same for all three families, the standing "
             "doublets give the up type two non-zero masses by ring mode and name no family by a mode",
    "Q005M": "no mass law for the third down-type quark: the bare seesaw is the same for all three families, the "
             "standing doublets give lepton = down by ring mode and name no family by a mode",
    "S126M": "no Higgs potential in the package: the doublet is a pair of roots (unification.higgs_doublet, "
             "masses.standing_higgs), with no quartic coupling and no mass law; m_H/m_Z is open (CRY-352)",
    "S008M": "no meson mass law: hadrons.meson builds the colourless pairs, hadrons.pi0_count the anomaly count; the "
             "light quarks at ring mode 0 are m_u = 0, m_d = m_e and no confinement scale is computed; the screening "
             "read backwards (test_modem) takes the hadrons' data in",
    "S009M": "no meson mass law (as for the charged pion); the pions' charge splitting needs a meson's own light, which "
             "the package computes for baryons only (hadrons.own_light_by_roots)",
    "S067P12": "no mixing law in the package: masses.seesaw_spectrum gives the neutral seesaw's masses, not a mixing "
               "matrix; the patterns found in runs (CRY-1007, tri-bimaximal in one labelling) are not in the code",
    "S067P23": "no mixing law in the package (as for theta_12)",
    "S067P13": "no mixing law in the package (as for theta_12); the tri-bimaximal pattern of CRY-1007 would put it at 0",
}


# -- reading the table ------------------------------------------------------------------------------------------------

def read(pdgid: str) -> PM.Measured:
    """One PDG property, a mass in MeV whatever unit the table uses, anything else as the table gives it."""
    m = PM.value(pdgid)
    k = PM.TO_MEV.get(m.unit)
    if k is None:
        return m
    def scale(e: float | None) -> float | None:
        return None if e is None else e * k
    return PM.Measured(m.pdgid, m.description, m.value * k, scale(m.error_positive), scale(m.error_negative), "MeV",
                       m.is_limit, m.text)


def _sym(m: PM.Measured) -> float | None:
    es = [e for e in (m.error_positive, m.error_negative) if e is not None]
    return sum(es) / len(es) if es else None


def _propagate(measure: Callable[..., float], ms: list[PM.Measured]) -> tuple[float, float | None]:
    """The measured side and its error, linear in each input's (symmetric) error, the inputs independent."""
    xs = [m.value for m in ms]
    v = measure(*xs)
    maybe = [_sym(m) for m in ms]
    errs = [e for e in maybe if e is not None]
    if len(errs) < len(maybe):
        return v, None
    var = 0.0
    for i, e in enumerate(errs):
        shifted = list(xs)
        shifted[i] += e
        var += (measure(*shifted) - v) ** 2
    return v, math.sqrt(var)


# -- the predictions: each one call into the package ------------------------------------------------------------------

def _mev(pid: str) -> float:
    return read(pid).value


def _gev(pid: str) -> float:
    return si.convert(_mev(pid), "MeV", "GeV")


def _koide_tau() -> float:
    return quantum.koide_tau_from(_mev("S003M"), _mev("S004M"))


def _lepton_phase() -> float:
    """the leptons' phase: sigma_e sigma_o, the side product of the joined pair's sides (9, 18), 2/9
    (koide_table.phase; the same pair's tick shares give alpha omega = 6/25, modem.demodulation.two_pairs)"""
    return float(koide_table.phase("leptons"))


def _tex_fraction(x: Fraction) -> str:
    """a fraction as LaTeX's \\tfrac{n}{d}"""
    return rf"\tfrac{{{x.numerator}}}{{{x.denominator}}}"


def _koide_law(ratio: str) -> str:
    """Koide's form at the leptons' side product, the value read from koide_table.phase (never typed)"""
    return (r"\sqrt{m_k}\propto 1+\sqrt2\cos\!\left(\delta+\tfrac{2\pi k}{3}\right),\ "
            rf"\delta=\sigma_e\sigma_o={_tex_fraction(koide_table.phase('leptons'))}:\ " + ratio)


def _lepton_masses() -> list[float]:
    """Koide's form at the leptons' side product sigma_e sigma_o (2/9), lightest first."""
    return sorted(x * x for x in projection.koide_sqrt_masses(_lepton_phase()))


def _proton_lifetime(i: int, j: int) -> float:
    m = unification.meeting(i, j)
    hbar = si.convert(codata.value("reduced Planck constant in eV s")[0], "eV", "GeV")
    return unification.proton_lifetime_years(unification.mass_at(m, _gev("S044M")), float(m.inverse_coupling),
                                             _gev("S016M"), hbar)


def _w_mass_from_fermi() -> float:
    """m_W = sqrt(pi alpha_W/(sqrt2 G_F)), tree level, alpha_W = 1/day, G_F from CODATA, in GeV."""
    g_f = codata.value("Fermi coupling constant")[0]
    return math.sqrt(alphabet.half_turn() * float(projection.weak_coupling()) / (math.sqrt(2) * g_f))     # pi, the half turn


def _z_mass_from_fermi() -> float:
    """m_Z = m_W/cos theta_W: the W from Fermi's constant with alpha_W = 1/day, cos^2 theta_W = 1 - 15/64 at the hinge"""
    return _w_mass_from_fermi() / math.sqrt(1 - unification.hinge_weak_angle())


def _down_up_step_in_electrons() -> float:
    """(m_d - m_u)/m_e under the standing doublets at ring mode 0 (run 2382: m_u = 0, m_d = m_e)"""
    dbl, tabs = masses.standing_doublets(), masses.mass_tables()
    d_day, u_day = masses.standing_day(dbl["H_d"]), masses.standing_day(dbl["H_u"])

    def at_mode_zero(day: Any, key: str) -> float:
        return max((m.m for m in masses.masses_by_mode(day, *tabs[key]) if m.k_left == 0 and m.k_right == 0),
                   default=0)
    return (at_mode_zero(d_day, "d|Qd") - at_mode_zero(u_day, "u|Qu")) / at_mode_zero(d_day, "e|L")


def _neutron_step() -> float:
    """m_n - m_p = (m_d - m_u) - alpha hbar c/(3 sqrt2 u) (hadrons.neutron_proton_step; one quark changes, CRY-NEW-171):
    the down-up step in electron masses (the PDG's m_e as the unit), the light in units alpha hbar c/u = alpha m_N c^2
    over u/(hbar/(m_N c)), the raster's unit from tick_laws.walk_scale; alpha(0) from CODATA, m_N CODATA's mean; in MeV"""
    m_n = few_body.nucleon_rest_energy()
    _, u_over_compton = few_body.walk_scale(m_n)
    light_unit = codata.value("fine-structure constant")[0] * m_n / u_over_compton
    return hadrons.neutron_proton_step(_down_up_step_in_electrons() * _mev("S003M"), light_unit)


# -- the list ---------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Tolerance:
    kind: str                                   # 'sigma', 'rel', 'limit', 'target'
    bound: float | None = None                  # n sigma, or the relative bound
    reason: str = ""                            # for 'target': why the package does not reach it yet


def sigma(n: float) -> Tolerance:
    return Tolerance("sigma", n)


def rel(rel_tol: float) -> Tolerance:
    return Tolerance("rel", rel_tol)


def above_limit() -> Tolerance:
    return Tolerance("limit")


def target(reason: str) -> Tolerance:
    """A target row: the PDG's value within its error (or above its limit) is the target; the package does not reach it
    yet, for `reason`. Its agreement is an expected failure in the tests; no band is set round the miss."""
    return Tolerance("target", None, reason)


@dataclass(frozen=True)
class Comparison:
    key: str
    name: str
    law: str | Callable[[], str]                # the LaTeX, or a callable that writes it with the package's values
    predict: Callable[[], float | Fraction]
    pdg: tuple[str, ...]
    measure: Callable[..., float]
    tolerance: Tolerance
    tests: tuple[str, ...]
    covers: tuple[str, ...]
    unit: str = ""


_ESTABLISHED = "laws/test_established.py::"
_MODEM = "modem/test_modem.py::"
_SELF = "observer/particles/test_pdg_views.py::test_every_row_holds_its_tolerance_or_is_off_on_purpose"
def _first(x: float) -> float:
    return x


def _ratio(a: float, b: float) -> float:
    return a / b


def _difference(a: float, b: float) -> float:
    return a - b


def _in_gev(mev: float) -> float:
    return si.convert(mev, "MeV", "GeV")


COMPARISONS: tuple[Comparison, ...] = (
    Comparison("koide_tau", "tau mass from Koide's Q = 2/3 with the electron and muon",
               r"\frac{m_e+m_\mu+m_\tau}{(\sqrt{m_e}+\sqrt{m_\mu}+\sqrt{m_\tau})^2}=\frac23",
               _koide_tau, ("S035M",), _first, sigma(1),
               (_ESTABLISHED + "test_H_096_koide_tau_prediction_2026",), ("S035M",), "MeV"),
    Comparison("koide_Q", "Koide's Q of the three measured charged leptons",
               r"Q=\frac{\sum m_\ell}{(\sum \sqrt{m_\ell})^2}=\frac23",
               lambda: projection.koide_ratio(_lepton_phase()),
               ("S003M", "S004M", "S035M"), quantum.koide_Q, rel(rel_tol=1e-5),
               (_ESTABLISHED + "test_H_089_koide_Q_two_thirds_alone",), ()),
    Comparison("muon_electron_ratio", "muon to electron mass ratio, Koide's form at delta = sigma_e sigma_o",
               lambda: _koide_law(r"\frac{m_\mu}{m_e}"),
               lambda: _lepton_masses()[1] / _lepton_masses()[0], ("S004M", "S003M"), _ratio, rel(rel_tol=3e-5),
               (_ESTABLISHED + "test_H_082_three_different_lepton_masses_with_two_ninths",
                _MODEM + "test_the_screenings_weights_and_the_leptons_places"), ("S004M",)),
    Comparison("tau_muon_ratio", "tau to muon mass ratio, Koide's form at delta = sigma_e sigma_o",
               lambda: _koide_law(r"\frac{m_\tau}{m_\mu}"),
               lambda: _lepton_masses()[2] / _lepton_masses()[1], ("S035M", "S004M"), _ratio, rel(rel_tol=2e-4),
               (_ESTABLISHED + "test_H_082_three_different_lepton_masses_with_two_ninths",
                _MODEM + "test_the_screenings_weights_and_the_leptons_places"), ("S035M",)),
    Comparison("sin2_theta_eff", "weak mixing angle at the hinge against the effective angle at the Z",
               r"\sin^2\theta_W=\alpha\omega=\frac{1-u^2}{4}=\frac{15}{64}\quad(u=-\tfrac14)",
               unification.hinge_weak_angle, ("S044SEF",), _first,
               target("15/64 is read at the hinge; the PDG's effective angle at the Z is not (no running from the "
                      "hinge to the Z in the package yet)"),
               ("observer/sheets/test_layers_sheet.py::test_target_the_effective_weak_angle_at_the_z_from_the_package_is_the_pdgs",),
               ("S044SEF",)),
    Comparison("w_z_mass_ratio", "W to Z mass ratio from the hinge's weak angle, on shell",
               r"\frac{m_W}{m_Z}=\cos\theta_W=\sqrt{1-\tfrac{15}{64}}=\tfrac78",
               lambda: math.sqrt(1 - unification.hinge_weak_angle()), ("S043MR",), _first,
               rel(rel_tol=ONE_PER_CENT), (_SELF,), ("S043MR",)),
    Comparison("w_mass_from_fermi", "W mass from Fermi's constant with the day's weak coupling",
               r"m_W=\sqrt{\frac{\pi\,\alpha_W}{\sqrt2\,G_F}},\quad \alpha_W=\frac{1}{30}",
               _w_mass_from_fermi, ("S043M",), _in_gev, rel(rel_tol=0.015),
               ("laws/test_views_of_the_basics.py::test_alpha_W_in_einstein_is_fermis_constant_over_the_w_mass",),
               ("S043M",), "GeV"),
    Comparison("z_mass_from_fermi", "Z mass from Fermi's constant with the day's weak coupling and the hinge's angle",
               r"m_Z=\frac{m_W}{\cos\theta_W}=\sqrt{\frac{\pi\,\alpha_W}{\sqrt2\,G_F}}\Big/\sqrt{1-\tfrac{15}{64}}",
               _z_mass_from_fermi, ("S044M",), _in_gev, rel(rel_tol=ONE_PER_CENT), (_SELF,), ("S044M",), "GeV"),
    Comparison("top_charge", "the up-type quark's charge against the top quark's measured charge",
               r"Q_u=T_3+Y=\tfrac23", lambda: hadrons.quark("u", 0).charge, ("Q007TQ",), _first, sigma(1),
               (_SELF,), ("Q007TQ",), "e"),
    Comparison("up_electron_bare", "u-quark to electron mass ratio, bare holon seesaw",
               r"\frac{m_u}{m_e}=2\ \ \text{(bare seesaw)}", lambda: kinematics.pdg_matter_ratio_gaps()["u/e"][0],
               ("Q002M", "S003M"), _ratio, target("bare seesaw masses are of order one; the modem's spread is owed"),
               ("observer/particles/test_kinematics.py::test_CRY_NEW_287_bare_seesaw_mass_ratios",), ("Q002M",)),
    Comparison("down_electron_bare", "d-quark to electron mass ratio, bare holon seesaw",
               r"\frac{m_d}{m_e}=\tfrac73\ \ \text{(bare seesaw)}",
               lambda: kinematics.pdg_matter_ratio_gaps()["d/e"][0],
               ("Q001M", "S003M"), _ratio, target("bare seesaw masses are of order one; the modem's spread is owed"),
               ("observer/particles/test_kinematics.py::test_CRY_NEW_287_bare_seesaw_mass_ratios",), ("Q001M",)),
    Comparison("top_electron_bare", "t-quark to electron mass ratio, bare holon seesaw",
               r"\frac{m_t}{m_e}=\sqrt{10}\ \ \text{(bare seesaw)}",
               lambda: kinematics.pdg_matter_ratio_gaps()["Q/e"][0],
               ("Q007TP", "S003M"), _ratio, target("bare seesaw masses are of order one; the modem's spread is owed"),
               ("observer/particles/test_kinematics.py::test_CRY_NEW_287_bare_seesaw_mass_ratios",), ("Q007TP",)),
    Comparison("neutron_proton_bare", "neutron minus proton mass, bare holon",
               r"m_n-m_p=0\ \ \text{(both } m=6\sqrt6\text{)}",
               lambda: nucleon_views.nucleon_relativistic_vs_pdg()["holon_mn_minus_mp"],
               ("S017M", "S016M"), _difference, target("the bare holon does not split the nucleons; owed"),
               ("observer/nuclei/test_nucleon_views.py::test_owed_nucleon_mass_and_splitting_vs_pdg",), ("S017M",), "MeV"),
    Comparison("neutron_proton_step", "neutron minus proton mass, the machine's down-up step less the quarks' light",
               r"m_n-m_p=(m_d-m_u)-\frac{\alpha\hbar c}{3\sqrt2\,u},\ m_d-m_u=m_e\ (k=0),\ u=\frac{3\sqrt5\,\hbar}{m_N c}",
               _neutron_step, ("S017M", "S016M"), _difference,
               target("one electron mass of down-up step less a third of a like pair's light at one raster step; the "
                      "step and the light are not seen through the modem here"),
               (_SELF, "observer/particles/test_pdg_views.py::test_the_neutron_step_is_the_machines_down_up_step_less_the_light",
                "math/kind/test_particles.py::test_the_down_up_step_in_the_machine"), ("S017M",), "MeV"),
    Comparison("proton_electron_bare", "proton to electron mass ratio, bare holon",
               r"\frac{m_p}{m_e}=\frac{E_p}{E_e}=1\ \ \text{(bare holon)}",
               lambda: nucleon_views.nucleon_relativistic_vs_pdg()["holon_mp_over_meL"],
               ("S016M", "S003M"), _ratio, target("in the bare holon every root weighs alike (6 pi^5 is a count "
                                                  "match, kept off the list: CRY-NEW-164, CRY-NEW-165)"),
               ("observer/nuclei/test_nucleon_views.py::test_owed_nucleon_mass_and_splitting_vs_pdg",), ("S016M",)),
    Comparison("proton_lifetime_x12", "proton lifetime with the X roots where alpha_1 = alpha_2 meet",
               r"\tau_p\sim\frac{M_X^4}{\alpha_X^2\,m_p^5},\quad M_X:\ \alpha_1=\alpha_2",
               lambda: _proton_lifetime(1, 2), ("S016T",), _first,
               target("the meeting of alpha_1 and alpha_2 puts the X roots too light; the X roots are excluded "
                      "there"),
               ("modem/translation/test_unification.py::"
                "test_where_alpha_1_and_alpha_2_meet_the_x_roots_give_the_proton_about_ten_to_the_23_years",
                "observer/particles/test_pdg_views.py::test_target_every_target_row_is_the_pdgs"), (), "years"),
    Comparison("proton_lifetime_x23", "proton lifetime with the X roots where alpha_2 = alpha_3 meet",
               r"\tau_p\sim\frac{M_X^4}{\alpha_X^2\,m_p^5},\quad M_X:\ \alpha_2=\alpha_3",
               lambda: _proton_lifetime(2, 3), ("S016T",), _first, above_limit(),
               ("modem/translation/test_unification.py::test_the_proton_outlives_the_pdgs_limit_where_alpha_2_and_alpha_3_meet",),
               (), "years"),
)


@dataclass(frozen=True)
class Row:
    key: str
    name: str
    law: str
    predicted: float
    exact: str | None
    pdg: tuple[str, ...]
    measured: float
    error: float | None
    is_limit: bool
    pull: float | None
    rel_err: float | None
    miss: float | None              # rel_err, or for a lower limit the orders below it, log10(limit/predicted)
    status: str
    within: bool                    # passes its tolerance; for a target row: within the PDG's error, or above its limit
    off: bool                       # a target row (the JSON's 'off', which the site reads)
    off_reason: str                 # why the package does not reach it yet
    tests: tuple[str, ...]
    covers: tuple[str, ...]
    unit: str
    tolerance: str


def _status(predicted: float, measured: float, pull: float | None, rel_err: float | None, is_limit: bool) -> str:
    if is_limit:
        return "within limit" if predicted >= measured else "off"
    if pull is not None and abs(pull) <= 1:
        return "within error"
    if rel_err is not None and abs(rel_err) <= ONE_PER_CENT:
        return "within 1%"
    return "off"


def _tolerance_text(t: Tolerance) -> str:
    if t.kind == "sigma":
        return f"within {t.bound:g} sigma"
    if t.kind == "rel":
        return f"|rel| <= {t.bound:g}"
    if t.kind == "limit":
        return "above the lower limit"
    return "a target: within the PDG's error or above its limit (an expected failure while not reached)"


def evaluate(c: Comparison) -> Row:
    p = c.predict()
    exact = str(p) if isinstance(p, Fraction) else None
    predicted = float(p)
    ms = [read(i) for i in c.pdg]
    is_limit = any(m.is_limit for m in ms)
    measured, error = _propagate(c.measure, ms)
    if is_limit:
        pull = rel_err = None
        miss = math.log10(measured / predicted)
    else:
        rel_err = (predicted - measured) / measured
        pull = (predicted - measured) / error if error else None
        miss = rel_err
    status = _status(predicted, measured, pull, rel_err, is_limit)
    t = c.tolerance
    if t.kind == "sigma":
        within = pull is not None and t.bound is not None and abs(pull) <= t.bound
    elif t.kind == "rel":
        within = rel_err is not None and t.bound is not None and abs(rel_err) <= t.bound
    else:                                       # 'limit', and a target row: the PDG's error or its limit
        within = predicted >= measured if is_limit else pull is not None and abs(pull) <= 1
    law = c.law if isinstance(c.law, str) else c.law()
    return Row(c.key, c.name, law, predicted, exact, c.pdg, measured, error, is_limit, pull, rel_err, miss, status,
               within, t.kind == "target", t.reason, c.tests, c.covers, c.unit, _tolerance_text(t))


@lru_cache(maxsize=1)
def _rows() -> tuple[Row, ...]:
    return tuple(evaluate(c) for c in COMPARISONS)


def rows() -> list[Row]:
    return list(_rows())


def row(key: str) -> Row:
    for r in _rows():
        if r.key == key:
            return r
    raise KeyError(key)


def coverage() -> dict[str, Any]:
    covered: dict[str, list[str]] = {}
    good: set[str] = set()
    for r in _rows():
        for pid in r.covers:
            covered.setdefault(pid, []).append(r.key)
            if not r.off:
                good.add(pid)
    missing = [{"pdgid": pid, "name": name, "missing_reason": MISSING_REASON.get(pid, "")}
               for pid, name in HEADLINE.items() if pid not in covered]
    return {
        "measured_count": len(HEADLINE),
        "covered_count": len(covered),
        "covered_not_off_count": len(good),
        "coverage": len(covered) / len(HEADLINE),
        "headline": [{"pdgid": pid, "name": name, "covered_by": covered.get(pid, [])} for pid, name in HEADLINE.items()],
        "missing": missing,
    }


def no_pdg_value() -> list[dict[str, Any]]:
    """Predictions the PDG summary table has no row to meet (the table carries no alpha_s(M_Z), alpha(M_Z) or CKM)."""
    out: list[dict[str, Any]] = []
    for key, name, law, value in (
        ("alpha_s_hinge", "strong coupling at the hinge", r"\alpha_s=\frac{3}{30}=\frac{1}{10}",
         projection.strong_coupling()),
        ("alpha_em_hinge", "fine-structure constant at the hinge", r"\alpha=\alpha_W\sin^2\theta_W=\frac{1}{128}",
         unification.hinge_weak_angle() * projection.weak_coupling()),
        ("alpha_s_meeting", "strong coupling at the Z from the alpha_1 = alpha_2 meeting",
         r"\frac{1}{\alpha_3(M_Z)}=\frac{1}{\alpha_X}+\frac{b_3}{2\pi}\ln\frac{M_X}{M_Z}",
         1 / unification.predicted_inverse_coupling(unification.meeting(1, 2), 3)),
    ):
        out.append({"key": key, "name": name, "law": law, "predicted": float(value), "exact": str(value),
                    "why": "the PDG summary table (registry/data/pdg_summaries.csv) has no row for it, and the PDG's "
                           "REST service has no node that carries it (the W and Z nodes S043, S044 checked, run 2568)"})
    return out


def to_json() -> dict[str, Any]:
    rs = _rows()
    values = [abs(r.rel_err) for r in rs if r.rel_err is not None]
    values_not_off = [abs(r.rel_err) for r in rs if r.rel_err is not None and not r.off]

    def count(s: str) -> int:
        return sum(1 for r in rs if r.status == s)
    cov = coverage()
    return {
        "chart": "pdg",
        "title": TITLE,
        "status": "computed",
        **{k: cov[k] for k in ("measured_count", "covered_count", "covered_not_off_count", "coverage")},
        "median_rel_err": statistics.median(values) if values else None,
        "median_rel_err_not_off": statistics.median(values_not_off) if values_not_off else None,
        "row_count": len(rs),
        "within_error_count": count("within error"),
        "within_1pct_count": count("within 1%"),
        "within_limit_count": count("within limit"),
        "off_count": count("off"),
        "rows": [{
            "key": r.key, "name": r.name, "law": r.law, "predicted": r.predicted, "exact": r.exact,
            "pdgid": list(r.pdg), "measured": r.measured, "error": r.error, "is_limit": r.is_limit, "unit": r.unit,
            "pull": r.pull, "rel_err": r.rel_err, "miss": r.miss, "status": r.status, "tolerance": r.tolerance,
            "within": r.within, "off": r.off, "off_reason": r.off_reason,
            "tests": list(r.tests), "covers": list(r.covers),
        } for r in rs],
        "headline": cov["headline"],
        "missing": cov["missing"],
        "no_pdg_value": no_pdg_value(),
        "source": "physics.observer.particles.pdg_views; measured: registry/data/pdg_summaries.csv via physics.data.pdg",
    }


def write(path: str = JSON_PATH) -> str:
    with open(path, "w", encoding="utf-8") as f:
        json.dump(to_json(), f, indent=1)
        f.write("\n")
    return path


if __name__ == "__main__":
    print(write())
