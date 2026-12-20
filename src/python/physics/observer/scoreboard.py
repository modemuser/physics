"""The scoreboard: where the package stands against the five measured data sets, every entry of each (15 Dec).

The front page draws this; nothing here is physics of its own. Each entry of a data set gets exactly one class:

    within error   the package's value lies within the measurement's stated uncertainty (|n sigma| <= 1; above a
                   lower limit where the data set gives a limit; an exact value met to the float's rounding)
    close          outside the error, but within the relative deviation config calls scoreboard_close (an
                   interpretation, priced; 1/1000 proposed 15 Dec)
    missed         the package computes it, and it is further off
    input          the package takes the measured value as given: a measured real config puts in, or a value a
                   module reads as a scale or a unit. Shown as an input, never counted as a hit
    not yet        no comparison in the package: no law for it, or a law no test compares with this data set

Precedence: a measured real config puts in is an input even where a law also derives it (alpha: the hinge's 1/128
read at the Z, in `why`); otherwise a compared entry takes its comparison's class; otherwise a value the package
reads is an input. Each comparison calls the SAME package function as the test that holds it (`test`,
module::function under physics.tests): the PDG's through observer.particles.pdg_views (its one list), the rest listed here.
Where several comparisons meet one entry the board shows the best and names the others in `why`.

The unit of entry, the whole data set as the denominator:

    CODATA   every recommended value of the 2022 adjustment (codata.table()): the constants are the data set
    PDG      every row of the PDG summary tables that carries a value (masses, widths, branching fractions, moments,
             mixings, limits: data.pdg.summaries()), and every row of the 2024 Review's tables
             (data.pdg.review_rows()); a summary row with no value is a listing, not a measurement
    NIST     every element's first ionization energy (data.nist.ionization_energies(0)), and every level NIST
             gives for hydrogen, H I (data.nist.nist_levels('H I')), the ionization limit included
    IAEA     every measured binding of a nuclide of two nucleons or more (data.iaea.bindings()), and every
             ground state's J-pi the IAEA gives (data.iaea.ground_spins())
    Planck   the 27 parameters of Planck 2018 VI, Table 2, in the combination the package quotes,
             TT,TE,EE+lowE+lensing+BAO (data.planck.table2_parameters()): the other five combinations
             measure the same parameters with less data

    table()      every row (cached: the Hartree-Fock atoms and the swap's clusters take most of the time)
    summary()    per data set the count of each class and the total
    recall(row)  the row's package call made again, uncached
    classify(ours, measured, uncertainty, lower_limit=False)   (class, deviation in sigma, relative deviation)
    deviation_summary(dataset, functions, kinds)   how close the compared rows come, whatever the error bars: the
                 median relative deviation, the rms, the counts within 1 and 0.1 per cent (the papers tie to it)
"""
from __future__ import annotations

import math
import time
from dataclasses import dataclass
from collections.abc import Mapping
from functools import lru_cache, partial

from physics.cache import freeze, tick_cache
from typing import Callable

from physics import config
from physics.observer import si
from physics.data import codata

BORROWED_LAWS: tuple[str, ...] = ()

DATASETS = ("CODATA", "PDG", "NIST", "IAEA", "Planck")
CLASSES = ("within error", "close", "missed", "input", "not yet")
ROUNDING_TOL = 10 ** -12           # an exact measured value (uncertainty 0) is met to the float's rounding, relative
SECONDS: dict[str, float] = {}     # the time table() took per data set, for the reader

NO_LAW = "no law in the package"


@dataclass(frozen=True)
class Row:
    dataset: str
    key: tuple                      # (kind, ...): ('constant', name), ('summary', pdgid), ('review', name),
                                    # ('ionization', Z), ('H I', config, J), ('binding', Z, N), ('J-pi', Z, N),
                                    # ('parameter', name)
    name: str
    unit: str
    measured: float | None          # the entry's value as its data module gives it
    uncertainty: float | None       # its standard uncertainty (the mean of the two where they differ)
    text: str                       # the data module's printed text (PDG), or the J-pi (IAEA)
    is_limit: bool
    klass: str                      # one of CLASSES
    ours: float | None              # the package's value of what is compared
    sigma: float | None             # (ours - measured)/uncertainty of what is compared
    relative: float | None          # (ours - measured)/measured of what is compared
    quantity: str = ""              # what is compared when not the entry itself (a PDG ratio or difference)
    compared: float | None = None   # its measured side, built from the data module
    test: str | None = None         # the test that holds the comparison, module::function
    function: str = ""              # the package function the value comes from
    where: str = ""                 # an input: the config setting or module:attr that takes it
    why: str = ""                   # an input or not yet: why; otherwise the other comparisons of the entry


@dataclass(frozen=True)
class Compare:
    call: Callable[[], float]       # the package call
    function: str                   # its name
    test: str                       # module::function under physics.tests
    why: str = ""                   # a note: what the law puts in, where it comes from


def classify(ours: float, measured: float, uncertainty: float | None, lower_limit: bool = False,
             cut_off: float = 0) -> tuple[str, float | None, float | None]:
    """(class, deviation in standard uncertainties, relative deviation) of a value of ours against a measured one;
    an exact value (uncertainty 0) is met to the float's rounding, or to its last printed digit (cut_off) where the
    data set prints it cut off"""
    close = float(config.get("scoreboard_close"))
    rel = (ours - measured) / measured if measured else None
    near = rel is not None and abs(rel) <= close
    if lower_limit:
        return ("within error" if ours >= measured else "close" if near else "missed"), None, rel
    n = (ours - measured) / uncertainty if uncertainty else None
    if n is not None and abs(n) <= 1:
        return "within error", n, rel
    if uncertainty == 0 and abs(ours - measured) <= max(ROUNDING_TOL * abs(measured), cut_off):
        return "within error", n, rel
    return ("close" if near else "missed"), n, rel


def _row(dataset: str, key: tuple, name: str, unit: str, measured: float | None, uncertainty: float | None,
         text: str = "", is_limit: bool = False, compare: Compare | None = None, ours: float | None = None,
         inp: tuple[str, str] | None = None, why: str = "", cut_off: float = 0) -> Row:
    """one row: an input (inp = (where, why)), a comparison (compare, with ours), or not yet"""
    base = dict(dataset=dataset, key=key, name=name, unit=unit, measured=measured, uncertainty=uncertainty,
                text=text, is_limit=is_limit)
    if inp is not None:
        return Row(**base, klass="input", ours=None, sigma=None, relative=None, where=inp[0],
                   why=inp[1] + (f"; {why}" if why else ""))
    if compare is not None and measured is not None:
        value = compare.call() if ours is None else ours
        _CALLS[(dataset, key)] = compare.call
        k, n, rel = classify(value, measured, uncertainty, lower_limit=is_limit, cut_off=cut_off)
        return Row(**base, klass=k, ours=value, sigma=n, relative=rel, test=compare.test,
                   function=compare.function, why=compare.why)
    return Row(**base, klass="not yet", ours=None, sigma=None, relative=None, why=why or NO_LAW)


def _none_if_nan(x: float) -> float | None:
    return None if math.isnan(x) else x


def _symmetric(plus: float | None, minus: float | None) -> float | None:
    es = [e for e in (plus, minus) if e is not None]
    return sum(es) / len(es) if es else None


def _test(path: str) -> str:
    """'observer/particles/test_pdg_views.py::name' (observer.particles.pdg_views' form) as module::function under physics.tests"""
    file, fn = path.split("::")
    return "physics.tests." + file[:-len(".py")].replace("/", ".") + "::" + fn


# ---------------------------------------------------------------------------------------------------- CODATA

# what the package takes from CODATA as given: (where, why)
_UNIT = "a unit of the SI the package writes its values in"
CODATA_INPUTS: dict[str, tuple[str, str]] = {
    "fine-structure constant": ("alpha_em", "put in: the atoms' Coulomb strength and the light's coupling"),
    "inverse fine-structure constant": ("alpha_em", "put in: config reads alpha as one over this"),
    "proton-electron mass ratio": ("mass_ratio_mp_me", "put in: hydrogen's reduced mass on the net"),
    "speed of light in vacuum": ("physics.math.units:CODATA_NAME", "the SI's defining constant: " + _UNIT),
    "reduced Planck constant": ("physics.math.units:CODATA_NAME", "an axis' SI size (si.value takes hbar as h over "
                                                              "the turn)"),
    "Newtonian constant of gravitation": ("physics.math.units:CODATA_NAME", "G read as an axis' SI size: the Planck units"),
    "Boltzmann constant": ("physics.math.units:CODATA_NAME", "the SI's defining constant: " + _UNIT),
    "Planck constant": ("physics.observer.si:value", "the SI's defining constant: hbar is h over the turn"),
    "elementary charge": ("physics.observer.si:named_units", "the SI's defining constant: the electron volt"),
    "Hartree energy": ("physics.observer.si:named_units", "the Hartree, the atoms' unit of energy"),
    "Rydberg constant times hc in J": ("physics.observer.si:named_units", "the Rydberg, a named unit of energy"),
    "Bohr radius": ("physics.observer.si:named_units", "the atoms' unit of length"),
    "atomic mass constant": ("physics.observer.si:named_units", "the unit u"),
    "electron mass": ("physics.observer.si:named_units", "the unit m_e; the electron in Planck units (rotation_sheet)"),
    "vacuum electric permittivity": ("physics.observer.sheets.rotation_sheet:CODATA_READ", "charge's axis in SI"),
    "proton mass": ("physics.observer.sheets.rotation_sheet:CODATA_READ", "the proton in Planck units, the mass of alpha_G"),
    "reduced Compton wavelength": ("physics.observer.atoms.coulomb_from_the_net:largest_step_m", "the net's step in metres"),
    "proton rms charge radius": ("physics.observer.atoms.lamb:finite_size", "the proton's size on hydrogen's s levels "
                                                                  "(run 2703)"),
    "deuteron rms charge radius": ("physics.observer.atoms.lamb:finite_size", "the deuteron's size on deuterium's s levels "
                                                                    "(run 2709)"),
    "deuteron mass energy equivalent in MeV": ("physics.observer.atoms.transitions:nucleus_mass", "deuterium's nucleus, its "
                                                                                        "reduced mass (run 2708)"),
    "Rydberg constant": ("physics.observer.atoms.lamb:rydberg_scale", "hydrogen's scale when config hydrogen_scale reads "
                                                            "'Rydberg constant' (run 2704; the default forms it from "
                                                            "alpha and m_e)"),
    "Fermi coupling constant": ("physics.observer.particles.pdg_views:_w_mass_from_fermi", "G_F sets the W mass's scale"),
    "reduced Planck constant in eV s": ("physics.observer.particles.pdg_views:_proton_lifetime",
                                        "turns the proton's lifetime into years"),
    "Planck mass energy equivalent in GeV": ("physics.observer.particles.quark_colour:PLANCK", "the Planck scale of the "
                                                                                      "couplings' running"),
    "proton mass energy equivalent in MeV": ("physics.observer.nuclei.few_body:nucleon_rest_energy",
                                             "the nucleon's rest energy, the walk's scale; the proton of alpha_G"),
    "neutron mass energy equivalent in MeV": ("physics.observer.nuclei.few_body:nucleon_rest_energy",
                                              "the nucleon's rest energy, the walk's scale"),
}
CODATA_ALSO = {
    "fine-structure constant": "also derived: 1/alpha(0) from the hinge's 1/128 read at the Z with the W "
                               "(physics.tests.observer.atoms.test_alpha_from_the_hinge::"
                               "test_the_hinge_read_at_the_z_with_the_w_gives_alpha_at_zero), within config's "
                               "alpha_one_loop_budget",
}
CODATA_ALSO["inverse fine-structure constant"] = CODATA_ALSO["fine-structure constant"]


def _hinge():
    from physics.observer.matter.thermo.modem_information import HINGE_U
    return HINGE_U


def _proton_gev() -> float:
    return si.convert(codata.value("proton mass energy equivalent in MeV")[0], "MeV", "GeV")


def _stefan_boltzmann() -> float:
    """sigma = pi^2/60 from the crowd's whole counts, in SI with k_B, hbar, c (si.value: hbar = h/turn, exact)"""
    from physics.observer.spacetime import evaporation
    return evaporation.stefan_boltzmann() * si.value("k_B") ** 4 / (si.value("hbar") ** 3 * si.value("c") ** 2)


def _alpha_g_over_proton_squared() -> float:
    """G/(hbar c) in (GeV/c^2)^-2: the machine's alpha_G = 2^-127 at the hinge over the proton's mass squared"""
    from physics.modem.modulation import tick_laws
    return float(tick_laws.gravitational_coupling(_hinge())) / _proton_gev() ** 2


def _electron_anomaly() -> float:
    """a_e = a_2 alpha, a_2 the one loop read through the modem on the electron's first line (alpha put in)"""
    from physics.machine.tick import DAY
    from physics.observer.particles import anomalous_moment as A
    return A.one_loop_modem_value(A.lines()["e"][0], DAY, A.theta_turn).real * float(config.get("alpha_em"))


def _muon_anomaly() -> float:
    """the discrete day's series on the electron's first line, summed at alpha (no line of the muon's own)"""
    from physics.machine.tick import DAY
    from physics.observer.particles import anomalous_moment as A
    series = A.anomaly_by_line(A.photon_corners(), DAY, 4, A.theta_turn)["e"][0]
    return A.anomaly(float(config.get("alpha_em")), series)


def _hydrogen_hartree_fock() -> float:
    from physics.observer.atoms.field import hartree_fock as X
    return X.first_ionization(1)


def _codata_compared() -> dict[str, Compare]:
    from physics.modem.translation import unification
    return {
        "Stefan-Boltzmann constant": Compare(
            _stefan_boltzmann, "physics.observer.spacetime.evaporation.stefan_boltzmann",
            "physics.tests.observer.spacetime.test_evaporation::test_stefan_boltzmann_from_the_crowds_whole_counts",
            "k_B, hbar, c the SI's"),
        "weak mixing angle": Compare(
            lambda: float(unification.hinge_weak_angle()), "physics.modem.translation.unification.hinge_weak_angle",
            "physics.tests.observer.sheets.test_layers_sheet::test_target_the_weak_mixing_angle_from_the_package_is_codatas",
            "15/64 at the hinge against CODATA's on-shell angle"),
        "electron mag. mom. anomaly": Compare(
            _electron_anomaly, "physics.observer.particles.anomalous_moment.one_loop_modem_value",
            "physics.tests.observer.particles.test_anomalous_moment::test_target_the_electron_anomaly_is_codatas",
            "alpha put in"),
        "muon mag. mom. anomaly": Compare(
            _muon_anomaly, "physics.observer.particles.anomalous_moment.anomaly",
            "physics.tests.observer.particles.test_anomalous_moment::test_target_the_muon_anomaly_is_codatas",
            "the electron's first line (the test spans all five), alpha put in"),
        "Newtonian constant of gravitation over h-bar c": Compare(
            _alpha_g_over_proton_squared, "physics.modem.modulation.tick_laws.gravitational_coupling",
            "physics.tests.laws.test_views_of_the_basics::"
            "test_alpha_G_in_quantum_is_the_proton_mass_over_the_planck_mass_squared",
            "the proton's mass (CODATA) taken as given"),
        "Rydberg constant times hc in eV": Compare(
            _hydrogen_hartree_fock, "physics.observer.atoms.field.hartree_fock.first_ionization",
            "physics.tests.test_site_status::test_nist_status_matches_package",
            "Hartree-Fock of hydrogen, a fixed nucleus; Coulomb and alpha put in, the Hartree a unit"),
    }


def _codata_rows() -> list[Row]:
    compared = _codata_compared()
    out = []
    for q in codata.table():
        v, u, unit = codata.value(q)
        args = ("CODATA", ("constant", q), q, unit, v, u)
        if q in CODATA_INPUTS:
            out.append(_row(*args, inp=CODATA_INPUTS[q], why=CODATA_ALSO.get(q, "")))
        else:
            out.append(_row(*args, compare=compared.get(q), cut_off=codata.cut_off(q)))
    return out


# ---------------------------------------------------------------------------------------------------- PDG

PDG_INPUTS: dict[str, tuple[str, str]] = {
    "S003M": ("physics.observer.particles.pdg_views:MISSING_REASON", "the unit: the package gives mass ratios, the "
                                                            "electron's mass sets the scale"),
}


def _review_compared() -> dict[str, Compare]:
    from physics.modem import projection
    return {
        "inverse_alpha_msbar_mz_2022": Compare(
            lambda: 1 / float(projection.fine_structure(_hinge())), "physics.modem.projection.fine_structure",
            "physics.tests.modem.test_modem::test_the_fine_structure_constant_through_the_modem",
            "the hinge's 1/128 against the MS-bar coupling at the Z"),
    }


def _pdg_attached() -> dict[str, list]:
    """the comparisons of observer.particles.pdg_views by the PDG id each reaches: its headline ids, or its one id"""
    from physics.observer.particles import pdg_views
    out: dict[str, list] = {}
    for c in pdg_views.COMPARISONS:
        for pid in c.covers or (c.pdg if len(c.pdg) == 1 else ()):
            out.setdefault(pid, []).append(c)
    return out


def _pdg_row(pid: str, m, comparisons: list) -> Row:
    from physics.observer.particles import pdg_views
    base = ("PDG", ("summary", pid), m.description, m.unit, m.value, _symmetric(m.error_positive, m.error_negative),
            m.text, m.is_limit)
    if pid in PDG_INPUTS:
        return _row(*base, inp=PDG_INPUTS[pid])
    if not comparisons:
        return _row(*base)
    rank = {k: i for i, k in enumerate(CLASSES)}
    cands = []
    for c in comparisons:
        e = pdg_views.row(c.key)
        k, n, rel = classify(e.predicted, e.measured, e.error, lower_limit=e.is_limit)
        cands.append((rank[k], abs(rel) if rel is not None else math.inf, c, e, k, n, rel))
    cands.sort(key=lambda t: t[:2])
    _, _, c, e, k, n, rel = cands[0]
    also = "; ".join(f"also {o[2].key}: {o[4]}" for o in cands[1:])
    _CALLS[("PDG", ("summary", pid))] = lambda c=c: float(c.predict())
    return Row(*base, klass=k, ours=e.predicted, sigma=n, relative=rel, quantity=c.name, compared=e.measured,
               test=_test(c.tests[0]), function=f"physics.observer.particles.pdg_views:{c.key}",
               why="; ".join(x for x in (e.off_reason, also) if x))


def _pdg_rows() -> list[Row]:
    from physics.data import pdg as PM
    attached = _pdg_attached()
    out = []
    for r in PM.summaries():
        if r["value"] in ("", "None"):
            continue
        out.append(_pdg_row(r["pdgid"], PM.value(r["pdgid"]), attached.get(r["pdgid"], [])))
    compared = _review_compared()
    for r in PM.review_rows():
        m = PM.review(r["name"])
        out.append(_row("PDG", ("review", r["name"]), m.description, m.unit, m.value,
                        _symmetric(m.error_positive, m.error_negative), m.text, False, compare=compared.get(r["name"])))
    return out


# ---------------------------------------------------------------------------------------------------- NIST


def _outer(z: int) -> str | None:
    """the outermost occupied subshell of atom z in NIST's ground configuration (observer.atoms.valence), as Hartree-Fock's
    first_ionization takes it: highest n, then highest l"""
    from physics.observer.atoms import valence
    try:
        cfg = [o for o, k in valence.measured_configuration(z).items() if k]
    except (KeyError, ValueError, IndexError):
        return None
    return max(cfg, key=lambda o: (int(o[:-1]), "spdfg".index(o[-1]))) if cfg else None


def _hartree_fock(z: int) -> float:
    from physics.observer.atoms.field import hartree_fock as X
    return X.first_ionization(z)


def _hydrogen_mu_ev() -> float:
    """hydrogen's reduced mass in eV, the PDG's electron and proton"""
    from physics.data import pdg as PM
    m_e, m_p = (si.convert(PM.mass(i).value, "MeV", "eV") for i in ("S003", "S016"))
    return m_e * m_p / (m_e + m_p)


def _hydrogen_binding_ev(n: int, j: float) -> float:
    """the lens's binding of a hydrogen level, mu (1 - sech y) at tanh y = u its speed (modem.projection.lens.level_speed; alpha
    put in), written mu u^2/(1 + sqrt(1 - u^2)) (observer.atoms.transitions.lens_binding) so that differences of levels keep
    their digits (run 2709: mu (sech y_n - sech y_1) lost 10 to 19 kHz)"""
    from physics.observer.atoms.transitions import lens_binding
    from physics.modem.projection import lens
    return lens_binding(_hydrogen_mu_ev(), lens.level_speed(n, j, float(config.get("alpha_em"))))


def _hydrogen_ionization_ev() -> float:
    """the ground's binding mu (1 - sech y), tanh y = alpha: Dirac's level through the lens (modem.projection.lens.seen_binding),
    in the form that keeps its digits"""
    return _hydrogen_binding_ev(1, 1 / 2)


def _hydrogen_level_cm(n: int, j: float) -> float:
    """a level of hydrogen above the ground, cm^-1: mu (sech y_nj - sech y_1s) (the lens), as the difference of the
    two bindings"""
    return (_hydrogen_binding_ev(1, 1 / 2) - _hydrogen_binding_ev(n, j)) * si.convert(1, "eV", "cm^-1")


def _hydrogen_shift_cm(n: int, l: int, j: float) -> float:
    """what the lens leaves out of a hydrogen level, cm^-1: the recoil, the Lamb shift to two loops and
    alpha (Z alpha)^6, Salpeter's recoil, the proton's size (observer.atoms.lamb.level_shift; alpha put in, the PDG's electron
    and reduced mass, CODATA's proton radius)"""
    from physics.observer.atoms import lamb
    from physics.data import pdg as PM
    m_e = si.convert(PM.mass("S003").value, "MeV", "eV")
    return lamb.level_shift(n, l, j, 1, float(config.get("alpha_em")), m_e, _hydrogen_mu_ev()) * si.convert(1, "eV", "cm^-1")


def _hydrogen_scale() -> float:
    """the factor of the scale (config hydrogen_scale; observer.atoms.lamb.rydberg_scale): 1 for alpha^2 m_e/2 from alpha and
    the PDG's m_e, CODATA's R_inf over it for 'Rydberg constant'"""
    from physics.observer.atoms import lamb
    from physics.data import pdg as PM
    return lamb.rydberg_scale(float(config.get("alpha_em")), si.convert(PM.mass("S003").value, "MeV", "eV"))


def _hydrogen_level_qed_cm(n: int, l: int, j: float) -> float:
    """a level above the ground, cm^-1: the lens plus what it leaves out, on the level and on the ground, on the scale"""
    return (_hydrogen_level_cm(n, j) + _hydrogen_shift_cm(n, l, j) - _hydrogen_shift_cm(1, 0, 1 / 2)) * _hydrogen_scale()


def _hydrogen_ionization_qed_cm() -> float:
    """the ionization limit, cm^-1: the lens's ground binding less what the lens leaves out of the ground, on the
    scale"""
    return (_hydrogen_ionization_ev() * si.convert(1, "eV", "cm^-1") - _hydrogen_shift_cm(1, 0, 1 / 2)) * _hydrogen_scale()


_LENS = "Dirac's level through the lens; alpha and the Coulomb law put in, the reduced mass from the PDG; no Lamb shift"
_QED = ("Dirac's level through the lens with the Lamb shift of every level (Bethe's logarithm from hydrogen's own "
        "levels; the form factor's slope and the anomalous moment put in; two loops, alpha (Z alpha)^6 and Salpeter's "
        "recoil put in or borrowed from CODATA 2010), the two-body recoil and the proton's size (CODATA's r_p)")
_HF = "Hartree-Fock from NIST's ground configuration (configurations averaged, no correlation); Coulomb and alpha put in"


def _nist_rows() -> list[Row]:
    return _nist_ionization_rows() + list(_nist_hydrogen_rows())


def _nist_ionization_rows() -> list[Row]:
    from physics.data import nist as AM
    out = []
    for z, (sym, v) in AM.ionization_energies(0).items():
        args = ("NIST", ("ionization", z), f"{sym} first ionization energy", "eV", v.x, _none_if_nan(v.s))
        outer = _outer(z)
        if z == 1:
            cmp = Compare(_hydrogen_ionization_ev, "physics.modem.projection.lens.seen_binding",
                          "physics.tests.observer.atoms.test_binding::"
                          "test_hydrogen_levels_are_the_electron_through_the_lens_at_bohr_speed", _LENS)
            out.append(_row(*args, compare=cmp))
        elif outer in ("2p", "3p"):
            cmp = Compare(partial(_hartree_fock, z), "physics.observer.atoms.field.hartree_fock.first_ionization",
                          "physics.tests.observer.atoms.field.test_field::test_target_the_first_ionization_of_the_p_rows_is_nists", _HF)
            out.append(_row(*args, compare=cmp))
        elif outer is not None and int(outer[:-1]) <= 3 or sym in ("Ag", "Au"):
            out.append(_row(*args, why="computed by observer.atoms.field.hartree_fock.first_ionization; no test compares it "
                                       "with NIST"))
        else:
            out.append(_row(*args))
    return out


def _nist_hydrogen_rows() -> tuple[Row, ...]:
    """NIST's levels of hydrogen, H I, against the lens (the table's rows)"""
    return nist_hydrogen_rows()


@lru_cache(maxsize=2)
def nist_hydrogen_rows(with_lamb: bool = False) -> tuple[Row, ...]:
    """NIST's levels of hydrogen, H I (cached apart: the lens is fast, the ionization rows' Hartree-Fock is not);
    with_lamb: beside the table's rows, the same levels with the Lamb shift and the proton's size (HYDROGEN_QED_LAWS)"""
    import re
    from fractions import Fraction
    from physics.data import nist as AM
    saved = dict(_CALLS)
    out = []
    per_cm = si.convert(1, "eV", "cm^-1")
    for r in AM.nist_levels("H I"):
        c, J, v = r["config"], r["J"], r["level"]
        args = ("NIST", ("H I", c, J), f"hydrogen {c} {r['term']} J = {J}".replace("  ", " "), "cm^-1", v.x,
                _none_if_nan(v.s))
        named = re.fullmatch(r"(\d+)[spdfghik]", c)
        if c == "1s":
            out.append(_row(*args, inp=("physics.data.nist:shell", "the zero the levels are counted from "
                                                                        "(NIST's ground of hydrogen is level 0)")))
        elif c == "Limit" and with_lamb:
            out.append(_row(*args, compare=Compare(_hydrogen_ionization_qed_cm, QED_LAW, QED_TEST, _QED)))
        elif c == "Limit":
            cmp = Compare(lambda: _hydrogen_ionization_ev() * per_cm, "physics.modem.projection.lens.seen_binding",
                          "physics.tests.observer.atoms.test_binding::"
                          "test_hydrogen_levels_are_the_electron_through_the_lens_at_bohr_speed", _LENS)
            out.append(_row(*args, compare=cmp))
        elif named and J and not math.isnan(v.x) and with_lamb:
            n, l, j = int(named.group(1)), "spdfghik".index(c[-1]), float(Fraction(J))
            out.append(_row(*args, compare=Compare(partial(_hydrogen_level_qed_cm, n, l, j), QED_LAW, QED_TEST, _QED)))
        elif named and J and not math.isnan(v.x):
            n, j = int(named.group(1)), float(Fraction(J))
            cmp = Compare(partial(_hydrogen_level_cm, n, j), "physics.modem.projection.lens.level_speed",
                          "physics.tests.observer.atoms.test_binding::test_every_hydrogen_like_level_is_the_lens_plus_the_lamb_shift",
                          _LENS)
            out.append(_row(*args, compare=cmp))
        else:
            out.append(_row(*args, why="the lens gives the levels by n, l and j; NIST's level of the whole shell n "
                                       "is not computed"))
    if with_lamb:                                    # rows beside the table: the table's calls stay the lens's
        _CALLS.clear()
        _CALLS.update(saved)
    return tuple(out)


# ---------------------------------------------------------------------------------------------------- IAEA

IAEA_INPUTS: dict[tuple[int, int], tuple[str, str]] = {
    (2, 2): ("helium4_binding", "put in: the unit of the cluster chart"),
    (1, 1): ("deuteron_binding", "put in: the chart's bit of kind is 20 ln 2 of it; the swap's unit"),
}
SWAP_CLUSTERS = ((1, 2), (2, 1))       # the triton and helium-3: the swap's light clusters against the deuteron's
_CHART = ("the cluster chart: a borrowed formula (law_nuclear_cluster_formula) with two terms fitted to this table "
          "(chart_pair, chart_count) and helium-4 its unit")


def _swap(z: int, n: int) -> float:
    """the swap's largest eigenvalue on the cluster over the deuteron's, times the deuteron's measured binding"""
    from physics.data import iaea as NM
    from physics.observer.nuclei.force import exchange as NF
    return NF.cluster_gain(z, n) / NF.cluster_gain(1, 1) * NM.binding(1, 1)


def _chart(z: int, n: int) -> float:
    from physics.observer.nuclei import chart
    return float(chart.binding(z, n))


@lru_cache(maxsize=1)
def _iaea_chart_rows() -> Mapping[tuple[int, int], Row]:
    """the bindings the cluster chart is compared with (cached apart: the chart is fast, the swap and the spins not)"""
    from physics.data import iaea as NM
    ground = NM.ground_states()
    out = {}
    for (z, n), (b, u) in NM.bindings().items():
        if (z, n) in ground and (z, n) not in IAEA_INPUTS:
            out[(z, n)] = _row("IAEA", ("binding", z, n), f"binding of Z = {z}, N = {n}", "MeV", b, u,
                               compare=Compare(partial(_chart, z, n), "physics.observer.nuclei.chart.binding",
                                               "physics.tests.observer.nuclei.test_chart::test_target_every_binding_of_the_chart_is_iaeas",
                                               _CHART))
    return freeze(out)


def _iaea_rows() -> list[Row]:
    from physics.observer.nuclei import established
    from physics.data import iaea as NM
    charted = _iaea_chart_rows()
    out = []
    for (z, n), (b, u) in NM.bindings().items():
        args = ("IAEA", ("binding", z, n), f"binding of Z = {z}, N = {n}", "MeV", b, u)
        if (z, n) in IAEA_INPUTS:
            out.append(_row(*args, inp=IAEA_INPUTS[(z, n)]))
        elif (z, n) in charted:
            out.append(charted[(z, n)])
        elif (z, n) in SWAP_CLUSTERS:
            out.append(_row(*args, compare=Compare(partial(_swap, z, n), "physics.observer.nuclei.force.exchange.cluster_gain",
                                                   "physics.tests.observer.nuclei.force.test_force::"
                                                   "test_the_swap_gives_the_light_nuclei_bindings",
                                                   "the deuteron's binding the unit")))
        else:
            out.append(_row(*args, why="the cluster chart starts at Z, N = 2; the swap's clusters are the triton "
                                       "and helium-3"))
    spins = established.even_even_spins()
    for (z, n), (text, _, _, _) in NM.ground_spins().items():
        why = (f"{NO_LAW} for a ground state's J-pi; observer.nuclei.established.even_even_spins gives total spin S = 0 here "
               f"(no orbital part, no parity) and no test compares it with the IAEA") if (z, n) in spins else \
            f"{NO_LAW} for a ground state's J-pi"
        out.append(_row("IAEA", ("J-pi", z, n), f"ground-state J-pi of Z = {z}, N = {n}", "", None, None, text,
                        why=why))
    return out


# ---------------------------------------------------------------------------------------------------- Planck

def _hubble_kms_mpc() -> float:
    """H0 in km/s/Mpc of the flat universe whose Hubble sphere holds 1920 proton masses over the machine's
    alpha_G^2 (observer.cosmos.hubble with modem.projection's 2^-127 at the hinge)"""
    from physics.modem import projection
    from physics.observer import cosmos
    from physics.data import planck as SM
    h = cosmos.hubble(projection.gravitational_coupling(_hinge()), si.value("G"), codata.value("proton mass")[0],
                      si.value("c"))
    return h * SM.mpc() / 1000


def _planck_rows() -> list[Row]:
    from physics.data import planck as SM
    compared = {"H0": Compare(_hubble_kms_mpc, "physics.observer.cosmos.hubble",
                              "physics.tests.observer.test_cosmos::test_target_the_hubble_constant_from_the_package_is_plancks",
                              "the machine's alpha_G = 2^-127 and config's universe_combinations = 1920, which was "
                              "read from this H0 with CODATA's alpha_G (circular)")}
    out = []
    for p in SM.table2_parameters():
        v, up, lo = SM.table2(p)
        out.append(_row("Planck", ("parameter", p), p, "", v, _symmetric(up, lo), compare=compared.get(p)))
    return out


# ---------------------------------------------------------------------------------------------------- the board

_BUILDERS: tuple[tuple[str, Callable[[], list[Row]]], ...] = (
    ("CODATA", _codata_rows), ("PDG", _pdg_rows), ("NIST", _nist_rows), ("IAEA", _iaea_rows), ("Planck", _planck_rows))
_CALLS: dict[tuple[str, tuple], Callable[[], float]] = {}


@tick_cache()
def _rows(dataset: str) -> tuple[Row, ...]:
    """one data set's rows (cached apart, so a summary of one data set does not build the other four)"""
    t = time.perf_counter()
    out = tuple(dict(_BUILDERS)[dataset]())
    SECONDS[dataset] = time.perf_counter() - t
    return out


@tick_cache()
def _table() -> tuple[Row, ...]:
    out: list[Row] = []
    for ds, _ in _BUILDERS:
        out += _rows(ds)
    return tuple(out)


def table() -> list[Row]:
    """every entry of the five data sets, one row each, in the data modules' order (cached; refresh() rebuilds)"""
    return list(_table())


def refresh() -> None:
    """forget the cached board (after config.override, say)"""
    _table.cache_clear()
    _rows.cache_clear()
    nist_hydrogen_rows.cache_clear()
    _iaea_chart_rows.cache_clear()
    _CALLS.clear()


def dataset_summary(dataset: str) -> dict[str, int]:
    """{class: count, ..., 'total': count} for one data set, from _rows(dataset) alone."""
    out = {k: 0 for k in CLASSES}
    for r in _rows(dataset):
        out[r.klass] += 1
    out["total"] = sum(out[k] for k in CLASSES)
    return out


def summary() -> dict[str, dict[str, int]]:
    """{data set: {class: count, ..., 'total': count}}"""
    return {ds: dataset_summary(ds) for ds in DATASETS}


def recall(row: Row) -> float:
    """the row's package call made again (not cached by the board)"""
    _table()
    return _CALLS[(row.dataset, row.key)]()


# ---------------------------------------------------------------------------------------------------- how close

CHART_LAW = "physics.observer.nuclei.chart.binding"                                   # the cluster chart's rows of the IAEA
HYDROGEN_LAWS = ("physics.modem.projection.lens.level_speed", "physics.modem.projection.lens.seen_binding")   # Dirac's levels through the lens
QED_LAW = "physics.observer.atoms.lamb.level_shift"
QED_TEST = "physics.tests.observer.test_scoreboard::test_the_lamb_shift_brings_nists_hydrogen_levels_to_parts_in_ten_billion"
HYDROGEN_QED_LAWS = (QED_LAW,)   # beside the lens: the lens with everything it leaves out (observer.atoms.lamb.level_shift, the full sum)
BANDS = (10 ** -2, 10 ** -3)            # the relative deviations a summary counts within: one per cent, one per mille


# parts of a data set that build alone, keyed (dataset, functions, kinds) as deviation_summary is called: the same rows
# the table holds (each part is cached and the table's builder takes it), without the slow rest of the data set
_PARTS: dict[tuple, Callable[[], tuple[Row, ...]]] = {
    ("NIST", HYDROGEN_LAWS, ("H I",)): _nist_hydrogen_rows,
    ("NIST", HYDROGEN_QED_LAWS, ("H I",)): partial(nist_hydrogen_rows, True),
    ("IAEA", (CHART_LAW,), None): lambda: tuple(_iaea_chart_rows().values())}


def deviations(pairs: list[tuple[float, float]], unit: str = "") -> dict:
    """How close a list of (ours, measured) comes, whatever the error bars: count; median and largest |relative
    deviation| (median_percent the median in per cent); the rms and the mean of |ours - measured| in the unit; how
    many lie within each of BANDS (bands_percent the bands in per cent)."""
    rel = sorted(abs(o - m) / abs(m) for o, m in pairs)
    n = len(rel)
    median = (rel[(n - 1) // 2] + rel[n // 2]) / 2
    per_cent = 10 ** 2
    return {"count": n, "median": median, "median_percent": median * per_cent, "largest": rel[-1],
            "rms": math.sqrt(sum((o - m) ** 2 for o, m in pairs) / n), "mean": sum(abs(o - m) for o, m in pairs) / n,
            "unit": unit,
            "within": tuple(sum(x <= b for x in rel) for b in BANDS),
            "bands_percent": tuple(b * per_cent for b in BANDS)}


def deviation_summary(dataset: str, functions: tuple[str, ...] | None = None,
                      kinds: tuple[str, ...] | None = None) -> dict:
    """deviations() of a data set's compared rows (those with a value of ours and a relative deviation), only those
    whose package function is in `functions` and whose key's kind is in `kinds` where these are given; the unit is
    the rows' own when they share one. E.g. deviation_summary("IAEA", (CHART_LAW,)): the cluster chart against every
    IAEA binding it is compared with; deviation_summary("NIST", HYDROGEN_LAWS, kinds=("H I",)): hydrogen's levels."""
    alone = _PARTS.get((dataset, functions, kinds))
    source = alone() if alone is not None else _rows(dataset)              # the same rows the table holds, cached
    rows = [r for r in source if r.ours is not None and r.relative is not None
            and (functions is None or r.function in functions) and (kinds is None or r.key[0] in kinds)]
    units = {r.unit for r in rows}
    out = deviations([(r.ours, r.measured) for r in rows], units.pop() if len(units) == 1 else "")
    if not out["unit"]:
        out["rms"] = out["mean"] = None                                       # no rms or mean across units
    return out
