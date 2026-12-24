"""The neutron-proton step and its two pieces (run 2787): the quarks' down-up step and the quarks' own light.

    m_n - m_p = (m_d - m_u) - alpha hbar c/(3 sqrt2 u),   u = 3 sqrt5 hbar/(m_N c)       (hadrons.neutron_proton_step)

The quark piece is the central equation's since run 2974: its ratios, boosted (observer.particles.boost_of_the_wheel),
times the two heaviest masses as measured. The equation gives no scale, so the bottom's and the top's are put in, and they
are carried to 2 GeV like with like, by the lattice's own ratio of bottom to strange (physics.data.quark_masses), since a
running by colour alone leaves ratios as they are; the package's one loop runs too little below the Z (1.52 against the
lattice's 1.75). Until then the piece was read on the ring of five (observer.particles.masses): under the standing
doublets the day's mass tables e|L, d|Qd (H_d) and u|Qu (H_u) have one mass per ring mode k = 0, +-1, +-2, the same for e, d
and u except that u has none at k = 0, a step of one electron (ONE-168). The light piece is the like quark pairs one
raster step apart (ONE-167).

    mode_masses()                    {'e', 'd', 'u'}: {k: mass in day units}, the largest singular value at each mode
    down_up_step_in_electrons(...)   (m_d(k_d) - m_u(k_u))/m_e(k_e) in that older table
    heaviest_at_two_gev(sector)      the measured bottom or top, MS-bar, carried to 2 GeV, in MeV
    light_quark(sector)              m_d or m_u at 2 GeV in MeV: that times the equation's lightest over heaviest
    scale_up_over_down()             the up family's scale A over the down family's, from the two measured masses
    scale_at_which_the_sign_turns()  how large that would have to be for the up quark to be the heavier one
    light_unit()                     alpha hbar c/u in MeV (alpha(0) from CODATA, m_N CODATA's mean)
    quark_part(), light_part()       the two pieces of m_n - m_p in MeV (light_part is negative: the proton's own
                                     light is the larger)
    step()                           their sum, the package's m_n - m_p in MeV
    beta_q(step)                     Q_beta = m_n - m_p - m_e: the free neutron decays only when it is positive

Measured values are not held here; the tests compare (tests/observer/particles/test_neutron_proton_step.py).
"""
from __future__ import annotations

from collections.abc import Mapping

from physics.cache import freeze
from physics.observer.particles.mass_choices import mass_cache
from physics.data import codata
from physics.data import pdg as PM
from physics.data import quark_masses as QM
from physics.observer.nuclei import few_body
from physics.observer.particles import hadrons, masses

MODES = (-2, -1, 0, 1, 2)
TABLES = {"e": ("H_d", "e|L"), "d": ("H_d", "d|Qd"), "u": ("H_u", "u|Qu")}   # the doublet that gives each its mass


@mass_cache()
def mode_masses() -> Mapping[str, Mapping[int, float]]:
    """{kind: {ring mode k: the largest mass at k, in day units}} for e, d (under H_d) and u (under H_u)"""
    dbl, tabs = masses.standing_doublets(), masses.mass_tables()
    days = {h: masses.standing_day(dbl[h]) for h in ("H_d", "H_u")}
    out: dict[str, dict[int, float]] = {}
    for kind, (h, key) in TABLES.items():
        ms = masses.masses_by_mode(days[h], *tabs[key])
        out[kind] = {k: max((m.m for m in ms if m.k_left == k and m.k_right == k), default=0.0) for k in MODES}
    return freeze(out)


def down_up_step_in_electrons(k_e: int = 0, k_d: int = 0, k_u: int = 0) -> float:
    """(m_d - m_u)/m_e with each read at its ring mode in the older table; k = 0 for all three gives one (run 2382)"""
    mm = mode_masses()
    return (mm["d"][k_d] - mm["u"][k_u]) / mm["e"][k_e]


def electron_mev() -> float:
    return PM.mass("S003").value


def light_unit() -> float:
    """alpha hbar c/u in MeV: alpha m_N c^2 over u/(hbar/(m_N c)), u the raster's unit (few_body.walk_scale)"""
    m_n = few_body.nucleon_rest_energy()
    _, u_over_compton = few_body.walk_scale(m_n)
    return codata.value("fine-structure constant")[0] * m_n / u_over_compton


def heaviest_at_two_gev(sector: str) -> float:
    """the bottom by the lattice's b/s and s at 2 GeV; the top by its ratio to the bottom at the Z's mass, in MeV"""
    b = QM.entry("b/s").value * QM.entry("s at 2 GeV").value
    return {"down": b, "up": b * QM.entry("t").value / QM.entry("b").value}[sector]


def _by_the_equation(sector: str) -> tuple[float, float]:
    """(the heaviest, the lightest) at A = 1"""
    from physics.observer.particles import boost_of_the_wheel as BW
    heaviest, lightest, _ = BW.masses(sector)
    return heaviest, lightest


def light_quark(sector: str) -> float:
    heaviest, lightest = _by_the_equation(sector)
    return heaviest_at_two_gev(sector) * lightest / heaviest


def scale_up_over_down() -> float:
    up, down = (heaviest_at_two_gev(s) / _by_the_equation(s)[0] for s in ("up", "down"))
    return up / down


def scale_at_which_the_sign_turns() -> float:
    return _by_the_equation("down")[1] / _by_the_equation("up")[1]


def quark_part() -> float:
    """m_d - m_u at 2 GeV in MeV"""
    return light_quark("down") - light_quark("up")


def light_part() -> float:
    """the light's share of m_n - m_p in MeV: hadrons.neutron_proton_step with no quark step"""
    return hadrons.neutron_proton_step(0.0, light_unit())


def step() -> float:
    """the package's m_n - m_p in MeV"""
    return hadrons.neutron_proton_step(quark_part(), light_unit())


def beta_q(step_mev: float) -> float:
    """Q_beta = m_n - m_p - m_e in MeV"""
    return step_mev - electron_mev()
