"""Beta equilibrium in dense matter: the outer crust of a cold star, the neutron drip, and uniform matter past it
(run 2716).

The chapter, as tests. The TARGETS first (published sequences and numbers, each a test that states the target; rule 14:
a target the package does not reach is an expected failure whose reason gives today's distance):

    the outer crust
      the sequence of equilibrium nuclei with the lattice in the Gibbs energy is Baym, Pethick and Sutherland's (1971,
      recomputed with their masses by Ruester, Hempel and Schaffner-Bielich 2006, Table II; data.ruester2006)
      the sequence is the one from measured masses (Ruester 2006, Table VII: the atomic mass table first)
      with measured masses (data.iaea) the package's Gibbs energy and lattice give the measured part of Table VII
    the neutron drip
      at Baym, Pethick and Sutherland's electron chemical potential (26.19 MeV, Table II) and density (4.3e11 g/cm^3,
      data.bps1971)
    uniform matter past the drip
      the proton fraction of beta-stable nucleon matter is Akmal, Pandharipande and Ravenhall's (1998, data.apr1998)
    the lattice
      the package's Madelung constant is the published bcc coefficient (Ruester 2006, eq. 4)

The guard on the owner's idea (squeezed matter becomes a crystal of deuterons), tested through the targets: a
body-centred crystal of deuterons in its electron sea is never the lowest Gibbs energy a nucleon, from the electron's
rest energy to past the drip. Then quick facts that pin the code (rule 21): the lattice-free Gibbs energy is
star.equilibrium's, the pressure balance round trip, the drip's baryon chemical potential is the neutron's rest
energy, the Gibbs energy continuous at each takeover, the ideal n + p + e gases' proton fraction near 1/200 at
saturation.

Run:  PYTHONPATH=. python -m physics.tests.observer.matter.test_crust
"""
from __future__ import annotations

import math
import sys

from scipy.optimize import brentq

from physics.math import alphabet
from physics.data import apr1998, bps1971, codata, ruester2006
from physics.observer.matter import crust as K
from physics.observer.matter import star as S
from physics.tests.targets import expected_failure, run_module

MEV_TOLERANCE_TAKEOVER = 0.1      # MeV: a takeover's mu_e, measured masses (AME 2003 against the IAEA's newer file)
MEV_TOLERANCE_DRIP = 0.5          # MeV, set before computing: over twice the published spread (26.09 to 26.29)
DENSITY_TOLERANCE_DRIP = 0.1      # relative: BPS state 4.3e11 g/cm^3 to two digits
PROTON_FRACTION_TOLERANCE = 0.2   # relative; tolerance: quadratic E_sym approximation vs full APR98 EOS and 2-digit rounding of 0.073 (~10% spread; ideal gas misses by ~10x)


# ================================================================================================ helpers for targets

def common_in_order(a: list, b: list) -> int:
    """the length of the longest common subsequence of a and b: how many of b's nuclides a has, in b's order"""
    L = [[0] * (len(b) + 1) for _ in range(len(a) + 1)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            L[i + 1][j + 1] = L[i][j] + 1 if x == y else max(L[i][j + 1], L[i + 1][j])
    return L[-1][-1]


def _names(seq: list[tuple[int, int]]) -> str:
    return " ".join(f"{z}+{n}" for z, n in seq)


def apr_proton_fraction(n_b: float) -> float:
    """The target's own number at n_b (fm^-3), computed here from APR's tables: E(n, x) = E_SNM + E_sym (1 - 2x)^2 with
    E_sym = E_PNM - E_SNM (Tables VII and VI, corrected), beta equilibrium 4 E_sym (1 - 2x) = mu_e = mu_mu with
    electrons and muons (ideal, relativistic), charge x n = n_e + n_mu."""
    v = lambda q: codata.value(q)[0]
    mev = v("electron volt") * 1e6
    hbar_c = v("reduced Planck constant") * v("speed of light in vacuum") / mev * 1e15     # MeV fm
    m_e = v("electron mass energy equivalent in MeV")
    m_mu = v("muon mass energy equivalent") / mev
    e_sym = apr1998.value("E PNM", n_b) - apr1998.value("E SNM corrected", n_b)

    def charge(x: float) -> float:
        mu = 4 * e_sym * (1 - 2 * x)
        n_lep = sum(max(mu * mu - m * m, 0.0) ** 1.5 for m in (m_e, m_mu)) / (3 * alphabet.half_turn() ** 2 * hbar_c ** 3)
        return x * n_b - n_lep
    return brentq(charge, 1e-6, 0.5 - 1e-9)


def _crust_today() -> str:
    s = [r["nucleus"] for r in K.sequence("chart")]
    t = ruester2006.sequence("II")
    return (f"the chart's sequence {_names(s)} has {common_in_order(s, t)} of BPS's {len(t)} nuclides in order "
            "(the chart's masses: Ni-62 below Fe-56 at the lowest mu_e)")


def _crust_vii_today() -> str:
    s = [r["nucleus"] for r in K.sequence("chart")]
    t = ruester2006.sequence("VII")
    return f"the chart's sequence has {common_in_order(s, t)} of Table VII's {len(t)} nuclides in order"


def _measured_today() -> str:
    rows = K.sequence("measured")
    t = [r for r in ruester2006.rows("VII") if r["measured"]]
    worst = max(zip(rows[:len(t) - 1], t[:-1]), key=lambda p: abs(p[0]["mu_e_top"] - p[1]["mu_e"]))
    return (f"the measured part comes whole and in order, but {_names([worst[0]['nucleus']])} gives way at mu_e = "
            f"{worst[0]['mu_e_top']:.2f} MeV against the table's {worst[1]['mu_e']} (the others within 0.02 MeV): for "
            "Se-84 to Ge-82 the IAEA file's Ge-82 is about 0.2 MeV less bound than the table's masses need (AME 2003, "
            "revised since: a reading, not checked at source)")


def _apr_today() -> str:
    n_sat = apr1998.densities("saturation density")[0]
    n_trans = apr1998.densities("proton fraction beta stable")[0]
    return (f"the package's nucleons are ideal Fermi gases: x_p = {K.npe(n_sat)['x_p']:.4f} at {n_sat} fm^-3 against "
            f"APR's {apr_proton_fraction(n_sat):.3f}; {K.npe(n_trans)['x_p']:.4f} at {n_trans} against "
            f"{apr1998.value('proton fraction beta stable', n_trans)} (no symmetry energy of interacting nucleons in the package)")


# ================================================================================================ the targets

@expected_failure(_crust_today)
def test_target_the_outer_crust_is_baym_pethick_sutherlands() -> None:
    """The sequence of equilibrium nuclei of the package's chart, least Gibbs energy a nucleon at fixed pressure with
    the bcc lattice, (M c^2 + Z mu_e + (4/3) E_L)/A, from the lowest pressure to the drip, is BPS's (Ruester 2006,
    Table II): Fe-56, Ni-62, Ni-64, Se-84, Ge-82, Zn-80, Ni-78, Fe-76, Mo-124, Zr-122, Sr-120, Kr-118; figure of merit
    the nuclides in common in order, which must be all of them, with nothing else."""
    s = [r["nucleus"] for r in K.sequence("chart")]
    t = ruester2006.sequence("II")
    assert common_in_order(s, t) == len(t) == len(s), (_names(s), _names(t))


@expected_failure(_crust_vii_today)
def test_target_the_outer_crust_is_the_one_from_measured_masses() -> None:
    """The chart's sequence is the modern one from measured masses (Ruester 2006, Table VII: the atomic mass table
    first, BSk8 beyond): Fe-56, Ni-62, Ni-64, Ni-66, Kr-86, Se-84, Ge-82, Zn-80, Zn-82, Pd-128, Ru-126, Mo-124, Zr-122,
    Sr-120, Kr-118, nothing else."""
    s = [r["nucleus"] for r in K.sequence("chart")]
    t = ruester2006.sequence("VII")
    assert common_in_order(s, t) == len(t) == len(s), (_names(s), _names(t))


@expected_failure(_measured_today)
def test_target_with_measured_masses_the_crust_is_the_measured_part_of_table_vii() -> None:
    """The machinery: with measured masses (data.iaea; the chart only where none is measured) the package's Gibbs
    energy with the lattice gives the measured part of Table VII (Fe-56, Ni-62, Ni-64, Ni-66, Kr-86, Se-84, Ge-82,
    Zn-80) in order as its first layers, each takeover's mu_e within 0.1 MeV of the table's."""
    rows = K.sequence("measured")
    t = [r for r in ruester2006.rows("VII") if r["measured"]]
    got = [r["nucleus"] for r in rows[:len(t)]]
    assert got == [(r["Z"], r["N"]) for r in t], (_names(got), _names([(r["Z"], r["N"]) for r in t]))
    for mine, theirs in zip(rows[:len(t) - 1], t[:-1]):          # the last measured layer's top is set by BSk8
        assert abs(mine["mu_e_top"] - theirs["mu_e"]) < MEV_TOLERANCE_TAKEOVER, (mine, theirs["mu_e"])


def test_target_the_neutron_drip_is_baym_pethick_sutherlands() -> None:
    """The equilibrium matter of the chart drips neutrons (least Gibbs energy a nucleon = m_n c^2) at BPS's electron
    chemical potential, 26.19 MeV (Ruester 2006, Table II, BPS's masses; within 0.5 MeV, set before computing), and at
    BPS's density, 4.3e11 g/cm^3 (BPS 1971, abstract; within 10 per cent)."""
    d = K.drip("chart")
    assert abs(d["mu_e"] - ruester2006.rows("II")[-1]["mu_e"]) < MEV_TOLERANCE_DRIP, d
    assert abs(d["rho_g_cm3"] / bps1971.value("neutron drip density") - 1) < DENSITY_TOLERANCE_DRIP, d


def test_target_the_first_layer_is_iron_and_then_nickel_62_with_measured_masses() -> None:
    """BPS 1971 (first page): at the lowest density the ground state is a lattice of Fe-56; above about 8e6 g/cm^3
    Ni-62 takes over. With measured masses, the package's first two layers, and Fe-56's top density within 10 per
    cent."""
    rows = K.sequence("measured")
    names = {"Fe-56": (26, 30), "Ni-62": (28, 34)}
    assert rows[0]["nucleus"] == names[bps1971.text("first nucleus")]
    assert rows[1]["nucleus"] == names[bps1971.text("second nucleus")]
    assert abs(rows[0]["rho_top"] / bps1971.value("first takeover density") - 1) < DENSITY_TOLERANCE_DRIP, rows[0]


@expected_failure(_apr_today)
def test_target_the_proton_fraction_of_beta_stable_matter_is_aprs() -> None:
    """Uniform nucleon matter in beta equilibrium past the drip has Akmal, Pandharipande and Ravenhall's proton
    fraction (A18+dv+UIX*): 0.073 at 0.204 fm^-3 (section IV A), and at saturation, 0.16 fm^-3, the one their Tables
    VI and VII give through E_sym = E_PNM - E_SNM (computed here, electrons and muons); each within 20 per cent."""
    n_sat = apr1998.densities("saturation density")[0]
    n_trans = apr1998.densities("proton fraction beta stable")[0]
    for n_b, target in ((apr1998.value("saturation density", n_sat), apr_proton_fraction(n_sat)),
                        (n_trans, apr1998.value("proton fraction beta stable", n_trans))):
        x = K.npe(n_b)["x_p"]
        assert abs(x / target - 1) < PROTON_FRACTION_TOLERANCE, (n_b, x, target)


def test_target_the_lattice_coefficient_is_the_published_bcc_one() -> None:
    """The package's Ewald sum (star.madelung, per Wigner-Seitz radius) in the published convention, per cubic lattice
    constant a with n a^3 = 2, is Ruester 2006's eq. (4) coefficient -1.81962 (Coldwell-Horsfall and Maradudin's)."""
    assert abs(K.lattice_coefficient_cubic() - ruester2006.lattice_coefficient()) < 1e-5, K.lattice_coefficient_cubic()


# ================================================================================================ the guard on the idea

def test_the_deuteron_crystal_is_never_the_lowest() -> None:
    """A body-centred crystal of deuterons in its electron sea, g_d = (M_d c^2 + mu_e + (4/3) E_L)/2 at the same
    pressure, is never below both the chart's equilibrium nucleus and a free neutron, from mu_e at the electron's rest
    energy to twice the drip's pressure. If it ever is, the assertion names the pressures and mu_e."""
    lowest = K.deuteron_lowest()
    assert lowest == [], f"the deuteron crystal IS lowest at (P Pa, mu_e MeV): {lowest[:5]} ... ({len(lowest)} points)"


def test_the_deuteron_crystal_margin() -> None:
    """Facts: the deuteron crystal's least margin over the cheaper of the equilibrium nucleus and the free neutron is
    several MeV a nucleon, at the lowest pressure; against the free neutron alone it is cheaper only below
    mu_e = 2 m_n c^2 - M_d c^2 (about 3.5 MeV)."""
    m = K.deuteron_margin()
    assert m["least"] > 5, m
    assert 3 < m["below_free_neutron_until_mu_e"] < 4, m


# ================================================================================================ facts that pin the code

def test_without_the_lattice_the_gibbs_energy_is_star_equilibriums() -> None:
    """At the pressure where the electrons alone have mu_e = 8 MeV, the lattice-free Gibbs minimum is
    star.equilibrium(8)'s nucleus and g."""
    mu = 8.0
    P = K.electron_pressure_at(mu)
    g = K.equilibrium_at_pressure(P, "chart", lattice=False)
    e = S.equilibrium(mu)
    assert g["nucleus"] == e["nucleus"] and abs(g["g"] - e["g"]) < 1e-9, (g, e)


def test_the_pressure_balance_round_trip() -> None:
    """For iron at a given pressure the solved electron density gives back the pressure: P_e(x) + E_L n_N / 3 = P."""
    P = 1e25
    x = K.electron_x_at_pressure(P, 26)
    assert abs(K.total_pressure(x, 26) / P - 1) < 1e-10, x


def test_the_drip_is_where_the_baryon_potential_is_the_neutrons() -> None:
    """At the drip the least Gibbs energy a nucleon is m_n c^2; without the lattice its mu_e is star.drip_mu_e's."""
    d = K.drip("chart")
    assert abs(d["g"] - K.neutron_rest_mev()) < 1e-6, d
    d0 = K.drip("chart", lattice=False)
    assert abs(d0["mu_e"] - S.drip_mu_e()) < 1e-3, (d0, S.drip_mu_e())


def test_the_gibbs_energy_is_continuous_at_each_takeover() -> None:
    """At each takeover pressure the two nuclei's Gibbs energies a nucleon agree to 1e-9 MeV."""
    rows = K.sequence("chart")
    for a, b in zip(rows[:-1], rows[1:]):
        ga = K.gibbs_at_pressure(a["P_top"], *a["nucleus"], "chart")
        gb = K.gibbs_at_pressure(a["P_top"], *b["nucleus"], "chart")
        assert abs(ga - gb) < 1e-9, (a, b, ga, gb)


def test_ideal_npe_matter_has_one_proton_in_two_hundred_at_saturation() -> None:
    """The ideal n + p + e Fermi gases (star.electron_gas's counting for each, beta equilibrium mu_n = mu_p + mu_e,
    n_p = n_e) at 0.16 fm^-3: x_p near the textbook's 1/200, between 0.004 and 0.006; and
    the equilibrium holds."""
    n_sat = apr1998.densities("saturation density")[0]
    r = K.npe(n_sat)
    assert 0.004 < r["x_p"] < 0.006, r  # tolerance: ±0.001 (±20%) bracket around textbook 1/200 = 0.005 benchmark at nuclear saturation density
    assert abs(r["mu_n"] - r["mu_p"] - r["mu_e"]) < 1e-6, r  # tolerance: brentq root tolerance on beta-equilibrium balance


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
