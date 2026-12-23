"""Freeze-out: bodies are made by meetings, but not every meeting makes a body (the owner's side chat, 16 Dec).

The owner: "bodies are made by meeting only, but not every meeting makes a body ... at the beginning ... all the chronons
constantly meet each other ... after a few minutes there's so many places that the chronons meet each other less, and
fewer bodies are created ... then ... when they meet, they're just light. Like it is nowadays."

The rule to put in the package (physics.observer.spacetime.freeze_out): a kind of meeting goes on while its rate per chronon,
Gamma = n sigma v, exceeds the rate at which places are made, H; when Gamma < H it freezes. (Not spacetime/freeze,
which is light at the clock's stop.) The abundances themselves are also tests/established H_187 (physics.observer.spacetime.bbn).
"""
from __future__ import annotations

from fractions import Fraction
import math

from physics.data import codata, fields2020_bbn as F, nist, pdg, planck, published
from physics.modem.modulation import tick_laws
from physics.modem.projection.reading_point import reading_point
from physics.observer import si
from physics.observer.nuclei import few_body
from physics.observer.particles import pdg_views
from physics.tests.targets import expected_failure, refused, run_module


def _fo():
    from physics.observer.spacetime import freeze_out  # type: ignore[attr-defined]
    return freeze_out


def _weak_inputs(use_package_step: bool = True) -> dict[str, float]:
    """Caller-supplied scales and constants for weak freeze-out (never held inside spacetime/)."""
    m_p_gev = si.convert(codata.value("proton mass energy equivalent in MeV")[0], "MeV", "GeV")
    m_W_gev = pdg.mass("S043").value / 1000.0
    m_e_mev = codata.value("electron mass energy equivalent in MeV")[0]
    hbar_gev_s = si.convert(codata.value("reduced Planck constant in eV s")[0], "eV", "GeV")
    q_mev = (
        pdg_views.row("neutron_proton_step").predicted
        if use_package_step
        else codata.value("neutron-proton mass difference energy equivalent in MeV")[0]
    )
    return dict(
        m_p_gev=m_p_gev,
        m_W_gev=m_W_gev,
        m_e_mev=m_e_mev,
        Q_mev=q_mev,
        hbar_gev_s=hbar_gev_s,
    )


def _package_bbn_temperature() -> float:
    """Deuterium survival temperature (MeV) from the package's deuteron binding (1.76 MeV) and CMB eta."""
    kappa, _ = few_body.walk_scale(few_body.nucleon_rest_energy())
    b_d = few_body.gain(2, 7 / 8, 400) * kappa
    eta = published.value("fields20_eta10_cmb") * 1e-10
    return _fo().deuterium_bottleneck_mev(b_d, eta)


# ---- unit / fact tests and textbook guards --------------------------------------------------------------------------

def test_meeting_rule_and_relativistic_dof() -> None:
    """Freeze-out rule (Gamma > H goes on, Gamma <= H freezes) and exact g_* = 43/4 for gamma, e+-, 3 neutrinos."""
    fo = _fo()
    assert fo.meeting_goes_on(2.0, 1.0)
    assert not fo.meeting_goes_on(1.0, 1.0)
    assert not fo.meeting_goes_on(0.5, 1.0)
    assert fo.radiation_g_star(3, include_electrons=True) == Fraction(43, 4)
    assert fo.radiation_g_star(3, include_electrons=False) == Fraction(29, 4)


def test_weak_freeze_out_time_from_package_couplings() -> None:
    """With alpha_W = 1/30, alpha_G = 2^-127, and borrowed Weinberg/Friedmann rates, weak meetings freeze near 1 s."""
    fo = _fo()
    t_f = fo.weak_freeze_out_seconds(**_weak_inputs(use_package_step=True))
    assert 0.5 < t_f < 2.0, t_f


def test_textbook_weak_freeze_out_guard_with_codata_step_and_lifetime() -> None:
    """Guard: the same Weinberg Boltzmann ODE with CODATA Q = 1.2933 MeV and measured tau_n gives n/p ~ 1/7 and
    Y_p within two errors of Fields et al. (2020) Eq. (4)."""
    fo = _fo()
    inp = _weak_inputs(use_package_step=False)
    tau_n = published.value("ucntau_lifetime")
    t_bbn = 0.075  # number: post-bottleneck BBN nuclear-burning start temperature in MeV (Weinberg 2008 ch. 3.2; Kolb & Turner 1990 ch. 4)
    np_bbn = fo.neutron_to_proton_at_nucleosynthesis(**inp, T_bbn_mev=t_bbn, tau_n_s=tau_n)
    y_p = fo.helium_mass_fraction(np_bbn)
    v, sp, sm = F.bbn("Y_p")
    # tolerance: 0.10 (10%), PDG 2024 quotes n/p ~ 1/7 to one digit (ODE gives 0.1408, 1.4% off)
    assert abs(np_bbn / published.value("pdg24_bbn_np_at_bbn") - 1) < 0.10, np_bbn
    assert abs(y_p - v) <= 2 * max(sp, sm), (y_p, v)


def _saha_inputs() -> dict[str, float]:
    """Planck, CODATA, and SI inputs for Saha Thomson decoupling (shared by guard and decoupling miss reason)."""
    from scipy.special import zeta
    return dict(
        eta=published.value("fields20_eta10_cmb") * 1e-10,
        T0_k=planck.value("Tcmb0")[0],
        H0_s=planck.hubble(),
        Omega_m=planck.value("Om0")[0],
        G_si=si.value("G"),
        m_e_kg=codata.value("electron mass")[0],
        hbar_j_s=si.value("hbar"),
        k_B_j_k=si.value("k_B"),
        c_m_s=si.value("c"),
        zeta3=float(zeta(3)),
        n_eff=planck.value("Neff")[0],
        Y_p=F.bbn("Y_p")[0],
    )


def test_thomson_cross_section_and_saha_equilibrium() -> None:
    """Exact Thomson formula (8 pi / 3)(alpha hbar / (m_e c))^2 matches CODATA, and Saha X_e -> 1/2 at S = 1/2."""
    fo = _fo()
    alpha = codata.value("fine-structure constant")[0]
    m_e = codata.value("electron mass")[0]
    hbar = si.value("hbar")
    c = si.value("c")
    k_B = si.value("k_B")
    sigma_t = fo.thomson_cross_section_m2(alpha, m_e, hbar, c)
    sigma_codata = codata.value("Thomson cross section")[0]
    assert abs(sigma_t / sigma_codata - 1) < 1e-9, (sigma_t, sigma_codata)

    # High T => X_e near 1; low T => X_e near 0
    b_h = si.to_si(nist.ionization_energies(0)[1][1].x, "eV")
    xe_hi = fo.saha_ionization_fraction(1e5, 1e6, m_e, k_B, hbar, b_h)
    xe_lo = fo.saha_ionization_fraction(300.0, 1e6, m_e, k_B, hbar, b_h)
    assert xe_hi > 0.999 and xe_lo < 1e-12

    # Saha Thomson freeze-out solver returns a well-posed recombination redshift when supplied cosmological inputs
    z_saha = fo.decoupling_redshift(alpha_em=alpha, **_saha_inputs())
    z_star, _, _ = planck.table2("z_star")
    # tolerance: 0.05 (5%), textbook Saha equilibrium omits Peebles recombination (~1133 vs z_* = 1089.8)
    assert abs(z_saha / z_star - 1) < 0.05, (z_saha, z_star)


def test_fields2020_table_has_target_rows() -> None:
    """Fields et al. (2020) rows N_nu, Y_p, D/H, eta_10 are present in physics.data.fields2020_bbn."""
    for q in ("N_nu", "Y_p", "D/H", "eta_10"):
        v, sp, sm = F.bbn(q)
        assert v > 0 and sp > 0 and sm > 0, q


# ---- targets ---------------------------------------------------------------------------------------------------------

def _decay(inp: dict[str, float]) -> str:
    opened = inp["Q_mev"] > inp["m_e_mev"]
    return (f"{'opens' if opened else 'closes'} free neutron decay (step {'above' if opened else 'below'} m_e = "
            f"{inp['m_e_mev']:.3f} MeV)")


def _weak_freeze_out_miss() -> str:
    """Compute the weak freeze-out miss reason directly from the package's freeze_out and data modules."""
    fo = _fo()
    inp = _weak_inputs(use_package_step=True)
    w = fo.weak_freeze_out(**inp)
    q_codata = codata.value("neutron-proton mass difference energy equivalent in MeV")[0]
    alpha_w = tick_laws.weak_coupling()
    alpha_g = tick_laws.gravitational_coupling(reading_point())
    ag_str = (
        f"2^-{alpha_g.denominator.bit_length() - 1}"
        if alpha_g.numerator == 1 and (alpha_g.denominator & (alpha_g.denominator - 1)) == 0
        else str(alpha_g)
    )
    t_bbn = _package_bbn_temperature()
    np_bbn = fo.neutron_to_proton_at_nucleosynthesis(**inp, T_bbn_mev=t_bbn)
    yp_pkg = fo.helium_mass_fraction(np_bbn)
    at_bbn = published.value("pdg24_bbn_np_at_bbn")
    return (
        f"weak freeze-out time is {w['t_f_s']:.2f} s at T_f = {w['T_f_mev']:.3f} MeV "
        f"(alpha_W = {alpha_w}, alpha_G = {ag_str}, borrowed Weinberg/Friedmann), "
        f"but the package's neutron-proton step is {inp['Q_mev']:.3f} MeV (pdg_views, against CODATA "
        f"{q_codata:.4f} MeV), which gives exp(-Q/T_f) = {w['np_at_freeze']:.3f} at freeze-out and "
        f"{_decay(inp)}, leaving n/p = {np_bbn:.3f} at T_bbn = "
        f"{t_bbn:.3f} MeV (and Y_p = {yp_pkg:.3f}) instead of ~ {at_bbn:.3f} (1/7)"
    )


@expected_failure(_weak_freeze_out_miss)
def test_the_weak_meetings_freeze_at_about_a_second() -> None:
    """Weinberg, Cosmology (2008) ch. 3.1; Kolb and Turner (1990) ch. 4: the n <-> p meetings freeze at T_f ~ 0.8 MeV,
    t ~ 1 s, n/p = exp(-Q/T_f) ~ 1/6, decaying to ~ 1/7 by the start of nucleosynthesis; the package's freeze time
    within a factor 2 and n/p at the start of nucleosynthesis within 10 per cent of 1/7."""
    fo = _fo()
    inp = _weak_inputs(use_package_step=True)
    # tolerance: [0.5, 2.0] s, factor of 2 around Weinberg / Kolb & Turner t ~ 1 s weak-freeze-out benchmark
    assert 0.5 < fo.weak_freeze_out_seconds(**inp) < 2.0
    t_bbn = _package_bbn_temperature()
    # tolerance: 0.10 (10%), PDG 2024 quotes n/p ~ 1/7 to one digit
    assert abs(fo.neutron_to_proton_at_nucleosynthesis(**inp, T_bbn_mev=t_bbn) / published.value("pdg24_bbn_np_at_bbn") - 1) < 0.10


def _the_miss_in_the_packages_freeze_out() -> str:
    """The reason of the light-elements target below, every number computed here: the package's step, the measured
    step and the target from the data modules. It also computes the textbook's freeze-out of
    nuclei/test_bbn_targets.py for the same step, so the two helium targets are seen side by side."""
    fo = _fo()
    inp = _weak_inputs(use_package_step=True)
    q = codata.value("neutron-proton mass difference energy equivalent in MeV")[0]
    t_bbn = _package_bbn_temperature()
    x = fo.neutron_to_proton_at_nucleosynthesis(**inp, T_bbn_mev=t_bbn)
    v, sp, sm = F.bbn("Y_p")
    at_freeze = published.value("pdg24_bbn_np_freezeout")
    t_fr = q / math.log(1 / at_freeze)
    x_tb = math.exp(-inp["Q_mev"] / t_fr) * published.value("pdg24_bbn_np_at_bbn") / at_freeze
    eta_pkg = fo.baryons_per_photon()
    return (f"with the package's neutron-proton step ({inp['Q_mev']:.3f} MeV against {q:.3f}) in the PACKAGE's own "
            f"freeze-out (the n <-> p rates integrated down to the package's deuterium temperature {t_bbn:.3f} MeV; "
            f"the step {_decay(inp)}) n/p = {x:.3f}, so "
            f"Y_p = 2 (n/p)/(1 + n/p) = {fo.helium_mass_fraction(x):.3f} against {v} +- {max(sp, sm)}. The same step "
            f"in the TEXTBOOK's freeze-out (T_fr = {q:.3f}/ln {1 / at_freeze:.0f} = {t_fr:.3f} MeV and the PDG's decay "
            "factor) is the other helium target, "
            "observer/nuclei/test_bbn_targets.py::test_the_helium_share_from_the_packages_neutron_step_is_avers: "
            f"n/p = {x_tb:.3f}, Y_p = {fo.helium_mass_fraction(x_tb):.3f}. And D/H has neither a derived eta "
            f"(baryons_per_photon = {eta_pkg:.1f}) nor nuclear d+d fusion cross sections")


@expected_failure(_the_miss_in_the_packages_freeze_out)
def test_nucleosynthesis_gives_the_light_elements() -> None:
    """Fields, Olive, Yeh, Young (JCAP 03 (2020) 010): Y_p = 0.2449 +- 0.0040 (Eq. 4), D/H = (2.55 +- 0.03)e-5 (Eq. 5),
    from the package's meetings at 3 to 20 minutes, within two sigma."""
    fo = _fo()
    inp = _weak_inputs(use_package_step=True)
    t_bbn = _package_bbn_temperature()
    np_bbn = fo.neutron_to_proton_at_nucleosynthesis(**inp, T_bbn_mev=t_bbn)
    y_p = fo.helium_mass_fraction(np_bbn)
    v_yp, sp_yp, sm_yp = F.bbn("Y_p")
    assert abs(y_p - v_yp) <= 2 * max(sp_yp, sm_yp), ("Y_p", y_p)
    d_h = fo.deuterium_to_hydrogen()
    v_dh, sp_dh, sm_dh = F.bbn("D/H")
    assert abs(d_h - v_dh) <= 2 * max(sp_dh, sm_dh), ("D/H", d_h)


def _baryon_excess_miss() -> str:
    """Compute the baryon-to-photon miss reason directly from freeze_out and fields2020_bbn."""
    eta_pkg = _fo().baryons_per_photon()
    v, _, _ = F.bbn("eta_10")
    return (f"no eta (baryons_per_photon = {eta_pkg:.1f}): nearly every pair annihilated to light leaves "
            f"{v * 1e-10:.2e} baryons per photon; the remainder needs CP violation: CP is exact for every meeting "
            "built from E8's reflections (ONE-447) and breaks only where a pair radiates on E12's chronons "
            "(ONE-478), which no test yet ties to baryon number (the thirds' hand is parity, not CP)")


@expected_failure(_baryon_excess_miss)
def test_the_baryons_per_photon() -> None:
    """eta = n_b/n_gamma = 6.1e-10 (Fields et al. 2020, Table IV, eta_10 = 6.104 +- 0.058, from Planck's omega_b); the package's eta
    from meetings that freeze on E12's chronons, where radiation breaks CP (ONE-478), within two sigma."""
    eta = _fo().baryons_per_photon()
    v, sp, sm = F.bbn("eta_10")
    assert abs(eta * 1e10 - v) <= 2 * max(sp, sm)


def _decoupling_miss() -> str:
    """Compute the decoupling redshift miss reason directly from freeze_out, tick_laws, codata, and planck."""
    fo = _fo()
    eta_pkg = fo.baryons_per_photon()
    alpha_pkg = tick_laws.fine_structure(reading_point())
    alpha_codata = codata.value("fine-structure constant")[0]
    kw = _saha_inputs()
    z_pkg = fo.decoupling_redshift(alpha_em=float(alpha_pkg), **kw)
    z_codata = fo.decoupling_redshift(alpha_em=alpha_codata, **kw)
    z_star, _, _ = planck.table2("z_star")
    return (f"no derived eta (baryons_per_photon = {eta_pkg:.1f} => n_e = 0), CMB T0, or Omega_m; even with "
            f"Planck's inputs, Saha Gamma_Thomson = H gives z = {z_pkg:.0f} at alpha = {alpha_pkg} "
            f"({z_codata:.0f} at CODATA alpha), outside 1 per cent of z_* = {z_star:.2f}")


@expected_failure(_decoupling_miss)
def test_light_decouples_at_planck_z_star() -> None:
    """Planck 2018 table 2: z_* = 1089.80 +- 0.21; the package's decoupling redshift within 1 per cent."""
    z, _, _ = planck.table2("z_star")
    alpha_pkg = float(tick_laws.fine_structure(reading_point()))
    with refused(ValueError):                                   # "cannot solve Gamma_Thomson = H": no derived eta
        z_pkg = _fo().decoupling_redshift(alpha_em=alpha_pkg)
    assert abs(z_pkg / z - 1) < 0.01


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
