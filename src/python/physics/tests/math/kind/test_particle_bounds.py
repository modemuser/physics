"""Measured bounds on particles as targets (run 2755, the Answers page's low-hanging experiments, 16 Dec 2026).

The TARGETS, each with its source (physics.data.published; data.pdg for the PDG's rows):
  1. the proton outlives Super-Kamiokande's limits, tau/B(p -> e+ pi0) > 2.4e34 yr and tau/B(p -> nu K+) > 5.9e33 yr,
     wherever E8's leptoquark roots could sit (the two meetings of the couplings, modem.translation.unification);
  2. the neutrino masses sum below DESI DR2's 0.064 eV (with the CMB, LCDM);
  3. the turn's CP phase of the leptons lies in NuFIT 6.0's three-sigma range;
  4. the strong CP angle theta-bar = -arg det(M_u M_d) is below 1e-10 (PDG 2024 from the neutron's EDM) in every
     construction of the quark tables that breaks CP;
  5. the colourless sets LHCb found, T_cc+ (c c u-bar d-bar) and P_c(4312)+ (u u d c c-bar), are allowed by the
     package's colour rule and carry charge +1;
  6. no root of E8 but the six gluons carries a colour octet's charges: no gluino (ATLAS: none below 2.30 TeV);
  7. the neutron's only way out is p e nu-bar: no dark channel (Tang et al. 2018), so bottle and beam must agree;
  8. a guide: colour averages out at the strong scale, Lambda_MSbar(3 flavours) = 332 +- 17 MeV (PDG 2018).
Run: PYTHONPATH=src/python python -m physics.tests.math.kind.test_particle_bounds
"""
from __future__ import annotations

import cmath
import math

import numpy as np

from physics.data import published as PB
from physics.tests.targets import expected_failure, run_module


def _proton_lifetimes() -> dict[str, float]:
    """The package's proton lifetime (years) with the X roots at each meeting of the couplings: the dimension-6
    estimate tau ~ M_X^4/(alpha_X^2 m_p^5) of observer.particles.pdg_views (rows proton_lifetime_x12 and _x23). A lifetime
    bounds every tau/B from below."""
    from physics.observer.particles import pdg_views
    return {m: pdg_views.row(f"proton_lifetime_{m}").predicted for m in ("x12", "x23")}


def test_the_proton_outlives_super_k_where_the_weak_and_strong_couplings_meet() -> None:
    """Target: tau/B(p -> e+ pi0) > 2.4e34 yr (Super-Kamiokande, Takenaka et al., PRD 102, 112011, 2020) and
    tau/B(p -> nu K+) > 5.9e33 yr (Abe et al., PRD 90, 072005, 2014), 90 per cent. Reached with the X roots at the
    alpha_2 = alpha_3 meeting (about 1.6e16 GeV): 3.8e36 years."""
    t = _proton_lifetimes()["x23"]
    assert t > PB.limit("superk_p_epi0") and t > PB.limit("superk_p_nuk"), t


@expected_failure("with the X roots where hypercharge and the weak coupling meet (6e12 GeV) the proton lives about "
                  "7e22 years, eleven decades below Super-K; the package keeps the proton by its meeting rule, put in")
def test_the_proton_outlives_super_k_at_every_meeting() -> None:
    """Target: Super-Kamiokande's limits (above) hold wherever the package could put the X roots: at both meetings."""
    for m, t in _proton_lifetimes().items():
        assert t > PB.limit("superk_p_epi0"), (m, t)


def test_the_neutrino_masses_sum_below_desis_bound() -> None:
    """Target: sum m_nu < 0.064 eV (DESI DR2 with the CMB, LCDM, 95 per cent; PRD 112, 083515, 2025). Reached by the
    package's Dirac pair (observer.particles.mass_law_guesses.neutrino_prediction): 0.054 eV. Its scale is borrowed from the
    measured Delta m^2_31, so the sum is the heavy state's; the splittings are targets of test_mass_law_guesses."""
    from physics.observer.particles import mass_law_guesses as G
    s = G.neutrino_prediction()["sum_from_dm31_eV"]
    assert s < PB.limit("desi_dr2_sum_mnu"), s


def test_the_turns_cp_phase_is_in_nufits_range() -> None:
    """Target: delta_CP of the leptons in NuFIT 6.0's three-sigma range for normal ordering, 124 to 364 degrees with
    the SK atmospheric data and 96 to 422 without (Esteban et al., JHEP 12 (2024) 216, Table 1). Reached by the turn's
    construction (observer.particles.pmns_turn.guess_matrix): delta = 1.563 pi = 281 degrees (the best fits are 212 and 177)."""
    from physics.observer.particles import pmns_guesses as G
    from physics.observer.particles import pmns_turn as T
    d = G.angles(T.guess_matrix())["delta"] * 180
    for lo, hi in (("nufit6_dcp_no_sk_3sigma_low", "nufit6_dcp_no_sk_3sigma_high"),
                   ("nufit6_dcp_no_nosk_3sigma_low", "nufit6_dcp_no_nosk_3sigma_high")):
        assert PB.value(lo) <= d <= PB.value(hi), (d, lo)


def _theta_bars() -> dict[tuple, float]:
    """theta-bar = -arg det(M_u M_d) for every construction of observer.particles.mixing_broken whose quark tables break CP
    (J != 0): with no theta term in the package, the strong CP angle is the tables' own phase, in their basis."""
    from physics.observer.particles import mixing_broken as B
    out = {}
    for key in B.history_keys():
        r = B.history_result(*key)
        if r["defined"] and abs(r["J"]) > 1e-6:
            Mu, Md = B.history_tables(*key)
            out[key] = -cmath.phase(np.linalg.det(np.asarray(Mu) @ np.asarray(Md)))
    return out


@expected_failure("in the four constructions whose quark tables break CP, arg det(M_u M_d) is 0.13 to 2.5 radians: "
                  "ten decades above the bound (the package has no theta term and nothing that makes the phase vanish)")
def test_theta_bar_is_below_the_neutron_edm_bound() -> None:
    """Target: |theta-bar| <~ 1e-10, which the neutron's electric dipole moment |d_n| < 1.8e-26 e cm (Abel et al., PRL
    124, 081803, 2020; PDG S017EDM) implies (PDG 2024, review 90, Sect. 90.2.1), in every construction of the
    package's quark tables that breaks CP."""
    tb = _theta_bars()
    assert tb
    for key, t in tb.items():
        assert abs(t) < PB.limit("pdg24_theta_bar"), (key, t)


def test_colour_allows_the_exotic_hadrons_lhcb_found() -> None:
    """Target: T_cc+(3875), c c u-bar d-bar, 273 keV below the D*+ D0 threshold (LHCb, Nature Physics 18, 751, 2022),
    and P_c(4312)+, u u d c c-bar (LHCb, PRL 122, 222001, 2019), are colourless sets of charge +1. Reached: the
    package's colour rule (math.kind.invariants.check_confined) accepts both (charm is the up kind at the second
    place), and both carry charge +1."""
    from physics.observer.particles import hadrons as H
    from physics.math.kind.invariants import charge, check_confined
    c0, c1 = H.quark("u", 0, 1), H.quark("u", 1, 1)
    tcc = [c0, c1, H.quark("u", 0, 0).conjugate(), H.quark("d", 1, 0).conjugate()]
    check_confined(tcc)
    pc = H.baryon(H.UP, H.UP, H.DOWN) + [H.quark("u", 2, 1), H.quark("u", 2, 1).conjugate()]
    check_confined(pc)
    assert charge(tcc) == 1 and charge(pc) == 1
    assert PB.value("lhcb_tcc_dm") < 0 and PB.value("lhcb_pc4312_mass") > 0


def test_no_root_but_the_gluons_carries_a_colour_octet() -> None:
    """Target: no gluino below 2.30 TeV (ATLAS, JHEP 02 (2021) 143, 95 per cent). Reached in the content: of E8's 240
    roots only the six gluons carry a colour weight e_i - e_j (an octet's charged members); E8 has no second octet
    to hold a partner of the gluon."""
    from physics.math import kind as P
    octet = [p for p in P.all_particles() if sorted(p.colour) == [-1, 0, 1]]
    assert len(octet) == 6 and {p.name for p in octet} == {"gluon"}
    assert PB.limit("atlas_gluino") > 0


@expected_failure("no function of the package lists the meetings a neutron root can make, so its decay channels are not "
                  "read from the machine")
def test_the_neutron_has_one_way_out() -> None:
    """Target: the neutron decays only to p e nu-bar (and its radiative form): the dark channel n -> chi gamma that
    would close the gap between bottle (877.75 s, UCNtau 2021) and beam (887.7 s, Yue et al. 2013) is excluded above
    4 sigma (Tang et al., PRL 121, 022505, 2018). From the package: the meetings a neutron root can make give one
    channel, through one W."""
    from physics.modem.screen import meetings
    assert meetings.decay_channels("n") == {("p", "e", "nu-bar")}
    assert PB.value("yue_beam_lifetime") > PB.value("ucntau_lifetime")


@expected_failure("a guide not yet coded: no function gives the energy of the window where colour first averages to "
                  "zero (colour shows over a tick and an hour, never over a day, CRY-NEW-196)")
def test_colour_averages_out_at_the_strong_scale() -> None:
    """Target (a guide, a consistency check: the nucleon's rest energy is read in): the energy of the shortest window
    in which a quark's colour averages to zero is the strong scale, Lambda_MSbar = 332 +- 17 MeV for three flavours
    (PDG 2018, review 9, Eq. 9.24d; PDG 2024 quotes alpha_s(M_Z) = 0.1180(9) only)."""
    from physics.observer import dictionary
    r = PB.row("pdg18_lambda_msbar_nf3")
    assert abs(dictionary.colour_scale_mev() - r.value) < 2 * r.err_plus


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
