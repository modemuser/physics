"""A compact star as a solid of end nuclei squeezed by its own gravity, and the white dwarfs that check the machinery
(run 2713).

The chapter, as tests. The TARGETS first (published laws and measured numbers, each a test that states the target;
rule 14: a target the package does not reach is an expected failure whose reason gives today's distance):

    the machinery on white dwarfs
      Chandrasekhar's limit (1931, 1935) is the largest mass of the package's carbon white dwarfs
      Sirius B (Bond et al. 2017, data.hst) lies on the package's white-dwarf curve within its errors
    the interior equation
      the package's Einstein tensor with a perfect fluid gives Tolman-Oppenheimer-Volkoff's balance (1939), and
      Newton's in the slow limit
    the star of end nuclei
      NICER's radii of PSR J0030+0451 (Miller 2019, Riley 2019) and PSR J0740+6620 (Riley 2021, Miller 2021) at their
      masses (data.nicer)
      the largest mass reaches J0740+6620's 2.08 suns less its error (Fonseca 2021, data.nanograv)
      the tidal deformability of a 1.4-sun star is GW170817's (Abbott et al. 2018, data.gw170817)
      the fundamental torsional mode is SGR 1806-20's lowest oscillation, 18 Hz (data.sgr1806)
      the end nucleus is what the electron sea holds at the star's centre (the package's own chart, no measurement)

Then the package's own pieces (facts, each checked against an independent computation): the sixteen's two modes a
place, the count of momenta on the periodic net, the walk's dispersion in the far view, the gas's pressure from the
count, the Coulomb lattice's Madelung constant and shear modulus by Ewald's sum, the Love number's Newtonian limit,
the torsional modes of a uniform sphere.

Run:  PYTHONPATH=. python -m physics.tests.observer.matter.test_star
"""
from __future__ import annotations

import math
import sys

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import spherical_jn

from physics.math import alphabet
from physics.data import codata, gw170817, gwtc, hst, nanograv, nicer, sgr1806
from physics.observer.matter import star as S
from physics.tests.targets import expected_failure, run_module


# ================================================================================================ helpers for targets

def _lane_emden_omega3() -> float:
    """omega_3 = -xi_1^2 theta'(xi_1) of the Lane-Emden equation of index 3 (the target's own number, computed here)"""
    def f(xi, y):
        return [y[1], -y[0] ** 3 - 2 * y[1] / xi]
    xi0 = 1e-6
    hit = lambda xi, y: y[0]
    hit.terminal = True
    sol = solve_ivp(f, (xi0, 20), [1 - xi0 ** 2 / 6, -xi0 / 3], events=hit, rtol=1e-12, atol=1e-14)
    xi1 = sol.t_events[0][0]
    return -xi1 ** 2 * sol.y_events[0][0][1]


def chandrasekhar_formula(mu_e: float) -> float:
    """M_Ch = (sqrt(3 pi) / 2) omega_3 (hbar c / G)^(3/2) / (mu_e m_u)^2, in suns (Chandrasekhar 1935, MNRAS 95, 207)"""
    hbar, c, G = (codata.value(q)[0] for q in ("reduced Planck constant", "speed of light in vacuum",
                                               "Newtonian constant of gravitation"))
    m_u = codata.value("atomic mass constant")[0]
    m_sun = gwtc.gw("sun", "GM_nominal")[0] / G
    return math.sqrt(3 * alphabet.half_turn()) / 2 * _lane_emden_omega3() * (hbar * c / G) ** 1.5 / (mu_e * m_u) ** 2 / m_sun


def _within(value: float, target: tuple[float, float, float]) -> bool:
    v, up, down = target
    return v - down <= value <= v + up


# ================================================================================================ the targets

def test_target_chandrasekhars_limit_is_the_largest_white_dwarf() -> None:
    """Target (Chandrasekhar 1931, ApJ 74, 81; 1935, MNRAS 95, 207, Eq. (63)): the largest mass of an ideal white dwarf,
    held by its electrons' degeneracy and its own Newtonian gravity, is M_Ch = (sqrt(3 pi)/2) omega_3 (hbar c/G)^(3/2) /
    (mu_e m_u)^2, 5.83 / mu_e^2 suns with modern m_u (Chandrasekhar 1935 Eq. (63) prints 5.728 mu_e^-2 M_sun with 1935
    constants and m_H). The package's carbon-12 white dwarfs (mu_e = A / Z = 2), counted by the sixteen's two modes on
    the net, reach it within one part in a thousand."""
    from physics.data import published
    wd = S.white_dwarf_limit(newton=True)
    assert abs(wd["mu_e"] - 2) < 1e-12
    target = chandrasekhar_formula(wd["mu_e"])
    assert abs(wd["M_max"] / target - 1) < 1e-3, (wd["M_max"], target)  # tolerance: 1e-3 matches docstring ("one part in a thousand") over 600-point EOS and finite P_c grid (actual ~7e-8)
    # Modern-constants textbook print 5.83 (with m_u), kept beside verified Chandrasekhar 1935 Eq. (63) 5.728 (with m_H)
    assert abs(target * wd["mu_e"] ** 2 - 5.83) < 0.01  # tolerance: 0.01 covers 3-digit rounding (5.83 vs CODATA 2022 5.8252)
    m_u = codata.value("atomic mass constant")[0]
    m_p = codata.value("proton mass")[0]
    c35 = target * wd["mu_e"] ** 2 * (m_u / m_p) ** 2
    assert abs(c35 - published.value("chandrasekhar35_m3_coeff")) < 0.02, c35  # tolerance: 0.02 covers 1935 vs CODATA 2022 constants (5.7413 vs 5.728)


def test_the_package_gravity_turns_the_white_dwarfs_unstable_before_the_limit() -> None:
    """Fact (run 2713): with the package's own interior equation the largest carbon white dwarf lies below the
    Newtonian limit, by 2.7 per cent (the balance turns unstable at a finite central density)."""
    wd = S.white_dwarf_limit(newton=False)
    newton = S.white_dwarf_limit(newton=True)["M_max"]
    assert 0.96 * newton < wd["M_max"] < 0.98 * newton, (wd["M_max"], newton)


def _sirius_today() -> str:
    m, _, _ = hst.hst("Sirius B", "mass")
    r = S.white_dwarf_radius(m)
    R, dR, _ = hst.hst("Sirius B", "radius")
    return (f"the package's carbon matter (electrons and the Coulomb lattice) at zero temperature gives "
            f"{r['R_sun_lattice']:.6f} R_sun at {m} suns against {R} +- {dR}, 6.5 per cent small; the electrons alone "
            f"give {r['R_sun']:.6f}; this is the cold star: its heat ({hst.hst('Sirius B', 'effective_temperature')[0]:.0f} K) "
            f"and its layers are in observer.matter.white_dwarf (run 2748, tests/observer/matter/test_white_dwarf.py)")


@expected_failure(_sirius_today)
def test_target_sirius_b_is_on_the_white_dwarf_curve() -> None:
    """Target (Bond et al. 2017, ApJ 840, 70; data.hst): Sirius B, 1.018 +- 0.011 suns and 0.008098 +- 0.000046
    solar radii, lies on the package's carbon white-dwarf curve: the curve's radius at the measured mass is within
    the radius's error, for some mass within the mass's error."""
    m, dm, _ = hst.hst("Sirius B", "mass")
    R = hst.hst("Sirius B", "radius")
    light, heavy = (S.white_dwarf_radius(x)["R_sun_lattice"] for x in (m - dm, m + dm))   # the curve falls with mass
    assert heavy <= R[0] + R[1] and light >= R[0] - R[2], (heavy, light, R)


def test_target_the_interior_balance_is_tolman_oppenheimer_volkoff() -> None:
    """Target (Tolman 1939, Phys. Rev. 55, 364; Oppenheimer and Volkoff 1939, Phys. Rev. 55, 374): a static ball of
    perfect fluid, energy density eps and pressure p, satisfies

        dm/dr = 4 pi r^2 eps,      dp/dr = -(eps + p) (m + 4 pi r^3 p) / (r (r - 2 m))        (G = c = 1).

    The package's Einstein tensor (observer.spacetime.jacobson, with its coupling R_kk = (turn / eta) T_kk) on the general
    static spherical metric, with a perfect fluid as source, gives exactly these."""
    eq = S.interior_equations()
    r, m, p, eps = eq["symbols"]
    assert sp.simplify(eq["dm_dr"] - 4 * alphabet.half_turn_exact() * r ** 2 * eps) == 0
    assert sp.simplify(eq["dp_dr"] + (eps + p) * (m + 4 * alphabet.half_turn_exact() * r ** 3 * p) / (r * (r - 2 * m))) == 0


def test_target_newtons_balance_in_the_slow_limit() -> None:
    """Target (Newton; hydrostatic balance): to lowest order in 1/c^2 the interior balance is dp/dr = -rho G m / r^2."""
    eq = S.interior_equations()
    r, m, p, eps = eq["symbols"]
    c2, rho, G = sp.symbols("c2 rho G", positive=True)
    # restore units: eps -> rho c^2, p -> p, m -> G m / c^2, and the balance's p -> G p / c^4 (dp/dr in G = c = 1)
    slow = eq["dp_dr"].subs({eps: G * rho / c2, p: G * p / c2 ** 2, m: G * m / c2}) * c2 ** 2 / G
    lead = sp.limit(slow, c2, sp.oo)
    assert sp.simplify(lead + rho * G * m / r ** 2) == 0


def _nicer_today() -> str:
    out = []
    for a in ("Miller 2019", "Riley 2019", "Riley 2021", "Miller 2021"):
        M = nicer.nicer(a, "mass")[0]
        R, up, dn = nicer.nicer(a, "equatorial_radius")
        out.append(f"{a}: {S.end_star_radius(M):.1f} km at {M} suns against {R} +{up} -{dn}")
    return "the star of end nuclei with the count's hard core at contact; " + "; ".join(out)


@expected_failure(_nicer_today)
def test_target_nicer_radii_at_nicer_masses() -> None:
    """Target (NICER, data.nicer): the package's star of end nuclei has the measured equatorial radius at the
    measured mass of PSR J0030+0451 (Miller 2019: 13.02 +1.24 -1.06 km at 1.44; Riley 2019: 12.71 +1.14 -1.19 at
    1.34) and PSR J0740+6620 (Riley 2021: 12.39 +1.30 -0.98 at 2.072; Miller 2021: 13.7 +2.6 -1.5 at 2.08)."""
    for a in ("Miller 2019", "Riley 2019", "Riley 2021", "Miller 2021"):
        M = nicer.nicer(a, "mass")[0]
        assert _within(S.end_star_radius(M), nicer.nicer(a, "equatorial_radius")), a


def test_target_the_largest_mass_reaches_j0740() -> None:
    """Target (Fonseca et al. 2021, ApJL 915, L12; data.nanograv): PSR J0740+6620 weighs 2.08 +- 0.07 suns, so the
    package's star of end nuclei must hold at least 2.08 - 0.07 suns."""
    M, _up, dn = nanograv.nanograv("PSR J0740+6620", "mass")
    assert S.end_star_max()["M_max"] >= M - dn


def _lambda_today() -> str:
    L = S.end_star_tidal(1.4)
    v, up, dn = gw170817.gw170817("Lambda_1.4")
    return f"the star of end nuclei has Lambda_1.4 = {L['Lambda']:.0f} (k2 = {L['k2']:.3f}, C = {L['C']:.3f}) against {v:.0f} +{up:.0f} -{dn:.0f}"


@expected_failure(_lambda_today)
def test_target_gw170817_tidal_deformability() -> None:
    """Target (Abbott et al. 2018, PRL 121, 161101; data.gw170817): the tidal deformability of a 1.4-sun star,
    Lambda = (2/3) k2 (R / M)^5, is 190 +390 -120 (90 per cent). The package's star of end nuclei, with its Love number
    k2 from the interior equation (Hinderer 2008), gives a value inside it."""
    assert _within(S.end_star_tidal(1.4)["Lambda"], gw170817.gw170817("Lambda_1.4"))


def _torsion_today() -> str:
    t = S.end_star_torsion(1.4)
    return (f"the whole-solid star of end nuclei rings at l = 2, n = 0: {t['f_inf']:.0f} Hz seen from far "
            f"({t['f_local']:.0f} Hz Newtonian), against {min(sgr1806.frequencies())} Hz")


@expected_failure(_torsion_today)
def test_target_sgr_1806_lowest_oscillation_is_the_fundamental_torsional_mode() -> None:
    """Target (Israel et al. 2005, ApJ 628, L53; Watts and Strohmayer 2006, ApJ 637, L117; data.sgr1806): the lowest
    oscillation in the tail of SGR 1806-20's giant flare, 18 Hz in both, is the star's fundamental torsional mode
    (l = 2, n = 0), within ten per cent, for a 1.4-sun star of end nuclei with the Coulomb crystal's shear modulus."""
    f = S.end_star_torsion(1.4)["f_inf"]
    assert abs(f / min(sgr1806.frequencies()) - 1) < 0.1  # tolerance: 10% covers integer-Hz QPO precision (18 Hz) and crust/core + surface-redshift modelling


def _capture_today() -> str:
    c = S.end_capture()
    return (f"Maxium + e -> {c['into']} + {c['neutrons']} n opens at mu_e = {c['mu_e']:.2f} MeV, while the electrons at "
            f"the centre of a 1.4-sun star have mu_e = {S.end_star_centre(1.4)['mu_e']:.0f} MeV; equilibrium matter "
            f"drips neutrons from mu_e = {S.drip_mu_e():.1f} MeV")


@expected_failure(_capture_today)
def test_target_the_end_nucleus_holds_at_the_stars_centre() -> None:
    """Target (the idea of run 2712, read on the package's own chart; no measurement): a star of end nuclei needs the
    end nucleus to hold against the electron sea at its centre: no electron capture with nucleons emitted lowers the
    energy there, i.e. the threshold mu_e of every such channel lies above the electrons' chemical potential at the
    centre of a 1.4-sun star."""
    assert S.end_capture()["mu_e"] > S.end_star_centre(1.4)["mu_e"]


# ================================================================================================ the package's pieces

def test_two_modes_a_place() -> None:
    """The sixteen's fermion modes (observer.quantum.fermions): two a place, each nilpotent, anticommuting, {a, a^dagger} a
    projector's complement: at most one electron a mode, two a momentum."""
    modes = S.modes_per_momentum()
    assert modes == 2


def test_the_count_of_momenta_on_the_net_is_the_fermi_sphere() -> None:
    """The momenta of a periodic net of n^3 places are 2 pi m / n; the count with |k| < k_F, two modes each, per place
    tends to the far view g k_F^3 / (6 pi^2): within one per cent once the ball holds some ten momenta across
    (n k_F / 2 pi of five or more: n = 96 for k_F from 1/2 to 3/2)."""
    for kF in (0.5, 1.0, 1.5):
        assert abs(S.net_count(96, kF) / S.count_density(kF) - 1) < 1e-2, kF


def test_the_walks_dispersion_is_einsteins_in_the_far_view() -> None:
    """The walk's own dispersion, cos omega = cos m cos qx cos qy cos qz (observer.spacetime.net), is omega^2 = m^2 + q^2 when
    the mass angle and momentum are small (the error falls as their square)."""
    assert S._walk_dispersion_is_the_nets()
    errs = [S.walk_energy_error(s) for s in (1e-1, 1e-2)]
    assert errs[1] < 1e-3 and errs[1] < errs[0] / 50, errs


def test_the_gas_from_the_count() -> None:
    """The electron gas at zero temperature: n, eps by quadrature of the count over the Fermi ball (each momentum two
    modes, energy sqrt(p^2 + m^2)) equal the closed forms; P = n mu - eps equals n^2 d(eps/n)/dn; P -> eps/3 (ultra
    relativistic) and P -> (2/5) n p_F^2 / (2m) (slow)."""
    for x in (1e-2, 0.3, 1.0, 10.0):
        g = S.electron_gas(x)
        q = S.electron_gas_by_quadrature(x)
        for k in ("n", "eps"):
            assert abs(g[k] / q[k] - 1) < 1e-8, (x, k)
    for x in (0.3, 1.0, 10.0):                     # (below, eps / n is the rest energy to five digits: no digits left)
        g = S.electron_gas(x)
        h = 1e-4
        lo, hi = S.electron_gas(x * (1 - h)), S.electron_gas(x * (1 + h))
        dP = (hi["eps"] / hi["n"] - lo["eps"] / lo["n"]) / (hi["n"] - lo["n"]) * g["n"] ** 2
        assert abs(dP / g["P"] - 1) < 1e-5, x
    ur = S.electron_gas(1e3)
    assert abs(ur["P"] / (ur["eps"] / 3) - 1) < 1e-5
    nr = S.electron_gas(1e-3)
    m_e, c = codata.value("electron mass")[0], codata.value("speed of light in vacuum")[0]
    pF = 1e-3 * m_e * c
    assert abs(nr["P"] / (2 * nr["n"] * pF ** 2 / (2 * m_e) / 5) - 1) < 1e-5


def test_madelung_constants_by_ewald() -> None:
    """The Coulomb lattice in its uniform sea, Ewald's sum: energy per ion K_M Z^2 e^2 / a (a the Wigner-Seitz radius),
    against physics.data.baiko2001 (Baiko, Potekhin & Yakovlev 2001, PRE 64, 057402, arXiv:physics/0109018, Table I),
    body-centred and face-centred, with the body-centred lower.
    tolerance: 1e-9 covers Ewald summation convergence (actual residuals 2.3e-13 bcc, 1.1e-13 fcc)."""
    from physics.data import baiko2001
    assert abs(S.madelung("bcc") - baiko2001.madelung("bcc")) < 1e-9
    assert abs(S.madelung("fcc") - baiko2001.madelung("fcc")) < 1e-9
    assert S.madelung("bcc") < S.madelung("fcc")


def test_shear_modulus_of_the_coulomb_crystal() -> None:
    """The body-centred Coulomb crystal's shear constants by straining Ewald's sum at fixed volume, checked against
    physics.data.published (Baiko 2011, MNRAS 416, 22, arXiv:1104.0173, Table 1, confirming Fuchs 1936 and Ogata &
    Ichimaru 1990): S_1212 = 0.74240395, A = 0.19894377, mu_eff = 0.48523113 in units of n Z^2 e^2 / (2 a_l) with
    n a_l^3 = 2; converted to n Z^2 e^2 / a via a / (2 a_l) = (1/2) (3 / (8 pi))^(1/3), these give c44 = 0.18276965,
    c' = (c11 - c12)/2 = A/2 = 0.02448861, and angle average mu_eff = (2 c' + 3 c44)/5 = 0.11945723.
    tolerance: 1e-6 covers the finite-difference strain step in S.shear_constants('bcc') (actual residuals 3.6e-7, 4.7e-7, 4.0e-7)."""
    from physics.data import published
    factor = 0.5 * (3.0 / (4.0 * alphabet.turn())) ** (1.0 / 3.0)
    c44_ref = published.value("baiko11_bcc_s1212") * factor
    c_prime_ref = 0.5 * published.value("baiko11_bcc_a") * factor
    mu_eff_ref = published.value("baiko11_bcc_mu_eff") * factor
    el = S.shear_constants("bcc")
    assert abs(el["c44"] - c44_ref) < 1e-6 and abs(el["c_prime"] - c_prime_ref) < 1e-6, (el, c44_ref, c_prime_ref)
    assert abs(el["mu_eff"] - mu_eff_ref) < 1e-6, (el, mu_eff_ref)


def test_love_number_of_a_uniform_ball_newtonian() -> None:
    """The Love number from the interior equation and the jump at a surface of nonzero density: a uniform ball of
    small compactness has y -> -1, and Hinderer's k2 at small C (fifty digits: its terms cancel to C^5) is the
    Newtonian homogeneous body's 3/4."""
    u = S.uniform_ball_y(1e-4)
    assert abs(u["y"] + 1) < 1e-4, u
    import mpmath
    with mpmath.workdps(50):
        k2 = S.love_k2(mpmath.mpf(u["C"]), mpmath.mpf(u["y"]))
    assert abs(k2 - 0.75) < 1e-3, k2


def test_torsional_modes_of_a_uniform_sphere_are_lambs() -> None:
    """The torsional equation dW/dr = W/r + T/mu, dT/dr = ((l-1)(l+2) mu / r^2 - rho w^2) W - 3T/r on a uniform solid
    sphere gives Lamb's (1882) (l - 1) j_l(kR) = kR j_{l+1}(kR), k = w / v_s, for l = 2."""
    k = S.uniform_sphere_torsion(2)
    lamb = brentq(lambda z: (2 - 1) * spherical_jn(2, z) - z * spherical_jn(3, z), 1.0, 4.0)
    assert abs(k / lamb - 1) < 1e-4, (k, lamb)


def test_the_end_star_is_a_hard_core_in_an_electron_envelope() -> None:
    """Facts of the star of end nuclei (run 2713): without the hard core, electrons with the Z = 146 bcc lattice hold
    at most 0.664 suns, below the Chandrasekhar limit M_Ch(mu_e = 386/146) = 0.833 suns (lowered by the lattice and
    gravity); at 1.4 suns the core sits at the contact density (the count's hard core)."""
    z, n = S._end()
    mu_e = (z + n) / z
    s = S.end_star(1.4)
    assert s["core_radius_km"] > 0
    assert math.isclose(S.end_star_centre(1.4)["x"], S.contact_x(), rel_tol=1e-12)
    contact_rho = S.matter(S.contact_x(), z, n, "bcc")["rho_rest"]
    assert math.isclose(S.end_eos().rho_of(s["P_c"]), contact_rho, rel_tol=1e-12)
    m_max = S.end_star_electrons_only()["M_max"]
    m_ch = chandrasekhar_formula(mu_e)
    assert 0.6 < m_max < m_ch < 1.0, (m_max, m_ch)


def test_the_chart_never_chooses_the_end_nucleus_and_drips_at_tens_of_mev() -> None:
    """Facts (run 2713): the chart's equilibrium nucleus in the electron sea (least (M c^2 + Z mu_e)/A over the held
    nuclides) is nickel-62 at low mu_e and never the end nucleus up to the drip; the equilibrium matter drips
    neutrons from mu_e of 24.3 MeV; the end nucleus gives up two protons for two free neutrons from 1.7 MeV."""
    assert S.equilibrium(1.0)["nucleus"] == (28, 34)
    assert S.end_is_ever_equilibrium() == []
    assert 24 < S.drip_mu_e() < 25
    c = S.end_capture()
    assert c["into"] == (144, 240) and 1.6 < c["mu_e"] < 1.8, c


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
