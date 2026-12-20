"""Hawking from the crowd, evaporation, the Page curve: the cube's corner hbar G k_B, second chapter (run 2606).

No textbook law says how a horizon's count gives its temperature, so these tests are the chapter: the published targets
and the old map's statements, each checked against the CURRENT package. The objects: the crowd's 1/T = ln(alpha/omega)
(modem.dictionary), the clock N = alpha/omega and the ruler psi^2 at the clock's stop rho = M/2 (observer.spacetime.gravity),
the area and the reader's weight (observer.spacetime.horizons), the one turn (alphabet.turn), and the module under test,
observer.spacetime.evaporation. Nothing passes the clock's stop (run 2710; observer.spacetime.freeze): a mode is read outside only, by
the outside's ticks against the ticks an infaller has left to the stop. The dark sphere (the limit in which the clock
N = alpha/omega stops, at areal radius 2M) and its radiation are two sets of possibilities, the total pure. "Black
hole" is said only where a target is cited.

The chapter:
    1. Hawking 1975: T_H = kappa/(2 pi) = 1/(8 pi M) from the crowd's count
         test_hawking_the_crowds_inverse_temperature_runs_at_kappa_along_outgoing_light
         test_hawking_the_infallers_ticks_run_out_at_kappa
         test_hawking_temperature_from_the_crowds_count                       (target)
         test_hawking_the_weight_needs_no_way_round_the_stop
         test_hawking_the_weight_is_the_outside_readers_at_the_freeze_rate
    2. Hawking 1975, Page 1976: evaporation
         test_stefan_boltzmann_from_the_crowds_whole_counts
         test_hawking_luminosity                                               (target)
         test_hawking_lifetime_is_the_cube_of_the_mass                         (target)
         test_geometric_optics_cross_section_from_the_light_circle            (target)
         test_page_1976_rates_with_greybody_factors_and_species                (expected failure)
    3. Page 1993: the Page curve
         test_page_average_entropy_exact_on_small_counts
         test_page_average_entropy_of_random_pure_states
         test_page_curve_turns_at_half_the_bits
         test_page_curve_over_the_evaporation                                  (target)
         test_page_a_pure_pair_has_equal_sides
         test_zurek_the_radiations_entropy_is_four_thirds_of_the_spheres_loss  (target)
    4. The old map against the package
         test_old_map_WAL_032_temperature_times_entropy
         test_old_map_WAL_050_area_over_four_from_the_weight
         test_old_map_WAL_051_the_pull_is_greatest_at_the_stop
         test_old_map_WAL_115_lights_length_grows_at_kappa
         test_old_map_CRY_082_negative_heat_capacity_and_the_cubic_decay
         test_old_map_CRY_176_fluxes
         test_old_map_CRY_179_pure_total_and_hayden_preskill
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np

from physics.math import alphabet, cube
from physics.data import codata
from physics.modem import translation
from physics.observer.spacetime import evaporation as ev, gravity, horizons
from physics.tests.targets import expected_failure, run_module

MASSES = (Fraction(1), Fraction(3, 2), Fraction(7))


def _consts() -> tuple[float, float, float, float]:
    return tuple(codata.value(q)[0] for q in ("Newtonian constant of gravitation", "reduced Planck constant",
                                               "speed of light in vacuum", "Boltzmann constant"))


# ---------------------------------------------------------------- 1. Hawking 1975 from the crowd

def test_hawking_the_crowds_inverse_temperature_runs_at_kappa_along_outgoing_light() -> None:
    """Target: outgoing light leaves the horizon exponentially at kappa = 1/(4M) (Hawking 1975). In counts: the crowd's
    1/T = ln(alpha/omega) at the place light passes runs in far time at d ln(alpha/omega)/dt = N'/psi^2, which is kappa
    at the stop, exactly; and the closed-form far time of outgoing light t(rho) differs from ln(alpha/omega)/kappa by
    a quantity that settles as rho -> M/2. So near the stop the crowd's ratio is e^(kappa t)."""
    for M in MASSES:
        stop = horizons.clock_stop(M)
        assert ev.crowd_rate_along_light(M, stop) == translation.surface_gravity(M)
        assert ev.crowd_ratio(M, stop + 1) == gravity.clock(M, stop + 1)
        kappa = float(translation.surface_gravity(M))
        gaps = [ev.light_time(M, stop + Fraction(1, 10 ** k)) - math.log(float(ev.crowd_ratio(M, stop + Fraction(1, 10 ** k)))) / kappa
                for k in (3, 5, 7, 9)]
        steps = [abs(a - b) for a, b in zip(gaps, gaps[1:])]
        assert steps[0] > steps[1] > steps[2] and steps[2] < 1e-5 * float(M), (M, gaps)
        rho = stop + Fraction(1, 3)                          # dt/drho of the closed form is psi^2/N, the package's
        h = 1e-6
        slope = (ev.light_time(M, float(rho) + h) - ev.light_time(M, float(rho) - h)) / (2 * h)
        assert abs(slope / float(1 / gravity.light_speed(M, rho)) - 1) < 1e-8


def test_hawking_the_infallers_ticks_run_out_at_kappa() -> None:
    """Outside only (run 2710, the freeze of run 2706 in closed form): kappa is the clock's slope in the ruler's length
    at the stop, dN/dl = N'/psi^2 = 1/(4M) exactly, so near the stop N = kappa l. Along ingoing light the ticks an
    infaller has left to the stop are l (int N dt = int psi^2 drho), and d ln l/dt = -N/l -> -kappa: the infaller's
    count runs out as e^(-kappa t) in the outside's ticks, which diverge while its own converge."""
    for M in MASSES:
        stop = horizons.clock_stop(M)
        assert ev.kappa_of(M) == translation.surface_gravity(M) == Fraction(1, 4) / M
        rates = [ev.freeze_rate(M, stop + M * Fraction(1, 10 ** k)) for k in (2, 4, 6, 8)]
        assert all(abs(r / float(ev.kappa_of(M)) - 1) < 3 * 10 ** -k for r, k in zip(rates, (2, 4, 6, 8))), rates
        for k in (6, 8):
            r1, r2 = stop + M * Fraction(1, 10 ** k), stop + M * Fraction(2, 10 ** k)
            dln = math.log(ev.ticks_left(M, r1) / ev.ticks_left(M, r2))
            dt = ev.light_time(M, r2) - ev.light_time(M, r1)       # ingoing light: the outside's ticks from r2 to r1
            assert abs(-dln / dt / float(ev.kappa_of(M)) - 1) < 1e-4 * 10 ** (6 - k), (M, k)


def test_hawking_temperature_from_the_crowds_count() -> None:
    """Target: k_B T_H = hbar kappa/(2 pi c), kappa = 1/(4M): T_H = 1/(8 pi M) (S. W. Hawking, Commun. Math. Phys. 43,
    199 (1975)), reached from the outside alone, nothing continued through the stop. A count steady in the infaller's
    own ticks, e^(i x), read in the outside's ticks t with x = e^(-kappa t) (test above), over t in (-inf, inf), x > 0
    only: F(nu) = int dt e^(i nu t) e^(i x) = Gamma(-i nu/kappa) (-i)^(i nu/kappa)/kappa; its pitches -E and +E weigh
    w = |F(-E)|^2/|F(E)|^2 = e^(-TURN E/kappa) (the 2 pi the phase of the shared i). The crowd takes w as its
    omega/alpha: 1/T = ln(alpha/omega) = TURN E/kappa, T = kappa/TURN for every E. It rests on one statement: the
    arriving count is steady in its own ticks up to the stop (the freeze: its own ticks converge)."""
    for M in MASSES:
        kappa = float(translation.surface_gravity(M))
        T_H = horizons.hawking_temperature(M)
        assert abs(ev.crowd_hawking_temperature(M) * 4 * alphabet.turn() * float(M) - 1) < 1e-12     # 1/(8 pi M)
        assert abs(ev.crowd_hawking_temperature(M) / T_H - 1) < 1e-12
        for E in (kappa / 7, kappa, 5 * kappa):
            assert abs(ev.crowd_temperature_of_mode(E, M) / T_H - 1) < 1e-12
            assert abs(math.log(ev.mode_weight(E, kappa)) + alphabet.turn() * E / kappa) < 1e-12


def test_hawking_the_weight_needs_no_way_round_the_stop() -> None:
    """Read outside only, the weight is below one for every E > 0 (no way round the stop to choose): the mode's share
    w/(1 + w) falls to nought and the radiated count is finite, T^2 pi^2/12, the crowd's Fermi integral."""
    for M in MASSES:
        kappa = float(translation.surface_gravity(M))
        T = ev.crowd_hawking_temperature(M)
        assert all(ev.mode_weight(k * kappa, kappa) < 1 for k in (0.01, 1, 10))
        assert ev.mode_share(10 * kappa, kappa) < 1e-12
        total = ev.radiated_energy(kappa, 60 * kappa)
        assert abs(total / (T * T * alphabet.half_turn() ** 2 / 12) - 1) < 1e-9


def test_hawking_the_weight_is_the_outside_readers_at_the_freeze_rate() -> None:
    """The mode's weight is the outside reader's (horizons.reader_weight, the damped power integral, old map WAL-042)
    at g = the rate at which the infaller's ticks run out, read near the stop (freeze_rate), to the nearness read."""
    for M in MASSES:
        g = ev.freeze_rate(M, horizons.clock_stop(M) + M * Fraction(1, 10 ** 14))
        kappa = float(ev.kappa_of(M))
        for E in (kappa / 3, kappa, 4 * kappa):
            assert abs(horizons.reader_weight(E, g) / ev.mode_weight(E, kappa) - 1) < 1e-12


def test_stefan_boltzmann_from_the_crowds_whole_counts() -> None:
    """Target: sigma = 2 pi^5 k_B^4/(15 h^3 c^2) = pi^2 k_B^4/(60 hbar^3 c^2) (Stefan 1879, Boltzmann 1884; CODATA).
    From the crowd's whole counts on a mode (one arrangement per count: Planck's 1/(e^(E/T) - 1), CRY-858), two
    helicities of light, modes d^3k/TURN^3, the outgoing half of the directions at mean cosine one half:
    u = (pi^2/15) T^4, sigma = pi^2/60. The Planck integral by quadrature equals Gamma(4) zeta(4) from Bernoulli's B_4.
    In SI with CODATA's k_B, hbar, c: CODATA's sigma."""
    q, exact = ev.planck_integral(3, -1)
    assert abs(q / exact - 1) < 1e-12
    assert abs(exact - alphabet.half_turn() ** 4 / 15) < 1e-12
    qf, exact_f = ev.planck_integral(3, +1)                                  # Fermi: 7/8 of Bose's, 7 pi^4/120
    assert abs(qf / exact_f - 1) < 1e-12 and abs(exact_f - 7 * alphabet.half_turn() ** 4 / 120) < 1e-12
    assert ev.energy_density_over_turn_squared() == Fraction(1, 60)          # u = TURN^2 T^4/60 = pi^2 T^4/15
    assert ev.stefan_boltzmann_over_turn_squared() == Fraction(1, 240)       # sigma = TURN^2/240 = pi^2/60
    G, hbar, c, kB = _consts()
    sigma_SI = ev.stefan_boltzmann() * kB ** 4 / (hbar ** 3 * c ** 2)
    assert abs(sigma_SI / codata.value("Stefan-Boltzmann constant")[0] - 1) < 1e-8


def test_hawking_luminosity() -> None:
    """Target: P = sigma A T_H^4 = hbar c^6/(15360 pi G^2 M^2) (photons only, geometric optics with the horizon's area,
    no greybody factors; Hawking 1975, Page 1976). With the package's area at the stop A = 16 pi M^2 and the crowd's
    T_H: P TURN = 1/(7680 M^2) exactly, the textbook's 1/(15360 pi M^2) (cube.LAWS, borrowed)."""
    for M in MASSES:
        assert ev.luminosity_times_turn(M) == 1 / (7680 * M * M)
        coef, power = cube.LAWS["Hawking luminosity"][0][1]
        assert power == -1 and ev.luminosity_times_turn(M) * M * M == 2 * coef        # 1/(15360 pi) = 2/(15360 TURN)
        P = ev.stefan_boltzmann() * float(horizons.area_over_pi(M)) * alphabet.half_turn() * ev.crowd_hawking_temperature(M) ** 4
        assert abs(ev.luminosity(M) / P - 1) < 1e-12


def test_the_textbooks_coefficients_of_pi_are_the_packages() -> None:
    """Target: the textbook forms with pi written out, P = hbar c^6/(15360 pi G^2 M^2) and t = 5120 pi G^2 M^3/(hbar c^4)
    (cube.LAWS, borrowed; photons only, geometric optics): the whole numbers beside pi are the package's, 1/(P pi M^2)
    and t/(pi M^3), and Stefan-Boltzmann's sigma = pi^2/(60) in G = hbar = c = k_B = 1, so the views sheet writes them
    from here."""
    lum, _ = cube.LAWS["Hawking luminosity"][0][1]
    life, _ = cube.LAWS["Hawking lifetime"][0][1]
    assert Fraction(1, ev.luminosity_pi_denominator()) == lum
    assert ev.lifetime_pi_coefficient() == life
    sigma, power = cube.LAWS["Stefan-Boltzmann"][0][1]                   # sigma = pi^2 k_B^4/(60 hbar^3 c^2)
    assert power == 2 and Fraction(1, ev.stefan_boltzmann_pi_squared_denominator()) == sigma
    for M in MASSES:
        assert ev.luminosity_times_turn(M) / 2 * M * M == Fraction(1, ev.luminosity_pi_denominator())   # pi = TURN/2
        assert ev.lifetime_over_turn(M) * 2 == ev.lifetime_pi_coefficient() * M ** 3


def test_luminosity_scales_as_inverse_mass_squared() -> None:
    """Schwarzschild scaling (A = 16 pi M^2, T_H = 1/(8 pi M) => P(M) = P(1)/M^2): ev.luminosity(M) equals
    ev.unit_luminosity()/M^2 and matches the full crowd formula directly on every M in MASSES."""
    p1 = ev.unit_luminosity()
    for M in MASSES:
        direct = (ev.stefan_boltzmann() * float(horizons.area_over_pi(M)) * alphabet.half_turn()
                  * ev.crowd_hawking_temperature(M) ** 4)
        assert abs(ev.luminosity(M) / (p1 / float(M) ** 2) - 1) < 1e-14
        assert abs(ev.luminosity(M) / direct - 1) < 1e-14


def test_hawking_lifetime_is_the_cube_of_the_mass() -> None:
    """Target: t = 5120 pi G^2 M0^3/(hbar c^4) (photons only, geometric optics; Page 1976 for the rates). Exactly:
    t/TURN = 2560 M0^3; doubling M0 multiplies t by eight; M(t)^3 = M0^3 - 3 C t with C = P M^2; RK4 of dM/dt = -P(M)
    from the package's P lands on M(t); in SI with CODATA's G, hbar, c: 5120 pi (M/m_P)^3 t_P."""
    coef, power = cube.LAWS["Hawking lifetime"][0][1]
    for M in MASSES:
        assert ev.lifetime_over_turn(M) == 2560 * M ** 3 and power == 1 and ev.lifetime_over_turn(M) * 2 == coef * M ** 3
        assert ev.lifetime_over_turn(2 * M) == 8 * ev.lifetime_over_turn(M)
        t_end = ev.lifetime(M)
        for share in (0.25, 0.5, 0.9):
            m = ev.mass_at(M, share * t_end)
            assert abs(m ** 3 - (float(M) ** 3 - 3 * float(ev.luminosity_times_turn(M) * M * M) / alphabet.turn() * share * t_end)) < 1e-9 * float(M) ** 3
        assert ev.mass_at(M, t_end) == 0
        m_rk = ev.evaporate(M, 0.9 * t_end, steps=4000)
        assert abs(m_rk / ev.mass_at(M, 0.9 * t_end) - 1) < 1e-8
    G, hbar, c, _ = _consts()
    M_kg = codata.value("proton mass")[0] * 1e20
    m_P, t_P = math.sqrt(hbar * c / G), math.sqrt(hbar * G / c ** 5)
    t_SI = ev.lifetime_si(M_kg, G, hbar, c)
    assert abs(t_SI / (ev.lifetime(Fraction(1)) * (M_kg / m_P) ** 3 * t_P) - 1) < 1e-12
    assert abs(t_SI / (2560 * alphabet.turn() * G ** 2 * M_kg ** 3 / (hbar * c ** 4)) - 1) < 1e-12


def test_geometric_optics_cross_section_from_the_light_circle() -> None:
    """Target: at high frequency a black hole takes in light over the capture cross-section pi b_c^2 = 27 pi M^2, b_c = 3 sqrt3 M
    (Misner, Thorne, Wheeler 25.6; Sanchez, Phys. Rev. D 18, 1030 (1978)), above the horizon's area 16 pi M^2. From the
    package: the light circle R = 3M and b_c^2 = R^2/N^2 with N^2 = 1 - 2M/R: 27 M^2 exactly. With it the geometric-optics
    luminosity is 27/16 of the area's."""
    for M in MASSES:
        assert ev.capture_cross_section_over_pi(M) == 27 * M * M
        assert ev.capture_cross_section_over_pi(M) / horizons.area_over_pi(M) == Fraction(27, 16)
        assert ev.geometric_optics_luminosity_times_turn(M) / ev.luminosity_times_turn(M) == Fraction(27, 16)


@expected_failure("the package has no wave scattering off the barrier around the light circle: no greybody factor "
                  "Gamma_(s,l)(E) for spin 1/2, 1, 2, so Page's rates (and the species mix: neutrinos, photons, "
                  "gravitons) are not reached; the package's photon rate is the geometric-optics bound only")
def test_page_1976_rates_with_greybody_factors_and_species() -> None:
    """Target: the emission rates of a Schwarzschild black hole with the greybody factors of each spin and the massless
    species (D. N. Page, Phys. Rev. D 13, 198 (1976)): about 81% of the power in neutrinos, 17% in photons, 2% in
    gravitons. Needs from the package: Gamma_(s,l)(E) for each spin, which tends to 0 as E -> 0 for light and to the
    capture cross-section's share at high E."""
    for s in (Fraction(1, 2), 1, 2):
        assert 0 < ev.greybody_factor(s, 1, 0.1, Fraction(1)) < 1
    assert ev.greybody_factor(1, 1, 1e-3, Fraction(1)) < 1e-4
    assert ev.greybody_factor(1, 1, 5.0, Fraction(1)) > 0.99
    shares = ev.page_species_power_shares(Fraction(1))
    assert abs(shares["neutrinos"] - 0.81) < 0.03
    assert abs(shares["photons"] - 0.17) < 0.03
    assert abs(shares["gravitons"] - 0.02) < 0.01
    assert abs(sum(shares.values()) - 1) < 1e-6


# ---------------------------------------------------------------- 3. Page 1993

def test_page_average_entropy_exact_on_small_counts() -> None:
    """Target: Page's average entanglement entropy of a part of dimension m of a random pure state on m n (m <= n),
    S_(m,n) = sum_(k=n+1)^(mn) 1/k - (m - 1)/(2n) (D. N. Page, Phys. Rev. Lett. 71, 1291 (1993); proven by Foong and
    Kanno 1994, Sen 1996). Exact Fractions: S_(1,n) = 0, S_(2,2) = 1/3, symmetric in m, n. For m = 2 against the
    Lloyd-Pagels density p(x) ~ (2x - 1)^2 (x (1 - x))^(n - 2) of the reduced state's eigenvalue x, by quadrature."""
    import mpmath
    assert all(ev.page_entropy(1, n) == 0 for n in range(1, 9))
    assert ev.page_entropy(2, 2) == Fraction(1, 3) and ev.page_entropy(3, 5) == ev.page_entropy(5, 3)
    mpmath.mp.dps = 30
    for n in range(2, 7):
        dens = lambda x: (2 * x - 1) ** 2 * (x * (1 - x)) ** (n - 2)
        h = lambda x: -x * mpmath.log(x) - (1 - x) * mpmath.log(1 - x)
        avg = mpmath.quad(lambda x: dens(x) * h(x), [0, 0.5, 1]) / mpmath.quad(dens, [0, 0.5, 1])
        assert abs(float(avg) - float(ev.page_entropy(2, n))) < 1e-12, (n, avg)
    mpmath.mp.dps = 15
    n_page = 10
    S_page = ev.page_curve(n_page)
    for k in range(n_page + 1):
        m, n2 = 2 ** min(k, n_page - k), 2 ** max(k, n_page - k)
        want = sum(1 / j for j in range(n2 + 1, m * n2 + 1)) - (m - 1) / (2 * n2)
        assert abs(float(S_page[k]) - want) < 1e-12, (k, S_page[k], want)


def test_page_average_entropy_of_random_pure_states() -> None:
    """Page's average against states: amplitudes a + i b with a, b independent normals (i the chronon's, alphabet.i)
    are uniform pure states; their reduced von Neumann entropy (observer.matter.thermo.surface_bits) averages to S_(m,n)."""
    from physics.observer.matter.thermo import surface_bits as SB
    rng = np.random.default_rng(2606)
    i = alphabet.i()
    n_bits = 8
    for k in (1, 3, 4):
        m, n = 2 ** k, 2 ** (n_bits - k)
        s = [SB.von_neumann_entropy(SB.reduced_density_matrix(rng.normal(size=(m, n)) + i * rng.normal(size=(m, n))), unit="nat")
             for _ in range(200)]
        assert abs(np.mean(s) - float(ev.page_entropy(m, n))) < 4 * np.std(s) / math.sqrt(len(s)) + 1e-3, (k, np.mean(s))


def test_page_curve_turns_at_half_the_bits() -> None:
    """Target: the radiation's entropy rises, turns when half the bits have left, and falls back to nought (Page 1993).
    Over k of n bits radiated, S(k) = S_(2^k, 2^(n-k)): S(k) = S(n - k) (the total is pure: the radiation's entropy is the
    dark sphere's), greatest at k = n/2, within half a nat of min(k, n - k) ln 2, nought at k = 0 and k = n."""
    for n in (6, 10, 11):
        S = ev.page_curve(n)
        assert len(S) == n + 1 and S[0] == 0 and S[n] == 0
        assert all(S[k] == S[n - k] for k in range(n + 1))
        assert all(a < b for a, b in zip(S[: n // 2 + 1], S[1: n // 2 + 1]))
        assert max(range(n + 1), key=lambda k: S[k]) == n // 2
        assert all(0 <= min(k, n - k) * math.log(2) - float(S[k]) <= 0.5 for k in range(n + 1))


def test_page_curve_over_the_evaporation() -> None:
    """Target: the Page time, when half the initial entropy S_BH = A/4 has been radiated: M = M0/sqrt2 and
    t_Page = (1 - 2^(-3/2)) t_evap (Page 1993 with Hawking's M^3 decay). The dark sphere's possibilities: S_BH/ln 2 bits with
    S_BH = TURN 2 M^2 = A/4 from the crowd's T_H and the first law; it radiates whole bits; the k-th leaves at t_k with
    S_BH(M(t_k)) = (n - k) ln 2. Page's curve over t_k rises to t_Page and falls to nought at t_evap."""
    for M in MASSES:
        assert ev.sphere_entropy_over_turn(M) == 2 * M * M
        assert abs(ev.sphere_entropy_over_turn(M) * alphabet.turn() / (float(horizons.area_over_pi(M)) * alphabet.half_turn() / 4) - 1) < 1e-12
    assert abs(ev.page_time_share() - (1 - 2 ** -1.5)) < 1e-12
    n = 12
    M0, steps = ev.bit_times(n)
    assert abs(ev.sphere_bits(M0) - n) < 1e-9
    times = [t for t, _ in steps]
    S = [s for _, s in steps]
    assert times[0] == 0 and abs(times[-1] / ev.lifetime(M0) - 1) < 1e-12
    assert all(a < b for a, b in zip(times, times[1:]))
    k_turn = max(range(n + 1), key=lambda k: S[k])
    assert k_turn == n // 2 and abs(times[k_turn] / ev.lifetime(M0) - ev.page_time_share()) < 1e-12
    assert S[0] == 0 and S[-1] == 0 and all(a < b for a, b in zip(S[: k_turn + 1], S[1: k_turn + 1]))
    assert all(a > b for a, b in zip(S[k_turn:], S[k_turn + 1:]))


def test_page_a_pure_pair_has_equal_sides() -> None:
    """What makes the curve turn: for a pure total the two sides' entropies are equal. The package's one-shared-i pairs
    (observer.quantum.gravity_entangles, 'each possibility'): S(A) = S(B) for the reduced states of either side; 'as read' keeps a
    product, S = 0 on both."""
    from physics.observer.quantum import gravity_entangles as GE
    from physics.observer.matter.thermo import surface_bits as SB
    pa, pb = (Fraction(-9), Fraction(-3)), (Fraction(3), Fraction(9))
    for rule in ("each possibility", "as read"):
        phi = GE.turns_at_rest(Fraction(1), Fraction(1), Fraction(1), 50, pa, pb, rule=rule)
        table = 0.5 * alphabet.spiral(np.array([[float(phi[i, j]) for j in range(2)] for i in range(2)]) / alphabet.turn())
        sa = SB.von_neumann_entropy(SB.reduced_density_matrix(table))
        sb = SB.von_neumann_entropy(SB.reduced_density_matrix(table.T))
        assert abs(sa - sb) < 1e-12 and abs(sa - SB.two_body_reduced_entropy(phi)) < 1e-12
        assert (sa > 1e-3) == (rule == "each possibility")


def test_zurek_the_radiations_entropy_is_four_thirds_of_the_spheres_loss() -> None:
    """Target: black-body radiation into empty space carries entropy 4/3 of what the black hole loses,
    dS_rad = (4/3) dM/T_H against dS_BH = dM/T_H (W. H. Zurek, Phys. Rev. Lett. 49, 1683 (1982); Page 1983 finds about 1.5 with greybody
    factors). From the crowd's whole counts: the entropy of the counts on a mode, (1 + n) ln(1 + n) - n ln n, over all
    modes, against their energy over T."""
    assert abs(ev.radiated_entropy_over_sphere_loss() - 4 / 3) < 1e-12


# ---------------------------------------------------------------- 4. the old map against the package

def test_old_map_WAL_032_temperature_times_entropy() -> None:
    """WAL-032 (old Lean, HorizonEntropy): if T = c kappa, the first law gives S = A/(8 pi c) and T S = M/2 whatever c;
    S = A/4 exactly when c = 1/TURN. Checked with the crowd's T_H (c = 1/TURN) and S = A/4 from the package's area, and
    with the family S(c) = 2 M^2/c."""
    for M in MASSES:
        S = ev.sphere_entropy_over_turn(M) * alphabet.turn()
        assert abs(ev.crowd_hawking_temperature(M) * S - float(M) / 2) < 1e-12
        for c in (Fraction(1, 3), Fraction(2)):
            S_c = ev.first_law_entropy(M, c)
            assert S_c == 2 * M * M / c and S_c * c * translation.surface_gravity(M) == M / 2
        A_over_4 = float(horizons.area_over_pi(M)) * alphabet.half_turn() / 4
        assert abs(ev.first_law_entropy(M, 1 / alphabet.turn()) / A_over_4 - 1) < 1e-12     # c = 1/TURN: A/4
        assert abs(ev.first_law_entropy(M, Fraction(1, 2)) / A_over_4 - 1) > 0.3            # another c: not A/4


def test_old_map_WAL_050_area_over_four_from_the_weight() -> None:
    """WAL-050 (old Lean, HorizonWays): with the weight a ratio of ways, exp(S(M - W) - S(M)), the slope of its log at
    W -> 0 is S'(M); with the crowd's weight e^(-TURN W/kappa) S' = TURN/kappa = 8 pi M, and with S(0) = 0, S = 4 pi M^2,
    the area over four. Checked on the crowd's weight (not the reader's)."""
    for M in MASSES:
        kappa = float(translation.surface_gravity(M))
        W = 1e-7 * kappa
        slope = -math.log(ev.mode_weight(W, kappa)) / W
        assert abs(slope / (8 * alphabet.half_turn() * float(M)) - 1) < 1e-9
        assert abs(slope * float(M) / 2 / (float(horizons.area_over_pi(M)) * alphabet.half_turn() / 4) - 1) < 1e-9


def test_old_map_WAL_051_the_pull_is_greatest_at_the_stop() -> None:
    """WAL-051 (old Lean, AreaOverFour): the clock's slope per ruler length N'/psi^2 is kappa = 1/(4M) at the stop and
    nowhere outside it greater; held at rho a reader's share of it is 64 M^2 rho^2/(2 rho + M)^4 <= 1, equal to one at
    the stop (inside the stop nothing is evaluated, run 2710)."""
    for M in MASSES:
        kappa = translation.surface_gravity(M)
        for k in range(10, 40):
            rho = horizons.clock_stop(M) * Fraction(k, 10)
            share = ev.crowd_rate_along_light(M, rho) / kappa
            assert share == 64 * M * M * rho * rho / (2 * rho + M) ** 4 and share <= 1
            assert (share == 1) == (rho == horizons.clock_stop(M))


def test_old_map_WAL_115_lights_length_grows_at_kappa() -> None:
    """WAL-115 (old map, a put-in there): near a horizon light's proper length from it grows by kappa l a unit of far
    time, and a steady far turn is l^(i W/kappa) there. Checked: dl/dt of outgoing light is N, and N/l -> kappa at the
    stop with l the package's proper distance int psi^2 drho; the far time and ln l/kappa differ by a settling amount."""
    for M in MASSES:
        kappa = float(translation.surface_gravity(M))
        stop = horizons.clock_stop(M)
        errs = [abs(float(gravity.clock(M, stop + Fraction(1, 10 ** k))) / ev.proper_distance(M, stop + Fraction(1, 10 ** k)) - kappa)
                for k in (3, 5, 7)]
        assert errs[0] > errs[1] > errs[2] and errs[2] < 1e-5 * kappa, errs
        gaps = [ev.light_time(M, stop + Fraction(1, 10 ** k)) - math.log(ev.proper_distance(M, stop + Fraction(1, 10 ** k))) / kappa
                for k in (4, 6, 8)]
        assert abs(gaps[2] - gaps[1]) < abs(gaps[1] - gaps[0]) and abs(gaps[2] - gaps[1]) < 1e-3 * float(M)


def test_old_map_CRY_082_negative_heat_capacity_and_the_cubic_decay() -> None:
    """CRY-082 (target Lean, Reached/HorizonThermodynamics): dT_H/dM = -1/(8 pi M^2) < 0 (the dark sphere warms as it
    loses mass); for dM/dt = -C/M^2, M(t) = (M0^3 - 3 C t)^(1/3) and the lifetime M0^3/(3C). Checked on the crowd's T_H and the
    package's C."""
    for M in MASSES:
        h = 1e-6 * float(M)
        dT = (ev.crowd_hawking_temperature(float(M) + h) - ev.crowd_hawking_temperature(float(M) - h)) / (2 * h)
        assert dT < 0 and abs(dT * 8 * alphabet.half_turn() * float(M) ** 2 + 1) < 1e-8
        C = float(ev.luminosity_times_turn(M) * M * M) / alphabet.turn()
        assert abs(ev.lifetime(M) - float(M) ** 3 / (3 * C)) < 1e-9 * ev.lifetime(M)


def test_old_map_CRY_176_fluxes() -> None:
    """CRY-176 (target Lean, Reached/CasiniBekenstein...): uRad = (pi^2/15) T^4, C_SB = 1/(15360 pi), t = 5120 pi M0^3
    (above), and in 1+1 dimensions one Dirac field's energy flux (pi/12) T^2 and entropy flux (pi/6) T. Checked on the
    crowd's Fermi share 1/(e^(E/T) + 1) (translation.fermi_share) over modes dk/TURN, particle and antiparticle."""
    for T in (0.1, 1.0, 3.0):
        assert abs(ev.dirac_flux_1p1(T) / (alphabet.half_turn() * T * T / 12) - 1) < 1e-10
        assert abs(ev.dirac_entropy_flux_1p1(T) / (alphabet.half_turn() * T / 6) - 1) < 1e-10


def test_old_map_CRY_179_pure_total_and_hayden_preskill() -> None:
    """CRY-179 (target Lean on a free-fermion model): for a pure total, S_tot = 0, S_int = S_ext <= min(|a|, |b|) ln 2,
    S_ext = 0 with an empty interior, and for any pure state on R, E, L: I(R:E) + I(R:L) = 2 S_R (Hayden-Preskill).
    Checked on random pure states of qubits built with the chronon's i, not only Gaussian ones."""
    from physics.observer.matter.thermo import surface_bits as SB
    rng = np.random.default_rng(179)
    i = alphabet.i()
    S = lambda psi, keep: SB.von_neumann_entropy(SB.reduced_density_matrix(psi.reshape(keep, -1)), unit="nat")
    for a, b in ((1, 3), (2, 2), (3, 4)):
        psi = rng.normal(size=2 ** (a + b)) + i * rng.normal(size=2 ** (a + b))
        psi /= np.linalg.norm(psi)
        rho = np.outer(psi, psi.conj())
        assert abs(SB.von_neumann_entropy(rho, unit="nat")) < 1e-9
        s_in = S(psi, 2 ** a)
        s_out = SB.von_neumann_entropy(SB.reduced_density_matrix(psi.reshape(2 ** a, -1).T), unit="nat")
        assert abs(s_in - s_out) < 1e-9 and s_in <= min(a, b) * math.log(2) + 1e-12
    psi = rng.normal(size=8) + i * rng.normal(size=8)
    assert S(psi / np.linalg.norm(psi), 1) < 1e-12                       # an empty interior: one possibility, nought
    r, e, l = 1, 2, 2
    psi = rng.normal(size=2 ** (r + e + l)) + i * rng.normal(size=2 ** (r + e + l))
    psi /= np.linalg.norm(psi)
    t = psi.reshape(2 ** r, 2 ** e, 2 ** l)
    def ent(axes_keep: tuple[int, ...]) -> float:
        rest = tuple(x for x in range(3) if x not in axes_keep)
        m = np.transpose(t, axes_keep + rest).reshape(int(np.prod([t.shape[x] for x in axes_keep])), -1)
        return SB.von_neumann_entropy(SB.reduced_density_matrix(m), unit="nat")
    SR, SE, SL, SRE, SRL = ent((0,)), ent((1,)), ent((2,)), ent((0, 1)), ent((0, 2))
    assert abs((SR + SE - SRE) + (SR + SL - SRL) - 2 * SR) < 1e-9
    assert abs(SRE - SL) < 1e-9 and abs(SRL - SE) < 1e-9


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
