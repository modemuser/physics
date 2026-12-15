"""Horizons: the published targets of the cube's corner hbar G k_B, checked against the package's own objects (run 2595).

No textbook law says why all horizons are alike, so these tests are the chapter. A horizon here is the standard one:
a black hole's (in the model's terms the dark sphere's, where the clock N = alpha/omega stops at areal radius 2M), an
accelerated reader's, the cosmological one. The modem is the package's (E9: modulation with
demodulation, and the projection u = sin theta = tanh phi); whether a horizon is a modem is what the tests decide.
Each test names one published target, its formula and its authors, and checks it against the CURRENT package: the clock
N = alpha/omega and the ruler psi^2 = (2 omega)^2 (physics.spacetime.gravity), the surface gravity kappa = 1/(4M)
(physics.modem.dictionary), the crowd's 1/T = ln(alpha/omega), the modem's read-out (physics.modem.modulation,
physics.modem.projection) and the cosmos (physics.spacetime.cosmos, physics.modem.tick_laws). The full turn TURN is one
shared object (horizons.turn). A target the package does not reach is an expected failure with its exact reason.

The chapter:
    1. Bekenstein 1973, Hawking 1975: S = A/4                                  test_bekenstein_hawking_area_over_four
    2. Hawking 1974/75: T_H = kappa/(2 pi) = 1/(8 pi M), thermal spectrum       test_hawking_surface_gravity_from_the_clock
                                                                              test_hawking_outgoing_light_peels_at_kappa
                                                                              test_hawking_reader_weight_gives_the_turn
                                                                              test_hawking_thermal_spectrum_is_the_crowds_share
                                                                              test_the_clocks_stop_is_the_crowds_heat_death
                                                                              test_hawking_from_the_crowds_temperature
    3. Unruh 1976: T = a/(2 pi)                                               test_unruh_reader_weight
                                                                              test_unruh_tolman_at_the_clocks_stop
    4. Gibbons and Hawking 1977: T = H/(2 pi), S = pi/(G H^2)                  test_gibbons_hawking_de_sitter_against_the_count
    5. Jacobson 1995: delta Q = T dS                                          test_jacobson_first_law_with_the_readers_temperature
                                                                              test_jacobson_einsteins_equations
    6. Page 1993: what goes in comes out                                      test_page_demodulation_is_lossless_on_the_roots
                                                                              test_page_projection_keeps_the_shares_and_needs_the_count
                                                                              test_page_curve_from_the_spheres_bits
    the shared turn (the owner, 15 Dec)                                       test_the_turn_is_one_shared_object_in_every_horizon_law
"""
from __future__ import annotations

import math
import sys
import traceback
from fractions import Fraction
from typing import Callable

from physics import alphabet, codata, config
from physics.e8 import ROOTS
from physics.modem import dictionary, projection
from physics.spacetime import cosmos, gravity, horizons, measured

MASSES = (Fraction(1), Fraction(3, 2), Fraction(7))
EXPECTED_FAILURES: dict[str, str] = {}


def expected_failure(reason: str) -> Callable[[Callable[[], None]], Callable[[], str]]:
    """Mark a target the package does not reach: the body states the target and must fail; the mark carries the reason.
    A body that passes raises, so an expected failure that turns into a pass is seen."""
    def wrap(fn: Callable[[], None]) -> Callable[[], str]:
        EXPECTED_FAILURES[fn.__name__] = reason

        def run() -> str:
            try:
                fn()
            except (AssertionError, AttributeError, ImportError, ValueError):
                return "expected failure: " + reason
            raise AssertionError(f"{fn.__name__} passes: remove its expected-failure mark ({reason})")
        run.__name__, run.__doc__ = fn.__name__, fn.__doc__
        return run
    return wrap


def _consts() -> tuple[float, float, float, float]:
    return tuple(codata.value(q)[0] for q in ("Newtonian constant of gravitation", "proton mass",
                                               "speed of light in vacuum", "reduced Planck constant"))


# ---------------------------------------------------------------- 1. Bekenstein 1973, Hawking 1975

def test_bekenstein_hawking_area_over_four() -> None:
    """Target: S = A/4 in Planck units (J. D. Bekenstein, Phys. Rev. D 7, 2333 (1973); S. W. Hawking, Commun. Math.
    Phys. 43, 199 (1975)). Checked: A = 4 pi R^2 from the package's areal radius at the clock's stop (R = 2M), and the
    first law dM = T d(eta A) with T = kappa/TURN fixes eta = TURN/(8 pi) = 1/4. The package's own
    gravity.horizon_entropy_over_pi agrees (it is built from the same first law)."""
    for M in MASSES:
        rho = horizons.clock_stop(M)
        assert gravity.clock(M, rho) == 0 and gravity.areal_radius(M, rho) == 2 * M
        eta = horizons.area_coefficient(M)
        assert abs(eta - 0.25) < 1e-12, eta
        assert abs(gravity.horizon_entropy_over_pi(M) - eta * float(horizons.area_over_pi(M))) < 1e-12


# ---------------------------------------------------------------- 2. Hawking 1974/75

def test_hawking_surface_gravity_from_the_clock() -> None:
    """Target: kappa = 1/(4M) at the Schwarzschild horizon (S. W. Hawking, Nature 248, 30 (1974)). Checked: the
    clock's slope per proper length at its stop, N'(rho)/psi^2 (gravity.static_acceleration, gravity.ruler), against
    dictionary.surface_gravity; and T_H = kappa/TURN = 1/(8 pi M)."""
    for M in MASSES:
        rho = horizons.clock_stop(M)
        assert gravity.static_acceleration(M, rho) / gravity.ruler(M, rho) == dictionary.surface_gravity(M)
        assert abs(horizons.hawking_temperature(M) * 4 * alphabet.turn() * float(M) - 1) < 1e-12     # 8 pi M: four turns M


def test_hawking_outgoing_light_peels_at_kappa() -> None:
    """Target: outgoing light near the horizon leaves it exponentially, at the rate kappa (Hawking 1975, the origin of
    the redshift that makes the spectrum thermal). Checked: the package's speed of light N/psi^2 at rho = M/2 + eps,
    divided by eps, tends to kappa as eps -> 0 (linearly in eps)."""
    for M in MASSES:
        kappa = dictionary.surface_gravity(M)
        errs = [abs(horizons.peel_rate(M, Fraction(1, 10 ** k)) - kappa) for k in (3, 4, 5, 6)]
        assert all(a > b for a, b in zip(errs, errs[1:])) and errs[-1] < Fraction(1, 10 ** 5), errs


def test_hawking_reader_weight_gives_the_turn() -> None:
    """Target: the weight exp(-2 pi W/kappa) of Hawking 1975 (and of Unruh 1976 with a for kappa), so T_H = kappa/(2 pi).
    Checked: horizons.reader_weight demodulates a steady outside turn read by a reader whose pitch falls as e^(-g t)
    (the damped power integral with complex rate, old map PRJ-013, WAL-042); its 2 pi comes out of the phase of i.
    With g the package's peel rate (kappa), the reader's temperature equals horizons.hawking_temperature (kappa/TURN)."""
    for M in MASSES:
        kappa = float(dictionary.surface_gravity(M))
        for W in (kappa / 3, kappa, 4 * kappa):
            w = horizons.reader_weight(W, kappa)
            assert abs(math.log(w) + alphabet.turn() * W / kappa) < 1e-12, (M, W, w)
        assert abs(horizons.reader_temperature(kappa) / horizons.hawking_temperature(M) - 1) < 1e-12


def test_hawking_thermal_spectrum_is_the_crowds_share() -> None:
    """Target: the horizon's spectrum is thermal at T_H (Hawking 1975: 1/(e^(W/T_H) -+ 1), the lower sign for Fermi's
    count). Checked: the reader's weight w makes the share w/(1 + w) of Fermi's count, which is the crowd's share
    1/(e^(1/T) + 1) (dictionary.fermi_share) at 1/T = W/T_H, the package's horizon_mode_share and horizons.thermal_share."""
    for M in MASSES:
        kappa = float(dictionary.surface_gravity(M))
        T_H = horizons.hawking_temperature(M)
        for E in (kappa / 5, kappa, 3 * kappa):
            w = horizons.reader_weight(E, kappa)
            share = w / (1 + w)
            assert abs(share - dictionary.fermi_share(E / T_H)) < 1e-12
            assert abs(share - dictionary.horizon_mode_share(E, kappa)) < 1e-12
            assert abs(share - horizons.thermal_share(E, kappa)) < 1e-12


def test_the_clocks_stop_is_the_crowds_heat_death() -> None:
    """Target (old map STA-022, in Lean): the clock stops exactly at alpha = 0, where R = 2M. Checked: the package's
    shares at the stop are (alpha, omega) = (0, 1); there the crowd's 1/T = ln(alpha/omega) runs to -infinity, the end
    the dictionary calls heat death, for every M; the modem's mirror alpha <-> omega (N -> 1/N) sends it to the cold
    start (omega = 0, 1/T -> +infinity)."""
    for M in MASSES:
        alpha, omega = horizons.stop_shares(M)
        assert (alpha, omega) == (0, 1)
        near = [dictionary.inverse_temperature(*gravity.shares(M, horizons.clock_stop(M) + Fraction(1, 10 ** k)))
                for k in (2, 4, 6, 8)]
        assert all(a > b for a, b in zip(near, near[1:])) and near[-1] < -15
        mirror = [dictionary.inverse_temperature(o, a) for a, o in
                  (gravity.shares(M, horizons.clock_stop(M) + Fraction(1, 10 ** k)) for k in (2, 4, 6, 8))]
        assert all(abs(x + y) < 1e-9 for x, y in zip(near, mirror))


def test_hawking_from_the_crowds_temperature() -> None:
    """Target: T_H = kappa/TURN = 1/(8 pi M) (Hawking 1975) from the crowd's count. Reached (run 2606) through the crowd
    of a horizon mode: along outgoing light the crowd's ln(alpha/omega) runs at kappa, continued through the clock's stop
    (alpha < 0 inside: the count continued through the stop as a step of the calculation, never a place a body
    reaches) the mode's two possibilities weigh exp(-TURN E/kappa), and the crowd takes that as its omega/alpha, so
    1/T = TURN E/kappa for every E. One step stays counted (WAL-049 reworded): the count passes the stop unmarked
    (Unruh's state, regular at the horizon). The static shares alone give T -> 0 at the stop (CRY-858): a fact, not
    this route."""
    from physics.spacetime import evaporation
    for M in MASSES:
        T_H = horizons.hawking_temperature(M)
        assert abs(evaporation.crowd_hawking_temperature(M) / T_H - 1) < 1e-12
        kappa = float(dictionary.surface_gravity(M))
        for E in (kappa / 3, 4 * kappa):
            assert abs(evaporation.crowd_temperature_of_mode(E, M) / T_H - 1) < 1e-12

# ---------------------------------------------------------------- 3. Unruh 1976

def test_unruh_reader_weight() -> None:
    """Target: a reader with proper acceleration a finds the empty outside thermal at T = a/(2 pi) (W. G. Unruh,
    Phys. Rev. D 14, 870 (1976)). Checked: horizons.reader_weight with g = a gives exp(-W/T) at T = a/(2 pi), for
    every W, and reader_temperature(a) = unruh_temperature(a) = a/TURN."""
    for a in (0.1, 1.0, 7.5):
        T = horizons.unruh_temperature(a)
        for W in (a / 4, a, 3 * a):
            assert abs(horizons.reader_weight(W, a) - math.exp(-W / T)) < 1e-12 * max(1.0, math.exp(-W / T))
        assert abs(horizons.reader_temperature(a) / T - 1) < 1e-12


def test_unruh_tolman_at_the_clocks_stop() -> None:
    """Target: a static reader near a horizon is an accelerated reader; its Unruh temperature a/(2 pi), seen from far
    away (Tolman: T N; R. C. Tolman, Phys. Rev. 35, 904 (1930)), tends to Hawking's kappa/(2 pi). Checked: the proper
    acceleration N'/(N psi^2) from the package's clock and ruler (horizons.proper_acceleration); N a/TURN -> kappa/TURN."""
    for M in MASSES:
        T_H = horizons.hawking_temperature(M)
        errs = []
        for k in (3, 5, 7):
            rho = horizons.clock_stop(M) + Fraction(1, 10 ** k)
            a = horizons.proper_acceleration(M, rho)
            errs.append(abs(float(gravity.clock(M, rho)) * horizons.unruh_temperature(float(a)) / T_H - 1))
        assert errs[0] > errs[1] > errs[2] and errs[2] < 1e-6, errs


# ---------------------------------------------------------------- 4. Gibbons and Hawking 1977

def test_gibbons_hawking_de_sitter_against_the_count() -> None:
    """Target: the cosmological horizon at R = c/H has T = H/(2 pi) and S = A/4 = pi c^5/(hbar G H^2) (G. W. Gibbons and
    S. W. Hawking, Phys. Rev. D 15, 2738 (1977)). With Planck 2018's H0: S about 2.2e122 (k_B), 3.2e122 bits.
    Against the package's count N = universe_combinations/alpha_G^2 (cosmos.count; 1920 and the 120 halvings are put-ins):
    S_dS is not the count. cosmos.hubble makes the Hubble sphere a dark sphere of N proton masses, so
    S_dS = 4 pi N^2 alpha_G = 4 pi sqrt(1920) N^(3/2) identically (a consequence of that definition, not a lead); with
    CODATA's alpha_G and Planck's H0 the two agree to the 0.02 sigma of the 1920 fit (circular, 1920 came from H0)."""
    G, mp, c, hbar = _consts()
    H0 = measured.hubble()
    S = horizons.de_sitter_entropy(H0, G, hbar, c)
    assert 122 < math.log10(S) < 123 and 122 < math.log10(S / math.log(2)) < 123
    assert abs(horizons.gibbons_hawking_temperature(H0) * horizons.turn() / H0 - 1) < 1e-15
    aG = G * mp * mp / (hbar * c)
    N = cosmos.count(aG)
    assert 79 < math.log10(N) < 80
    S_count = horizons.sphere_entropy_of_count(aG)
    assert abs(horizons.de_sitter_entropy(cosmos.hubble(aG, G, mp, c), G, hbar, c) / S_count - 1) < 1e-12
    assert abs(S_count / N ** 1.5 / (2 * alphabet.turn() * math.sqrt(config.get("universe_combinations"))) - 1) < 1e-12     # 4 pi: two turns
    assert abs(S / S_count - 1) < 1e-3                       # the 1920 fit to Planck's H0, read back
    assert 42 < math.log10(S / N) < 43                       # nats per proton mass of the count: not one
    # the machine's alpha_G = 2^-127: S = 4 pi 1920^2 2^381 nats
    aG_m = projection.gravitational_coupling(Fraction(-1, 4))
    assert aG_m == Fraction(1, 2 ** 127)
    bits_m = horizons.sphere_entropy_of_count(aG_m) / math.log(2)
    assert abs(math.log2(bits_m) - (math.log2(2 * alphabet.turn() * 1920 ** 2 / math.log(2)) + 381)) < 1e-9
    assert 406 < math.log2(bits_m) < 408 and 264 < math.log2(cosmos.count(aG_m)) < 266


# ---------------------------------------------------------------- 5. Jacobson 1995

def test_jacobson_first_law_with_the_readers_temperature() -> None:
    """Target: delta Q = T dS on a horizon, with T the reader's (Unruh) temperature and S proportional to the area
    (T. Jacobson, Phys. Rev. Lett. 75, 1260 (1995)). The chain the package carries: with T from the reader's weight at
    the peel rate (not typed) and S = A/4 from the package's areal radius, dM = T dS holds for Schwarzschild's M."""
    for M in MASSES:
        kappa = float(horizons.peel_rate(M, Fraction(1, 10 ** 12)))
        T = horizons.reader_temperature(kappa)
        h = 1e-6
        half = alphabet.half_turn()
        S = lambda m: horizons.area_coefficient(Fraction(1)) * half * float(horizons.area_over_pi(Fraction(m)))
        dS = (S(float(M) + h) - S(float(M) - h)) / (2 * h)
        assert abs(T * dS - 1) < 1e-6, (M, T * dS)


def test_jacobson_einsteins_equations() -> None:
    """Target: imposing delta Q = T dS on every local horizon gives Einstein's equations G_ab + Lambda g_ab = 8 pi G T_ab
    (Jacobson 1995). Reached (run 2605): the package's local horizon (Unruh's temperature from the reader), its focusing
    (Raychaudhuri on the package's clock and ruler) and the flux across it force R_kk/T_kk = TURN/eta = 4 TURN = 8 pi for
    every null k; all null k give X_ab = f g_ab, Bianchi fixes f up to Lambda. Borrowed: Jacobson's principle and the
    metric form (config). Two bodies at rest and a uniform ball stay expected failures in test_jacobson."""
    from physics.spacetime import jacobson
    coeff, residual = jacobson.einstein_from_horizons(Fraction(1))
    assert abs(coeff - 4 * alphabet.turn()) < 1e-8 and residual == 0


# ---------------------------------------------------------------- 6. Page 1993

def test_page_demodulation_is_lossless_on_the_roots() -> None:
    """Target: information is not lost (D. N. Page, Phys. Rev. Lett. 71, 3743 (1993)). What the package can say of the
    modem: modulation splits a root into its pieces on the four carriers (steady, two, three, five) and demodulation
    adds them back: horizons.demodulate(root) == root for all 240 roots, exactly."""
    assert len(ROOTS) == 240
    for r in ROOTS:
        assert horizons.demodulate(r) == tuple(Fraction(x) for x in r)


def test_page_projection_keeps_the_shares_and_needs_the_count() -> None:
    """The projection (E, Q) -> u = (Q - E)/B keeps the shares and forgets the count B: (1, 3) and (2, 6) read the
    same u, N and phi. With B, the tick count the observer keeps (one tick per tick), it is one-to-one:
    horizons.counts_from_read_out(u, B) gives (E, Q) back for every split of B."""
    a, b = projection.from_counts(1, 3), projection.from_counts(2, 6)
    assert (a.u, a.N, a.phi) == (b.u, b.N, b.phi) and a.B != b.B
    for B in (1, 7, 30, 120):
        for Q in range(B + 1):
            h = projection.from_counts(B - Q, Q)
            assert horizons.counts_from_read_out(h.u, B) == (B - Q, Q)


def test_page_curve_from_the_spheres_bits() -> None:
    """Target: the Page curve (D. N. Page, Phys. Rev. Lett. 71, 1291 and 3743 (1993)): the radiation's entropy after k
    of n bits have left rises and falls, turning at half; Page's average for a part of dimension m of a pure state on
    m n' is sum_{j = n'+1}^{m n'} 1/j - (m - 1)/(2 n'). Reached (run 2606) over the dark sphere's own bits S_BH/ln 2 and the
    evaporation's times; Page's typical pure state is the assumption named there. (The crowd's ways ln C(n, k) rise
    and fall too, as n H(k/n), about twice Page's at half: a different count.)"""
    from physics.spacetime import evaporation
    n = 10
    def page(k: int) -> float:
        m, n2 = 2 ** min(k, n - k), 2 ** max(k, n - k)
        return sum(1 / j for j in range(n2 + 1, m * n2 + 1)) - (m - 1) / (2 * n2)
    S = evaporation.page_curve(n)
    assert all(abs(float(S[k]) - page(k)) < 1e-12 for k in range(n + 1))
    assert max(range(n + 1), key=lambda k: S[k]) == n // 2
    M0, steps = evaporation.bit_times(n)
    assert abs(evaporation.sphere_bits(M0) - n) < 1e-9 and steps[0][1] == 0 and steps[-1][1] == 0

# ---------------------------------------------------------------- the shared turn

def test_the_turn_is_one_shared_object_in_every_horizon_law() -> None:
    """The owner, 15 Dec: the 2 pi is one shared object, config Setting "turn" (the modem's unit). Under
    config.override(turn=...) every horizon temperature must move exactly as 1/TURN; a law that does not has a private
    2 pi, and the test names it."""
    M, a, H, E = Fraction(3), 0.5, 2.0, 0.25
    kappa = float(dictionary.surface_gravity(M))
    def from_share(s: float) -> float:                   # the temperature a share 1/(e^(E/T) + 1) carries
        return E / math.log(1 / s - 1)
    laws: dict[str, Callable[[], float]] = {
        "horizons.hawking_temperature": lambda: horizons.hawking_temperature(M),
        "horizons.unruh_temperature": lambda: horizons.unruh_temperature(a),
        "horizons.gibbons_hawking_temperature": lambda: horizons.gibbons_hawking_temperature(H),
        "horizons.thermal_share": lambda: from_share(horizons.thermal_share(E, kappa)),
        "horizons.reader_temperature": lambda: horizons.reader_temperature(kappa),
        "dictionary.horizon_mode_share": lambda: from_share(dictionary.horizon_mode_share(E, kappa)),
        "dictionary.temperature": lambda: float(dictionary.temperature(M)) / alphabet.half_turn(),     # the coefficient of 1/pi, pi the half turn
    }
    t0 = horizons.turn()
    base = {k: f() for k, f in laws.items()}
    other = t0 * 3 / 2
    with config.override(turn=other):
        assert horizons.turn() == other
        moved = {k: f() for k, f in laws.items()}
    private = [k for k in laws if abs(moved[k] * other / (base[k] * t0) - 1) > 1e-12]
    assert private == [], f"a private 2 pi in: {private}"


def main() -> int:
    failed = 0
    for k, t in list(globals().items()):
        if k.startswith("test_") and callable(t):
            try:
                out = t()
                print(("xfail " if isinstance(out, str) and out.startswith("expected") else "ok ") + k, flush=True)
            except Exception:
                failed += 1
                print("FAIL", k, flush=True)
                traceback.print_exc(limit=2)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
