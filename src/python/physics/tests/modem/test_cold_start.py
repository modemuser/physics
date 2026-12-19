"""The cold start as a temperature (run 2791; chapter for physics.modem.cold_start).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The owner, 17 Dec: "When creation happened in temperature terms, we kind of know. It was at 0 degrees. We have a cold
start. If you have nothing, you can't have temperature. And we can calculate temperature."

The package's temperature is defined once, modem.translation.inverse_temperature: 1/T = ln(alpha/omega), the crowd
temperature of a place's ticks (alpha the share of empty ticks, omega of ticks with a bit). Run 2790's density lambda
(chronons per place per tick) becomes a temperature through the shares a place's ticks have at that density.

The targets:
  S1  the cold start: with no chronons every tick is empty, alpha = 1, omega = 0, and T = 0 exactly (the owner's
      statement).
  S2  the temperature rises as chronons fill the places: the hotness -1/T rises monotonically from -infinity with
      lambda; T is positive below the equator (alpha = omega), infinite there, and an inverted population beyond.
  S3  eta = n_B/n_gamma (Fields et al. 2020, Table IV, CMB alone) with the starting density fixed by the cold start.

Run: python -m physics.tests.modem.test_cold_start
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.data import fields2020_bbn
from physics.tests.targets import expected_failure, run_module


def _S():
    from physics.modem import cold_start  # type: ignore[attr-defined]
    return cold_start


def _eta() -> float:
    v, _, _ = fields2020_bbn.bbn("eta_10")
    return v * 1e-10                                   # the row's unit, 1e-10


def _eta_error() -> float:
    _, ep, em = fields2020_bbn.bbn("eta_10")
    return max(ep, em) * 1e-10                         # published 68% error from Fields et al. (2020), Table IV


# ================================================================================================ S1 the cold start


def test_target_the_start_is_cold() -> None:
    """Target (the owner, 17 Dec: "It was at 0 degrees. We have a cold start. If you have nothing, you can't have
    temperature"): at the start no chronon is at any place, every tick is empty, alpha = 1 and omega = 0 exactly, and
    the package's temperature, 1/T = ln(alpha/omega), is T = 0 (1/T = +infinity)."""
    S = _S()
    assert S.start_shares() == (Fraction(1), Fraction(0))
    assert S.shares(0.0) == (1.0, 0.0)
    assert S.inverse_temperature(0.0) == math.inf
    assert S.temperature(0.0) == 0.0


def test_the_temperature_is_the_packages_one() -> None:
    """The temperature read here is the package's one definition, modem.translation.inverse_temperature, at every
    density with a bit (no second definition)."""
    S = _S()
    from physics.modem import translation
    for lam in (1e-3, 0.5, 2.0, 7.0):                                # number: densities across the range
        a, w = S.shares(lam)
        assert S.inverse_temperature(lam) == translation.inverse_temperature(Fraction(a), Fraction(w))


# ================================================================================================ S2 the rise


def test_target_the_temperature_rises_as_chronons_fill_the_places() -> None:
    """Target (the owner: "if you have nothing, you can't have temperature"; the standard order of hotness, -1/T, under
    which an inverted population is hotter than any positive temperature): as lambda grows from nought the hotness
    -1/T rises strictly; T itself is positive and rising up to the equator alpha = omega, where it passes through
    infinity, and negative beyond."""
    S = _S()
    lams = [10 ** (k / 8) for k in range(-48, 17)]                  # number: 1e-6 to 1e2 in eighths of a decade
    hot = [-S.inverse_temperature(x) for x in lams]
    assert all(b > a for a, b in zip(hot, hot[1:]))
    star = S.equator_density()
    a, w = S.shares(star)
    assert abs(a - w) < 1e-12
    below = [x for x in lams if x < star]
    assert all(0 < S.temperature(x) < S.temperature(y) for x, y in zip(below, below[1:]))
    assert all(S.temperature(x) < 0 for x in lams if x > star)


def test_the_soups_bit_share_is_nineteen_fortieths() -> None:
    """The soup's share of ticks with a bit, the mean of Q/30 over the 240 roots (the same in every frame), is 19/40
    exactly (CRY-1572: with all 240 present the shares are 21/40 and 19/40)."""
    assert _S().soup_bit_share() == Fraction(19, 40)


def test_the_map_from_density_to_shares_is_an_ansatz() -> None:
    """Stated: the package does not force the map from lambda to the shares; it is the config Setting density_to_shares
    of kind ansatz, and both candidates (a bit at a place; the ratio omega/alpha = lambda) give the cold start and the
    rise."""
    S = _S()
    from physics import config
    s = config.setting("density_to_shares")
    assert s.kind == "ansatz" and s.value in S.READINGS
    for reading in S.READINGS:
        assert S.shares(0.0, reading) == (1.0, 0.0)
        assert -S.inverse_temperature(0.5, reading) < -S.inverse_temperature(2.0, reading)


# ================================================================================================ S3 eta


def test_the_cold_start_is_a_fixed_point_of_the_meetings() -> None:
    """Run 2790's law (ansatz meeting_adds_place) lowers lambda only, lambda' = -(p_2/2) lambda^3 e^-lambda: at the cold
    start lambda' vanishes as lambda^3, so a history that starts cold stays cold, and the bodies it makes are nought."""
    S = _S()
    assert S.start_rate_order() == 3
    assert S.bodies_from_the_cold_start() == 0.0


@expected_failure(lambda: "the cold start fixes lambda_0 = 0, a fixed point of run 2790's meetings: it makes no bodies, "
                  "eta = {e} against {eta:.4g}; a filling that raises lambda from nought is not in the package, so the "
                  "density at which creation begins is still free (eta = {need:.3g} needs lambda_0 = {lam:.3g})".format(
                      e=_S().bodies_from_the_cold_start(), eta=_eta(), need=_eta(),
                      lam=_S().start_density_for_eta(_eta())))
def test_target_the_baryon_to_photon_ratio_from_the_cold_start() -> None:
    """Target (Fields, Olive, Yeh and Young 2020, Table IV, CMB alone from Planck 2018, read from physics.data): the
    bodies per light left when creation has frozen, with the starting density fixed by the cold start rather than
    chosen, within published error."""
    got = _S().bodies_from_the_cold_start()
    assert abs(got - _eta()) <= _eta_error()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
