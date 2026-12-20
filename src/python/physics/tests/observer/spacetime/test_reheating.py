"""Reheating: the creation window as a temperature against the measured epochs (run 2791; chapter for
physics.observer.spacetime.reheating).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The start is cold (physics.modem.cold_start, T = 0 at lambda = 0); run 2790's creation window (1.394 < lambda < 5.526,
peak 3.0) is then the reheating. Two routes to a temperature in kelvin:
  the crowd's   T = T_P / ln(alpha/omega) at the density lambda (the package's one temperature, in its own unit: energy
                one per nat with every axis one, the Planck temperature T_P = E_P/k_B);
  the ruler's   T = T_0 (1 + z), the lights' density falling as (1 + z)^3 (CRY-1570; a black body's count of lights
                goes as T^3, the borrowed law law_light_count_cubed).

The targets:
  R1  the end of reheating lies above nucleosynthesis's floor: T_RH > 4.1 MeV (de Salas et al. 2015, from BBN alone,
      95 per cent; Kawasaki, Kohri and Sugiyama 1999 first), read from physics.data;
  R2  the pairs freeze out after creation: the window's end hotter than the e+e- freeze-out T_f = m_e/x_f (run 2789,
      Kolb and Turner 1990, ch. 5);
  R3  R1 by the ruler, with today's density the one the meetings leave after the measured age (Planck 2018);
  R4  the vacuum today (no spontaneous creation in empty space): with today's density from T_0 = 2.7255 K (Fixsen 2009,
      as Planck uses it) the four-fold rate gives far less than one body per Hubble volume per Hubble time;
  R5  R4 at the density the meetings leave after the measured age;
  R6  T = T_0 (1 + z): the crowd's temperature follows the ruler's as the density falls (CRY-1570's route), a guard
      between the two routes to temperature;
  R7  the routes to today's density agree: from T_0 through the shares, from the measured age through the meetings, and
      from the measured light count (Planck's black body at T_0) per place.

Run: python -m physics.tests.observer.spacetime.test_reheating
"""
from __future__ import annotations

import math
import sys

from physics.data import codata, planck, published
from physics.observer import si
from physics.tests.targets import expected_failure, run_module


def _R():
    from physics.observer.spacetime import reheating  # type: ignore[attr-defined]
    return reheating


def _k_b() -> float:
    return codata.value("Boltzmann constant")[0]


def _unit_kelvin() -> float:
    """The package's unit of temperature in kelvin: one Planck energy (every axis one, observer.si) per nat, E_P/k_B."""
    return si.in_si("M") * si.in_si("L") ** 2 / si.in_si("T") ** 2 / _k_b()


def _mev_kelvin(x: float) -> float:
    return si.to_si(x, "MeV") / _k_b()


def _floor_kelvin() -> float:
    return _mev_kelvin(published.limit("desalas_t_rh_bbn"))


def _t0() -> float:
    return planck.cmb("T0")[0]


def _age_ticks() -> float:
    return planck.table2("age_Gyr")[0] * 1e9 * si.JULIAN_YEAR_S / si.tick_seconds()


def _hubble() -> dict[str, float]:
    """Places in a Hubble volume (c/H0)^3, a place one link cubed (a link the unit length, observer.si), and ticks in a
    Hubble time 1/H0."""
    c = codata.value("speed of light in vacuum")[0]
    h0 = planck.hubble()
    return {"places": (c / h0 / si.in_si("L")) ** 3, "ticks": 1 / (h0 * si.tick_seconds())}


def _pairs_kelvin() -> float:
    from physics.observer.spacetime import pair_freeze_out
    m = codata.value("electron mass energy equivalent in MeV")[0]
    alpha = codata.value("fine-structure constant")[0]
    m_p = codata.value("proton mass energy equivalent in MeV")[0] * 1e-3
    return _mev_kelvin(pair_freeze_out.pair_freeze_out(m, alpha, m_p)["T_f_kev"] * 1e-3)


# ================================================================================================ R1, R2 the window


def test_target_reheating_ends_above_the_bbn_floor() -> None:
    """Target (de Salas et al. 2015, PRD 92, 123534: T_RH > 4.1 MeV from BBN alone at 95 per cent, read from
    physics.data; Kawasaki, Kohri and Sugiyama 1999): the end of the creation window (its low-density edge, the
    density falling in time), read as the package's temperature in its own unit, lies above the floor (in hotness,
    -1/T, so that an inverted population counts as hotter than any positive temperature)."""
    R = _R()
    end = R.end_of_creation_kelvin(_unit_kelvin())
    assert -1 / end > -1 / _floor_kelvin()


def test_target_the_pairs_freeze_out_after_creation() -> None:
    """Target (Kolb and Turner 1990, ch. 5; run 2789's e+e- freeze-out, T_f = m_e/x_f): the pairs freeze out after
    creation has ended: the window's end is hotter than T_f."""
    R = _R()
    assert -1 / R.end_of_creation_kelvin(_unit_kelvin()) > -1 / _pairs_kelvin()


def test_the_window_straddles_the_equator() -> None:
    """Stated: in the crowd's temperature the window's late edge sits just below the equator alpha = omega (positive T),
    its peak and early edge beyond it, at negative T: creation happens where the place's ticks are more full than
    empty, hotter than any positive temperature."""
    R = _R()
    w = R.window_inverse_temperatures()
    assert w["end"] > 0 > w["peak"] > w["start"]


@expected_failure(lambda: "by the ruler (T proportional to the lights' density to the third, T = T_0 (1 + z)) with "
                  "today's density the meetings leave after the measured age, lambda_today = {lam:.3g}, the window runs "
                  "from {s:.3g} to {e:.3g} MeV, peak {p:.3g} MeV: the end lies below the floor {f} MeV".format(
                      lam=_R().density_after_age(_age_ticks()),
                      s=_R().window_by_the_ruler_mev(_t0(), _age_ticks(), _mev_kelvin(1.0))["start"],
                      e=_R().window_by_the_ruler_mev(_t0(), _age_ticks(), _mev_kelvin(1.0))["end"],
                      p=_R().window_by_the_ruler_mev(_t0(), _age_ticks(), _mev_kelvin(1.0))["peak"],
                      f=published.limit("desalas_t_rh_bbn")))
def test_target_reheating_by_the_ruler_ends_above_the_bbn_floor() -> None:
    """Target (de Salas et al. 2015: T_RH > 4.1 MeV, from physics.data): the window's end read by the ruler, T_0 (1 + z)
    with 1 + z the cube root of the density over today's, today's density the one the meetings (run 2790's law) leave
    after the measured age (Planck 2018, 13.787 Gyr, in ticks of the Planck time), lies above the floor."""
    R = _R()
    w = R.window_by_the_ruler_mev(_t0(), _age_ticks(), _mev_kelvin(1.0))
    assert w["end"] > published.limit("desalas_t_rh_bbn")


# ================================================================================================ R4, R5 the vacuum today


def test_target_the_vacuum_today_makes_no_bodies() -> None:
    """Target (measured: no spontaneous creation of matter in empty space; Schwinger 1951's threshold far above any
    field of the empty sky): with today's density read from T_0 = 2.7255 K through the shares, the four-fold rate
    (p_4/24) lambda^3 per chronon per tick gives far less than one body per Hubble volume per Hubble time."""
    R = _R()
    ln_lam = R.log_density_from_temperature(_t0(), _unit_kelvin())
    h = _hubble()
    assert R.bodies_per_hubble_volume(ln_lam, h["places"], h["ticks"]) < 1e-3       # number: a thousandth of one body


@expected_failure(lambda: "at the density the meetings leave after the measured age, lambda = {lam:.3g} a place a "
                  "tick, the vacuum makes 10^{n:.1f} bodies per Hubble volume per Hubble time".format(
                      lam=_R().density_after_age(_age_ticks()),
                      n=_R().log10_bodies_per_hubble_volume(math.log(_R().density_after_age(_age_ticks())),
                                                            _hubble()["places"], _hubble()["ticks"])))
def test_target_the_vacuum_today_makes_no_bodies_at_the_density_the_meetings_leave() -> None:
    """Target (no spontaneous creation in empty space): at today's density from run 2790's law after the measured age
    (lambda^-2 = lambda_0^-2 + p_2 t_0), far less than one body per Hubble volume per Hubble time."""
    R = _R()
    h = _hubble()
    ln_lam = math.log(R.density_after_age(_age_ticks()))
    assert R.bodies_per_hubble_volume(ln_lam, h["places"], h["ticks"]) < 1e-3       # number: a thousandth of one body


# ================================================================================================ R6, R7 the two routes


@expected_failure(lambda: "the crowd's temperature is logarithmic in the density, the ruler's a cube root: from today's "
                  "T_0 (1/T = {L:.3g} in the unit) the density raised by (1 + z)^3 = {opz:.4g}^3 raises the crowd's T by a "
                  "factor 1 + {d:.3g}, not {opz:.4g}".format(
                      L=1 / (_t0() / _unit_kelvin()),
                      opz=1 + planck.table2("z_star")[0],
                      d=_R().crowd_rise_excess(_t0(), _unit_kelvin(), planck.table2("z_star")[0])))
def test_target_the_crowd_temperature_is_t0_one_plus_z() -> None:
    """Target (CRY-1570; Fixsen 2009 and the CMB's T(z) = T_0 (1 + z), Planck 2018): as the density of lights rises by
    (1 + z)^3 into the past, the package's temperature from the shares rises by 1 + z, at last scattering z_*
    (Planck 2018) and at nucleosynthesis (tolerance: 0.01, 1% scaling-law target band against ~0.02% errors on T_0 and z_*)."""
    R = _R()
    z_star = planck.table2("z_star")[0]
    for z in (z_star, 1e9):                                          # number: last scattering and nucleosynthesis
        # tolerance: 0.01 (1%), target scaling-law band across z_* and BBN
        assert abs(R.crowd_rise(_t0(), _unit_kelvin(), z) / (1 + z) - 1) < 0.01


@expected_failure(lambda: "today's density in chronons a place a tick: from T_0 through the shares ln lambda = {a:.3g}; "
                  "after the measured age through the meetings {b:.3g}; from the measured light count per place "
                  "{c:.3g}".format(a=_R().log_density_from_temperature(_t0(), _unit_kelvin()),
                                   b=_R().density_after_age(_age_ticks()),
                                   c=_R().lights_per_place(_t0(), _unit_kelvin())))
def test_target_the_routes_to_todays_density_agree() -> None:
    """Target (the package must be one: Planck 2018's T_0 and age, and a black body's count of lights at T_0): today's
    density from T_0 through the shares, from the age through the meetings, and from the measured light count per
    place agree within a factor two."""
    R = _R()
    a = R.log_density_from_temperature(_t0(), _unit_kelvin())
    b = math.log(R.density_after_age(_age_ticks()))
    c = math.log(R.lights_per_place(_t0(), _unit_kelvin()))
    assert abs(a - b) < math.log(2) and abs(b - c) < math.log(2)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
