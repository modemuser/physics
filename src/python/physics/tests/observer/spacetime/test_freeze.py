"""A wave sent at the clock's stop, stepped tick by tick on the package's clock (run 2706: at the stop there
are no ticks left, so nothing moves there; a wave can neither pass through nor bounce back).

Targets:
    the wave slows as N -> 0 and freezes: it never crosses the stop        test_wave_never_crosses_the_stop
    it never returns: no share of its flow comes back out                  test_wave_never_returns
    its front's arrival time grows without bound as it nears the stop      test_front_freezes
    no echoes, then (Westerweck et al. 2018; LVK 2021)                     test_no_echoes_from_a_frozen_wave
Question: an infaller's own ticks to the stop                              test_own_ticks_converge
Nothing passes the stop (run 2710): no function of the package evaluates a clock, count, mode or wave beyond it; where
the clock N enters, N >= 0; inside the stop every radial function of the spacetime modules refuses, at the stop it
refuses or freezes (N = 0, light's time infinite), and no function takes a way round the stop
                                                                           test_nothing_is_evaluated_beyond_the_stop
                                                                           test_the_clock_is_never_negative
                                                                           test_no_way_round_the_stop
"""
from __future__ import annotations

import importlib
import inspect
import pkgutil
import sys
from fractions import Fraction

import physics.observer.spacetime as _spacetime
from physics.observer.spacetime import evaporation, freeze, gravity
from physics.tests.targets import run_module


def test_wave_never_crosses_the_stop() -> None:
    """After many ticks no share of the wave stands at or beyond the stop."""
    r = freeze.send(ticks=4000)
    assert r["crossed"] == 0 and r["held"] > 1 - 1e-12


def test_wave_never_returns() -> None:
    """No share of the flow comes back past the place it was sent from."""
    r = freeze.send(ticks=4000)
    assert r["returned"] == 0


def test_front_freezes() -> None:
    """The ticks for the front to reach the k-th last place grow without bound (each tenfold nearer takes about the
    same added time, ln: the peel rate kappa), so it never arrives."""
    t = [freeze.ticks_to_reach(Fraction(1, 10 ** k)) for k in (2, 3, 4)]
    assert t[0] < t[1] < t[2] and abs((t[2] - t[1]) / (t[1] - t[0]) - 1) < 0.1


def test_no_echoes_from_a_frozen_wave() -> None:
    """A wave that freezes sends nothing back: the share returned from the stop is zero."""
    assert freeze.send(ticks=4000)["returned"] == 0


def test_own_ticks_converge() -> None:
    """The question: a share's own ticks (sum of N over the outside's ticks while it waits) to come within eps of the
    stop converge as eps -> 0 (to the proper distance, finite), while the outside's ticks diverge."""
    own = [freeze.own_ticks_to_reach(Fraction(1, 10 ** k)) for k in (3, 5, 8)]
    assert abs(own[2] - own[1]) < abs(own[1] - own[0]) and abs(own[2] - own[1]) < 1e-2
    dt = inspect.signature(freeze.hop_shares).parameters["dt"].default
    proper = evaporation.proper_distance(Fraction(1), Fraction(3, 2))
    assert abs(own[-1] * dt / proper - 1) < 0.02


# ---------------------------------------------------------------- nothing passes the stop (run 2710)

_RADII = ("rho", "R", "r", "rho1", "rho2", "R1")        # the radial arguments a function of the dark sphere takes
_M = Fraction(1)
_INSIDE = {"rho": Fraction(2, 5), "R": Fraction(1), "r": 1.0, "rho1": Fraction(2, 5), "rho2": Fraction(1), "R1": 1.0}
_AT = {"rho": Fraction(1, 2), "R": Fraction(2)}
_OTHER = {"M": 1.0, "a": 0.5, "Q": 0.3, "th": 1.0, "d": 2, "R0": 6.0}   # Kerr's r_+ at a = 0.5: 1.87; with Q: 1.81


def _radial_functions():
    """Every public function of the spacetime modules that takes M and a radius."""
    for info in pkgutil.iter_modules(_spacetime.__path__):
        mod = importlib.import_module(f"physics.observer.spacetime.{info.name}")
        for name, fn in inspect.getmembers(mod, inspect.isfunction):
            if name.startswith("_") or fn.__module__ != mod.__name__:
                continue
            params = inspect.signature(fn).parameters
            if "M" in params and any(p in params for p in _RADII):
                yield f"{info.name}.{name}", fn, params


def _call(fn, params, radii):
    args = {}
    for p, spec in params.items():
        if p in radii:
            args[p] = radii[p]
        elif p in _OTHER:
            args[p] = _OTHER[p]
        elif spec.default is inspect.Parameter.empty:
            raise KeyError(p)
    return fn(**args)


def test_nothing_is_evaluated_beyond_the_stop() -> None:
    """Inside the clock's stop (rho < M/2, R < 2M, r < r_+) every radial function of the spacetime modules refuses
    (ValueError): no clock, count, mode or wave is continued there. At the stop it refuses or freezes: a real value
    (the clock 0, light's time infinite, an own-tick limit), never a complex one."""
    continued, unknown = [], []
    for name, fn, params in _radial_functions():
        try:
            out = _call(fn, params, _INSIDE)
        except KeyError as e:
            unknown.append(f"{name}: {e}")
            continue
        except ValueError:
            pass
        else:
            continued.append(f"{name} -> {out!r}"[:120])
        if any(p in params for p in _AT):
            try:
                at = _call(fn, params, _AT)
            except (ValueError, ZeroDivisionError):
                continue
            assert not isinstance(at, complex) and not getattr(at, "imag", 0), (name, at)
    assert not unknown, unknown
    assert not continued, "continued beyond the stop: " + "; ".join(continued)


def test_the_clock_is_never_negative() -> None:
    """Wherever the clock N = alpha/omega enters, N >= 0: zero at the stop, positive outside, and both shares in
    [0, 1]."""
    stop = _M / 2
    for k in range(0, 40):
        rho = stop + Fraction(k, 7) ** 3
        N = gravity.clock(_M, rho)
        alpha, omega = gravity.shares(_M, rho)
        assert N >= 0 and 0 <= alpha <= 1 and 0 <= omega <= 1, (rho, N, alpha, omega)
    assert gravity.clock(_M, stop) == 0


def test_no_way_round_the_stop() -> None:
    """No function of the spacetime modules takes a way round the stop (a branch of a logarithm continued through it):
    a mode is read outside only."""
    ways = [f"{info.name}.{n}" for info in pkgutil.iter_modules(_spacetime.__path__)
            for n, fn in inspect.getmembers(importlib.import_module(f"physics.observer.spacetime.{info.name}"), inspect.isfunction)
            if not n.startswith("_") and "way" in inspect.signature(fn).parameters]
    assert not ways, ways


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
