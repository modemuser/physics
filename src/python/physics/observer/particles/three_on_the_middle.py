"""Three times stronger on the middle generation (run 2905).

Georgi and Jarlskog's factors, 1, 3, 1/3 on tau, mu, e over b, s, d, as a direction of E8 between the two halves of a
mass: Phi = b Q + t T3 + c J, Q and T3 the charge and the weak isospin of the left-handed state, J the circle the
generation cycle leaves beside E7 (ONE-632), 0 and +-1 on the modes. The heaviest pair's factor 1 asks for opposite
values, t = -4b/3: Phi = -a + c J on the charged leptons, +a + c J on the down quarks, and the middle factor is
|a + c|/|a - c|. a = c leaves a lepton and a quark massless; the smallest whole numbers that do not are (2, 1) and
(1, 2), and both give 3. Put in: nothing in the package; that a direction stands there, and that its values are the
smallest whole ones with no massless fermion, is a choice made after the factor 3 was known, and is stated.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8
RIGHT = {"L": "e", "Q_down": "d"}
CHOICES = ((2, 1), (1, 2))                       # (a, c)


@mass_cache()
def _tables() -> Mapping[str, np.ndarray]:
    """name -> |[h, left g] on right g'| for every colourless neutral doublet root h, one colour, generations in order"""
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import mode_apart as M
    ads = M._ads()
    hs = [i for i, r in enumerate(e8.ROOTS)
          if P.particle(r).charge == 0 and P.particle(r).T3 != 0 and not any(P.particle(r).colour)]
    out = {}
    for left, right in RIGHT.items():
        ls = [LW._idx(r) for r in next(iter(M._by_colour(left).values()))]
        out[left] = sum(np.abs(ads[np.ix_(hs, [LW._idx(r) for r in rs], ls)]) for rs in M._by_colour(right).values())
    return out


def neutral_joins() -> int:
    """how many of the twenty neutral doublet roots join a generation's left to a generation's right"""
    return int(np.sum(_tables()["L"].max(axis=(1, 2)) > TOL))


def tables_agree() -> bool:
    t = _tables()
    return bool(np.allclose(t["L"], t["Q_down"], atol=TOL))


@mass_cache()
def _parts() -> tuple[np.ndarray, np.ndarray]:
    """(3 Q - 4 T3, J), Hermitian on the 248"""
    from physics.math import alphabet, counts, e8
    from physics.modem import kind as P
    from physics.observer.particles import charge_on_the_wheel as W
    d = np.zeros(counts.DIMENSION, dtype=complex)
    d[:len(e8.ROOTS)] = [float(3 * P.particle(r).charge - 4 * P.particle(r).T3) for r in e8.ROOTS]
    return np.diag(d), -alphabet.i() * W._circle()


def direction(a: int, c: int) -> np.ndarray:
    A, J = _parts()
    return a * A + c * J


def commutes_with(names: tuple[str, ...], a: int = 2, c: int = 1) -> bool:
    from physics.observer.particles import charge_on_the_wheel as W
    from physics.observer.particles import massless as ML
    from physics.observer.particles import mode_apart as M
    ads = M._ads()
    from physics.observer.particles import lifted_wheel as LW
    obj = {"cycle": lambda: [W._object("cycle")], "charge": lambda: [W._charge()],
           "colour": lambda: [ads[LW._idx(r)] for r in ML._named("gluon")]}
    F = direction(a, c)
    return all(np.allclose(F @ X, X @ F, atol=TOL) for n in names for X in obj[n]())


def values(name: str, a: int = 2, c: int = 1) -> list[int]:
    """Phi on (kept, omega, conj omega)"""
    from physics.observer.particles import charge_on_the_wheel as W
    v = W._values(direction(a, c), name)
    assert v is not None and all(abs(x.imag) < TOL and abs(x.real - round(x.real)) < 1e-6 for x in v)
    return [int(round(x.real)) for x in v]


def _on_tau_mu_e(name: str, a: int, c: int) -> tuple[int, int, int]:
    """the values in the order of the leptons' masses; J's sense taken so that the electron reads +1 (ONE-635)"""
    from physics.observer.particles import charge_on_the_wheel as W
    jt, je, jm = W._tau_e_mu()
    kept = values(name, a, c)[0]
    return kept + c * jt, kept + c * jm, kept + c * je


def factors(a: int = 2, c: int = 1) -> tuple[Fraction, Fraction, Fraction]:
    """|lepton over down| on tau/b, mu/s, e/d"""
    return tuple(Fraction(abs(x), abs(y)) for x, y in zip(_on_tau_mu_e("L", a, c), _on_tau_mu_e("Q_down", a, c)))


def solutions() -> set[tuple[Fraction, Fraction]]:
    """every (b, t), b > 0, with b Q + t T3 + J giving 1 on the kept mode and 3 on another. On the left-handed charged
    lepton Q = -1, on the down -1/3, T3 = -1/2 on both. Equal values on the kept mode need b = 0 and give 1 everywhere;
    opposite ones give t = -4 b/3 and values -+a, a = b/3, then a + 1 = +-3 (a - 1)."""
    out = set()
    for s in (1, -1):
        a = Fraction(3 * s + 1, 3 * s - 1)                          # a + 1 = 3 s (a - 1)
        if a > 0:
            out.add((3 * a, -4 * a))
    return out


def smallest_without_a_massless() -> set[tuple[int, int]]:
    """the whole (a, c), both above nought, of the least a + c for which no value on a lepton or a down is nought"""
    n = 2
    while True:
        ok = {(a, n - a) for a in range(1, n) if 0 not in (a - (n - a), a, n)}
        if ok:
            return ok
        n += 1


def lengths() -> dict[tuple[int, int], Fraction]:
    """E8's form on Phi: the trace of its square over 60"""
    from physics.math import counts
    return {k: Fraction(float(np.trace(direction(*k) @ direction(*k)).real) / (2 * counts.DAY)).limit_denominator(counts.ROOT_COUNT)
            for k in CHOICES}


def _leptons() -> tuple[float, float, float]:
    """the wheel's tau, mu, e"""
    from physics.observer.particles import extended_koide as EK
    e, mu, tau = EK.masses(*EK.machine("leptons"))
    return tau, mu, e


def _ratios(m) -> tuple[float, float]:
    a, b, c = sorted(m)
    return b / a, c / b


def down_ratios() -> tuple[float, float]:
    return _ratios([float(m / f) for m, f in zip(_leptons(), factors())])


def hits() -> bool:
    from physics.observer.particles import phase_power as PP
    return all(lo <= x <= hi for x, (lo, hi) in zip(down_ratios(), PP.window("down")))


def report() -> str:
    x, y = down_ratios()
    return f"m_s/m_d = {x:.2f} (19.1-20.4), m_b/m_s = {y:.2f} (44.4-49.7)"


def with_the_direction(name: str, a: int, c: int) -> tuple[float, float]:
    """the wheel's three masses each times |Phi| on the name: what Phi does where it stands"""
    return _ratios([m * abs(x) for m, x in zip(_leptons(), _on_tau_mu_e(name, a, c))])


def lepton_change() -> float:
    old = _ratios(_leptons())
    return min(max(abs(x / y - 1) for x, y in zip(with_the_direction("L", *k), old)) for k in CHOICES)


def report_leptons() -> str:
    show = lambda r: f"{r[0]:.1f}, {r[1]:.2f}"
    return "; ".join(f"(a, c) = {k}: leptons {show(with_the_direction('L', *k))}, down {show(with_the_direction('Q_down', *k))}"
                     for k in CHOICES) + "; measured leptons 206.8, 16.82"
