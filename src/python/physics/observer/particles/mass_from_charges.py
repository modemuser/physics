"""Mass, energy and charge of a root in one formula (run 2900).

Over a day a root has two sides, E_e and E_o, its squared bits on even and odd ticks: E = E_e + E_o, p = E_e - E_o,
m^2 = E^2 - p^2 = 4 E_e E_o (ONE-281). Both are charges: E = 12 - 6 Y^2 + 18 T3^2 + 4 b_3 (ONE-252) and p = -12 Y T3
(ONE-248), so m^2 is a number of hypercharge, weak isospin and colour alone. In the machine's counts, not in MeV; it
is the same for the three generations. Put in: nothing.
"""
from __future__ import annotations

from fractions import Fraction

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
MEASURED = {"e": "S003", "u": "Q002", "d": "Q001"}


def roots() -> tuple:
    from physics.math import e8
    return tuple(e8.ROOTS)


def _sides(root) -> tuple[int, int]:
    from physics.modem.screen import reflect
    ev, od = reflect.sides(root)
    return int(ev), int(od)


def energy(root) -> int:
    return sum(_sides(root))


def momentum(root) -> int:
    ev, od = _sides(root)
    return ev - od


def mass_squared(root) -> int:
    ev, od = _sides(root)
    return 4 * ev * od


def charges(root) -> tuple[Fraction, Fraction, Fraction]:
    """(Y, T3, b_3): hypercharge, weak isospin, the brightness on the clock of three, which is colour"""
    from physics.modem import kind as P
    from physics.modem import modulation
    p = P.particle(root)
    return Fraction(p.Y), Fraction(p.T3), Fraction(modulation.brightness(root)[3])


def energy_from_charges(root) -> Fraction:
    Y, T3, b3 = charges(root)
    return 12 - 6 * Y ** 2 + 18 * T3 ** 2 + 4 * b3      # number: ONE-252, 9 b_2 with b_2 = 2 T3^2


def momentum_from_charges(root) -> Fraction:
    Y, T3, _ = charges(root)
    return -12 * Y * T3


def mass_squared_from_charges(root) -> Fraction:
    return energy_from_charges(root) ** 2 - momentum_from_charges(root) ** 2


def right_handed_masses() -> dict[str, int]:
    """m of the right-handed e, u, d (T3 = 0, so p = 0 and m = E), the same for every root of the name"""
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    out: dict[str, set] = {"e": set(), "u": set(), "d": set()}
    for r in roots():
        n = D.name(P.particle(r))
        if n in out:
            assert momentum(r) == 0
            out[n].add(energy(r))
    return {n: next(iter(v)) for n, v in out.items() if len(v) == 1}


def measured_masses() -> dict[str, float]:
    """MeV, PDG (the quarks at 2 GeV)"""
    from physics.data import pdg
    return {n: pdg.mass(i).value for n, i in MEASURED.items()}


def order(masses: dict) -> tuple[str, ...]:
    return tuple(sorted(masses, key=lambda n: masses[n]))


def _ratios(m: dict) -> tuple[float, float]:
    return float(m["u"] / m["e"]), float(m["d"] / m["u"])


def ratios_hit() -> bool:
    """m_u/m_e and m_d/m_u within two sigma of PDG"""
    from physics.data import pdg
    rel = {n: max(x.error_positive or 0, x.error_negative or 0) / x.value for n, i in MEASURED.items() for x in (pdg.mass(i),)}
    ours, meas = _ratios(right_handed_masses()), _ratios(measured_masses())
    return all(abs(a / b - 1) <= 2 * (rel[x] + rel[y]) for a, b, (x, y) in zip(ours, meas, (("u", "e"), ("d", "u"))))


def report() -> str:
    a, b = _ratios(right_handed_masses()), _ratios(measured_masses())
    return (f"right-handed e, u, d at 6, 12, 14 in the machine's counts: m_u/m_e = {a[0]:.2f} against {b[0]:.2f}, "
            f"m_d/m_u = {a[1]:.2f} against {b[1]:.2f} (PDG)")


def order_holds() -> tuple[bool, ...]:
    """generation by generation: is the measured order of the charged lepton, the up and the down type e < u < d's?"""
    from physics.data import pdg
    from physics.observer.particles import charge_on_the_wheel as W
    ours = order(right_handed_masses())
    return tuple(order(dict(zip(("e", "u", "d"), (pdg.mass(i).value for i in ids)))) == ours for ids in W.GENERATIONS)


def report_order() -> str:
    return f"the machine's order {' < '.join(order(right_handed_masses()))}, generation by generation: {order_holds()}"
