"""One formula for mass, energy, charge and the generations (run 2901).

For every vector v of E8's lattice, a root or a body fused from several,

    E = 6 |v|^2 - 6 Y^2 + 18 T3^2 + 4 b_3,    p = -12 Y T3,    m^2 = E^2 - p^2,

|v|^2 the number of roots' worth of length, b_3 colour (ONE-636 is the case |v|^2 = 2). A charged fermion's body is
its left and right halves fused where E8 joins them (ONE-624). The phase of its generation wheel is the body's own
mass over its energy, and the three masses are the wheel's (ONE-629):

    delta = m^2 / (4 E^2) = 1 / (4 cosh^2 phi),    sqrt(m_k) = A f_k (1 + sqrt2 cos(delta + 2 pi k / 3)),

with u = p/E = tanh phi the modem's Mercator. So the ratios of three generations are read from Y, T3, colour and the
fusion; delta is read in radians (ONE-615). f (1 for the leptons) and A are not given by the first line. Put in:
nothing.
"""
from __future__ import annotations

import functools
import math
from fractions import Fraction

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
SECTORS = ("leptons", "down", "up")


@functools.lru_cache(maxsize=None)
def _simple_charges() -> tuple[tuple[Fraction, Fraction], ...]:
    """(Y, T3) of the simple roots; both are linear, so this fixes them on the lattice"""
    from physics.modem import kind as P
    return tuple((Fraction(P.particle(v).Y), Fraction(P.particle(v).T3)) for v in probes()[:8])      # number: the rank


def probes() -> list[tuple[int, ...]]:
    """the simple roots and their sums of two: enough to fix a quadratic form in eight dimensions"""
    from physics.math import counts
    n = counts.RANK
    unit = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    return unit + [tuple(a + b for a, b in zip(unit[i], unit[j])) for i in range(n) for j in range(i + 1, n)]


def charges(v) -> tuple[Fraction, Fraction, Fraction, int]:
    """(Y, T3, b_3, |v|^2) of any vector of the lattice"""
    from physics.math import e8
    from physics.modem.modulation import lepton_power as LP
    c = _simple_charges()
    Y, T3 = (sum((x * q[i] for x, q in zip(v, c)), Fraction(0)) for i in (0, 1))
    return Y, T3, LP.colour_brightness(tuple(v)), e8.inner(e8.Root(tuple(v)), e8.Root(tuple(v)))


def _sides(v) -> tuple[int, int]:
    from physics.modem.screen import reflect
    ev, od = reflect.sides(tuple(v))
    return int(ev), int(od)


def energy(v) -> int:
    return sum(_sides(v))


def momentum(v) -> int:
    ev, od = _sides(v)
    return ev - od


def energy_from_charges(v) -> Fraction:
    Y, T3, b3, n = charges(v)
    return 6 * n - 6 * Y ** 2 + 18 * T3 ** 2 + 4 * b3                                  # number: ONE-252, 9 b_2


def momentum_from_charges(v) -> Fraction:
    Y, T3, _, _ = charges(v)
    return -12 * Y * T3


def generation_values(name: str) -> set[tuple[int, int]]:
    """(E, m^2) of a name's roots, all generations and colours"""
    from physics.observer.particles import lifted_wheel as LW
    return {(energy(r), energy(r) ** 2 - momentum(r) ** 2) for g in LW.generation_roots(name) for r in g}


@functools.lru_cache(maxsize=None)
def bodies(sector: str) -> frozenset:
    """(Y, T3, b_3, |v|^2, E, p) from the charges, of every left and right of a generation that E8 joins, fused"""
    from physics.math import e8
    from physics.observer.particles import lifted_wheel as LW
    roots = {tuple(int(x) for x in r) for r in e8.ROOTS}
    left, right = (LW.generation_roots(n) for n in LW.SECTORS[sector])
    out = set()
    for ls, rs in zip(left, right):
        for a in ls:
            for b in rs:
                s, d = (tuple(x + k * y for x, y in zip(a, b)) for k in (1, -1))
                if s in roots or d in roots:
                    out.add((*charges(s), energy_from_charges(s), momentum_from_charges(s)))
    return frozenset(out)


def energy_momentum(sector: str) -> tuple[Fraction, Fraction]:
    """(E, |p|) of the sector's body, one value"""
    ((E, p),) = {(b[4], abs(b[5])) for b in bodies(sector)}
    return E, p


def phase(sector: str) -> Fraction:
    E, p = energy_momentum(sector)
    return (E * E - p * p) / (4 * E * E)


def earlier_phase(sector: str) -> Fraction:
    from physics.observer.particles import quark_phase as QP
    return QP.rule_phases()[sector][1]


def modem_error() -> float:
    out = 0.0
    for s in SECTORS:
        E, p = map(float, energy_momentum(s))
        m, phi = math.sqrt(E * E - p * p), math.atanh(p / E)
        out = max(out, abs(m * math.cosh(phi) - E), abs(m * math.sinh(phi) - p),
                  abs(1 / (4 * math.cosh(phi) ** 2) - float(phase(s))))
    return out


def ratios(sector: str) -> tuple[float, float]:
    """the wheel at the charges' phase; f as built so far (extended_koide.machine: 1, down ONE-627, up 0)"""
    from physics.observer.particles import extended_koide as EK
    return EK._ratios(EK.masses(float(phase(sector)), EK.machine(sector)[1]))


def miss(sector: str) -> float:
    from physics.observer.particles import extended_koide as EK
    m = EK.measured(sector)
    return max(abs(x / y - 1) for x, y in zip(ratios(sector), EK._ratios(m)))


def hits(sector: str) -> bool:
    from physics.observer.particles import phase_power as PP
    return all(lo <= x <= hi for x, (lo, hi) in zip(ratios(sector), PP.window(sector)))


def report() -> str:
    from physics.observer.particles import phase_power as PP
    out = []
    for s in SECTORS:
        E, p = energy_momentum(s)
        w = (f"measured to {miss(s):.1e}" if s == "leptons"
             else ", ".join(f"{lo:.4g}-{hi:.4g}" for lo, hi in PP.window(s)))
        out.append(f"{s}: E {E}, p {p}, delta {phase(s)} = {float(phase(s)):.4f}, "
                   f"ratios {ratios(s)[0]:.5g}, {ratios(s)[1]:.5g} ({w})")
    return "; ".join(out)


def scales() -> dict[str, tuple[float, float, float]]:
    """sector -> (the body's m over the leptons', the measured A^2 over the leptons', quoted and at one scale)"""
    from physics.observer.particles import quark_angle as QA
    m = {s: math.sqrt(float(4 * phase(s))) * float(energy_momentum(s)[0]) for s in SECTORS}
    A = {(s, k): QA.triple(s, k).A ** 2 for s in SECTORS[1:] for k in ("quoted", "common")}
    l2 = QA.triple("leptons").A ** 2
    return {s: (m[s] / m["leptons"], A[s, "quoted"] / l2, A[s, "common"] / l2) for s in SECTORS[1:]}


def scales_hit() -> bool:
    return all(min(a, b) <= x <= max(a, b) for x, a, b in scales().values())


def report_scales() -> str:
    return "; ".join(f"{s} over leptons: the body's m {x:.3f}, measured A^2 {a:.3f} (quoted), {b:.3f} (one scale)"
                     for s, (x, a, b) in scales().items())


def carrier_masses() -> dict[str, float]:
    """m of the force carriers that are roots, one value a name"""
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    out: dict[str, set] = {}
    for r in e8.ROOTS:
        n = D.name(P.particle(r))
        if n in ("g", "W", "gluon"):
            out.setdefault(n, set()).add(math.sqrt(energy(r) ** 2 - momentum(r) ** 2))
    return {n: v.pop() for n, v in out.items() if len(v) == 1}


def report_carriers() -> str:
    return ", ".join(f"{n} {m:.4g}" for n, m in sorted(carrier_masses().items())) + " in the machine's counts; the gluon is massless"
