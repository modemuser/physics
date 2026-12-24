"""Storeys E0..E8 below the holon and the six layers (runs 2540, 2542).

Reads E1..E8 via E8's sub-diagrams (e8.storey_roots), E0's invariants (math.e8.series), the four durations
(physics.math.alphabet: ALEPH, GIMEL, DALETH, BETH), and the tick's shares, clocks, and couplings.
"""
from __future__ import annotations

import math
from collections.abc import Mapping
from fractions import Fraction
from typing import Callable, Sequence, TypeVar

from physics import config
from physics.math import e8
from physics.modem import kind as particles
from physics.observer import dictionary
from physics.cache import freeze, tick_cache
from physics.math.alphabet import ALEPH, BETH, DALETH, GIMEL, clock, interval, psi, ruler, side_shares
from physics.math.e8 import Root, series as S
from physics.modem.screen import reflect
from physics.machine import tick
from physics.modem import day_sums, readout
from physics.modem.projection import lens
from physics.modem import modulation
from physics.modem.modulation import tick_laws
from physics.modem.screen.places import Places
from physics.math.counts import RANK

T = TypeVar("T")


def born_on_storeys(read: Callable[[Root], T]) -> dict[int, set[T]]:
    """For each storey n = 1..8, the set of values of read(root) on E_n's roots not seen on any lower storey."""
    seen: set[T] = set()
    born: dict[int, set[T]] = {}
    for n in range(1, RANK + 1):
        vals = {read(r) for r in e8.storey_roots(n)}
        born[n] = vals - seen
        seen |= vals
    return born


def e0_summary() -> dict[str, object]:
    """The empty storey E0 (the One): det = 1, |W| = 1 = aleph, 0 roots, no clocks."""
    return {
        "det": S.det_exact(0),
        "weyl": S.group_order(0),
        "roots": len(e8.storey_roots(0)),
        "clocks": S.clocks(0),
    }


def _day_bit_counts(r: Root) -> tuple[int, int]:
    q = sum(1 for b in readout.bits(r) if b != 0)
    return DALETH - q, q


@tick_cache()
def storey_shares_born() -> Mapping[str, Mapping[int, frozenset]]:
    """Values of the chronon's sides, shares, and derived quantities born at each storey n = 1..8."""
    def sides(r: Root) -> tuple[int, int]:
        return reflect.sides(r)

    def sh(r: Root) -> tuple[Fraction, Fraction]:
        """(sigma_o, sigma_e): the side shares in the shares' formulas' slots (not the tick shares alpha, omega)"""
        se, so = side_shares(*sides(r))
        return so, se

    return freeze({
        "sides": born_on_storeys(sides),
        "B": born_on_storeys(lambda r: sum(sides(r))),
        "p": born_on_storeys(lambda r: sides(r)[0] - sides(r)[1]),
        "m2": born_on_storeys(lambda r: 4 * sides(r)[0] * sides(r)[1]),
        "side_shares": born_on_storeys(sh),
        "u": born_on_storeys(lambda r: Fraction(sides(r)[0] - sides(r)[1], sum(sides(r)))),
        "abs_u": born_on_storeys(lambda r: abs(Fraction(sides(r)[0] - sides(r)[1], sum(sides(r))))),
        "N": born_on_storeys(lambda r: Fraction(sides(r)[1], sides(r)[0])),
        "four_sigma_e_sigma_o": born_on_storeys(lambda r: 4 * sh(r)[0] * sh(r)[1]),
        "psi": born_on_storeys(lambda r: 2 * sh(r)[1]),
        "min_share": born_on_storeys(lambda r: min(sh(r))),
        "Q_day": born_on_storeys(lambda r: _day_bit_counts(r)[1]),
        "ways": born_on_storeys(lambda r: math.comb(DALETH, _day_bit_counts(r)[1])),
    })


def born(quantity: str, n: int) -> list:
    """the values of a quantity of storey_shares_born() first built at E_n, in order (the sheets point here)"""
    return sorted(storey_shares_born()[quantity][n])


def holon(quantity: str) -> list:
    """the values of a quantity of storey_shares_born() over all of E8's roots, in order; sigma_e_sigma_o is a quarter of
    four_sigma_e_sigma_o (the side shares' product)"""
    if quantity == "sigma_e_sigma_o":
        return sorted(x / 4 for x in holon("four_sigma_e_sigma_o"))
    return sorted(set().union(*storey_shares_born()[quantity].values()))


_SIDE_READ: dict[str, Callable[[int, int], object]] = {
    "B": lambda e, o: e + o, "p": lambda e, o: e - o, "m2": lambda e, o: 4 * e * o,
    "abs_u": lambda e, o: abs(Fraction(e - o, e + o)),
}


def holon_counts(quantity: str) -> list[int]:
    """how many of E8's roots hold each value of holon(quantity), in the same order (quantity: B, p, m2, abs_u)"""
    read = _SIDE_READ[quantity]
    values = [read(*reflect.sides(r)) for r in e8.storey_roots(RANK)]
    return [values.count(v) for v in holon(quantity)]


def holon_count(quantity: str, value: object) -> int:
    """how many of E8's roots hold the value"""
    return holon_counts(quantity)[holon(quantity).index(value)]


def whole_energy(name: str) -> Fraction:
    """the energy E of a whole body (both its halves and its colours), as the sheet's cell prints it"""
    from physics.observer.particles import whole_body
    return whole_body.read(name)[0]


def storey_alphabet_born() -> dict[str, dict[int, object]]:
    """Alphabet births on E1..E8: primes of daleth in clocks, hour_pair (mu, xi), colour norm b3, and Weyl orders."""
    seen_primes: set[int] = set()
    primes_born: dict[int, set[int]] = {}
    for n in range(1, RANK + 1):
        clks = S.clocks(n)
        ps = {p for p in (2, 3, 5) if any(d % p == 0 for d in clks)}
        primes_born[n] = ps - seen_primes
        seen_primes |= ps
    return {
        "hour_pair": born_on_storeys(dictionary.hour_pair),
        "b3": born_on_storeys(lambda r: modulation.brightness_of(r, 3)),
        "daleth_primes_born": primes_born,
        "weyl_orders": {n: S.group_order(n) for n in range(1, RANK + 1)},
        "positive_roots": {n: S.positive_real_roots(n, DALETH + 10) for n in range(1, RANK + 1)},
    }


def _sm_families() -> list[set[tuple[int, ...]]]:
    ps = particles.all_particles()
    pairs = [(b, c) for b in range(5) for c in range(b + 1, 5)]
    out: list[set[tuple[int, ...]]] = []
    for a in range(5):
        for pr in pairs:
            s15 = ([p for p in ps if dictionary.name(p) in ("Q", "u^c", "e^c") and p.places == (a,)]
                   + [p for p in ps if dictionary.name(p) in ("d^c", "L") and p.places == pr])
            out.append({tuple(p.root) for p in s15})
    return out


@tick_cache()
def storey_couplings_summary() -> Mapping[int, Mapping[str, object]]:
    """Weak mixing trace Tr(T3^2)/Tr(Q^2), complete SM families, and born gauge/gravity couplings on E1..E8."""
    fams = _sm_families()
    sh = storey_shares_born()["four_sigma_e_sigma_o"]
    seen_em: set[Fraction] = set()
    seen_g: set[Fraction] = set()
    halvings = int(config.get("gravity_halvings"))
    u_count = int(config.get("universe_combinations"))
    out: dict[int, dict[str, object]] = {}
    side_seen: set[Fraction] = set()
    for n in range(1, RANK + 1):
        rs = e8.storey_roots(n)
        sub = {tuple(r) for r in rs}
        tr_t3 = sum((dictionary.reading(r).weak_isospin ** 2 for r in rs), Fraction(0))
        tr_q = sum((dictionary.reading(r).charge ** 2 for r in rs), Fraction(0))
        side_seen |= {val / 4 for val in sh[n]}
        has_beth = (S.group_order(n) or 0) >= BETH
        if has_beth:
            em_vals = {tick_laws.weak_coupling() * ss for ss in side_seen}
            em_born = em_vals - seen_em
            seen_em |= em_vals
            g_vals = {em / (2 ** halvings) for em in em_vals}
            g_born = g_vals - seen_g
            seen_g |= g_vals
        else:
            em_born = set()
            g_born = set()
        out[n] = {
            "tr_t3_sq": tr_t3,
            "tr_q_sq": tr_q,
            "weak_mixing_trace": (tr_t3 / tr_q) if tr_q and tr_t3 else None,
            "complete_families": sum(1 for f in fams if f <= sub),
            "has_beth": has_beth,
            "has_universe_count": (S.group_order(n) or 0) >= u_count,
            "alpha_em_born": em_born,
            "grav_born": g_born,
        }
    return freeze(out)


def coupling(key: str, n: int) -> list:
    """a coupling of storey_couplings_summary() at E_n as a list in order: a set's values, one value, or none"""
    v = storey_couplings_summary()[n][key]
    return sorted(v) if isinstance(v, (set, frozenset)) else [] if v is None else [v]   # type: ignore[arg-type]


def e1_to_e7_cannot_be_checks() -> dict[int, dict[str, object]]:
    """Exact invariants proving why light, gravity, area, and c cannot exist on E1..E7."""
    out: dict[int, dict[str, object]] = {}
    for n in range(1, RANK):
        rs = e8.storey_roots(n)
        max_u = max(abs(Fraction(reflect.sides(r)[0] - reflect.sides(r)[1], sum(reflect.sides(r)))) for r in rs)
        inert = S.inertia(n)
        det = S.det_exact(n)
        out[n] = {
            "inertia": inert,
            "det": det,
            "max_abs_u": max_u,
            "has_light": max_u == 1,
            "has_gravity_or_area": inert[1] > 0 or inert[2] > 0,
        }
    return out


def pair_mediant_shares(a: Root, b: Root) -> dict[str, object]:
    """Mediant side shares of a pair of roots on summed even and odd sides (E_e = E_e^a + E_e^b, E_o = E_o^a + E_o^b):
    sigma_e = E_e/B, sigma_o = E_o/B, u = sigma_e - sigma_o (the side shares, not the tick shares alpha, omega;
    tests/modem/demodulation/test_two_pairs.py)."""
    ea, oa = reflect.sides(a)
    eb, ob = reflect.sides(b)
    ee, eo = ea + eb, oa + ob
    se, so = side_shares(ee, eo)
    u = se - so
    return {
        "E_e": ee,
        "E_o": eo,
        "B": ee + eo,
        "sigma_o": so,
        "sigma_e": se,
        "u": u,
        "N": clock(u),
        "four_sigma_e_sigma_o": interval(u),
        "psi": psi(u),
        "ruler": ruler(u),
    }


def sum_hour_pair(roots: Sequence[Root]) -> tuple[Fraction, Fraction]:
    """Sum of the hour pairs (mu, xi) over a sequence of roots."""
    mu = Fraction(0)
    xi = Fraction(0)
    for r in roots:
        a, b = dictionary.hour_pair(r)
        mu += a
        xi += b
    return mu, xi


def wave_shares(r: Root) -> dict[str, Fraction]:
    """Side shares of a root expressed through the wave sums B = b_1 + 15 b_2 + 10 b_3 + 6 b_5, f, s_2:
    u = f s_2/(15 B) = sigma_e - sigma_o (the sides' u; not the tick shares alpha, omega: tests/modem/demodulation/test_two_pairs.py)."""
    b = modulation.brightness(r)
    B = b[1] + (DALETH // 2) * b[2] + GIMEL * b[3] + (DALETH // 5) * b[5]
    f = Fraction(day_sums.day_sum(r))
    s2 = Fraction(day_sums.alternating_sum(r))
    u = f * s2 / ((DALETH // 2) * B)
    so = (1 - u) / 2
    se = (1 + u) / 2
    return {
        "B": B,
        "f": f,
        "s2": s2,
        "u": u,
        "sigma_o": so,
        "sigma_e": se,
        "N": clock(u),
        "four_sigma_e_sigma_o": interval(u),
        "psi": psi(u),
    }


def screen_shares(r: Root, order: str = "t mod 4", ticks: int = BETH) -> dict[str, object]:
    """Side shares read off the four-link screen sums c_0+c_2 and c_1+c_3 after `ticks` steps under `order`: the odd
    sum stands for E_e, the even for E_o (c_0+c_2 = 2 E_o, c_1+c_3 = 2 E_e under 't mod 4' over two days), so
    sigma_e, sigma_o, u = sigma_e - sigma_o (the side shares, not the tick shares alpha, omega)."""
    m = Places()
    m.links = order
    m.add([r])
    m.step(ticks)
    c = m.places[0].energy
    c_even = c[0] + c[2]
    c_odd = c[1] + c[3]
    tot = c_even + c_odd
    se, so = side_shares(c_odd, c_even)
    u = se - so
    return {
        "c": tuple(c),
        "c_even_sum": c_even,
        "c_odd_sum": c_odd,
        "sigma_o": so,
        "sigma_e": se,
        "u": u,
        "N": clock(u),
        "four_sigma_e_sigma_o": interval(u),
        "psi": psi(u),
        "inv_T": math.log(float(c_even / c_odd)),
    }


def lens_tick_laws(y: float) -> dict[str, object]:
    """Tick-law couplings seen at observer depth y on the lens (sech^2 y = 1 - u^2 = 4 alpha omega)."""
    w2 = lens.focus_weight(2, y)
    a_em = w2 / BETH
    a_w = tick_laws.weak_coupling()
    a_g = a_em * (2.0 ** (-int(config.get("gravity_halvings"))))
    return {
        "four_alpha_omega": w2,
        "alpha_em": a_em,
        "alpha_W": a_w,
        "sin2_theta_W": w2 / 4.0,
        "alpha_G": a_g,
    }
