"""Where the table of nuclei ends, what sticks to the last nucleus, and a ball of them (run 2712).

The count. On a set of eight places every root of E8 is named by one, two or three places or by none (the 56 movers,
the centre): slots.carrier_closures fills the named ones in layers closing at 2, 6, 14, ..., 126, 184 and the centre
last, ending at the 240 roots. Read here (the picture of CRY-1868, not forced): each kind, protons and neutrons, fills
one E8 so; beyond 240 of a kind no root is left.

The chart. observer.nuclei.chart's binding from helium-4 units: P(Z, N) = payout_less_cost (the nucleus on its own), B(Z, N) =
binding (no nucleon held at a loss). The separations of the nucleus on its own,

    S_p = P(Z, N) - B(Z - 1, N)          S_n = P(Z, N) - B(Z, N - 1)
    S_d = P(Z, N) - B(Z - 1, N - 1) - B(d)          S_alpha = P(Z, N) - B(Z - 2, N - 2) - B(He-4) = -Q_alpha,

and a nuclide holds as one nucleus when S_p, S_n and S_d are positive (each where the lighter nuclide is on the chart,
Z, N >= 2) and the count has a root for every nucleon.

    count_capacity(), count_layers_end()   240 and 184: where a kind's roots end and where its named layers end
    separations(Z, N), holds(Z, N)          the four separations; held as one nucleus
    end()                                    Z_max, N_max, A_max, the last nucleus and what sets each
    neutron_border(Z), proton_border(Z)      the chart's heaviest N with S_n > 0 and lightest N with S_p > 0
    measured_neutron_drip(Z), measured_proton_drip(Z)   the heaviest and lightest bound isotope seen (IAEA decay modes)
    q_alpha(Z, N), alpha_misses(), alpha_jump(Z, c), polonium_jump()   the chart's alpha energies against the IAEA's
    fusion(Z, N)                             two of a nucleus in one: the count's say and the chart's gain
    touching(Z, N)                           two side by side on the raster: the push between them and the pull
    nuclear_radius(A), nuclear_density(A), crystal_density(A), ball_radius(mass_suns)   the crystal and a ball of it

What goes in beyond the chart: the reading that a kind fills one E8's roots (above); a nucleus as a uniform sphere
of radius sqrt(5/3) times the measured rms charge radius (textbook), scaled as A^(1/3) from the heaviest nuclide with a
measured radius (IAEA); a nucleus's mass A atomic mass units (electrons and binding left out); the ball uniform and
Newtonian. Measured values: IAEA (data.iaea), CODATA (data.codata), the IAU's GM of the sun (data.gwtc), NICER
(data.nicer, in the tests).
"""
from __future__ import annotations

from collections.abc import Mapping
import itertools
import math

import numpy as np

from physics.math import alphabet
from physics import config
from physics.observer import dictionary
from physics.cache import disk_cache, freeze
from physics.data import codata, gwtc, iaea
from physics.observer.light import exchange
from physics.observer.nuclei import chart as C
from physics.observer.nuclei import established as EST

BORROWED_LAWS: tuple[str, ...] = ()

LIGHT_ELEMENTS: tuple[int, ...] = tuple(range(2, 11))          # helium to neon
ALPHA_TOLERANCE: float = 0.1                                     # MeV
BCC_PACKING: float = alphabet.half_turn() * math.sqrt(3) / 8                  # body-centred spheres at contact fill this share
NAN = float("nan")


# ---------------------------------------------------------------- the count

def count_capacity() -> int:
    """The last closure of E8's place rule: every root filled (the 240)."""
    return EST.e8_place_closures()[-1]


def count_layers_end() -> int:
    """The last closure of the layers named by places, before the centre's movers (184 = 240 - 56)."""
    return EST.e8_place_closures()[-2]


# ---------------------------------------------------------------- the separations

def _B(Z: int, N: int) -> float:
    return C.binding(Z, N) if Z >= 2 and N >= 2 else NAN


def separations(Z: int, N: int) -> dict[str, float]:
    """S_p, S_n, S_d, S_alpha of the nucleus on its own, MeV (nan where the lighter nuclide is off the chart)."""
    p = C.payout_less_cost(Z, N)
    return {"S_p": p - _B(Z - 1, N), "S_n": p - _B(Z, N - 1),
            "S_d": p - _B(Z - 1, N - 1) - config.get("deuteron_binding"),
            "S_alpha": p - _B(Z - 2, N - 2) - config.get("helium4_binding")}


def _chart_holds(Z: int, N: int) -> bool:
    s = separations(Z, N)
    return all(not s[k] <= 0 for k in ("S_p", "S_n", "S_d"))        # nan (off the chart) does not stop it


def holds(Z: int, N: int) -> bool:
    """Held as one nucleus: the count has a root for every nucleon and no proton, neutron or deuteron falls off."""
    cap = count_capacity()
    return 2 <= Z <= cap and 2 <= N <= cap and _chart_holds(Z, N)


# ---------------------------------------------------------------- the end

@disk_cache
def _held_set() -> frozenset[tuple[int, int]]:
    cap = count_capacity()
    return frozenset((Z, N) for Z in range(2, cap + 1) for N in range(2, cap + 1) if _chart_holds(Z, N))


def end() -> dict:
    """{'Z_max', 'N_max', 'A_max', 'last': (Z, N) of A_max, 'sets': {'Z', 'N', 'A': what sets each}}.

    N: 'count' when it is the count's last root, else 'chart'. Z: 'chart' when the chart alone holds nothing at
    Z_max + 1 with N up to twice the count; 'chart at the count's N' when it would hold one there with more neutrons
    than the count has roots. A: 'count', 'chart' or 'both', by what stops the last nucleus's Z and N."""
    held = _held_set()
    cap = count_capacity()
    z_max = max(z for z, _n in held)
    n_max = max(n for _z, n in held)
    last = max(held, key=lambda k: (k[0] + k[1], k[0]))
    beyond = any(_chart_holds(z_max + 1, n) for n in range(cap + 1, 2 * cap + 1))
    sets_z = "chart at the count's N" if beyond else "chart"
    sets_n = "count" if n_max == cap else "chart"
    by = {last[1] == cap, last[0] == cap}
    sets_a = "both" if (last[1] == cap) != (last[0] == cap) else ("count" if by == {True} else "chart")
    return {"Z_max": z_max, "N_max": n_max, "A_max": sum(last), "last": last,
            "sets": {"N": sets_n, "Z": sets_z, "A": sets_a}}


# ---------------------------------------------------------------- the drip lines of the light elements

def neutron_border(Z: int) -> int:
    """The chart's heaviest N with S_n > 0 (established.chart_border)."""
    return EST.chart_border(Z)


def proton_border(Z: int) -> int:
    """The chart's lightest N with S_p = P(Z, N) - B(Z - 1, N) > 0."""
    return min(N for N in range(2, 4 * Z + 12) if C.payout_less_cost(Z, N) > _B(Z - 1, N))


def _measured(Z: int, N: int) -> float | None:
    try:
        return iaea.binding(Z, N)
    except KeyError:
        return None


def _bound_by_masses(Z: int, N: int) -> bool:
    """S_p, S_n, S_2p, S_2n > 0 wherever the IAEA's masses give them (a nucleon-free side counts zero binding)"""
    b = _measured(Z, N)
    if b is None:
        return True
    for dz, dn in ((1, 0), (0, 1), (2, 0), (0, 2)):
        z, n = Z - dz, N - dn
        lighter = 0.0 if z + n <= 1 else _measured(z, n)
        if lighter is not None and b <= lighter:
            return False
    return True


def _bound_seen(Z: int) -> list[int]:
    """N >= 2 of every isotope seen whose ground state is bound: its first decay mode (IAEA) is not the emission of
    nucleons and, where the IAEA's masses give them, S_p, S_n, S_2p, S_2n > 0 (beryllium-6 is written as an alpha
    emitter, and its two protons are unbound)."""
    return sorted(n for (z, n), (mode, _year) in iaea.observed().items()
                  if z == Z and n >= 2 and mode and mode not in iaea.PARTICLE_EMISSION and _bound_by_masses(z, n))


def measured_neutron_drip(Z: int) -> int:
    return _bound_seen(Z)[-1]


def measured_proton_drip(Z: int) -> int:
    return _bound_seen(Z)[0]


def heaviest_seen() -> tuple[int, int]:
    """(Z, N) of the heaviest element seen, its heaviest isotope."""
    seen = iaea.observed()
    z = max(z for z, _n in seen)
    return z, max(n for zz, n in seen if zz == z)


# ---------------------------------------------------------------- alpha energies

def q_alpha(Z: int, N: int) -> float:
    """Q_alpha = B(Z - 2, N - 2) + B(He-4) - P(Z, N), MeV."""
    return -separations(Z, N)["S_alpha"]


def alpha_misses() -> dict[tuple[int, int], float]:
    """{(Z, N): chart less IAEA} for every Q_alpha the IAEA gives to better than ALPHA_TOLERANCE with N above the last
    measured mass."""
    edge = EST.measured_neutron_edge()
    return {(z, n): q_alpha(z, n) - q for (z, n), (q, dq) in iaea.alpha_energies().items()
            if n > edge and dq < ALPHA_TOLERANCE}


def alpha_jump(Z: int, c: int) -> float:
    """Q_alpha(Z, c + 2) - Q_alpha(Z, c) on the chart: the parent two neutrons past c decays onto it."""
    return q_alpha(Z, c + 2) - q_alpha(Z, c)


def polonium_jump() -> tuple[float, float]:
    """(chart, IAEA) jump of polonium's Q_alpha across the closure before the count's last layer (126 neutrons)."""
    Z = dictionary.element_z("polonium")
    c = max(x for x in config.get("chart_closures") if x < count_layers_end())
    Q = iaea.alpha_energies()
    return alpha_jump(Z, c), Q[(Z, c + 2)][0] - Q[(Z, c)][0]


# ---------------------------------------------------------------- two of them: fusing, touching

def fusion(Z: int, N: int) -> dict:
    """{'count_allows': 2Z and 2N within the count, 'chart_gain': P(2Z, 2N) - 2 P(Z, N) in MeV, 'chart_holds'}."""
    cap = count_capacity()
    return {"count_allows": 2 * Z <= cap and 2 * N <= cap,
            "chart_gain": C.payout_less_cost(2 * Z, 2 * N) - 2 * C.payout_less_cost(Z, N),
            "chart_holds": _chart_holds(2 * Z, 2 * N)}


def _fcc_ball(k: int) -> np.ndarray:
    """the k points of the raster with twelve neighbours (x + y + z even) nearest a point of it"""
    r = int(np.ceil(np.cbrt(k * 3 / alphabet.half_turn()))) + 2                 # a ball of k points at density one half, with room
    pts = [p for p in itertools.product(range(-r, r + 1), repeat=3) if sum(p) % 2 == 0]
    return np.array(sorted(pts, key=lambda p: (p[0] ** 2 + p[1] ** 2 + p[2] ** 2, p))[:k], dtype=np.int64)


NEIGHBOURS = np.array([p for p in itertools.product((-1, 0, 1), repeat=3) if sorted(map(abs, p)) == [0, 1, 1]],
                      dtype=np.int64)                               # the twelve


def _touching_shifts(ball: np.ndarray) -> list[tuple[np.ndarray, int]]:
    """(t, touching pairs) for every raster shift t (one of t, -t) that puts a copy of the ball beside it: no point
    shared, at least one pair of neighbours across"""
    rb = float(np.sqrt((ball ** 2).sum(axis=1).max()))
    reach = int(np.ceil(2 * rb)) + 2
    size = 2 * reach + 1
    grid = np.zeros((size, size, size), dtype=bool)
    grid[tuple((ball + reach).T)] = True
    out = []
    for t in itertools.product(range(0, reach + 1), range(-reach, reach + 1), range(-reach, reach + 1)):
        if sum(t) % 2 or not (2 * rb - 3) ** 2 <= t[0] ** 2 + t[1] ** 2 + t[2] ** 2 <= (2 * rb + 2) ** 2:
            continue
        moved = ball + np.array(t) + reach
        inside = (moved >= 0).all(axis=1) & (moved < size).all(axis=1)
        if grid[tuple(moved[inside].T)].any():
            continue
        n = 0
        for v in NEIGHBOURS:
            q = moved + v
            ok = (q >= 0).all(axis=1) & (q < size).all(axis=1)
            n += int(grid[tuple(q[ok].T)].sum())
        if n:
            out.append((np.array(t), n))
    return out


def _cross_spread(ball: np.ndarray, t: np.ndarray) -> float:
    """the mean of g(x - y) / g(0) over x in the ball and y in its copy shifted by t (the raster's spread, chart.green)"""
    g = C.green()
    d = ball[:, None, :] - (ball + t)[None, :, :]
    return float(g[d[..., 0], d[..., 1], d[..., 2]].mean() / g[0, 0, 0])


@disk_cache
def _touching(Z: int, N: int) -> Mapping[str, float | int]:
    pixels = _fcc_ball((Z + N) // 2)
    push = min(_cross_spread(pixels, t) for t, _n in _touching_shifts(pixels))
    push *= float(exchange.sign(1)) * config.get("chart_push") * config.get("chart_count") * 2 * Z * Z
    units = _fcc_ball((Z + N) // 4)
    contacts = max(n for _t, n in _touching_shifts(units))
    pull = config.get("chart_pair") * contacts
    return freeze({"push": push, "pull": pull, "contacts": contacts, "net": pull - push})


def touching(Z: int, N: int) -> dict:
    """Two nuclei (Z, N) side by side, no root in common. The push between them: the chart's push across the two
    clouds, UNIT x 2 Z^2 x the mean spread between their A/2 pixels each, at the touching placement that pushes least.
    The pull: PAIR for every touching pair of helium-4 units (A/4 each, whole units) across the contact, at the
    touching placement with the most. MeV; 'net' = pull - push (positive sticks)."""
    return dict(_touching(Z, N))


# ---------------------------------------------------------------- the crystal and a ball of it

def _reference_radius() -> tuple[int, float]:
    """(A, equivalent uniform radius in fm) of the heaviest nuclide with a measured charge radius: R = sqrt(5/3) r_ch."""
    (z, n), (r, _dr) = max(iaea.charge_radii().items(), key=lambda kv: (sum(kv[0]), kv[0]))
    return z + n, (2 * alphabet.phi() - 1) / math.sqrt(3) * r


def nuclear_radius(A: int) -> float:
    """R = R_ref (A / A_ref)^(1/3), fm."""
    a_ref, r_ref = _reference_radius()
    return r_ref * float(np.cbrt(A / a_ref))


def nuclear_density(A: int) -> float:
    """A atomic mass units in a sphere of radius nuclear_radius(A), kg/m^3."""
    m_u = codata.value("atomic mass constant")[0]
    R = nuclear_radius(A) * 1e-15
    return A * m_u / (4 * alphabet.half_turn() * R ** 3 / 3)


def crystal_density(A: int) -> float:
    """Nuclei on a body-centred lattice at contact (side a = 4R / sqrt3, two a cell): kg/m^3."""
    return BCC_PACKING * nuclear_density(A)


def ball_radius(mass_suns: float, A: int | None = None) -> float:
    """The radius, km, of a uniform ball of the crystal of nuclei A (the end nucleus by default) of the given mass
    (solar masses, the sun's mass GM_sun / G)."""
    A = end()["A_max"] if A is None else A
    M = mass_suns * gwtc.gw("sun", "GM_nominal")[0] / codata.value("Newtonian constant of gravitation")[0]
    return float(np.cbrt(3 * M / (4 * alphabet.half_turn() * crystal_density(A)))) * 1e-3


if __name__ == "__main__":
    e = end()
    print("end", e, flush=True)
    print("separations at the last", separations(*e["last"]), flush=True)
    print("fusion", fusion(*e["last"]), flush=True)
    print("touching", touching(*e["last"]), flush=True)
    print("heaviest seen", heaviest_seen(), holds(*heaviest_seen()), separations(*heaviest_seen()), flush=True)
    print("polonium", polonium_jump(), flush=True)
    print("crystal", crystal_density(e["A_max"]), "kg/m^3; radius", nuclear_radius(e["A_max"]), "fm", flush=True)
