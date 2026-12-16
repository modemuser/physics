"""The temperature of a moving body, and the sky's count seen in motion (run 2711).  Chapter: tests/observer/matter/thermo/test_moving.py.

The package's temperature is the log of a ratio of two counts per unit of energy: the crowd's 1/T = ln(alpha/omega) =
dH/d omega (observer.matter.thermo.temperature, observer.matter.thermo.information), and on a mode of energy E the count 1/(e^(E/T) -+ 1)
(observer.spacetime.horizons.thermal_share, observer.spacetime.evaporation's whole counts). A count is the observer's grid's: no reader
changes how many quanta a mode holds. What a reader changes is the energy the count is read against: that goes through
the lens, the boost on the screen (observer.screen_boost, in the plane of E12's stretch; observer.boost_frame).

So a reader moving at speed beta through a crowd of light at rest temperature T0 reads, in the direction n:

    the lens's Doppler factor     D(n) = E'/E = 1/(gamma (1 - beta cos theta))     (theta from the direction of motion)
    the same count                n = 1/(e^(E/T0) - 1) = 1/(e^(E'/(T0 D)) - 1)       a black body at T0 D(n)
    the inverse temperature       1/T(n) = a - b.n  exactly, (a, b) = U/T0             (U the crowd's four-velocity)

and the one number no reader changes is sqrt(a^2 - b^2) = 1/T0: the temperature of a moving body is its rest
temperature (Landsberg 1966). Planck and Einstein's T0/gamma = 1/a and Ott's gamma T0 = a/(a^2 - b^2) are time
components of the four-vectors U/T0 and T0 U in the reader's frame: readings that change with the reader.

The sides (E_e, E_o) of a root are not such a pair of counts: they are the two light-cone counts, which the lens
stretches by e^(+-y); their ratio's log, the seesaw's 1/T = ln(E_o/E_e), moves with the reader by -2y and reads the
motion of the root (ln N = 2 ln D), not the heat of a crowd.

A reader at constant rapidity reads every outside turn at one pitch: the count is only rescaled, an empty count stays
empty. A reader whose rapidity grows as g t reads the turns behind it at the falling pitch e^(-g t), the lens's backward
Doppler factor; that pitch is observer.spacetime.horizons.reader_weight's, and it weighs as T = g/TURN.
"""
from __future__ import annotations

import math
from functools import lru_cache
from typing import Sequence

import numpy as np

from physics import observer
from physics.cache import freeze

_ETA = np.diag([-1.0, 1.0, 1.0, 1.0])                   # the screen's form R^(3,1)


def _dot(u: np.ndarray, v: np.ndarray) -> float:
    return float(u @ _ETA @ v)


@lru_cache(maxsize=None)
def lens_frame() -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """(t, x, y, z): the lens's time t and boost axis x (observer.boost_frame), with two space directions y, z
    orthonormal to them in the screen's form, by Gram-Schmidt from the screen's coordinate axes."""
    t, x = (np.asarray(v, dtype=float) for v in observer.boost_frame())
    basis = [t, x]
    for e in np.eye(len(t))[1:]:
        v = e.copy()
        for b in basis:
            v = v - _dot(v, b) / _dot(b, b) * b
        if _dot(v, v) > 1e-6 and len(basis) < len(t):
            basis.append(v / math.sqrt(_dot(v, v)))
    return freeze((basis[0], basis[1], basis[2], basis[3]))


@lru_cache(maxsize=None)
def reader_lens(beta: float) -> np.ndarray:
    """The lens taking the crowd's frame to the frame of a reader moving at beta along the lens's axis x:
    screen_boost(-y), y = artanh(beta), which takes the reader's four-velocity cosh y t + sinh y x to t."""
    return freeze(np.asarray(observer.screen_boost(-math.atanh(beta)), dtype=float))


def _direction(nvec: Sequence[float]) -> np.ndarray:
    _, x, y, z = lens_frame()
    return nvec[0] * x + nvec[1] * y + nvec[2] * z


def _unit(c: float) -> tuple[float, float, float]:
    return (c, math.sqrt(max(0.0, 1 - c * c)), 0.0)


def doppler_n(beta: float, nvec: Sequence[float]) -> float:
    """D = E'/E for light the reader sees arriving from the direction nvec (components on x, y, z of the lens frame):
    its four-momentum t - n in the reader's frame, taken back to the crowd's frame through the inverse lens."""
    t = lens_frame()[0]
    p_seen = t - _direction(nvec)
    p = np.linalg.solve(reader_lens(beta), p_seen)
    return -_dot(p_seen, t) / -_dot(p, t)


def doppler(beta: float, cos_theta: float) -> float:
    """the lens's Doppler factor for light arriving from the angle theta to the reader's motion"""
    return doppler_n(beta, _unit(cos_theta))


def aberration(beta: float, cos_theta: float) -> float:
    """cos theta' of the direction the moving reader sees light come from, which arrives from theta in the crowd's
    frame: the spatial part of the lens's image of t - n."""
    t, x, _, _ = lens_frame()
    p_seen = reader_lens(beta) @ (t - _direction(_unit(cos_theta)))
    E = -_dot(p_seen, t)
    n_seen = -(p_seen - E * t) / E
    return _dot(n_seen, x)


def mode_count(E: float, T: float) -> float:
    """the count of a mode of energy E in a crowd of light at temperature T: whole counts, 1/(e^(E/T) - 1)"""
    return 1 / math.expm1(E / T)


def seen_count(E_seen: float, beta: float, cos_theta: float, T0: float) -> float:
    """the count in the mode the moving reader sees at energy E_seen from theta: the same mode, read in the crowd's
    frame at E_seen/D; the count itself is not changed"""
    return mode_count(E_seen / doppler(beta, cos_theta), T0)


def seen_temperature(E_seen: float, beta: float, cos_theta: float, T0: float) -> float:
    """the temperature the reader reads off one count: E/ln(1 + 1/n)"""
    return E_seen / math.log1p(1 / seen_count(E_seen, beta, cos_theta, T0))


def sky_temperature(T0: float, beta: float, cos_theta: float) -> float:
    """T0 D(theta): the black body the reader sees in the direction theta"""
    return T0 * doppler(beta, cos_theta)


def cell_jacobian(beta: float, cos_theta: float, h: float = 1e-6) -> float:
    """|d^3k/d^3k'| E'/E for light seen at energy one from theta: the lens keeps the cell d^3k/E when this is one
    (central differences of the inverse lens on the seen momentum)"""
    t = lens_frame()[0]
    _, x, y, z = lens_frame()
    axes = (x, y, z)
    Linv = np.linalg.inv(reader_lens(beta))

    def back(k3: np.ndarray) -> np.ndarray:
        k_seen = math.sqrt(float(k3 @ k3)) * t + sum(k3[i] * axes[i] for i in range(len(axes)))
        k = Linv @ k_seen
        return np.array([_dot(k, a) for a in axes])

    k0 = -np.array(_unit(cos_theta))                    # travels against the arrival direction, energy one
    J = np.column_stack([(back(k0 + h * e) - back(k0 - h * e)) / (2 * h) for e in np.eye(len(axes))])
    E = math.sqrt(float(back(k0) @ back(k0)))
    return abs(float(np.linalg.det(J))) / E


def multipoles(T0: float, beta: float, lmax: int, n_quad: int = 200) -> list[float]:
    """a_l of T(theta) = sum_l a_l P_l(cos theta) for l = 0 .. lmax (Gauss-Legendre over cos theta)"""
    c, w = np.polynomial.legendre.leggauss(n_quad)
    T = np.array([sky_temperature(T0, beta, float(ci)) for ci in c])
    out = []
    for l in range(lmax + 1):
        P = np.polynomial.legendre.legval(c, [0] * l + [1])
        out.append(float((2 * l + 1) / 2 * np.sum(w * T * P)))
    return out


def beta_from_dipole(A: float, T0: float, iters: int = 8) -> float:
    """the beta whose sky has the dipole coefficient A (in the units of T0): fixed point of beta -> beta A/a_1(beta)"""
    beta = A / T0
    for _ in range(iters):
        beta *= A / multipoles(T0, beta, 1)[1]
    return beta


def sky_means(T0: float, beta: float, n_quad: int = 200) -> dict[str, float]:
    """the sky's averages over directions (uniform in cos theta) of the seen T(theta): the mean, the harmonic mean
    1/<1/T>, the root mean square, the photon number's <T^3>^(1/3) and the energy's <T^4>^(1/4)"""
    c, w = np.polynomial.legendre.leggauss(n_quad)
    T = np.array([sky_temperature(T0, beta, float(ci)) for ci in c])
    avg = lambda f: float(np.sum(w * f) / np.sum(w))
    return {"mean": avg(T), "harmonic": 1 / avg(1 / T), "rms": math.sqrt(avg(T ** 2)),
            "number": float(np.cbrt(avg(T ** 3))), "energy": math.sqrt(math.sqrt(avg(T ** 4)))}


def _directions() -> list[tuple[float, float, float]]:
    """the reader's directions for the fit: the six axes and the eight corners of the lens frame"""
    out: list[tuple[float, float, float]] = []
    for i in range(3):
        for s in (1.0, -1.0):
            v = [0.0, 0.0, 0.0]
            v[i] = s
            out.append((v[0], v[1], v[2]))
    r = 1 / math.sqrt(3)
    out += [(sx * r, sy * r, sz * r) for sx in (1, -1) for sy in (1, -1) for sz in (1, -1)]
    return out


def inverse_temperature_vector(T0: float, beta: float) -> tuple[float, tuple[float, float, float], float]:
    """(a, b, residual): the least-squares fit 1/T(n) = a - b.n over the reader's directions, each 1/T(n) read off
    the count at energy T0 in that direction; the residual is the largest misfit (zero when the counts are exactly
    the inverse-temperature four-vector's)"""
    dirs = _directions()
    inv = []
    for n in dirs:
        D = doppler_n(beta, n)
        count = mode_count(T0 / D, T0)
        inv.append(math.log1p(1 / count) / T0)
    M = np.array([[1.0, -n[0], -n[1], -n[2]] for n in dirs])
    sol, *_ = np.linalg.lstsq(M, np.array(inv), rcond=None)
    resid = float(np.max(np.abs(M @ sol - np.array(inv))))
    return float(sol[0]), (float(sol[1]), float(sol[2]), float(sol[3])), resid


def rest_temperature(T0: float, beta: float) -> float:
    """1/sqrt(a^2 - b^2) from the moving reader's counts: the invariant of the inverse-temperature four-vector"""
    a, b, _ = inverse_temperature_vector(T0, beta)
    return 1 / math.sqrt(a * a - sum(x * x for x in b))


def planck_einstein(T0: float, beta: float) -> float:
    """1/a: the reciprocal of the time component of U/T0 in the reader's frame (Planck 1908, Einstein 1907)"""
    return 1 / inverse_temperature_vector(T0, beta)[0]


def ott(T0: float, beta: float) -> float:
    """a/(a^2 - b^2): the time component of T0 U in the reader's frame (Ott 1963)"""
    a, b, _ = inverse_temperature_vector(T0, beta)
    return a / (a * a - sum(x * x for x in b))


def heat_on_the_sides(beta: float) -> tuple[float, float]:
    """(dE', dp'): one unit of energy added to a body at rest, read by the reader moving at beta through the lens:
    the energy and the momentum along the body's seen motion (gamma and gamma beta)"""
    t = lens_frame()[0]
    q = reader_lens(beta) @ t
    E = -_dot(q, t)
    space = q - E * t
    return E, math.sqrt(max(0.0, _dot(space, space)))


def sides_inverse_temperature(sides: tuple[int, int], y: float) -> float:
    """ln(E_o'/E_e') of a root's sides (E_e, E_o) seen at depth y (observer.seen_four_momentum): the light-cone counts
    (E' + p')/2 and (E' - p')/2 along the lens's axis"""
    t, x, _, _ = lens_frame()
    p = np.asarray(observer.seen_four_momentum(sides, y), dtype=float)
    E, px = -_dot(p, t), _dot(p, x)
    return math.log((E - px) / (E + px))


def pitch(g: float, t: float) -> float:
    """the pitch at which a reader of rapidity g t reads a turn from behind it: the lens's backward Doppler factor"""
    return doppler(math.tanh(g * t), -1.0)
