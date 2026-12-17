"""How a nucleus decays on the package: its Q-values, its mode, its path on the chart, and its half-life (18 Dec).

The Q-values come from the package's bindings (observer.nuclei.chart.binding, B below), with atomic masses
M(Z, N) = Z (m_p + m_e) + N m_n - B(Z, N):

    Q_beta-  = M(Z, N) - M(Z + 1, N - 1) = B(Z + 1, N - 1) - B(Z, N) + (m_n - m_p - m_e)
    Q_EC     = M(Z, N) - M(Z - 1, N + 1) = B(Z - 1, N + 1) - B(Z, N) - (m_n - m_p - m_e)     (beta-plus above 2 m_e)
    Q_alpha  = M(Z, N) - M(Z - 2, N - 2) - M(He-4) = B(Z - 2, N - 2) + B(2, 2) - B(Z, N)

The package's mode is the one with the largest positive Q; with none positive the package holds the nucleus still
('stable'). The nucleon masses are CODATA's (physics.data.codata). Each decay is a straight step on the chart turned
by 45 degrees, x = A/2 (deuterons; half steps for odd A), y = N - Z (twice T_z): beta-minus (0, -2), capture and
beta-plus (0, +2), alpha (-2, 0); mirror nuclei are reflections across y = 0, isobars are columns.

The half-lives turn the package's Q into a time through two borrowed textbook laws (config: law_alpha_tunnelling,
law_beta_fermi_integral, beta_log_ft):

    alpha   Gamow's tunnelling: t = ln 2 / ((v / 2R) e^(-2G)), v the alpha's speed at Q, R the touching radii of
            daughter and alpha (observer.nuclei.end_of_table.nuclear_radius, from the IAEA's charge radii), G the
            Coulomb barrier's integral in closed form. No number is added.
    beta    Sargent's rule: t = ft / f, f Fermi's integral with the Fermi function at the daughter's charge (capture:
            the K shell's 2 pi (alpha Z)^3 q^2), ft the typical log ft of allowed transitions, 5.7 (one borrowed number).

    place(Z, N), STEPS                      the turned chart and its steps
    q_values(Z, N), q_values_from(B, Z, N)  the package's Q-values; the same formula on any bindings
    predicted_mode(Z, N), observed_mode(Z, N), path(Z, N)
    mode_counts(), q_scores()               against the IAEA
    alpha_half_life, beta_minus_half_life, capture_half_life, partial_half_lives, half_life, half_life_scores
"""
from __future__ import annotations

import math
from collections.abc import Callable, Mapping
from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics import config
from physics.cache import freeze
from physics.data import codata, iaea
from physics.math import alphabet
from physics.observer.nuclei import chart as C
from physics.observer.nuclei import end_of_table as EOT

HALF_LIFE_SETTINGS: tuple[str, ...] = ("law_alpha_tunnelling", "law_beta_fermi_integral", "beta_log_ft")
BORROWED_LAWS: tuple[str, ...] = HALF_LIFE_SETTINGS

STEPS: dict[str, tuple[int, int]] = {"B-": (1, -1), "EC": (-1, 1), "A": (-2, -2)}
OBSERVED_AS: dict[str, str] = {"STABLE": "stable", "B-": "B-", "EC+B+": "EC", "EC": "EC", "B+": "EC", "A": "A"}
COMPARED: tuple[str, ...] = ("stable", "B-", "EC", "A")
MAX_PATH = 60                     # number: a bound on the walk, longer than any path on the chart
NAN = float("nan")
INF = float("inf")


def _c(name: str) -> float:
    return codata.value(name)[0]


def place(Z: int, N: int) -> tuple[Fraction, int]:
    """(A/2, N - Z): the chart turned by 45 degrees."""
    return Fraction(Z + N, 2), N - Z


def _beta_gap() -> float:
    """m_n - m_p - m_e in MeV (CODATA)."""
    return (_c("neutron mass energy equivalent in MeV") - _c("proton mass energy equivalent in MeV")
            - _c("electron mass energy equivalent in MeV"))


def q_values_from(binding: Callable[[int, int], float], Z: int, N: int) -> dict[str, float]:
    """{'B-', 'EC', 'A': Q in MeV} from these bindings; nan where a nuclide is off the chart (Z or N below 2) or the
    bindings do not give it."""
    def b(z: int, n: int) -> float:
        if z < 2 or n < 2:
            return NAN
        try:
            return float(binding(z, n))
        except KeyError:
            return NAN
    parent, gap = b(Z, N), _beta_gap()
    return {"B-": b(Z + 1, N - 1) - parent + gap,
            "EC": b(Z - 1, N + 1) - parent - gap,
            "A": b(Z - 2, N - 2) + b(2, 2) - parent}


@lru_cache(maxsize=None)
def _package_q(Z: int, N: int) -> tuple[float, float, float]:
    q = q_values_from(C.binding, Z, N)
    return q["B-"], q["EC"], q["A"]


def q_values(Z: int, N: int) -> dict[str, float]:
    """The package's Q-values of beta-minus, capture (and beta-plus) and alpha, MeV."""
    return dict(zip(STEPS, _package_q(Z, N)))


def predicted_mode(Z: int, N: int) -> str:
    """The mode with the largest positive Q on the package; 'stable' when none is positive."""
    q = {m: v for m, v in q_values(Z, N).items() if v > 0}
    return max(q, key=lambda m: q[m]) if q else "stable"


def observed_mode(Z: int, N: int) -> str | None:
    """The IAEA's first mode, read as 'stable', 'B-', 'EC' (capture and beta-plus) or 'A'; any other mode as the file
    writes it (SF, P, N, ...); None where the file gives no mode."""
    seen = iaea.observed().get((Z, N))
    if seen is None or not seen[0]:
        return None
    return OBSERVED_AS.get(seen[0], seen[0])


def path(Z: int, N: int) -> list[tuple[int, int, str]]:
    """[(Z, N, the package's mode)] from this nucleus, step by step, to one the package holds still."""
    out: list[tuple[int, int, str]] = []
    z, n = Z, N
    while len(out) < MAX_PATH:
        mode = predicted_mode(z, n)
        out.append((z, n, mode))
        if mode not in STEPS:
            break
        dz, dn = STEPS[mode]
        z, n = z + dz, n + dn
    return out


def _measured_nuclei() -> list[tuple[int, int]]:
    return sorted(iaea.ground_states())


def _beta_direction(Z: int, N: int) -> str | None:
    q = q_values(Z, N)
    up = {m: q[m] for m in ("B-", "EC") if q[m] > 0}
    return max(up, key=lambda m: up[m]) if up else None


@lru_cache(maxsize=1)
def _mode_counts() -> Mapping:
    by_mode = {m: {"compared": 0, "matched": 0} for m in COMPARED}
    beta_compared = beta_matched = 0
    for Z, N in _measured_nuclei():
        seen = observed_mode(Z, N)
        if seen not in COMPARED:
            continue
        by_mode[seen]["compared"] += 1
        by_mode[seen]["matched"] += int(predicted_mode(Z, N) == seen)
        if seen in ("B-", "EC"):
            beta_compared += 1
            beta_matched += int(_beta_direction(Z, N) == seen)
    return freeze({"compared": sum(v["compared"] for v in by_mode.values()),
                   "matched": sum(v["matched"] for v in by_mode.values()),
                   "beta_compared": beta_compared, "beta_matched": beta_matched, "by_mode": by_mode})


def mode_counts() -> dict:
    """{'compared', 'matched', 'beta_compared', 'beta_matched', 'by_mode': {mode: {'compared', 'matched'}}} over every
    nucleus with a measured binding whose first IAEA mode is stable, beta-minus, capture or beta-plus, or alpha."""
    c = _mode_counts()
    return {**c, "by_mode": {m: dict(v) for m, v in c["by_mode"].items()}}


def q_scores() -> dict[str, dict]:
    """{mode: {'n', 'median_abs_MeV', 'within_3_sigma'}}: the package's Q against the IAEA's qbm, qec, qa."""
    tables = {"B-": iaea.beta_energies(), "EC": iaea.capture_energies(), "A": iaea.alpha_energies()}
    out = {}
    for mode, table in tables.items():
        diffs, within = [], 0
        for Z, N in _measured_nuclei():
            if (Z, N) not in table:
                continue
            q = q_values(Z, N)[mode]
            if math.isnan(q):
                continue
            val, unc = table[(Z, N)]
            d = abs(q - val)
            diffs.append(d)
            within += int(d <= 3 * (0.0 if math.isnan(unc) else unc))
        out[mode] = {"n": len(diffs), "median_abs_MeV": float(np.median(diffs)), "within_3_sigma": within}
    return out


# ---------------------------------------------------------------- half-lives (borrowed laws on the package's Q)

def borrowed_numbers() -> list[str]:
    """The half-life laws' Settings that are numbers (the rest are forms)."""
    return [s for s in HALF_LIFE_SETTINGS if isinstance(config.get(s), (int, float))]


def alpha_half_life(Z: int, N: int, q: float | None = None) -> float:
    """Gamow's tunnelling (config law_alpha_tunnelling) on the package's Q_alpha (or this q), seconds; inf when Q <= 0.

    The law as read here: R = R(A - 4) + R(4) from nuclear_radius, mu = 4 (A - 4)/A u, v = c sqrt(2Q/mu),
    b = 2 Z_d alpha hbar c / Q, G = sqrt(2 mu Q)/(hbar c) b [arccos sqrt(x) - sqrt(x (1 - x))], x = R/b."""
    assert config.get("law_alpha_tunnelling")
    Q = q_values(Z, N)["A"] if q is None else q
    if not Q > 0:
        return INF
    A, zd = Z + N, Z - 2
    alpha, hbarc = _c("fine-structure constant"), _c("reduced Planck constant times c in MeV fm")
    mu = 4 * (A - 4) / A * _c("atomic mass constant energy equivalent in MeV")
    R = EOT.nuclear_radius(A - 4) + EOT.nuclear_radius(4)
    b = 2 * zd * alpha * hbarc / Q
    x = min(1.0, R / b)
    G = math.sqrt(2 * mu * Q) / hbarc * b * (math.acos(math.sqrt(x)) - math.sqrt(x * (1 - x)))
    v = _c("speed of light in vacuum") * 1e15 * math.sqrt(2 * Q / mu)      # fm/s
    rate = v / (2 * R) * math.exp(-2 * G)
    return math.log(2) / rate if rate > 0 else INF


_GL_X, _GL_W = np.polynomial.legendre.leggauss(96)      # number: quadrature nodes (numerics)


def _fermi_integral(z_daughter: int, w0: float, sign: int) -> float:
    """f = int_1^W0 F(Z', W) p W (W0 - W)^2 dW, F = 2 pi eta / (1 - exp(-2 pi eta)), eta = sign alpha Z' W / p, in
    units of the electron's mass (config law_beta_fermi_integral)."""
    if not w0 > 1:
        return 0.0
    w = 1 + (w0 - 1) * (_GL_X + 1) / 2
    p = np.sqrt(w * w - 1)
    eta = sign * _c("fine-structure constant") * z_daughter * w / p
    x = alphabet.turn() * eta
    with np.errstate(over="ignore"):
        F = np.where(np.abs(x) < 1e-12, 1.0, x / -np.expm1(-x))
    return float(np.sum(_GL_W * F * p * w * (w0 - w) ** 2) * (w0 - 1) / 2)


def _ft() -> float:
    assert config.get("law_beta_fermi_integral")
    return 10.0 ** float(config.get("beta_log_ft"))


def beta_minus_half_life(Z: int, N: int, q: float | None = None) -> float:
    """Sargent's rule t = ft / f on the package's Q_beta- (or this q), seconds; inf when Q <= 0."""
    Q = q_values(Z, N)["B-"] if q is None else q
    if not Q > 0:
        return INF
    f = _fermi_integral(Z + 1, 1 + Q / _c("electron mass energy equivalent in MeV"), +1)
    return _ft() / f if f > 0 else INF


def capture_half_life(Z: int, N: int, q: float | None = None) -> float:
    """Sargent's rule on the package's Q_EC (or this q): capture from the K shell, f_K = 2 pi (alpha Z)^3 q^2 with
    q = Q / m_e, and beta-plus above 2 m_e (Fermi's integral at the daughter's charge, repelled); seconds."""
    Q = q_values(Z, N)["EC"] if q is None else q
    if not Q > 0:
        return INF
    me = _c("electron mass energy equivalent in MeV")
    f = alphabet.turn() * (_c("fine-structure constant") * Z) ** 3 * (Q / me) ** 2
    f += _fermi_integral(Z - 1, 1 + (Q - 2 * me) / me, -1)
    return _ft() / f


@lru_cache(maxsize=None)
def _partial(Z: int, N: int) -> tuple[float, float, float]:
    return beta_minus_half_life(Z, N), capture_half_life(Z, N), alpha_half_life(Z, N)


def partial_half_lives(Z: int, N: int) -> dict[str, float]:
    """{'B-', 'EC', 'A': the package's partial half-life in s} (inf where that mode is closed)."""
    return dict(zip(STEPS, _partial(Z, N)))


def half_life(Z: int, N: int) -> float:
    """The package's half-life, all its open modes together, seconds; inf when the package holds it still."""
    rate = sum(1 / t for t in partial_half_lives(Z, N).values() if math.isfinite(t))
    return 1 / rate if rate > 0 else INF


def _spearman(a: list[float], b: list[float]) -> float:
    ra = np.argsort(np.argsort(a)).astype(float)
    rb = np.argsort(np.argsort(b)).astype(float)
    return float(np.corrcoef(ra, rb)[0, 1])


@lru_cache(maxsize=1)
def _half_life_scores() -> Mapping:
    groups = {"alpha": {"A": alpha_half_life}, "beta": {"B-": beta_minus_half_life, "EC": capture_half_life}}
    out = {}
    for kind, laws in groups.items():
        n = within_1 = within_2 = none = 0
        logs_m, logs_p, misses = [], [], []
        for Z, N in _measured_nuclei():
            hl = iaea.half_lives().get((Z, N))
            seen = observed_mode(Z, N)
            if hl is None or seen not in laws or not hl[0] > 0:
                continue
            measured = hl[0] / hl[2]
            predicted = laws[seen](Z, N)
            n += 1
            if not math.isfinite(predicted):
                none += 1
                continue
            d = math.log10(predicted) - math.log10(measured)
            within_1 += int(abs(d) <= 1)
            within_2 += int(abs(d) <= 2)
            logs_m.append(math.log10(measured))
            logs_p.append(math.log10(predicted))
            misses.append(abs(d))
        out[kind] = {"n": n, "within_1": within_1, "within_2": within_2, "no_prediction": none,
                     "median_decades": float(np.median(misses)), "spearman": _spearman(logs_m, logs_p)}
    return freeze(out)


def half_life_scores() -> dict[str, dict]:
    """{'alpha', 'beta': {'n', 'within_1', 'within_2', 'no_prediction', 'median_decades', 'spearman'}}: the package's
    partial half-life of the measured first mode against the IAEA's (half-life over the mode's branch), in decades;
    a nucleus the package does not let decay that way counts as a miss (no_prediction)."""
    return {k: dict(v) for k, v in _half_life_scores().items()}
