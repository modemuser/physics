"""The electric charge on the generation wheel (run 2899).

The charge commutes with everything neutral in E8, the generation cycle included, so any number of charge factors in a
mass join is one number for the three modes. The neutral direction that reads the modes differently is the circle J
the cycle leaves beside E7 (ONE-632), 0 on the kept mode and +1, -1 on the two others; the wheel's phase delta is the
amount of J in 1 + c P + conj(c) P^-1. The charge ratio 3 of a charged lepton to a down quark, to the power J on the
leptons' masses, is Georgi and Jarlskog's relation (1979): 1, 3, 1/3. That the power is J is a reading: nothing here
builds it. Put in: nothing.
"""
from __future__ import annotations

import math

import numpy as np

from physics.math import alphabet
from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8
GENERATIONS = (("S003", "Q002", "Q001"), ("S004", "Q004", "Q003"), ("S035", "Q007", "Q005"))   # e u d, mu c s, tau t b


@tick_cache()
def _charge() -> np.ndarray:
    """ad of the charge on the 248: diagonal, each root's charge"""
    from physics.math import counts, e8
    from physics.modem import kind as P
    q = np.zeros(counts.DIMENSION)
    q[:len(e8.ROOTS)] = [float(P.particle(r).charge) for r in e8.ROOTS]
    return np.diag(q)


@tick_cache()
def _circle() -> np.ndarray:
    """ad of J, the centre of what the cycle fixes, scaled to 0, 1, 2 in size"""
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    Z = S._ad_of(M._centre()[:, 0])
    return Z * 2 / np.abs(np.linalg.eigvals(Z)).max()


def _object(name: str) -> np.ndarray:
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    return M._cycle()[0] if name == "cycle" else S._ad_of(S.join(name))


def charge_commutes_with(names: tuple[str, ...]) -> bool:
    Q = _charge()
    return all(np.allclose(Q @ X, X @ Q) for X in map(_object, names))


def _values(A: np.ndarray, name: str) -> tuple[complex, ...] | None:
    """A's value on each of the family's cycle modes, the same for every colour; None if a mode is not kept"""
    from physics.observer.particles import mode_apart as M
    got = set()
    for rs in M._by_colour(name).values():
        V = M._modes(rs)
        G = V.conj().T @ A @ V
        if not np.allclose(A @ V, V @ np.diag(np.diag(G)), atol=TOL):
            return None
        got.add(tuple((round(x.real, 6) + alphabet.i() * round(x.imag, 6)) for x in np.diag(G)))
    return got.pop() if len(got) == 1 else None


def charge_on_modes_is_one_number(name: str) -> bool:
    v = _values(_charge(), name)
    return v is not None and len(set(v)) == 1


def circle_on_modes(name: str) -> tuple[int, ...] | None:
    """J on (kept, omega, conj omega); ad J is real and antisymmetric, so its values are i times these"""
    v = _values(_circle(), name)
    return None if v is None else tuple(int(round(x.imag)) for x in v)


def _wheel_values(delta: float) -> np.ndarray:
    return np.array([1 + math.sqrt(2) * math.cos(delta + alphabet.turn() * k / 3) for k in range(3)])


def phase_identity_error() -> float:
    J = np.array([0, 1, -1])
    C = np.array([math.cos(alphabet.turn() * k / 3) for k in range(3)])
    return max(float(np.abs(_wheel_values(d) - (1 + math.sqrt(2) * math.cos(d) * C
                                                - math.sqrt(2) * math.sin(d) * math.sqrt(3) / 2 * J)).max())
               for d in np.linspace(0, 1, 11))


def charge_ratio() -> float:
    """the charged lepton's charge over the down quark's, from the exact charges"""
    from physics.modem import kind as P
    from physics.observer.particles import mode_apart as M
    L, q = (P.particle(next(iter(M._by_colour(n).values()))[0]).charge for n in ("L", "Q_down"))
    return float(L / q)


def _tau_e_mu() -> tuple[int, int, int]:
    """J on the modes ordered tau, electron, muon: the wheel at the leptons' phase, heaviest, lightest, middle; J's
    overall sign is the cycle's sense, taken so that the electron reads +1"""
    from physics.observer.particles import extended_koide as EK
    m = _wheel_values(EK.machine("leptons")[0]) ** 2
    lo, mid, hi = (int(k) for k in np.argsort(m))
    J = circle_on_modes("L")
    assert J is not None
    return J[hi] * J[lo], J[lo] * J[lo], J[mid] * J[lo]


def georgi_jarlskog_factors() -> tuple[float, float, float]:
    """(charge ratio) to the power J on tau, electron, muon: what turns them into b, d, s"""
    a, b, c = _tau_e_mu()
    r = charge_ratio()
    return r ** a, r ** b, r ** c


def down_ratios() -> tuple[float, float]:
    from physics.observer.particles import extended_koide as EK
    e, mu, tau = sorted(_wheel_values(EK.machine("leptons")[0]) ** 2)
    ft, fe, fm = georgi_jarlskog_factors()
    return mu * fm / (e * fe), tau * ft / (mu * fm)


def down_hits() -> bool:
    from physics.observer.particles import phase_power as PP
    return all(lo <= x <= hi for x, (lo, hi) in zip(down_ratios(), PP.window("down")))


def report() -> str:
    from physics.observer.particles import phase_power as PP
    (a0, a1), (b0, b1) = PP.window("down")
    x, y = down_ratios()
    return (f"the leptons' ratios with the charge ratio 3 to the power J: m_s/m_d = {x:.2f} ({a0:.1f}-{a1:.1f}), "
            f"m_b/m_s = {y:.2f} ({b0:.1f}-{b1:.1f})")


def exceptions_to_less_charge_is_heavier() -> tuple[str, ...]:
    """pairs of one generation (PDG, quoted scales) in which the smaller |charge| is the lighter"""
    from physics.data import pdg
    names = (("electron", 3), ("up type", 2), ("down type", 1))
    out = []
    for n, ids in enumerate(GENERATIONS, 1):
        m = [pdg.mass(i).value for i in ids]
        for i in range(3):
            for j in range(i + 1, 3):
                if m[i] > m[j]:
                    out.append(f"generation {n}: {names[i][0]} over {names[j][0]}")
    return tuple(out)


def report_order() -> str:
    x = exceptions_to_less_charge_is_heavier()
    return f"of 9 pairs {9 - len(x)} follow the rule; not: {'; '.join(x)} (and the neutrinos, charge 0, are the lightest)"
