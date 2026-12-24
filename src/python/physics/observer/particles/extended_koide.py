"""The extended Koide formula (run 2893).

On the lifted wheel any real cycle-invariant block scales the cycle-fixed mode alone (ONE-627), so every sector's
masses take one form:

    sqrt(m_k) = A f_k (1 + sqrt2 cos(delta + 2 pi k / 3)),   f_0 = f, f_1 = f_2 = 1.

Two kinds of angle stand in it. 2 pi k / 3 is a fraction of a TURN: the eigenvalues of the generation cycle P (order
3), omega = (-1 + i sqrt3)/2, algebraic, a count of the machine's cycle with no pi as a number. delta is laid as an
ARC: the electrons' 2/9 radian, e^(2i/9) not algebraic, a fraction turned into an angle by the modem (the
projection). Brannen's neutrino shift pi/12 (2006) is a turn fraction, 1/24 of a turn, the angle of a cycle of
order 24 (24 is a degree of E8; a lead, not built).

Three numbers fit any three masses: the fit of (delta, f^2) is a guide. The targets use the (delta, f) the machine
has built: leptons (2/9, 1), ONE-623; up quarks (2/9 by the sum join, ONE-624; f = 0, E8's up Yukawa kills the
fixed mode, ONE-623); down quarks (650/2601, ONE-624; f^2 of exp(ad Phi), ONE-627). The owner's forward-and-back
walk on the circle: a - a q + a q^2 - ... -> a/(1+q). Put in: nothing.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TURN_FRACTION_BRANNEN = Fraction(1, 24)  # number: pi/12 as a fraction of a turn (published relative, Brannen 2006)


def lam(delta: float) -> list[float]:
    return [1 + math.sqrt(2) * math.cos(delta + alphabet.turn() * k / 3) for k in range(3)]


def masses(delta: float, f2: float) -> list[float]:
    """the three masses (scale 1), sorted; the cycle-fixed mode k = 0 carries f^2"""
    l = lam(delta)
    return sorted([f2 * l[0] ** 2, l[1] ** 2, l[2] ** 2])


def _ratios(m: list[float]) -> tuple[float, float]:
    return (m[1] / m[0] if m[0] > 1e-12 * m[2] else math.inf), m[2] / m[1]


def measured(sector: str, scale: str = "common") -> list[float]:
    if sector == "leptons":
        from physics.data import pdg
        return sorted(pdg.mass(x).value for x in ("S003", "S004", "S035"))
    from physics.observer.particles import quark_angle as QA
    return sorted(QA.triple(sector, scale).masses)


def _fixed_is_lightest(sector: str) -> bool:
    return sector == "up"


def fit(sector: str, scale: str = "common") -> tuple[float, float]:
    """a guide: (delta, f^2) that return the measured triple; the two modes off the fixed one carry the lighter
    pair (leptons, down) or the heavier pair (up)"""
    from scipy.optimize import brentq
    m = measured(sector, scale)
    up = _fixed_is_lightest(sector)
    pair = m[2] / m[1] if up else m[1] / m[0]
    g = lambda d: (lambda l: (max(l[1], l[2]) / min(l[1], l[2])) ** 2)(lam(d)) - pair
    d = brentq(g, 1e-6, alphabet.half_turn() / 12 - 1e-9)
    l = lam(d)
    lo, hi = sorted((l[1] ** 2, l[2] ** 2))
    f2 = (m[0] / m[1]) * lo / l[0] ** 2 if up else (m[2] / m[1]) * hi / l[0] ** 2
    return d, f2


def fit_miss(sector: str) -> float:
    d, f2 = fit(sector)
    a, b = _ratios(masses(d, f2))
    m = measured(sector)
    return max(abs(a / (m[1] / m[0]) - 1), abs(b / (m[2] / m[1]) - 1))


def lepton_ratio_miss() -> float:
    a, b = _ratios(masses(2 / 9, 1.0))  # number: Brannen's phase, published
    m = measured("leptons")
    return max(abs(a / (m[1] / m[0]) - 1), abs(b / (m[2] / m[1]) - 1))


def walk(a: float, q: float, n: int) -> list[float]:
    """the partial sums of a - a q + a q^2 - ...: forward, a bit back, forward, ..."""
    out, s, step = [], 0.0, a
    for i in range(n):
        s += step if i % 2 == 0 else -step
        out.append(s)
        step *= q
    return out


def machine(sector: str) -> tuple[float, float]:
    """the (delta, f^2) the machine has built so far"""
    if sector == "leptons":
        return 2 / 9, 1.0  # number: Brannen's phase, published
    from physics.observer.particles import quark_phase as QP
    if sector == "up":
        return float(QP.rule_phases()["up"][1]), 0.0
    from physics.observer.particles import group_lift as GL
    return float(QP.rule_phases()["down"][1]), GL.heaviest_factor("down")


def hits(sector: str) -> bool:
    from physics.observer.particles import phase_power as PP
    return all(lo <= x <= hi for x, (lo, hi) in zip(_ratios(masses(*machine(sector))), PP.window(sector)))


def report(sector: str) -> str:
    from physics.observer.particles import phase_power as PP
    d, f2 = machine(sector)
    r = _ratios(masses(d, f2))
    (a0, a1), (b0, b1) = PP.window(sector)
    fc, fq = fit(sector, "common"), fit(sector, "quoted")
    out = (f"{sector} at the machine's (delta, f^2) = ({d:.4f}, {f2:.4f}): ratios {r[0]:.2f}, {r[1]:.2f} against "
           f"{a0:.1f}-{a1:.1f}, {b0:.1f}-{b1:.1f}; the fit (a guide): one scale ({fc[0]:.4f}, {fc[1]:.3g}), quoted "
           f"scales ({fq[0]:.4f}, {fq[1]:.3g})")
    if sector == "down":
        g = _ratios(masses((2 / 9) / math.sqrt(2), 2.0))  # number: Brannen's phase, published
        out += (f"; guide, the wheel's sqrt2 twice (the walk 2/9 - (2/9)(sqrt2 - 1) + ... = (2/9)/sqrt2, f^2 = 2): "
                f"{g[0]:.2f}, {g[1]:.2f}, neither sqrt2 built")
    return out


def _splittings_ratio(m: list[float]) -> float:
    return (m[2] ** 2 - m[1] ** 2) / (m[1] ** 2 - m[0] ** 2)


def neutrino_target() -> tuple[float, float, float]:
    """(Delta m^2_32 / Delta m^2_21, low, high at 2 sigma), normal ordering, PDG S067"""
    from physics.data import pdg
    p = pdg.pmns("normal")
    a, b = p["dm2_32"], p["dm2_21"]
    ea = max(a.error_positive or 0, a.error_negative or 0)
    eb = max(b.error_positive or 0, b.error_negative or 0)
    r = a.value / b.value
    e = r * math.hypot(ea / a.value, eb / b.value)
    return r, r - 2 * e, r + 2 * e


def neutrino_ratio(delta: float, f2: float = 1.0) -> float:
    return _splittings_ratio(masses(delta, f2))


def neutrinos_hit() -> bool:
    _, lo, hi = neutrino_target()
    return lo <= neutrino_ratio(*machine("leptons")) <= hi


def neutrino_needed(f2: float = 1.0) -> list[tuple[float, float]]:
    """a reading: the phases in [0, 2 pi / 3) where the ratio is in its window at f^2"""
    _, lo, hi = neutrino_target()
    ds = np.linspace(0, alphabet.turn() / 3, 200001)[:-1]  # number: a grid
    ok = np.array([lo <= neutrino_ratio(float(d), f2) <= hi for d in ds])
    runs, start = [], None
    for d, k in zip(ds, ok):
        if k and start is None:
            start = d
        if not k and start is not None:
            runs.append((float(start), float(d)))
            start = None
    return runs


def report_neutrinos() -> str:
    r, lo, hi = neutrino_target()
    d, f2 = machine("leptons")
    b = 2 / 9 + alphabet.turn() * float(TURN_FRACTION_BRANNEN)  # number: Brannen's phase, published
    need = ", ".join(f"[{a:.4f}, {c:.4f}]" for a, c in neutrino_needed())
    return (f"neutrinos: Delta m^2_32 / Delta m^2_21 = {r:.2f} ({lo:.2f}-{hi:.2f}); at the doublet's (2/9, 1) "
            f"{neutrino_ratio(d, f2):.1f}; Brannen's 2/9 + 1/24 turn: {neutrino_ratio(b):.2f}; phases with f = 1 in "
            f"the window: {need} (a reading)")


def _mass_matrix(sector: str) -> np.ndarray:
    import cmath

    from physics.observer.particles import compound_masses as CM
    from physics.observer.particles import group_lift as GL
    from physics.observer.particles import lifted_wheel as LW
    d, _ = machine(sector)
    lefts, _ = LW._basis(sector)
    PL = LW._restricted(list(lefts))
    c = math.sqrt(float(CM.amplitude_squared())) * cmath.exp(alphabet.i() * d)
    B = LW.yukawa("up") if sector == "up" else GL.mass_block("down")
    return B @ (np.eye(3) + c * PL + np.conj(c) * np.linalg.inv(PL))


def ckm() -> np.ndarray:
    """|V_ij| = |<left eigenvector of the up mass i, W's bracket on that of the down mass j>|, each ordered by mass
    (rows u c t, columns d s b), from E8's blocks on the wheel at the machine's phases. The W's bracket carries signs
    of its own (corrected in run 2896: the first version compared bare basis vectors)"""
    out = []
    for s in ("up", "down"):
        _, sv, vh = np.linalg.svd(_mass_matrix(s))
        order = np.argsort(sv)
        out.append(vh[order])
    vu, vd = out
    return np.abs(vu @ w_bracket() @ vd.conj().T)


def w_bracket() -> np.ndarray:
    """ad E_W from the left down quarks to the left up quarks of the same colour, one row a generation"""
    from physics.observer.particles import lifted_wheel as LW
    ups, downs = LW._basis("up")[0], LW._basis("down")[0]
    (w,) = {tuple(int(x) for x in np.array(u) - d) for u, d in zip(ups, downs)}
    ad = LW._ad(w)
    return np.array([[ad[LW._idx(u), LW._idx(d)] for d in downs] for u in ups])


def w_commutes_with_the_cycle() -> bool:
    from physics.observer.particles import lifted_wheel as LW
    pu, pd = (LW._restricted(list(LW._basis(s)[0])) for s in ("up", "down"))
    return bool(np.allclose(pu @ w_bracket(), w_bracket() @ pd))


def mixing_is_a_permutation() -> bool:
    v = ckm()
    return bool(np.allclose(np.sort(v, axis=1), [[0, 0, 1]] * 3, atol=1e-6) and np.allclose(v.sum(axis=0), 1, atol=1e-6))


def pairing() -> tuple[str, ...]:
    """the down quark each of u, c, t is paired with most by the W"""
    return tuple("dsb"[int(k)] for k in np.argmax(ckm(), axis=1))


def measured_pairing() -> tuple[str, ...]:
    from physics.data import pdg
    return tuple("dsb"[max(range(3), key=lambda j: row[j].value)] for row in pdg.ckm_review("fit"))


def report_pairing() -> str:
    return (f"u, c, t paired with {', '.join(pairing())} against {', '.join(measured_pairing())}: the up quarks' mode "
            f"the cycle keeps is the lightest (f about 0), the down quarks' the heaviest, and the W joins the two")


def cabibbo_target() -> tuple[float, float, float]:
    from physics.data import pdg
    v = pdg.ckm_review("fit")[0][1]
    e = max(v.error_positive or 0, v.error_negative or 0)
    return v.value, v.value - 2 * e, v.value + 2 * e


def cabibbo_hits() -> bool:
    _, lo, hi = cabibbo_target()
    return lo <= ckm()[0][1] <= hi


def report_cabibbo() -> str:
    v, lo, hi = cabibbo_target()
    return (f"|V_us| = {ckm()[0][1]:.4f} against {v:.5f} ({lo:.5f}-{hi:.5f}); |V| from E8's blocks "
            f"{np.round(ckm(), 4).tolist()}: blocks that respect the cycle share the cycle's eigenbasis")
