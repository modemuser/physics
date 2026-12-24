"""The full turn is one shared object (the owner, 15 Dec; run 2596).

The observer's part of tests/math/test_turn.py (18 Dec: math reads nothing of physics, and a test that reads the
observer stands under tests/observer); the math stays in tests/math/test_turn.py."""
from __future__ import annotations

import cmath
import math
import sys
from fractions import Fraction
from typing import Callable

import numpy as np

from physics.math import alphabet as A
from physics import config
from physics.tests.targets import run_module
from physics.tests.math.test_turn import turn_reads


def test_the_modems_continuous_power() -> None:
    """S^u = sum_j P_j e^(i turn j u/DAY): u = 0 is 1, u = 1 is S, u = DAY is 1 (the counted day read as
    e^(i turn) = 1); each projector P_j carries the angle turn j/DAY a tick, S P_j = e^(i turn j/DAY) P_j."""
    from physics.math.counts import DAY
    from physics.observer.particles import anomalous_moment as AM
    from physics.modem.screen import feynman
    S = feynman.signed_tick(DAY).astype(complex)
    one = np.eye(len(S))
    assert np.abs(AM.continuous_power(0) - one).max() < 1e-12
    assert np.abs(AM.continuous_power(1) - S).max() < 1e-12
    assert np.abs(AM.continuous_power(DAY) - one).max() < 1e-12
    T = A.turn()
    P = AM.tick_projectors()
    assert np.abs(sum(P) - one).max() < 1e-12
    for j, Pj in enumerate(P):
        assert np.abs(S @ Pj - cmath.exp(1j * T * j / DAY) * Pj).max() < 1e-12, j


# ---------------------------------------------------------------- the cascade

def _power_laws() -> dict[str, tuple[Callable[[], float], int]]:
    """law -> (its value, the power of the turn it carries): -1 moves as 1/turn, +1 as turn."""
    from physics.observer import si
    from physics.modem import translation
    from physics.modem.translation import screening, unification
    from physics.observer.particles import pmns_guesses as G, pmns_turn, quark_angle
    from physics.observer.spacetime import horizons
    from physics.observer.matter.thermo import information
    M, a, H, E = Fraction(3), 0.5, 2.0, 0.25
    kappa = float(translation.surface_gravity(M))

    def from_share(s: float) -> float:                   # the temperature a share 1/(e^(E/T) + 1) carries
        return E / math.log(1 / s - 1)

    def hawking_bit() -> float:
        (row,) = [r for r in information.consistency_table(M_horizon=1.0) if r["id"] == "H-028"]
        return row["eps_value"]

    def pmns_complementarity_turn() -> float:            # theta_12 of the guess + turn/DAY, less theta_12
        c, _ = pmns_turn.complementarity()
        return c - math.asin(math.sqrt(G.angles(pmns_turn.guess_matrix())["s12"]))

    def running(f: Callable[[float], float], at: float, base: float) -> Callable[[], float]:
        return lambda: f(at) - base                    # the running part, b0 ln(mu/mu0)/turn

    m = unification.Meeting(1, 2, Fraction(1, 3), Fraction(1), (Fraction(1),) * 3, (Fraction(1),) * 3)
    return {
        "si.value('hbar') = h/turn": (lambda: si.value("hbar"), -1),
        "horizons.hawking_temperature": (lambda: horizons.hawking_temperature(M), -1),
        "horizons.unruh_temperature": (lambda: horizons.unruh_temperature(a), -1),
        "horizons.gibbons_hawking_temperature": (lambda: horizons.gibbons_hawking_temperature(H), -1),
        "horizons.thermal_share": (lambda: from_share(horizons.thermal_share(E, kappa)), -1),
        "horizons.reader_temperature": (lambda: horizons.reader_temperature(kappa), -1),
        "translation.horizon_mode_share": (lambda: from_share(translation.horizon_mode_share(E, kappa)), -1),
        "translation.temperature": (lambda: float(translation.temperature(M)) / A.half_turn(), -1),
        "information.consistency_table H-028 (ln 2 kappa/turn)": (hawking_bit, -1),
        "screening.strong_inverse_coupling (b0 ln/turn)":
            (lambda: screening.strong_inverse_coupling(91.0, 10.0, 0.0, thresholds=(), light=3), -1),
        "quark_angle.inverse_alpha_s (b0 ln/turn)":
            (lambda: quark_angle.inverse_alpha_s(2000.0, (), anchor=(1000.0, 0.0)), -1),
        "unification.mass_at: ln(M/M_Z) = turn t": (lambda: math.log(unification.mass_at(m, 1.0)), +1),
        "pmns_guesses.rotation: the angle turn theta": (lambda: math.acos(G.rotation(0, 1, 0.05, 0.0)[0, 0].real), +1),
        "pmns_guesses.rotation: the phase turn psi": (lambda: -cmath.phase(G.rotation(0, 1, 0.05, 0.05)[0, 1]), +1),
        "pmns_turn.complementarity: the turn's thirtieth": (pmns_complementarity_turn, +1),
    }


def test_the_cascade_every_full_turn_follows_the_one_turn() -> None:
    """Under config.override(turn=other) each law moves as turn^p (p = -1 or +1); Schwinger's read-out
    a_2 = r + (DAY/turn) sum_k y_k e^(i turn k/60) follows the turn in its prefactor and in its roots of unity.
    A law that does not follow keeps a private turn: named."""
    from physics.math.counts import DAY
    from physics.observer.particles import anomalous_moment as AM
    laws = _power_laws()
    T0 = A.turn()
    other = T0 * 3 / 2
    base = {k: f() for k, (f, _) in laws.items()}
    e = AM.lines()["e"][0]
    r, y = AM.one_loop_modem(e, AM.return_period(e)[0])

    def schwinger(T: float) -> complex:
        return float(r) + DAY / T * sum(float(c) * cmath.exp(1j * T * k / AM.ORDER) for k, c in enumerate(y))
    s0 = AM.one_loop_modem_value(e, AM.return_period(e)[0])
    with config.override(turn=other):
        moved = {k: f() for k, (f, _) in laws.items()}
        s1 = AM.one_loop_modem_value(e, AM.return_period(e)[0])
    private = [k for k, (_, p) in laws.items() if abs(moved[k] / base[k] / (other / T0) ** p - 1) > 1e-12]
    if abs(s0 - schwinger(T0)) > 1e-12 * abs(s0) or abs(s1 - schwinger(other)) > 1e-12 * abs(s1):
        private.append("anomalous_moment.one_loop_modem_value")
    assert private == [], f"a private turn in: {private}"
    assert A.turn() == T0


def _fraction_laws() -> dict[str, tuple[Callable[[], float], int]]:
    """law -> (its value, the power of the turn it carries) for the laws whose pi is a half, a quarter or an eighth of
    the turn (run 2598), and for one law in which the turns cancel (power 0)."""
    import cmath as cm
    from physics.observer import pipeline
    from physics.math import units
    from physics.observer.atoms import on_the_net
    from physics.modem.demodulation import numbers
    from physics.modem import projection
    from physics.modem.translation import screening
    from physics.observer.nuclei import day_split
    from physics.observer.particles import pmns_guesses as G
    from physics.observer.spacetime import gravity, horizons, net
    from physics.observer.matter.thermo import modem_information as MI
    m = 0.4

    def green_at_origin() -> float:
        return float(gravity.net_green_box(8)[net.box(8).origin])
    return {
        "config mass_angle = turn/8": (lambda: config.get("mass_angle"), +1),
        "config g = turn/8": (lambda: config.get("g"), +1),
        "config electric_coupling = turn/8": (lambda: config.get("electric_coupling"), +1),
        "pipeline.Viewpoint().angle_b = turn/16": (lambda: pipeline.Viewpoint().angle_b, +1),
        "projection.lam_from_theta(0) = turn/8": (lambda: projection.lam_from_theta(0.0), +1),
        "gravity.net_green_box: (1 - P) G = (turn/4) delta": (green_at_origin, +1),
        "gravity.walk_turn_back_clock: the band edge m (1 + 1/N) = turn/2":
            (lambda: m * (1 + 1 / gravity.walk_turn_back_clock(m)), +1),
        "pmns_guesses.pdg_matrix: delta in half turns": (lambda: -cm.phase(G.pdg_matrix(0.3, 0.5, 0.02, 0.3)[0, 2]), +1),
        "screening.pair_screening: alpha/(3 pi)": (lambda: screening.pair_screening(1e4, 1.0, 1.0, 0.01), -1),
        "units.parsec_m: (648000/pi) au": (units.parsec_m, -1),
        "numbers.proton_electron_ratio: 6 pi^5": (numbers.proton_electron_ratio, +5),
        "day_split.watson_fcc: pi^-4": (day_split.watson_fcc, -4),
        "on_the_net.watson_g0: pi^-3": (on_the_net.watson_g0, -3),
        "horizons.area_coefficient: eta = 1/4 at any turn": (lambda: horizons.area_coefficient(Fraction(1)), 0),
        "modem_information.hole_nats: 4 pi N^2 alpha_G": (lambda: MI.hole_nats(1e3), +1),
    }


def test_the_cascade_half_quarter_and_eighth_turns_follow_the_one_turn() -> None:
    """Under config.override(turn=other) each law whose pi is a fraction of the turn moves as turn^p: the mass angle and
    the couplings given in config as an eighth of the turn move with it (kind unchanged); the half turns of the QED
    running, the band edge, the PMNS phase, the parsec, the Watson integrals and 6 pi^5 move as their powers; the
    horizon's eta = 1/4 does not move (its turns cancel: T = kappa/turn against dA = pi d(A/pi))."""
    laws = _fraction_laws()
    T0 = A.turn()
    other = T0 * 3 / 2
    base = {k: f() for k, (f, _) in laws.items()}
    with config.override(turn=other):
        moved = {k: f() for k, (f, _) in laws.items()}
    private = [k for k, (_, p) in laws.items() if abs(moved[k] / base[k] / (other / T0) ** p - 1) > 1e-12]
    assert private == [], f"a private turn in: {private}"
    assert A.turn() == T0 and config.get("mass_angle") == math.pi / 4


def test_the_chronons_i() -> None:
    """A chronon is a quaternion: its units 1, e_x, e_y, e_z multiply as Hamilton's (whole numbers), the same table as
    the walk's quaternion on the four links (observer.quantum.walk, modem.translation.walk_spin). Its i is its first unit with square -1,
    e_x, read in the chronon's complex form q = (q0 + q1 i) + (q2 + q3 i) j as the complex number q0 + q1 i;
    i^2 = -1, and the form is multiplicative on the complex slice span(1, e_x)."""
    import sympy as sp
    from physics.modem.translation import walk_spin
    from physics.observer.quantum import walk
    one, ex, ey, ez = A.CHRONON_UNITS
    minus = tuple(-c for c in one)
    assert A.chronon_product(ex, ex) == A.chronon_product(ey, ey) == A.chronon_product(ez, ez) == minus
    assert A.chronon_product(ex, ey) == ez and A.chronon_product(ey, ex) == tuple(-c for c in ez)
    for a in A.CHRONON_UNITS:
        for b in A.CHRONON_UNITS:
            want = np.array(A.chronon_product(a, b), dtype=float)
            assert (walk._qmul(np.array(a, float), np.array(b, float)) == want).all()
            assert (walk_spin._qmul(np.array(a, float), np.array(b, float)) == want).all()
    i = A.i()
    assert isinstance(i, complex) and i.real == 0 and i * i == -1 and i ** 4 == 1
    assert i == complex(*ex[:2])

    def form(q: tuple) -> complex:
        return complex(q[0], q[1])
    for p in ((1, 2, 0, 0), (-3, 1, 0, 0), (0, 1, 0, 0)):
        for q in ((2, -5, 0, 0), (0, 1, 0, 0), (4, 0, 0, 0)):
            assert form(A.chronon_product(p, q)) == form(p) * form(q)
    assert A.i_exact() ** 2 == -1 and complex(A.i_exact()) == i
    assert sp.simplify(A.i_exact() - sp.sqrt(-1)) == 0


# The machine side: E8 and its series (math side), the machine, E9's stack, the machine side of particles (the names
# of the roots; physics.sides), and the two sheets' storey numbers (unskew.own_numbers, machine_sheet).
MACHINE_EXTRA = ("physics.observer.sheets.unskew", "physics.observer.sheets.machine_sheet")


# (module, function) -> why the machine leans on the continuum there. The allowlist is a result.
STOREY_ALLOWLIST: dict[tuple[str, str], str] = {
    ("physics.math.e8.bracket", "best_annihilation"):
        "the meeting's angle theta in U = exp(i theta Omega) is a real number the bracket does not fix: the scan covers "
        "one period of U, a fraction of the turn only through the turn",
    ("physics.math.e8.bracket", "cardy_ratio"):
        "Cardy's and Rademacher's leading term exp(4 pi sqrt(Delta x)) is the continuum's asymptotic, read on the "
        "observer's side to compare the counted grades with it",
    ("physics.math.e8.series", "_continuum_angle"):
        "above E9 the Coxeter element's unit-circle eigenvalues are Salem conjugates that no clock returns: their angle "
        "is a real number, a fraction of the turn only through the turn",
    ("physics.modem.stack.forward_turn", "tick_turn"):
        "an angle measured in a plane of the tick is read in ticks: a fraction of the turn only through the turn",
    ("physics.modem.stack.handed_angle", "signed_angle"):
        "an angle measured between two parts of a root is read in half turns, a fraction of the turn only through the turn",
    ("physics.observer.sheets.unskew", "_Parser.atom"): "reads the written pi of a sheet's formula as the half turn",
    ("physics.observer.sheets.unskew", "_kind"): "a written number is transcendental when it carries the turn's pi or e",
    ("physics.observer.sheets.unskew", "audit"): "caches the audit of the written formulas on the turn (their pi reads the turn)",
    ("physics.observer.sheets.machine_sheet", "value"): "reads the written pi and e of a sheet's formula",
    ("physics.observer.sheets.machine_sheet", "conductor"): "reads a written cosine's argument as a fraction of the turn",
    ("physics.observer.sheets.machine_sheet", "transcendental"): "a written number is transcendental when it carries the turn or e",
}


def machine_modules() -> dict[str, str]:
    from physics import sides
    return {m: p for m, p in sides.modules().items()
            if m.startswith(("physics.math.e8", "physics.machine", "physics.modem.stack")) or m in MACHINE_EXTRA
            or (m.startswith("physics.math.kind") and sides.side(m) in ("math", "machine"))}


def test_the_machine_reads_no_turn_and_no_e() -> None:
    """No module of the machine side reads the turn, pi or e (they enter at the modem), except where it is listed in
    STOREY_ALLOWLIST with its reason; no entry is stale."""
    found: dict[tuple[str, str], list[int]] = {}
    for m, p in machine_modules().items():
        for fn, line in turn_reads(open(p).read()):
            found.setdefault((m, fn), []).append(line)
    unlisted = sorted(f"{m}.{fn}: lines {ls}" for (m, fn), ls in found.items() if (m, fn) not in STOREY_ALLOWLIST)
    stale = sorted(f"{m}.{fn}" for (m, fn) in STOREY_ALLOWLIST if (m, fn) not in found)
    assert unlisted == [] and stale == [], "\n".join(["read the turn:"] + unlisted + ["stale:"] + stale)
    assert all(r.strip() for r in STOREY_ALLOWLIST.values())


def test_the_machines_numbers_do_not_move_with_the_turn() -> None:
    """Under another turn the machine's numbers stay: the Coxeter plane's radii (math.e8.lattice, modem.modulation.two_ticks), the
    diagrams' largest eigenvalues 2 cos(turn/2h) (math.e8.first_numbers), the Coxeter element's smallest angle as a
    fraction of the day up to E9 (math.e8.series), the storeys' own numbers with their clock cosines (unskew.own_numbers)."""
    from physics.observer.sheets import unskew
    from physics.math.e8 import first_numbers as F, lattice, series as S
    from physics.modem.modulation import two_ticks

    def read() -> list:
        return ([lattice.coxeter_orbit_radii(), two_ticks.coxeter_radii(two_ticks.fused_in_tick_order())]
                + [float(F.largest_eigenvalue(n)) for n in range(1, 9)]
                + [S.spectral(n) for n in range(4, 10)] + [unskew.own_numbers(n) for n in (3, 4, 8)])
    base = read()
    with config.override(turn=A.turn() * 3 / 2):
        moved = read()
    assert moved == base


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
