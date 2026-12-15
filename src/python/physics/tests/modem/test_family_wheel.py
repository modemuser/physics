"""The family wheel: is the family triangle, seen from the side, Koide's wheel? (run 2603)

The owner, 15 Dec: "Let's crack this family generation color nut once and for all." The three families and the three
colours are two triangles that coincide in E8 (machine.trinification, run 2600); seen from the side, through the
modem's projection, they differ (modem.families_from_the_side, run 2602).

The target is Koide's law in Brannen's form, sqrt m_k = A (1 + r cos(delta + k turn/3)), k = 0, 1, 2: r^2 = 2 is
Koide's Q = 2/3, and the charged leptons' delta is close to 2/9 radian. Three corners equally spaced on a circle of
radius r round a centre at distance one, read along one axis, give three different lengths: a triangle seen from the
side. The chapter:

  1. The centre. Family j's left roots are x + lambda_j, the centre x off the family plane and the same for the three
     families; the colour triangle likewise (y + mu_c).
  2. The law of a reading. A reading along an axis a, g_j = <x + lambda_j, a>, has Brannen's form with A = <x, a>,
     r^2 = |lambda|^2 |P_F a|^2 / A^2 and cos 3 delta = sign(A) sqrt6 sum d^3/(sum d^2)^(3/2); Koide's 45 degrees to
     (1, 1, 1) is E8's |P_F a| = 2 |a_x|.
  3. The candidates, each once: theta, the hypercharge direction, the screen's and the window's parts of both, the
     seesaw's E; colour on the same readings.
  4. The phase and one round against the measured masses (particles.measured), a target only.

Run: python -m physics.tests.modem.test_family_wheel
"""
from __future__ import annotations

import sys

from typing import Callable

import numpy as np
import sympy as sp

from physics import alphabet, observer
from physics.machine.tick import DAY
from physics.modem import family_wheel as FW
from physics.modem import families_from_the_side as FS
from physics.modem import projection as PR
from physics.particles import quark_angle as QA

PHI = FS.golden()
LEFT_KINDS = ("Q", "u^c", "e^c", "d^c", "L")
EXPECTED_FAILURES: dict[str, str] = {}


def expected_failure(reason: str) -> Callable[[Callable[[], None]], Callable[[], str]]:
    """Mark a target the package does not reach: the body states the target and must fail; the mark carries the reason.
    A body that passes raises, so an expected failure that turns into a pass is seen (as tests/spacetime/test_horizons)."""
    def wrap(fn: Callable[[], None]) -> Callable[[], str]:
        EXPECTED_FAILURES[fn.__name__] = reason

        def run() -> str:
            try:
                fn()
            except (AssertionError, AttributeError, ImportError, ValueError):
                return "expected failure: " + reason
            raise AssertionError(f"{fn.__name__} passes: remove its expected-failure mark ({reason})")
        run.__name__, run.__doc__ = fn.__name__, fn.__doc__
        return run
    return wrap


def _zero(x) -> bool:
    return sp.simplify(sp.sympify(x)) == 0


# ---- 1. the centre ---------------------------------------------------------------------------------------------------

def test_the_family_triangle_has_one_centre() -> None:
    """Each of family 1's fifteen left roots has partners in families 2 and 3 with the same part off the family plane:
    x + lambda_j, j = 1, 2, 3. |x|^2 = 2 |lambda|^2 (a root is 2, a weight of the 3 is 2/3)."""
    tris = FW.family_triangles()
    assert len(tris) == len(FS.family_roots(1, LEFT_KINDS)) == 15
    lam = FW.weight_norm("family")
    for t in tris:
        assert t.lambdas == tuple(FS.family_weights()[j] for j in (1, 2, 3))
        assert FW.norm(t.centre) == 2 * lam
        assert _zero(FW.inner(t.centre, FS.family_weights()[1]))


def test_the_colour_triangle_has_one_centre() -> None:
    """Family 1's coloured left roots (Q in two weak slots, u^c, d^c) are y + mu_c, c = 0, 1, 2, with one centre y."""
    tris = FW.colour_triangles()
    assert sorted(t.name for t in tris) == ["Q", "Q", "d^c", "u^c"]
    lam = FW.weight_norm("colour")
    for t in tris:
        assert FW.norm(t.centre) == 2 * lam


# ---- 2. the law of a reading -----------------------------------------------------------------------------------------

def test_brannens_invariants_of_a_triple() -> None:
    """For sqrt m_k = 1 + sqrt2 cos(delta + k turn/3) (projection.koide_sqrt_masses): r^2 = 2, Q = (1 + r^2/2)/3 = 2/3,
    the folded phase is delta, and cos^2 of the triple's angle to (1, 1, 1) is 1/(3Q) (Koide's 45 degrees). The same
    (A, r, delta) as quark_angle.koide_parameters (whose r is this r over sqrt2)."""
    d = observer.from_u(observer.THIRDS_U).angle_per_tick
    g = PR.koide_sqrt_masses(d)
    w = FW.wheel(g)
    assert abs(float(w.r2) - 2) < 1e-12 and abs(FW.folded_phase(w) - d) < 1e-12
    assert abs(float(w.Q) - PR.koide_ratio(d)) < 1e-12
    assert abs(float(FW.cos2_to_the_diagonal(g)) - 1 / (3 * float(w.Q))) < 1e-12
    A, r, delta = QA.koide_parameters(g)
    assert abs(A - float(w.A)) < 1e-12 and abs(r * r * 2 - float(w.r2)) < 1e-12 and abs(delta - d) < 1e-12


def test_the_law_of_a_reading() -> None:
    """Along every candidate axis a and for every family triangle: A = <x, a>, r^2 = |lambda|^2 |P_F a|^2 / A^2 exactly
    (where A != 0), and one |cos 3 delta| for every kind on the axis (the phase is P_F a's direction in the plane)."""
    lam = FW.weight_norm("family")
    for name, a in FW.axes().items():
        aF = FW.norm(FW.plane("family") * a)
        c3 = set()
        for t in FW.family_triangles():
            w = FW.wheel(FW.readings(t, a))
            assert _zero(w.A - FW.inner(t.centre, a))
            if not _zero(w.A):
                assert _zero(w.r2 - lam * aF / w.A ** 2), (name, t.name)
            if not _zero(aF):
                c3.add(sp.nsimplify(sp.simplify(w.cos2_3delta)))
        assert len(c3) <= 1, (name, c3)


def test_koides_45_degrees_in_e8s_form() -> None:
    """r^2 = (|lambda|^2/|x|^2) |P_F a|^2 / a_x^2 = |P_F a|^2 / (2 a_x^2), a_x the axis's part along the centre: Koide's
    r^2 = 2 is |P_F a| = 2 |a_x|, the axis leaning at arctan 2 from the centre towards the family plane."""
    for name, a in FW.axes().items():
        for t in FW.family_triangles():
            w = FW.wheel(FW.readings(t, a))
            ax2 = FW.inner(t.centre, a) ** 2 / FW.norm(t.centre)
            if not _zero(ax2):
                assert _zero(w.r2 - FW.norm(FW.plane("family") * a) / (2 * ax2)), (name, t.name)


# ---- 3. the candidates -----------------------------------------------------------------------------------------------

def _phi(x, a, b) -> bool:
    """x == a + b phi, exactly."""
    return _zero(sp.sympify(x) - (sp.Rational(a) + sp.Rational(b) * PHI))


def test_hypercharge_lies_on_the_steady_line() -> None:
    """|P_X b|^2 = (5/6, 0, 0, 0, 0) on (steady, two, three, screen, window): the steady direction has no side, so the
    screen's and the window's parts of b are nothing and give no axis."""
    assert FW.hypercharge_pieces() == {"1": sp.Rational(5, 6), "2": 0, "3": 0, "5:1": 0, "5:2": 0}


def test_hypercharge_gives_no_wheel() -> None:
    """The hypercharge direction b is family-blind and colour-blind: P_F b = P_C b = 0, r = 0 for every triangle."""
    b = FW.axes()["hypercharge"]
    assert _zero(FW.norm(FW.plane("family") * b)) and _zero(FW.norm(FW.plane("colour") * b))
    for t in FW.family_triangles() + FW.colour_triangles():
        assert _zero(FW.wheel(FW.readings(t, b)).r2), t.name


def test_the_seesaw_gives_no_wheel() -> None:
    """The day's energy E = E_even + E_odd (momentum.seesaw) of family j's root is the same for j = 1, 2, 3, every kind:
    r = 0."""
    for t in FW.family_triangles():
        assert len(set(FW.seesaw_readings(t))) == 1, t.name


def test_the_wheels_along_theta() -> None:
    """Along theta (one tick) every reading is a third of a whole number: A in {-4/3, -1/3, 2/3}, r^2 in {1/4, 1, 4},
    cos^2 3 delta = 1 for every kind (two families read alike: the two and one split). Q = (1 + r^2/2)/3 in
    {3/8, 1/2, 1}."""
    th = FW.axes()["theta"]
    ws = [FW.wheel(FW.readings(t, th)) for t in FW.family_triangles()]
    assert {w.A for w in ws} == {sp.Rational(-4, 3), sp.Rational(-1, 3), sp.Rational(2, 3)}
    assert {w.r2 for w in ws} == {sp.Rational(1, 4), 1, 4}
    assert {w.cos2_3delta for w in ws} == {1}
    assert {w.Q for w in ws} == {sp.Rational(3, 8), sp.Rational(1, 2), 1}
    e = FW.wheel(FW.readings(next(t for t in FW.family_triangles() if t.name == "e^c"), th))
    assert (e.A, e.r2) == (sp.Rational(-1, 3), 4)


def test_what_koide_asks_of_theta() -> None:
    """Along theta, r^2 = 2 asks A^2 = |P_F theta|^2/3 = 2/9 = alpha omega at the thirds (the share product); the
    centres' readings are thirds of whole numbers, A^2 in {1/9, 4/9, 16/9}."""
    th = FW.axes()["theta"]
    need = FW.norm(FW.plane("family") * th) / 3
    a, w = alphabet.alpha_omega_from_u(observer.THIRDS_U)
    assert need == sp.Rational(a * w)
    assert {FW.wheel(FW.readings(t, th)).A ** 2 for t in FW.family_triangles()} == \
        {sp.Rational(1, 9), sp.Rational(4, 9), sp.Rational(16, 9)}


def test_the_colours_stay_equal_on_the_day_along_theta() -> None:
    """Over the day each colour's readings along theta add to DAY times its steady part, the same for the three (the
    tick carries the colours into each other)."""
    for t in FW.colour_triangles():
        assert len(set(FW.day_sums(t))) == 1, t.name


def test_the_colours_split_along_theta_at_one_tick() -> None:
    """Exact fact: P_C theta != 0 (|P_C theta|^2 = 2/3), so at one tick along theta the colour triangles read
    r^2 = 4 (Q one weak slot, u^c, d^c) and r^2 = 1 (Q the other slot), cos^2 3 delta = 1."""
    th = FW.axes()["theta"]
    assert FW.norm(FW.plane("colour") * th) == sp.Rational(2, 3)
    ws = sorted((t.name, FW.wheel(FW.readings(t, th)).r2) for t in FW.colour_triangles())
    assert ws == [("Q", 1), ("Q", 4), ("d^c", 4), ("u^c", 4)], ws


@expected_failure("along theta at one tick the colour triangle reads r^2 = 4 or 1: theta has 2/3 on the carrier of "
                  "three, the colour plane; the colours are equal only on the day's sum")
def test_target_equal_colours_on_every_reading() -> None:
    """Target: the three colours are read alike (confinement: no colour is told apart) on every reading that splits the
    families: r_colour = 0 on every axis, theta included."""
    for name, a in FW.axes().items():
        for t in FW.colour_triangles():
            assert _zero(FW.wheel(FW.readings(t, a)).r2), (name, t.name)


def test_the_screen_and_window_axes() -> None:
    """The screen's and the window's parts of theta: colour r = 0 exactly (the colour plane is the carrier of three);
    |P_F a|^2 = 4/15 on both; every kind cos^2 3 delta = 5/32; r^2 = 40 for the kinds of the 10 (Q, u^c, e^c, A = -1/15)
    and for the 5bar (d^c, L) r^2 = 40(13 - 3 phi)/121 on the screen, 40(10 + 3 phi)/121 on the window."""
    fives = {"screen theta": (sp.Rational(520, 121), sp.Rational(-120, 121)),
             "window theta": (sp.Rational(400, 121), sp.Rational(120, 121))}
    for name in FW.SIDE_AXES:
        a = FW.axes()[name]
        assert _zero(FW.norm(FW.plane("colour") * a)), name
        assert FW.norm(FW.plane("family") * a) == sp.Rational(4, 15), name
        for t in FW.colour_triangles():
            assert _zero(FW.wheel(FW.readings(t, a)).r2), (name, t.name)
        for t in FW.family_triangles():
            w = FW.wheel(FW.readings(t, a))
            assert w.cos2_3delta == sp.Rational(5, 32), (name, t.name)
            if t.name in ("Q", "u^c", "e^c"):
                assert w.r2 == 40 and w.A == sp.Rational(-1, 15), (name, t.name)
            else:
                assert _phi(w.r2, *fives[name]), (name, t.name, w.r2)


def test_the_screen_axis_over_the_day() -> None:
    """Read at tick t = 1 .. 5, <W^t v, P_s theta>, the e^c wheel has r^2 = 5 phi^-4, 40, 20 phi^-4, 20 phi^-4, 40 and
    cos^2 3 delta = 1, 5/32, 1, 1, 5/32, then repeats (W turns the screen by a fifth): period five."""
    seq = FW.screen_wheel_over_the_day("e^c")
    assert len(seq) == DAY
    inv4 = 1 / PHI ** 4
    want = [(5 * inv4, 1), (40, sp.Rational(5, 32)), (20 * inv4, 1), (20 * inv4, 1), (40, sp.Rational(5, 32))]
    for t in range(DAY):
        r2, c2 = seq[t]
        assert _zero(r2 - want[t % 5][0]) and _zero(c2 - want[t % 5][1]), (t, r2, c2)


def test_every_phase_is_algebraic() -> None:
    """Every wheel of the candidates has cos^2 3 delta in Q(phi), the values {1, 5/32} (delta = 0 or turn/6, or
    acos(sqrt(5/32))/3 folded); neither is 2/9 of a turn (cos^2 3 delta = 1/4). By Lindemann-Weierstrass an algebraic
    cos 3 delta is never cos(2/3): no projection of the package's objects has a phase of 2/9 radian."""
    vals = set()
    for _, _, w in FW.candidate_wheels():
        FS.in_phi(w.cos2_3delta)
        vals.add(w.cos2_3delta)
    assert vals == {1, sp.Rational(5, 32)}


# ---- 4. the phase and the measured masses ----------------------------------------------------------------------------

def test_the_measured_wheels() -> None:
    """The measured charged leptons (particles.measured): r^2 = 2 to the masses' precision and the folded phase within
    a hundred-thousandth of the observer's angle per tick at the thirds, alpha omega (hand_pairing's delta, an existing
    law). The three sectors' |cos 3 delta| differ, so one axis (one |cos 3 delta| for every kind) cannot carry all
    three."""
    m = {s: FW.measured_wheel(s) for s in FW.SECTORS}
    lep = m["charged leptons"]
    assert abs(lep.r2 - 2) < 1e-4
    assert abs(lep.delta - observer.from_u(observer.THIRDS_U).angle_per_tick) < 1e-5
    c = sorted(abs(w.cos3delta) for w in m.values())
    assert c[1] - c[0] > 1e-2 and c[2] - c[1] > 1e-2, c


def test_target_koides_two_thirds_from_the_triangle() -> None:
    """Target: Koide's Q = 2/3 (Koide 1983) from the package's family triangle for the charged leptons. Reached (run
    2609) by the triangle's centre-and-arm table |x| 1 + |lambda| (u P + conj(u) P^-1), with |x|^2 = 2|lambda|^2:
    staying weighs as much as moving. (Read along one axis instead, no axis of the package gives r^2 = 2: theta 1/4, 1,
    4; screen and window 40, 40(13 - 3 phi)/121; the axis would have to lean at arctan 2.)"""
    from physics.particles import koide_table as KT
    phase = KT.phase("leptons")
    T = KT.centre_and_arm_table(sp.Rational(phase.numerator, phase.denominator))
    assert sp.simplify(KT.koide_q(T) - sp.Rational(2, 3)) == 0


def test_target_brannens_phase_from_the_triangle() -> None:
    """Target: Brannen's phase of the charged leptons (measured, particles.measured: delta = 0.22222 rad) from the
    family triangle. Reached (run 2609): the centre-and-arm table's phase is hand_pairing's alpha omega = 2/9 rad, the
    observer's angle in radians. (Every phase of a projection along one axis is algebraic, never 2/9 rad.)"""
    from physics.particles import koide_table as KT
    lep = FW.measured_wheel("charged leptons")
    assert abs(float(KT.phase("leptons")) - lep.delta) < 1e-4


def _ratio_target(sector: str, kinds: tuple[str, ...]) -> None:
    meas = FW.measured_wheel(sector).ratios
    assert any(all(abs(x / y - 1) < 1e-2 for x, y in zip(FW.predicted_ratios(w), meas))
               for _, kind, w in FW.candidate_wheels() if kind in kinds), meas


def test_target_lepton_mass_ratios_from_the_wheel() -> None:
    """Target: m_mu/m_e and m_tau/m_mu (particles.measured) from the wheel of the package's family triangle, read as
    sqrt m, to a per cent. Reached (run 2609) by the triangle's centre-and-arm table at hand_pairing's phase. (The
    readings along one axis give none: (7.11, massless), (1, 4), (6.85, 10.47), ...)"""
    from physics.particles import koide_table as KT
    phase = KT.phase("leptons")
    T = KT.centre_and_arm_table(sp.Rational(phase.numerator, phase.denominator))
    m = sorted(float(x) ** 2 for x in np.linalg.eigvalsh(np.array(T.evalf().tolist(), dtype=complex)))
    meas = FW.measured_wheel("charged leptons").ratios
    assert all(abs(x / y - 1) < 1e-2 for x, y in zip((m[1] / m[0], m[2] / m[1]), meas)), (m, meas)


@expected_failure("no candidate wheel is near the up-type steps (589, 136; quoted scales, running ignored)")
def test_target_up_type_mass_ratios_from_the_wheel() -> None:
    """Target: m_c/m_u and m_t/m_c (particles.measured) from the wheel of the package's family triangle."""
    _ratio_target("up type", ("Q", "u^c"))


@expected_failure("no candidate wheel is near the down-type steps (19.8, 45.1; quoted scales, running ignored)")
def test_target_down_type_mass_ratios_from_the_wheel() -> None:
    """Target: m_s/m_d and m_b/m_s (particles.measured) from the wheel of the package's family triangle."""
    _ratio_target("down type", ("Q", "d^c"))


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            out = t()
            print(("xfail " if isinstance(out, str) and out.startswith("expected") else "ok ") + k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
