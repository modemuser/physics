"""The reading point: where on the projection the modem reads the couplings (run 2753, CRY-NEW-549).

The couplings the package reads (modem.modulation.tick_laws) are read at one point of the projection, u = omega - alpha. There

    1/alpha_em = ℶ/(1 - u^2),  sin^2 theta_W = (1 - u^2)/4,  alpha_G = alpha_em 2^-120,  alpha_W = 1/30,  alpha_s = 1/10,

and at u = -1/4 they are 128, 15/64, 2^-127. The targets (sources):

    Georgi and Glashow, PRL 32, 438 (1974); Georgi, Quinn and Weinberg, PRL 33, 451 (1974): sin^2 theta_W = 3/8 where
        SU(5) is unbroken (the trace form);
    PDG, RPP 2024 (Phys. Rev. D 110, 030001), review 93 eqs. 93.4, 93.5: 1/alpha(M_Z) = 127.951(9),
        sin^2 theta_W(M_Z) = 0.23122(4) in MS-bar (the edition run 2742 used); review 9 eq. 9.25: alpha_s(M_Z) = 0.1180(9);
    CODATA 2022: the fine-structure constant, G m_p^2/(hbar c), the Rydberg energy;
    QED at one loop (Peskin and Schroeder eq. 7.96; the package's modem.translation.screening): 1/alpha runs straight in ln mu
        between the masses of the charged pairs, with slope -(2/3 pi) sum N_c Q^2.
"""
from __future__ import annotations

import ast
import functools
import math
import os
from fractions import Fraction

from physics import config
from physics.observer import si
from physics.data import codata, pdg as M
from physics.modem.translation import screening as SC
from physics.tests.targets import expected_failure, run_module


# ---------------------------------------------------------------------------------------------- 1. derived, and priced

def test_the_full_symmetry_weak_angle_is_three_eighths_on_e8s_roots() -> None:
    """Target (Georgi and Glashow 1974; Georgi, Quinn and Weinberg 1974): sin^2 theta_W = 3/8 at full symmetry, here
    from E8's roots three ways: |T3|^2/(|T3|^2 + |Y|^2) in E8's form, (1/2)/(1/2 + 5/6) (CRY-010's squared length 5/6);
    the trace form Tr T3^2/Tr Q^2 over the 240 roots; k/(1 + k) with k = Tr T3^2/Tr Y^2 = 3/5."""
    from physics.observer import dictionary, light
    from physics.observer import properties
    from physics.modem.projection import reading_point as R
    assert R.charge_length_squared(lambda p: p.T3) == Fraction(1, 2)
    assert R.charge_length_squared(lambda p: p.Y) == Fraction(5, 6)
    assert R.unified_weak_angle() == Fraction(3, 8)
    assert R.unified_weak_angle_three_ways() == (Fraction(3, 8),) * 3
    assert light.mixing_angle() == properties.weinberg_angle() == R.unified_weak_angle()


def test_the_reading_point_is_twice_the_unified_angle_less_one() -> None:
    """u = omega - alpha = 2 omega - 1 with omega the full-symmetry angle: u = -1/4, (alpha, omega) = (5/8, 3/8); the
    name READING_U is the same number."""
    from physics.modem.projection import reading_point as R
    u = R.reading_point()
    assert u == 2 * R.unified_weak_angle() - 1 == Fraction(-1, 4)
    assert R.READING_U == u and R.reading_shares() == (Fraction(5, 8), Fraction(3, 8))


def test_what_is_put_in_is_one_entry_in_config_with_its_price() -> None:
    """Rule 4: the identification (the modem reads where the bit share equals the full-symmetry angle) is one entry
    in config, with its price (an ansatz since 16 Dec: chosen, and it reaches alpha at zero); turned, it moves every
    coupling the package reads, through the package's own code."""
    from physics.modem.projection import reading_point as R
    from physics.modem.modulation import tick_laws
    from physics.modem.translation import unification as U
    s = config.setting("reading_share")
    assert s.kind == "ansatz" and "reading_share" in config.PRICES and config.number_class("reading_share").number == "switch"
    assert s.value == "unified weak angle"
    with config.override(reading_share=Fraction(1, 3)):
        assert R.reading_point() == Fraction(-1, 3)
        assert tick_laws.fine_structure(R.reading_point()) == Fraction(1, 135)
        assert U.hinge_inverse_couplings()[0] == Fraction(3, 5) * (135 - 30)
    assert R.reading_point() == Fraction(-1, 4)


def _is_quarter_below_zero(x: ast.AST) -> bool:
    """x is the literal -1/4: Fraction(-1, 4) under any alias, Fraction('-1/4'), -0.25, -1/4"""
    try:
        if isinstance(x, ast.Call) and x.args and not x.keywords:
            vals = [ast.literal_eval(a) for a in x.args]
            if len(vals) == 2 and all(isinstance(v, int) for v in vals):
                return Fraction(vals[0], vals[1]) == Fraction(-1, 4)
            if len(vals) == 1 and isinstance(vals[0], str):
                return Fraction(vals[0]) == Fraction(-1, 4)
            return False
        if isinstance(x, ast.UnaryOp) and isinstance(x.op, ast.USub):
            return isinstance(x.operand, ast.Constant) and x.operand.value == 0.25
        if isinstance(x, ast.BinOp) and isinstance(x.op, ast.Div):
            return ast.literal_eval(x.left) == -1 and ast.literal_eval(x.right) == 4
    except (ValueError, TypeError, ZeroDivisionError, SyntaxError):
        return False
    return False


COUPLINGS_OF_U = ("fine_structure", "weak_mixing", "gravitational_coupling", "interval", "couplings")


def typed_reading_points(source: str) -> list[int]:
    """lines where a module types the reading point: a coupling of u called on a literal -1/4, a name of the point
    (hinge, reading, u) bound to one, or a loop over u that lists one"""
    out = []
    for n in ast.walk(ast.parse(source)):
        if isinstance(n, ast.Call):
            f = n.func.attr if isinstance(n.func, ast.Attribute) else getattr(n.func, "id", "")
            if f in COUPLINGS_OF_U and any(_is_quarter_below_zero(a) for a in n.args):
                out.append(n.lineno)
        elif isinstance(n, (ast.Assign, ast.AnnAssign)):
            targets = n.targets if isinstance(n, ast.Assign) else [n.target]
            names = [t.id for t in targets if isinstance(t, ast.Name)]
            if n.value is not None and _is_quarter_below_zero(n.value) and \
                    any("hinge" in m.lower() or "reading" in m.lower() or m == "u" for m in names):
                out.append(n.lineno)
        elif isinstance(n, ast.For) and isinstance(n.target, ast.Name) and n.target.id == "u":
            if any(_is_quarter_below_zero(e) for e in ast.walk(n.iter)):
                out.append(n.lineno)
    return sorted(set(out))


def test_the_guard_sees_a_typed_reading_point() -> None:
    """the guard's own cases: it sees the four ways of typing the point and leaves other quarters alone"""
    bad = ("HINGE_U = Fraction(-1, 4)\nx = P.fine_structure(F(-1, 4))\nfor u in (Fraction(0), Fr(-1, 4)):\n    pass\n"
           "y = weak_mixing(-0.25)\n")
    good = "q = Fraction(-1, 4)\nd = dot(a, b) == Fraction(-1, 4)\nz = fine_structure(reading_point())\n"
    assert typed_reading_points(bad) == [1, 2, 3, 5] and typed_reading_points(good) == []


def test_no_module_types_the_reading_point() -> None:
    """every coupling the package reads at the point takes it from modem.projection.reading_point (rule 4: no bare copy)"""
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
    found = []
    for d, _, fs in os.walk(root):
        for f in fs:
            if f.endswith(".py"):
                p = os.path.join(d, f)
                found += [f"{os.path.relpath(p, root)}:{k}" for k in typed_reading_points(open(p, encoding="utf-8").read())]
    assert found == [], found


# ---------------------------------------------------------------------------------------------- 2. the cascade

def _candidates() -> dict[str, Fraction]:
    """the points the probe moves the reading to: the thirds, the reading point, the fifths, the middle"""
    from physics.modem.projection import reading_point as R
    return {"thirds": Fraction(-1, 3), "reading point": R.reading_point(), "fifths": Fraction(-1, 5), "middle": Fraction(0)}


def test_the_couplings_move_with_the_point() -> None:
    """The package's own numbers at each point (exact): 1/alpha_em = 120/(1 - u^2), sin^2 = (1 - u^2)/4,
    alpha_G = alpha_em 2^-120; alpha_W and alpha_s do not move; the three couplings meet (run 2742) with
    sin^2(M_Z) = 0.17164 + 5.423 alpha_em, never at u^2 >= 0 near 0.23."""
    from physics.modem.projection import reading_point as R
    c = {k: R.couplings(u) for k, u in _candidates().items()}
    assert [c[k].inverse_alpha_em for k in c] == [135, 128, 125, 120]
    assert [c[k].weak_mixing for k in c] == [Fraction(2, 9), Fraction(15, 64), Fraction(6, 25), Fraction(1, 4)]
    assert c["reading point"].alpha_g == Fraction(1, 2 ** 127)
    assert {(x.alpha_w, x.alpha_s) for x in c.values()} == {(Fraction(1, 30), Fraction(1, 10))}
    assert c["reading point"].meeting_weak_mixing == Fraction(2753, 12864)
    assert all(x.meeting_weak_mixing < Fraction(11, 50) for x in c.values())


@functools.lru_cache(maxsize=1)
def _pairs_and_masses():
    m = {k: si.convert(M.mass(i).value, "MeV", "GeV")
         for k, i in (("e", "S003"), ("mu", "S004"), ("tau", "S035"), ("t", "Q007"), ("p", "S016"), ("n", "S017"),
                      ("W", "S043"), ("Z", "S044"))}
    pairs = [(m["e"], 1.0), (m["mu"], 1.0), (m["tau"], 1.0), (m["t"], 4 / 3), ((m["p"] + m["n"]) / 6, 11 / 3)]
    return pairs, m


def _alpha_zero(u: Fraction | float) -> float:
    """1/alpha(0) when the point's 1/alpha_em is read at M_Z the modem's way (config alpha_reading)"""
    from physics.modem.projection import reading_point as R
    pairs, m = _pairs_and_masses()
    return SC.inverse_alpha_at_zero_read_by_the_modem(R.inverse_alpha_em(u), m["Z"], pairs, m["W"])


def _alpha_g_codata() -> tuple[float, float]:
    G, sG, _ = codata.value("Newtonian constant of gravitation")
    mp, hbar, c = (codata.value(q)[0] for q in ("proton mass", "reduced Planck constant", "speed of light in vacuum"))
    a = G * mp * mp / (hbar * c)
    return a, a * sG / G


def coupling_targets():
    """(name, package value at u, measured, tolerance): the targets a reading point must hold"""
    from physics.modem.projection import reading_point as R
    budget = config.get("alpha_one_loop_budget")
    inv0 = 1 / codata.value("fine-structure constant")[0]
    ryd = codata.value("Rydberg constant times hc in eV")[0]
    me = codata.value("electron mass energy equivalent in MeV")[0] * 1e6
    em, s2, a_s = (M.review(n) for n in ("inverse_alpha_msbar_mz_2022", "sin2_theta_w_msbar_mz_2022", "alpha_s_mz"))
    aG, saG = _alpha_g_codata()
    return [
        ("1/alpha_em(M_Z)", lambda u: R.inverse_alpha_em(u), em.value, em.error_positive),
        ("1/alpha(0)", _alpha_zero, inv0, budget),
        ("sin^2 theta_W(M_Z)", lambda u: R.couplings(Fraction(u)).weak_mixing, s2.value, s2.error_positive),
        ("alpha_s(M_Z)", lambda u: R.couplings(Fraction(u)).alpha_s, a_s.value, a_s.error_positive),
        ("sin^2 theta_W(M_Z) where the three meet", lambda u: R.couplings(Fraction(u)).meeting_weak_mixing, s2.value,
         s2.error_positive),
        ("alpha_G", lambda u: R.couplings(Fraction(u)).alpha_g, aG, saG),
        ("Rydberg energy (eV)", lambda u: me / _alpha_zero(u) ** 2 / 2, ryd, ryd * 2 * budget / inv0),
    ]


def _holds(f, x, tol, u) -> bool:
    return abs(float(f(u)) - x) <= tol


def _asks(f, x) -> float | None:
    """the u in [-0.99, 0] at which the target is met exactly (bisection; None when it is not met on the interval)"""
    g = lambda u: float(f(u)) - x
    a, b = -0.99, 0.0
    if g(a) * g(b) > 0:
        return None
    for _ in range(80):
        c = (a + b) / 2
        a, b = (c, b) if g(a) * g(c) > 0 else (a, c)
    return (a + b) / 2


def cascade_table() -> list[tuple[str, float, float, list[tuple[float, bool]], float | None]]:
    """for each target: name, measured, tolerance, (value, held) at each candidate and at the measured u_Z, and the
    point the target asks for"""
    from physics.modem.projection import reading_point as R
    us = list(_candidates().values()) + [R.point_of_inverse_alpha(M.review("inverse_alpha_msbar_mz_2022").value)]
    return [(name, x, tol, [(float(f(u)), _holds(f, x, tol, u)) for u in us], _asks(f, x))
            for name, f, x, tol in coupling_targets()]


def _misses_at_the_point() -> str:
    from physics.modem.projection import reading_point as R
    u = R.reading_point()
    out = []
    for name, f, x, tol in coupling_targets():
        v, ask = float(f(u)), _asks(f, x)
        if abs(v - x) > tol:
            out.append(f"{name} {v:.6g} against {x:.6g} ({100 * (v / x - 1):+.2f} per cent; it asks "
                       + ("no point" if ask is None else f"u = {ask:.4f}") + ")")
    return "at u = -1/4 held: 1/alpha(0) and the Rydberg energy; missed: " + "; ".join(out)


@expected_failure(_misses_at_the_point)
def test_one_reading_point_holds_every_coupling_target() -> None:
    """Target (PDG 2024, CODATA 2022): at the one reading point the couplings the package reads are the measured ones:
    1/alpha_em(M_Z), 1/alpha(0) read down by the modem's screening, sin^2 theta_W(M_Z), alpha_s(M_Z), sin^2 theta_W(M_Z)
    from 3/8 where the three couplings meet (run 2742), alpha_G and the Rydberg energy, each within its uncertainty
    (1/alpha(0) and the Rydberg energy within the package's one-loop budget)."""
    from physics.modem.projection import reading_point as R
    u = R.reading_point()
    assert all(_holds(f, x, tol, u) for _, f, x, tol in coupling_targets())


def test_the_reading_point_is_the_only_simple_point_that_gives_alpha_at_zero() -> None:
    """Target (CODATA 2022): 1/alpha(0) = 137.035999 from the point's 1/alpha_em read at M_Z the modem's way, within the
    one-loop budget 0.03: of all points u = -p/q with 0 <= p < q <= 30 (a day's denominators) exactly one holds it,
    -1/4 (137.06)."""
    from physics.modem.projection import reading_point as R
    inv0, budget = 1 / codata.value("fine-structure constant")[0], config.get("alpha_one_loop_budget")
    points = sorted({Fraction(-p, q) for q in range(1, 31) for p in range(q)})
    assert [u for u in points if abs(_alpha_zero(u) - inv0) <= budget] == [R.reading_point()]


# ---------------------------------------------------------------------------------------------- 3. the slide

def test_read_at_the_point_and_carried_down_by_qed_u_lands_on_codatas() -> None:
    """Target (CODATA 2022, read through the modem: u(0) = -sqrt(1 - 120 alpha(0)) = -0.35259): the reading point at
    M_Z, carried down to zero energy by the package's one-loop screening (the modem's way), slides to u(0) within the
    budget carried to u; on the way it passes the thirds (1/alpha = 135) once, between the quarks' one place m_N/3 and
    the tau."""
    from physics.modem.projection import reading_point as R
    pairs, m = _pairs_and_masses()
    alpha0 = codata.value("fine-structure constant")[0]
    want = R.point_of_inverse_alpha(1 / alpha0)
    du = config.get("alpha_one_loop_budget") * R.slide_derivative(1 / alpha0)
    got = R.slide(0.0, R.reading_point(), m["Z"], pairs, m["W"])
    assert abs(got - want) <= du, (got, want, du)
    mu3 = R.scale_of_point(Fraction(-1, 3), R.reading_point(), m["Z"], pairs, m["W"])
    assert (m["p"] + m["n"]) / 6 < mu3 < m["tau"], mu3


def _steady_miss() -> tuple[float, float]:
    """the largest gap in 1/alpha between QED's running and a steady slide (phi straight in ln mu through m_e and
    M_Z), and the scale where it is"""
    from physics.modem.projection import reading_point as R
    pairs, m = _pairs_and_masses()
    lo, hi = m["e"], m["Z"]
    u_lo, u_hi = R.slide(lo, R.reading_point(), hi, pairs, m["W"]), float(R.reading_point())
    worst = (0.0, lo)
    for k in range(1, 400):
        mu = lo * (hi / lo) ** (k / 400)
        qed = R.inverse_alpha_down(mu, R.inverse_alpha_em(R.reading_point()), hi, pairs, m["W"])
        steady = R.inverse_alpha_of_point(R.steady_slide(mu, lo, hi, u_lo, u_hi))
        if abs(steady - qed) > abs(worst[0]):
            worst = (steady - qed, mu)
    return worst


@expected_failure(lambda: "a steady slide of phi through m_e and M_Z is off QED's running by {:+.2f} in 1/alpha at "
                  "{:.3g} GeV: the running is straight in ln mu only between the masses, and the slide of u is QED's "
                  "screening re-read, not a law of its own".format(*_steady_miss()))
def test_the_slide_of_the_point_is_a_steady_turn_of_the_mercator() -> None:
    """Target (QED at one loop, Peskin and Schroeder eq. 7.96, as modem.translation.screening carries it): if the running were a
    slide of the reading point at a steady rate on the modem's Mercator (phi = atanh u straight in ln mu, through the
    two ends m_e and M_Z), it would give QED's 1/alpha(mu) at every scale between, within the one-loop budget."""
    assert abs(_steady_miss()[0]) <= config.get("alpha_one_loop_budget")


# ---------------------------------------------------------------------------------------------- 4. the other leg

def _alpha_w_measured() -> tuple[float, float]:
    """1/alpha_2(M_Z) = (1/alpha_em(M_Z)) sin^2 theta_W(M_Z) from the PDG's pair, with its propagated uncertainty"""
    em, s2 = M.review("inverse_alpha_msbar_mz_2022"), M.review("sin2_theta_w_msbar_mz_2022")
    v = em.value * s2.value
    return v, v * math.hypot(em.error_positive / em.value, s2.error_positive / s2.value)


def _two_asks() -> tuple[float, float]:
    """the points the PDG's 1/alpha_em(M_Z) and sin^2 theta_W(M_Z) ask, each alone"""
    t = {name: (f, x) for name, f, x, _ in coupling_targets()}
    return tuple(_asks(*t[n]) for n in ("1/alpha_em(M_Z)", "sin^2 theta_W(M_Z)"))   # type: ignore[return-value]


@expected_failure(lambda: "1/alpha_W = 30 (config weak_per_day) against 1/alpha_2(M_Z) = {:.3f} +- {:.3f} from the PDG's "
                  "1/alpha_em and sin^2 theta_W: {:+.2f} per cent; the two M_Z readings ask u = {:.4f} (alpha_em) and "
                  "u = {:.4f} (sin^2), and that gap is this leg, not the point".format(
                      *_alpha_w_measured(), 100 * (30 / _alpha_w_measured()[0] - 1), *_two_asks()))
def test_alpha_w_at_mz_is_the_pdgs() -> None:
    """Target (PDG 2024, review 93 eqs. 93.4 and 93.5): alpha_2(M_Z) = alpha_em(M_Z)/sin^2 theta_W(M_Z) in MS-bar, from
    the package's weak coupling, within the propagated uncertainty."""
    from physics.modem.modulation import tick_laws
    v, s = _alpha_w_measured()
    assert abs(1 / float(tick_laws.weak_coupling()) - v) <= s


@expected_failure("alpha_W = weak_per_day/ℸ = 1/30 is a count match in config (one per tick of a day, run 2372; an "
                  "ansatz since 16 Dec); no share of the structure set equal to an angle of E8 gives it the way 3/8 "
                  "gives the reading point")
def test_alpha_w_is_derived_like_the_reading_point() -> None:
    """Target: alpha_W, the other leg of alpha_em = alpha_W sin^2 theta_W, comes from the structure (a tested law), not
    from a put-in or an ansatz: config holds weak_per_day as neither."""
    assert config.setting("weak_per_day").kind not in ("put in", "ansatz")


# ---------------------------------------------------------------------------------------------- 5. candidate structural reasons (run 2766)

def test_w3_photon_and_z_shares_on_the_cartan_and_roots() -> None:
    """Candidate 1: in E8's Killing form, W3 = sin theta_W A + cos theta_W Z has squared projection shares (3/8, 5/8)
    on (A, Z), orthogonal <h_T3, h_Y> = 0 and <h_Q, h_Z> = 0; on the 240 roots, Tr T3^2/Tr Q^2 = 3/8, Tr Y^2/Tr Q^2 =
    5/8, and Tr Z^2/Tr Q^2 = 15/64."""
    from physics.modem.projection import reading_point as R
    shares = R.w3_photon_z_shares()
    assert shares == (Fraction(3, 8), Fraction(5, 8))
    traces = R.root_charge_trace_shares()
    assert traces == {"T3/Q": Fraction(3, 8), "Y/Q": Fraction(5, 8), "Z/Q": Fraction(15, 64)}


def test_e8_and_tick_counts_at_the_reading_point() -> None:
    """Candidate 2: exact E8, family, and tick counts at omega = 3/8, alpha = 5/8, 1 - u^2 = 15/16: 15 SM Weyl roots
    per family out of SO(10)'s 16, 1/alpha_em = 120/(15/16) = 128 = 2^7, 240 * (5/8, 3/8) = (150, 90),
    120 * (5/8, 3/8) = (75, 45), while 30 * 3/8 = 45/4 is not whole (no root has tick share omega = 3/8)."""
    from physics.modem.projection import reading_point as R
    c = R.reading_point_counts()
    assert c["interval"] == Fraction(15, 16)
    assert c["family_weyl_roots"] == 15
    assert c["inverse_alpha_em"] == 128
    assert c["alpha_w_alpha_omega"] == Fraction(1, 128)
    assert c["year_shares"] == (75, 45)
    assert c["root_shares"] == (150, 90)
    assert c["day_omega"] == Fraction(45, 4)
    assert c["roots_with_tick_omega"] == 0
    assert c["roots_with_side_omega"] == 0 and c["roots_with_side_alpha"] == 0


def test_only_two_rational_points_give_a_power_of_two_for_inverse_alpha_em() -> None:
    """Candidate 3: over all rational u in (-1, 0], 1/alpha_em(u) = 120/(1 - u^2) = 2^k has exactly two solutions,
    u = -1/4 (k = 7, 1/alpha_em = 128, alpha_G = 2^-127) and u = -7/8 (k = 9, 1/alpha_em = 512, alpha_G = 2^-129)."""
    from physics.modem.projection import reading_point as R
    pts = R.rational_power_of_two_points()
    assert pts == [(7, Fraction(-1, 4)), (9, Fraction(-7, 8))]


@expected_failure("reading_share remains an ansatz in config.py: equating the modem bit share omega to W3's photon "
                  "share 3/8 (or preferring 1/alpha_em = 2^7 = 128) is an identification not forced by E8, E9, or "
                  "the tick; at omega = 3/8 the modem's weak mixing is alpha omega = 15/64, not 3/8")
def test_the_reading_share_is_forced_without_an_ansatz() -> None:
    """Target: reading_share is derived from E8, E9, or the tick, not an ansatz or put-in in config.py."""
    assert config.setting("reading_share").kind not in ("put in", "ansatz")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
