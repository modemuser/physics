"""The holon's 1/128 at the hinge, read the modem's way, gives alpha at zero energy (run 2538)."""
from __future__ import annotations

import math
from fractions import Fraction

from physics.math import alphabet
from physics import config
from physics.observer import si
from physics.data import codata
from physics.modem import projection
from physics.modem.translation import screening as SC
from physics.data import pdg as M
from physics.tests.targets import expected_failure, run_module
from physics.modem.projection.reading_point import reading_point


def _pairs_and_scales():
    m = {k: si.convert(M.mass(i).value, "MeV", "GeV")
         for k, i in (("e", "S003"), ("mu", "S004"), ("tau", "S035"), ("t", "Q007"), ("p", "S016"), ("n", "S017"),
                      ("W", "S043"), ("Z", "S044"))}
    pairs = [(m["e"], 1.0), (m["mu"], 1.0), (m["tau"], 1.0), (m["t"], 4 / 3), ((m["p"] + m["n"]) / 6, 11 / 3)]
    return pairs, m


def test_the_hinge_read_at_the_z_with_the_w_gives_alpha_at_zero() -> None:
    """1/alpha(0) = 1/alpha_hinge + sum_f (w_f/3 pi) ln(mu^2/m_f^2) - 1/(6 pi): each pair lighter than mu screens by its
    charge squared times its Mercator distance, the W antiscreens with w = -21/4. Read at M_Z: 137.06 against 137.036
    (the on-shell chain, with the process constant -5/3 and no W, gave 136.064 and needed 185 GeV)."""
    pairs, m = _pairs_and_scales()
    inv128 = 1 / float(projection.fine_structure(reading_point()))
    inv0 = SC.inverse_alpha_at_zero_read_by_the_modem(inv128, m["Z"], pairs, m["W"])
    target = 1 / codata.value("fine-structure constant")[0]
    assert abs(inv0 - target) < config.get("alpha_one_loop_budget"), (inv0, target)
    assert config.get("alpha_reading") == "modem at M_Z"


def test_the_modem_reading_is_the_standard_conversion_from_on_shell() -> None:
    """The difference to the on-shell chain at M_Z is the textbook conversion (1/pi)(100/27 - 1/6 - (7/4) ln(M_Z^2/M_W^2)),
    100/27 = (5/9)(20/3) the light pairs' process constants; the top's below-threshold on-shell term is the rest.
    tolerance: 0.01 covers the top quark's below-threshold on-shell vacuum-polarization term (~0.0084) omitted from the light-pair conversion."""
    pairs, m = _pairs_and_scales()
    inv128 = 128.0
    modem = SC.inverse_alpha_at_zero_read_by_the_modem(inv128, m["Z"], pairs, m["W"])
    on_shell = 1 / SC.alpha_at_zero(inv128, m["Z"], pairs)
    conversion = (100 / 27 - 1 / 6 - 1.75 * math.log(m["Z"] ** 2 / m["W"] ** 2)) / alphabet.half_turn()
    assert abs(modem - on_shell - conversion) < 0.01, (modem - on_shell, conversion)


def test_with_the_w_the_reading_barely_depends_on_the_scale() -> None:
    """Between M_W and m_t, d(1/alpha(0))/d ln mu = (2/3 pi)(20/3 - 21/4) = 17/(18 pi) = 0.30, against 40/(9 pi) = 1.41
    without the W: a factor 2 in the scale moves 1/alpha(0) by 0.2. The scale that gives 137.036 lies between M_W and M_Z."""
    pairs, m = _pairs_and_scales()
    s = SC.modem_reading_slope(120.0, pairs, m["W"])
    assert abs(s - 17 / (18 * alphabet.half_turn())) < 1e-12, s
    target = 1 / codata.value("fine-structure constant")[0]
    mu = SC.scale_for_inverse_alpha_at_zero(target, 128.0, pairs, m["W"], m["W"], m["t"])
    assert m["W"] < mu < m["Z"], mu


@expected_failure("the 4 in alpha_em = alpha_W (1 - u^2)/4 (modem.modulation.tick_laws.fine_structure) is a bare literal: the code does "
                  "not yet say whether it is LINKS, the four null links of E12 (alpha = cos^2 theta/(LINKS x DAY), the "
                  "fourth dimension a cube with c = 1 squeezes out), or the 4 of cos^2 theta = 4 alpha omega (then "
                  "alpha_em = alpha omega/DAY carries no four)")
def test_the_four_in_alpha_is_named_by_the_structure() -> None:
    """The owner, 16 Dec, on the hypercube page: "what alpha probably also contains is we have a fourth dimension. And standard
    physics doesn't. They try to squeeze it into a normal cube, not a hypercube." In the package
    alpha_em = alpha_W (1 - u^2)/4 = cos^2 theta/ℶ, ℶ = LINKS x DAY = 4 x 30, 1/128 at the hinge u = -1/4; the same
    number is alpha omega/ℸ, with no four. Target: fine_structure takes its four from the structure, by name, and a test
    says which four it is (one frame per link, or the shares' 4 alpha omega)."""
    import inspect
    from physics.modem.modulation import tick_laws
    body = inspect.getsource(tick_laws.fine_structure).split('"""')[-1]
    assert "/ 4" not in body and "/4" not in body, body.strip()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
