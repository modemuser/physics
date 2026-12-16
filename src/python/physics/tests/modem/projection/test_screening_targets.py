"""The screening of the electric coupling down to zero energy, held to the precision of the measured running (run 2755,
the Answers page's low-hanging experiments, 16 Dec 2026).

TARGET: 1/alpha(0) = 137.035999177(21) (CODATA 2022), read from the modem's 1/128 at the reading point and carried
down by the modem's screening (modem.translation.screening.inverse_alpha_at_zero_read_by_the_modem), within the error the PDG
gives the running itself: 1/alpha-hat(M_Z) = 127.930 +- 0.008 (PDG 2024, review 10, Sect. 10.2.2). The one-loop
check (137.06 within config's alpha_one_loop_budget, 0.03) is the one-loop check in tests/atoms.
Run: PYTHONPATH=src/python python -m physics.tests.modem.projection.test_screening_targets
"""
from __future__ import annotations

import math

from physics import config
from physics.observer import si
from physics.data import codata
from physics.data import pdg as M
from physics.tests.targets import expected_failure, run_module


def _pairs_and_scales():
    """The charged pairs lighter than M_Z with their colour-weighted charges squared, as the one-loop check reads them
    (the one-loop check in tests/atoms): the leptons, the top as a heavy reference, the hadrons at one place."""
    m = {k: si.convert(M.mass(i).value, "MeV", "GeV")
         for k, i in (("e", "S003"), ("mu", "S004"), ("tau", "S035"), ("t", "Q007"), ("p", "S016"), ("n", "S017"),
                      ("W", "S043"), ("Z", "S044"))}
    pairs = [(m["e"], 1.0), (m["mu"], 1.0), (m["tau"], 1.0), (m["t"], 4 / 3), ((m["p"] + m["n"]) / 6, 11 / 3)]
    return pairs, m


@expected_failure("1/alpha(0) from the modem's screening is 137.058, +0.022 above CODATA (about 2.7x PDG's 0.008 error on "
                  "1/alpha-hat(M_Z)): +0.070 anchor offset at M_Z (128 vs 127.930) minus 0.048 in the one-place "
                  "hadronic (-0.047) and one-loop leptonic (-0.011) / conversion (+0.009) screening = +0.022")
def test_the_screened_alpha_at_zero_is_codatas_within_the_measured_runnings_error() -> None:
    """Target: |1/alpha(0) from the package - 137.035999| below the PDG's error on 1/alpha-hat(M_Z)."""
    from physics.modem import projection
    from physics.modem.translation import screening as SC
    from physics.modem.projection.reading_point import reading_point
    pairs, m = _pairs_and_scales()
    inv = 1 / float(projection.fine_structure(reading_point()))
    inv0 = SC.inverse_alpha_at_zero_read_by_the_modem(inv, m["Z"], pairs, m["W"])
    target = 1 / codata.value("fine-structure constant")[0]
    assert abs(inv0 - target) < M.review("inverse_alpha_msbar_mz").error_positive, (inv0, target)


def test_the_alpha_zero_tension_decomposes_into_anchor_and_screening_terms() -> None:
    """Decompose 1/alpha(0)_pkg - 1/alpha(0)_CODATA into the M_Z anchor difference against PDG 2024
    1/alpha-hat^(5)(M_Z) and the screening difference (five light quarks at one place vs PDG Delta alpha_had^(5),
    one-loop leptons vs higher-order QED, and MS-bar/on-shell conversion); verify the exact algebraic partition."""
    from physics.modem import projection
    from physics.modem.translation import screening as SC
    from physics.modem.projection.reading_point import reading_point
    pairs, m = _pairs_and_scales()
    inv_pkg_mz = 1 / float(projection.fine_structure(reading_point()))
    inv0_codata = 1 / codata.value("fine-structure constant")[0]
    inv_pdg_mz = M.review("inverse_alpha_msbar_mz").value
    had5_pdg = M.review("delta_alpha_had5_mz").value
    conv_pdg = M.review("delta_alpha_msbar_minus_onshell").value
    bd = SC.screening_tension_breakdown(
        inv_pkg_mz, m["Z"], pairs, m["W"], inv0_codata, inv_pdg_mz, had5_pdg, conv_pdg,
    )
    assert abs((bd["anchor_offset"] + bd["screening_offset"]) - bd["total_tension"]) < 1e-12
    assert abs((bd["had5_diff"] + bd["lep_order_diff"] + bd["scheme_conversion_diff"]) - bd["screening_offset"]) < 1e-12
    assert bd["top_active"] == 0.0
    assert bd["anchor_offset"] > 0.0 and bd["screening_offset"] < 0.0


def test_reading_scale_sensitivity_and_gravity_full_turn_against_em_tension() -> None:
    """Check the reading-scale sensitivity between M_W and M_Z (slope 17/(18 pi)), the scale mu_0 where
    1/alpha(0) matches CODATA, and that gravity's full turn S = 2/3 (excluded on the electron in run 2763) is an
    order of magnitude larger than the residual EM difference."""
    from physics.math import alphabet
    from physics.modem import projection
    from physics.modem.translation import screening as SC
    from physics.modem.projection.reading_point import reading_point
    pairs, m = _pairs_and_scales()
    inv_pkg_mz = 1 / float(projection.fine_structure(reading_point()))
    inv0_codata = 1 / codata.value("fine-structure constant")[0]
    inv0_pkg = SC.inverse_alpha_at_zero_read_by_the_modem(inv_pkg_mz, m["Z"], pairs, m["W"])
    mu0 = SC.scale_for_inverse_alpha_at_zero(inv0_codata, inv_pkg_mz, pairs, m["W"], m["W"], m["t"])
    assert m["W"] < mu0 < m["Z"], mu0
    slope = SC.modem_reading_slope(m["Z"], pairs, m["W"])
    assert abs(slope - 17 / (18 * alphabet.half_turn())) < 1e-12
    s_turn = SC.modem_screening(math.exp(config.get("gravity_full_turn") / 2), [(1.0, 1.0)])
    assert abs(s_turn - 2 / 3) < 1e-12
    assert abs(inv0_pkg - inv0_codata) < s_turn / 10


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
