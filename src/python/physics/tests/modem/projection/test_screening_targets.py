"""The screening of the electric coupling down to zero energy, held to the precision of the measured running (run 2755,
the Answers page's low-hanging experiments, 16 Dec 2026).

TARGET: 1/alpha(0) = 137.035999177(21) (CODATA 2022), read from the modem's 1/128 at the reading point and carried
down by the modem's screening (modem.translation.screening.inverse_alpha_at_zero_read_by_the_modem), within the error the PDG
gives the running itself: 1/alpha-hat(M_Z) = 127.930 +- 0.008 (PDG 2024, review 10, Sect. 10.2.2). The one-loop
check (137.06 within config's alpha_one_loop_budget, 0.03) is the one-loop check in tests/atoms.
Run: PYTHONPATH=src/python python -m physics.tests.modem.projection.test_screening_targets
"""
from __future__ import annotations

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


@expected_failure("1/alpha(0) from the modem's screening is 137.058, 0.022 above CODATA: about three times the PDG's "
                  "error on the running (0.008); the screening is one-loop, the hadrons at one place")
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


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
