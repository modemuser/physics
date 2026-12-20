"""CODATA's constants as data: the table reads, the exact ones are exact, and it agrees with the other data sets."""
from __future__ import annotations

import math
import sys

from physics.data import codata


def test_the_codata_table_reads() -> None:
    """355 constants of the 2022 adjustment; c, h-bar's h, e, k_B exact; G measured to 22 parts per million."""
    assert len(codata.table()) == 355 and codata.edition() == "2022 CODATA adjustment"
    for q in ("speed of light in vacuum", "Planck constant", "elementary charge", "Boltzmann constant"):
        assert codata.value(q)[1] == 0, q
    G, dG, unit = codata.value("Newtonian constant of gravitation")
    assert unit == "m^3 kg^-1 s^-2" and abs(dG / G - 2.2e-5) < 1e-6


def test_codata_agrees_with_the_pdg_table() -> None:
    """The proton's mass in MeV from CODATA and from PDG's summaries agree within their combined uncertainties."""
    from physics.data import pdg as M
    c, dc, _ = codata.value("proton mass energy equivalent in MeV")
    p = M.mass("S016")
    dp = max(p.error_positive or 0.0, p.error_negative or 0.0)
    sigma = math.hypot(dc, dp)
    # tolerance: 3-sigma combined CODATA (dc) and PDG (dp) proton mass uncertainties
    assert abs(c - p.value) < 3 * sigma, (c, p.value, dc, dp)


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())
