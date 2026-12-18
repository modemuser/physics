"""Run 2325: the recoil from a coupled two-body walk (physics.observer.atoms.recoil)."""
from __future__ import annotations

import math

import sys

from physics import config
from physics.data import codata
from physics.observer.atoms import recoil as T


def test_the_two_body_walk_is_one_walker_with_the_reduced_mass() -> None:
    """Electron and proton walking on one net at their own rates, meeting by observer.light.exchange: the ground level of the
    full two-body walk equals that of one walker at rate t_e + t_p (1/mu = 1/m_e + 1/m_p) exactly, for an exaggerated
    ratio 3, for equal masses (positronium-like) and for the measured ratio; holding the proton still binds more."""
    for L, ratio, alpha in ((6, 3.0, 1.0), (6, 1.0, 2.0), (6, float(config.get("mass_ratio_mp_me")), 1.0)):
        lv = T.levels(L, 1.0, ratio, alpha)
        assert abs(lv["two_body"] - lv["relative_mu"]) < 1e-12
        assert lv["static_proton"] < lv["two_body"]


def test_the_recoil_factor_comes_from_the_rates() -> None:
    """m_e/mu = (t_e + t_p)/t_e = 1 + m_e/m_p, the factor data.nist applies to the Bohr radius."""
    mp = float(config.get("mass_ratio_mp_me"))
    mu = mp * 1.0 / (mp + 1.0)  # the reduced mass in units of m_e, from the textbook definition, not from the rates
    assert abs(T.recoil_factor(mp) - 1.0 / mu) < 1e-14
    assert T.recoil_factor(1.0) == 2.0
    # Pinned to CODATA 2022 proton-electron mass ratio (back in the ledger since 13 Dec, CRY-NEW-178).
    # tolerance: 1e-14 covers IEEE-754 rounding against CODATA 2022 proton-electron mass ratio.
    mp_codata = codata.value("proton-electron mass ratio")[0]
    assert abs(T.recoil_factor(mp) - (1.0 + 1.0 / mp_codata)) < 1e-14


def main() -> int:
    for t in (test_the_two_body_walk_is_one_walker_with_the_reduced_mass, test_the_recoil_factor_comes_from_the_rates):
        t()
        print("ok", t.__name__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
