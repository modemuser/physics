"""Quark and electron in the relativistic and Newtonian views (run 2472)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.modem import modulation as M
from physics.observer.particles import kinematics as PK, pdg_views as PV
from physics.observer.quantum import walk


def test_CRY_NEW_285_quark_electron_relativistic() -> None:
    """Holds: over all 200 matter roots, E^2 - p^2 = m^2 = 4 E_e E_o exact (rest singlets e: 6, u: 12, d: 14;
    moving doublets L: 6 sqrt(6) at |u|=1/5, Q: 6 sqrt(10) at |u|=1/19; antiparticles equal mass, opposite u),
    and the walk dispersion cos(omega) = cos(m) cos(phi) satisfies the relativistic mass shell."""
    tbl = PK.matter_seesaw_table()
    assert tbl["e"]["m2"] == 36 and tbl["e"]["u_abs"] == {Fraction(0)}
    assert tbl["u"]["m2"] == 144 and tbl["u"]["u_abs"] == {Fraction(0)}
    assert tbl["d"]["m2"] == 196 and tbl["d"]["u_abs"] == {Fraction(0)}
    assert tbl["L"]["m2"] == 216 and tbl["L"]["u_abs"] == {Fraction(1, 5)}
    assert tbl["Q"]["m2"] == 360 and tbl["Q"]["u_abs"] == {Fraction(1, 19)}
    for name, conj in (("e", "e^c"), ("u", "u^c"), ("d", "d^c"), ("L", "Lbar"), ("Q", "Qbar")):
        assert tbl[name]["m2"] == tbl[conj]["m2"]
        assert tbl[name]["E"] == tbl[conj]["E"]
        assert tbl[name]["u_abs"] == tbl[conj]["u_abs"]
        assert tbl[name]["shell_ok"] is True
    m_val = 0.01
    p_vec = (0.003, -0.002, 0.005)
    w = walk.law_omega(p_vec[0], p_vec[1], p_vec[2], m_val)
    assert abs(w * w - (m_val * m_val + sum(x * x for x in p_vec))) < 1e-6


def test_CRY_NEW_286_quark_electron_newtonian() -> None:
    """Holds: SymPy slow limit of E = m cosh phi gives E = m + m v^2/2 + O(v^4), and the walk dispersion
    arccos(cos m cos(k/2)) - m = k^2/(8 tan m) + O(k^4) (inertia m_walk = tan m); on the screen, every electron root
    is colourless (b_3 = 0, passes check_confined) while every single quark root has b_3 = 2/3 and fails check_confined."""
    res = PK.slow_limit_and_confinement()
    assert res["sympy_slow_limit_ok"] is True
    assert res["sympy_walk_slow_ok"] is True
    assert res["electron_confined_count"] == 10
    assert {M.brightness(r)[3] for r in res["electron_roots"]} == {Fraction(0)}
    assert res["quark_rejected_count"] == 150
    assert {M.brightness(r)[3] for r in res["quark_roots"]} == {Fraction(2, 3)}


def test_CRY_NEW_287_bare_seesaw_mass_ratios() -> None:
    """The bare holon seesaw's mass ratios are of order one: m_u/m_e = 2, m_d/m_e = 7/3, m_Q/m_e = sqrt(10), from the
    rest masses m^2 = 4 E_e E_o of the matter roots (facts of the package). That they are the PDG's ratios is the target
    row up_electron_bare, down_electron_bare, top_electron_bare of observer.particles.pdg_views, stated by
    observer/particles/test_pdg_views.py::test_target_every_target_row_is_the_pdgs (an expected failure)."""
    tbl = PK.matter_seesaw_table()
    ratio = lambda k: math.sqrt(Fraction(tbl[k]["m2"], tbl["e"]["m2"]))
    assert math.isclose(ratio("u"), 2) and math.isclose(ratio("d"), math.sqrt(Fraction(49, 9)))
    assert math.isclose(ratio("Q"), math.sqrt(10))
    gaps = PK.pdg_matter_ratio_gaps()
    for key, k in (("u/e", "u"), ("d/e", "d"), ("Q/e", "Q")):
        assert math.isclose(gaps[key][0], ratio(k)), key
    for key, g in (("up_electron_bare", "u/e"), ("down_electron_bare", "d/e"), ("top_electron_bare", "Q/e")):
        assert PV.row(key).predicted == gaps[g][0], key


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
