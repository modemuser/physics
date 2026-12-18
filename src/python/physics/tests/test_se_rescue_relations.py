"""Algebraic relations uncovered by Step B of the run 2796 pairwise covering array.

Targets:
  - gravity_halvings + weak_per_day: bare gravitational coupling at the reading point obeys the exact
    level-set invariant weak_per_day * 2**(-gravity_halvings) == 2**(-120) (alpha_G_bare == 2**(-127))
    across (120, 1), (121, 2), and (122, 4), while proton-read screening breaks the degeneracy to (120, 1).
  - mass_angle + net_potential: on on_the_net.net_atom, potential='electric' at mass_angle=m equals
    potential='kernel' at a_B = pi / (tan(m) * electric_coupling) identically across the mass-angle grid.
  - reading_share + weak_per_day: alpha_em obeys weak_per_day * reading_share * (1 - reading_share) == 15/64,
    while sin^2 theta_W = reading_share * (1 - reading_share) cancels weak_per_day and breaks the level set.
  - strong_per_day + weak_per_day: in modem.translation.unification, t_23 = (180/23) * (1/weak_per_day -
    1/strong_per_day) exactly across the grid, rescuing test_ring_scale whenever 1/w - 1/s clears the floor.
"""
from __future__ import annotations

from fractions import Fraction
import importlib.util
from pathlib import Path
from typing import Any

from physics.tests.targets import run_module  # pyright: ignore[reportUnknownVariableType]

ROOT = Path(__file__).resolve().parents[4]
TOOL_PATH = ROOT / "tools" / "rescue_relations.py"


def _load_tool() -> Any:
    assert TOOL_PATH.is_file(), f"missing {TOOL_PATH}"
    spec = importlib.util.spec_from_file_location("tools_rescue_relations", TOOL_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_gravity_halvings_weak_per_day_bare_alpha_g_invariant() -> None:
    """weak_per_day * 2**(-gravity_halvings) == 2**(-120) holds at (120,1), (121,2), (122,4); screening breaks it."""
    rr = _load_tool()
    grid = rr.scan_gravity_halvings_weak_per_day()
    passing = {(row["gravity_halvings"], row["weak_per_day"]) for row in grid["rows"] if row["bare_invariant_holds"]}
    assert passing == {(120, 1), (121, 2), (122, 4)}, passing
    for row in grid["rows"]:
        expected = Fraction(row["weak_per_day"], 1) * Fraction(1, 2 ** row["gravity_halvings"]) == Fraction(1, 2 ** 120)
        assert row["bare_invariant_holds"] == expected, row
    # Proton-read screening breaks the degeneracy: only (120, 1) passes the measured alpha_G tolerance
    read_passing = {(row["gravity_halvings"], row["weak_per_day"]) for row in grid["rows"] if row["proton_read_within_tol"]}
    assert read_passing == {(120, 1)}, read_passing


def test_mass_angle_net_potential_electric_kernel_equivalence() -> None:
    """net_atom(potential='electric', m) == net_atom(potential='kernel', a_B=pi/(tan(m)*electric_coupling), m)."""
    rr = _load_tool()
    res = rr.scan_mass_angle_net_potential()
    assert len(res["rows"]) == 3
    for row in res["rows"]:
        assert row["n_levels_electric"] == row["n_levels_kernel"], row
        assert row["max_abs_diff"] < 1e-12, row


def test_reading_share_weak_per_day_em_level_set_and_breaking() -> None:
    """weak_per_day * omega * (1 - omega) == 15/64 preserves alpha_em, while sin^2 theta_W breaks degeneracy."""
    rr = _load_tool()
    res = rr.scan_reading_share_weak_per_day()
    assert res["alpha_em_matches"] == [(Fraction(3, 8), 1)], res["alpha_em_matches"]
    for row in res["rows"]:
        assert row["alpha_em_exact"] == Fraction(row["weak_per_day"], 30) * row["omega"] * (1 - row["omega"])
        assert row["sin2_theta_w"] == row["omega"] * (1 - row["omega"])
    # Check non-grid rational compensation (e.g. w=1 at 3/8 vs w=15/16 at 1/2 gives identical alpha_em, different sin^2)
    assert res["off_grid_sin2_differs"] is True


def test_strong_per_day_weak_per_day_ring_scale_reciprocal_threshold() -> None:
    """t_23 = (180/23) * (1/weak_per_day - 1/strong_per_day) governs the ring-scale rescue threshold."""
    rr = _load_tool()
    res = rr.scan_strong_per_day_weak_per_day()
    for row in res["rows"]:
        s, w = row["strong_per_day"], row["weak_per_day"]
        assert row["t_23_exact"] == Fraction(180, 23) * (Fraction(1, w) - Fraction(1, s)), row
    passing = {(r["strong_per_day"], r["weak_per_day"]) for r in res["rows"] if r["ring_scale_passes"]}
    assert (4, 3) in passing and (5, 3) in passing, passing
    assert (3, 3) not in passing and (5, 4) not in passing, passing


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
