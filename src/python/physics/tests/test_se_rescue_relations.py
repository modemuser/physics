"""Algebraic relations uncovered by Step B of the run 2796 pairwise covering array.

Targets:
  - gravity_halvings + weak_per_day: bare gravitational coupling at the reading point obeys the exact
    level-set invariant weak_per_day * 2**(-gravity_halvings) == 2**(-120) (alpha_G_bare == 2**(-127))
    across (120, 1), (121, 2), and (122, 4), while proton-read screening breaks the degeneracy to (120, 1).
  - mass_angle + net_potential: held exact place-by-place in observer/atoms/test_atom.py::test_the_electric_potential_is_the_kernel_potential_at_the_bohr_length_of_its_coupling (not duplicated here).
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
    """weak_per_day * 2**(-gravity_halvings) equals the default ratio at (120,1), (121,2), (122,4); screening breaks it."""
    from physics import config
    from physics.data import codata
    from physics.modem import projection
    from physics.modem.projection.reading_point import reading_point

    default_gh = int(config.DEFAULTS["gravity_halvings"].value)
    default_w = int(config.DEFAULTS["weak_per_day"].value)
    default_ratio = Fraction(default_w, 2 ** default_gh)
    target_bare = projection.gravitational_coupling(reading_point())
    g_val, g_sig, _ = codata.value("Newtonian constant of gravitation")
    codata_rel_tol = g_sig / g_val

    rr = _load_tool()
    grid = rr.scan_gravity_halvings_weak_per_day()
    passing = {(row["gravity_halvings"], row["weak_per_day"]) for row in grid["rows"] if row["bare_invariant_holds"]}
    assert passing == {(120, 1), (121, 2), (122, 4)}, passing
    for row in grid["rows"]:
        expected = Fraction(row["weak_per_day"], 1) * Fraction(1, 2 ** row["gravity_halvings"]) == default_ratio
        assert row["bare_invariant_holds"] == expected, row
        assert (row["alpha_G_bare"] == target_bare) == expected, row
        assert (abs(row["proton_read_rel_err"]) < codata_rel_tol) == row["proton_read_within_tol"], row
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
    """weak_per_day * omega * (1 - omega) preserves default alpha_em along its level set, while sin^2 theta_W breaks degeneracy."""
    from physics import config
    from physics.modem import projection
    from physics.modem.projection.reading_point import reading_point
    from physics.modem.translation import unification

    default_u = reading_point()
    default_omega = (1 + default_u) / 2
    default_w = int(config.DEFAULTS["weak_per_day"].value)
    default_a_em = projection.fine_structure(default_u)
    default_sin2 = unification.hinge_weak_angle(default_u)
    level_set_const = default_w * default_sin2

    rr = _load_tool()
    res = rr.scan_reading_share_weak_per_day()
    assert res["alpha_em_matches"] == [(default_omega, default_w)], res["alpha_em_matches"]
    for row in res["rows"]:
        assert row["alpha_em_exact"] == Fraction(row["weak_per_day"], 30) * row["omega"] * (1 - row["omega"])
        assert row["sin2_theta_w"] == row["omega"] * (1 - row["omega"])
        assert (row["alpha_em_exact"] == default_a_em) == ((row["omega"], row["weak_per_day"]) in res["alpha_em_matches"])

    # Live off-grid rational compensation via physics.modem.projection and unification
    alt_omega = Fraction(1, 2)
    alt_w = level_set_const / (alt_omega * (1 - alt_omega))
    with config.override(reading_share=str(alt_omega), weak_per_day=alt_w):
        u_alt = reading_point()
        a_em_alt = projection.fine_structure(u_alt)
        sin2_alt = unification.hinge_weak_angle(u_alt)
    assert a_em_alt == default_a_em
    assert sin2_alt != default_sin2


def test_strong_per_day_weak_per_day_ring_scale_reciprocal_threshold() -> None:
    """t_23 = (180/23) * (1/weak_per_day - 1/strong_per_day) governs the ring-scale rescue threshold across all 20 rows."""
    rr = _load_tool()
    res = rr.scan_strong_per_day_weak_per_day()
    assert len(res["rows"]) == 20
    passing_diffs: list[Fraction] = []
    failing_diffs: list[Fraction] = []
    for row in res["rows"]:
        s, w = row["strong_per_day"], row["weak_per_day"]
        diff = Fraction(1, w) - Fraction(1, s)
        assert row["t_23_exact"] == Fraction(180, 23) * diff, row
        if row["ring_scale_passes"]:
            passing_diffs.append(diff)
        else:
            failing_diffs.append(diff)
    assert passing_diffs and failing_diffs
    floor = min(passing_diffs)
    assert max(failing_diffs) < floor
    passing = {(r["strong_per_day"], r["weak_per_day"]) for r in res["rows"] if r["ring_scale_passes"]}
    assert (4, 3) in passing and (5, 3) in passing, passing
    assert (3, 3) not in passing and (5, 4) not in passing, passing
    for row in res["rows"]:
        diff = Fraction(1, row["weak_per_day"]) - Fraction(1, row["strong_per_day"])
        assert row["ring_scale_passes"] == (diff >= floor), row


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
