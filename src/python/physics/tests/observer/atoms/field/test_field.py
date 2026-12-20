"""Run 2338: the energy engine (physics.observer.atoms.field.self_consistent) and the outlier pattern (physics.observer.atoms.valence.outliers)."""
from __future__ import annotations

import sys
from functools import lru_cache

from physics.observer.atoms.field import self_consistent as F
from physics.observer.atoms import valence as V
from physics.tests.targets import expected_failure

# Tests that take minutes (run with CORE_SLOW=1): the move scans, Dirac ionizations, neon's second order.
SLOW: list[str] = ["test_the_local_engine_moves_chromium_and_copper",
                   "test_target_ionization_of_silver_and_gold_with_dirac_is_nists",
                   "test_the_exact_engine_moves_with_dirac_and_with_correlation"] # neon (3 s) back in the default run (run 2445)

# Cutoff above every core orbital energy (correlation.second_order defaults to frozen=5.0 Ha) for all-electron MP2.
ALL_ELECTRONS_FROZEN = 1e9


def test_the_engine_on_hydrogen_and_helium() -> None:
    """Package regression pins (local-exchange engine, run 2338): hydrogen -0.4571 Ha (local exchange leaves one
    electron's own field), helium -2.7236 Ha, and helium's 1s2s singlet above its triplet (sum rule) with splitting
    between 1.0 and 1.2 eV (measured 0.796).
    tolerance: 2e-4 Ha covers 4-decimal rounding (5e-5) of the run-2338 pins plus SCF/grid convergence; [1.0, 1.2] eV brackets the positive local-exchange splitting (~1.1 eV vs NIST 0.796 eV)."""
    assert abs(F.solve(1, {"1s": (1, 0)})["E"] + 0.4571) < 2e-4
    he = F.solve(2, {"1s": (1, 1)})["E"]
    assert abs(he + 2.7236) < 2e-4
    trip = F.solve(2, {"1s": (1, 0), "2s": (1, 0)})["E"]
    mixed = F.solve(2, {"1s": (1, 0), "2s": (0, 1)})["E"]
    split = (2 * mixed - trip - trip) * F.HARTREE_EV
    assert 1.0 < split < 1.2


def test_the_outliers_early_in_a_row_lie_below_the_threshold() -> None:
    """Run 2338's lead: the atoms that leave the built order early in a row all lie below the Z_c of the level being
    filled; the 5d row, which starts above its Z_c, has none; the late ones (Cu, Ru to Ag, Pt, Au, Lr) lie above."""
    out = V.outliers()
    early = [o["z"] for o in out if o["early"]]
    assert early == [24, 41, 42, 57, 58, 64, 89, 90, 91, 92, 93, 96]
    assert [o["z"] for o in out if not o["early"]] == [29, 44, 45, 46, 47, 78, 79, 103]
    assert not any(o["early"] and o["level"] == "5d" for o in out)


def test_exact_exchange_reaches_the_hartree_fock_limit_and_the_lithium_2p() -> None:
    """Run 2340 (observer.atoms.field.hartree_fock): published Hartree-Fock limits from physics.data.hf_limits
    (Lehtola 2019, Int. J. Quantum Chem. 119, e25945, arXiv:1810.11651, Table 3, finite-element column) for helium
    and neon, exact hydrogen (-0.5 Ha), lithium 2p (-7.365069 Ha, Froese Fischer 1977), plus the
    package HF 2s->2p regression pin 1.841 eV (measured 1.848), no electron meeting itself.
    tolerance: 1e-8 Ha for exact H in 34 basis functions; 1e-5, 2e-4, 2e-5 Ha cover 34-function even-tempered basis truncation on He, Ne, Li 2p; 0.005 eV covers 3-decimal rounding of the 1.841 eV pin."""
    from physics.data import hf_limits
    from physics.observer.atoms.field import hartree_fock as X
    assert abs(X.solve(1, {"1s": (1, 0)})["E"] + 0.5) < 1e-8
    assert abs(X.solve(2, {"1s": (1, 1)})["E"] - hf_limits.value("He")) < 1e-5
    assert abs(X.solve(10, {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3)})["E"] - hf_limits.value("Ne")) < 2e-4
    li = X.solve(3, {"1s": (1, 1), "2s": (1, 0)})["E"]
    li2p = X.solve(3, {"1s": (1, 1), "2p": (1, 0)})["E"]
    # Froese Fischer 1977, The Hartree-Fock Method for Atoms
    assert abs(li2p + 7.365069) < 2e-5 and abs((li2p - li) * X.HARTREE_EV - 1.841) < 0.005


def test_dirac_one_electron_levels() -> None:
    """Run 2342: the engine's one-electron part with Dirac's equation (spin-free, exactly decoupled, c = 1/alpha from
    the ledger) gives Dirac's 1s, c^2 (sqrt(1 - (Z/c)^2) - 1), at Z = 20 to 1e-6 and at Z = 80 to 1e-4 relative."""
    from physics.observer.atoms.field import hartree_fock as X
    for z, tol in ((20, 1e-6), (80, 1e-4)):
        e, d = X.one_electron_1s(z)
        assert abs((e - d) / d) < tol, (z, e, d)


def test_second_order_correlation_on_helium_and_lithium() -> None:
    """Package numerical regression pins (run 2344, observer.atoms.field.correlation): helium's second-order correlation
    deepens with l_max (-0.035517 at l_max 2, -0.036666 at 4, -0.036825 at 6; limit -0.0374), giving He ionization
    24.445 eV at l_max 4 and 24.449 eV at l_max 6 (field only 23.447 eV), and all-electron lithium's 5.383 eV (field
    only 5.343 eV; measured 24.587, 5.392).
    tolerance: 2e-6 Ha covers basis/SCF convergence and 6-decimal rounding; 0.005 / 0.002 eV cover 3-decimal rounding of the ionization pins."""
    from physics.observer.atoms.field import correlation as C
    from physics.observer.atoms.field import hartree_fock as X
    e2s = {}
    for lm, e2 in ((2, -0.035517), (4, -0.036666), (6, -0.036825)):
        e2s[lm] = C.second_order(2, {"1s": (1, 1)}, l_max=lm)["E2"]
        assert abs(e2s[lm] - e2) < 2e-6
    assert e2s[6] < e2s[4] < e2s[2] < 0
    hep = C.second_order(2, {"1s": (1, 0)})
    he4 = C.second_order(2, {"1s": (1, 1)}, l_max=4)
    assert abs((hep["E"] - he4["E"]) * X.HARTREE_EV - 24.445) < 0.005
    he6 = C.second_order(2, {"1s": (1, 1)}, l_max=6)
    assert abs((hep["E"] - he6["E"]) * X.HARTREE_EV - 24.449) < 0.002
    assert abs((hep["E_field"] - he6["E_field"]) * X.HARTREE_EV - 23.447) < 0.002
    li = C.second_order(3, {"1s": (1, 1), "2s": (1, 0)}, frozen=ALL_ELECTRONS_FROZEN)
    lip = C.second_order(3, {"1s": (1, 1)}, frozen=ALL_ELECTRONS_FROZEN)
    assert abs((lip["E"] - li["E"]) * X.HARTREE_EV - 5.383) < 0.002
    tot, fld = C.ionization(3, {"1s": (1, 1), "2s": (1, 0)}, {"1s": (1, 1)}, frozen=ALL_ELECTRONS_FROZEN)
    assert abs(tot - 5.383) < 0.002 and abs(fld - 5.343) < 0.002


def test_outlier_configurations_come_from_one_place() -> None:
    """Runs 2339 to 2344 set each atom of the outlier rows beside the same atom with its row's move made; both
    configurations come from observer.atoms.valence.configs. The move is the row's level (3d: 4s to 3d, 4f: 4f to 5d, ...);
    two electrons move in Pd and Th; the measured configuration makes the move in 14 of the 22 (outliers())."""
    assert len(V.OUTLIER_STUDY) == 22
    built, moved = V.configs(24)
    assert built == {"1s": 2, "2s": 2, "2p": 6, "3s": 2, "3p": 6, "3d": 4, "4s": 2}
    assert moved["3d"] == 5 and moved["4s"] == 1 and sum(moved.values()) == sum(built.values())
    assert V.outlier_move(46) == ("5s", "4d", 2, True) and V.outlier_move(90) == ("5f", "6d", 2, True)
    assert V.outlier_move(74) == ("6s", "5d", 1, False) and V.outlier_move(63) == ("4f", "5d", 1, False)
    measured = [z for z in V.OUTLIER_STUDY if V.outlier_move(z)[3]]
    assert measured == [24, 29, 41, 42, 46, 47, 57, 58, 64, 78, 79, 90, 92, 96]
    out = {o["z"]: o["moved"] for o in V.outliers()}
    for z in measured:
        src, dst, k, _ = V.outlier_move(z)
        assert out[z] == {src: -k, dst: k}, z


def test_the_exact_engine_moves_chromium() -> None:
    """Run 2340 (observer.atoms.field.hartree_fock.move_energy): with exact exchange 4s to 3d in Cr changes the energy by -1.217 eV
    (the local engine, run 2339: -2.596; measured: Cr moves). The engine moves where the change is negative."""
    from physics.observer.atoms.field import hartree_fock as X
    r = X.move_energy(24)
    assert abs(r["delta_eV"] + 1.217) < 0.005 and r["engine_moves"] and r["measured_moves"]


def test_exact_exchange_reaches_beryllium_and_argon() -> None:
    """Run 2340: beryllium and argon within 1e-5 and 3e-4 Ha of the published Hartree-Fock limits in
    physics.data.hf_limits (Lehtola 2019, Int. J. Quantum Chem. 119, e25945, arXiv:1810.11651, Table 3,
    finite-element column).
    tolerance: 1e-5 and 3e-4 Ha cover the 34-function even-tempered basis truncation errors (+7.9e-6 and +2.6e-4 Ha)."""
    from physics.data import hf_limits
    from physics.observer.atoms.field import hartree_fock as X
    be = X.solve(4, {"1s": (1, 1), "2s": (1, 1)})["E"]
    ar = X.solve(18, {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3), "3s": (1, 1), "3p": (3, 3)})["E"]
    assert abs(be - hf_limits.value("Be")) < 1e-5 and abs(ar - hf_limits.value("Ar")) < 3e-4


def test_helium_and_lithium_ionization_with_exact_exchange() -> None:
    """Package Hartree-Fock regression pins (run 2340): He 1s^2 to 1s 23.447 eV (measured 24.587), 1s2s triplet and
    singlet 18.706 and 19.853 eV (split 1.147 vs measured 0.796), and Li ionization 5.343 eV (measured 5.392)."""
    from physics.observer.atoms.field import hartree_fock as X
    he = X.energy(2, {"1s": (1, 1)})
    assert abs(X.ionization(2, {"1s": (1, 1)}, {"1s": (1, 0)}) - 23.447) < 0.002
    trip = X.energy(2, {"1s": (1, 0), "2s": (1, 0)})
    sing = 2 * X.energy(2, {"1s": (1, 0), "2s": (0, 1)}) - trip
    assert abs((trip - he) * X.HARTREE_EV - 18.706) < 0.002 and abs((sing - he) * X.HARTREE_EV - 19.853) < 0.002
    assert abs(X.ionization(3, {"1s": (1, 1), "2s": (1, 0)}, {"1s": (1, 1)}) - 5.343) < 0.002


def test_the_local_engine_moves_chromium_and_copper() -> None:
    """Package regression pins (run 2339, observer.atoms.field.self_consistent.move_energy): the local-exchange engine's
    change for 4s to 3d is -2.596 eV in Cr, -2.182 in Cu, -2.023 in Nb (5s to 4d), and -4.750 in Ag; each moves, as
    measured."""
    for z, d in ((24, -2.596), (29, -2.182), (41, -2.023), (47, -4.750)):
        r = F.move_energy(z)
        assert abs(r["delta_eV"] - d) < 0.005 and r["engine_moves"] and r["measured_moves"], (z, r)


def _ag_au_today() -> str:
    from physics.data import nist
    from physics.observer.atoms.field import hartree_fock as X
    ie = nist.ionization_energies(0)
    parts = []
    for z in (47, 79):
        sym, v = ie[z]
        ours = X.first_ionization(z, relativistic=True)
        parts.append(f"{sym} {ours:.3f} vs {v.x:.3f} eV ({100 * (ours / v.x - 1):+.1f} per cent)")
    return "Dirac Hartree-Fock without correlation lies below NIST: " + ", ".join(parts)


@expected_failure(_ag_au_today)
def test_target_ionization_of_silver_and_gold_with_dirac_is_nists() -> None:
    """Target (NIST ASD): the first ionization energies of Ag (5s) and Au (6s) from the package with Dirac's equation
    (observer.atoms.field.hartree_fock.first_ionization, relativistic=True) are NIST's within NIST's uncertainty."""
    from physics.data import nist
    from physics.observer.atoms.field import hartree_fock as X
    ie = nist.ionization_energies(0)
    for z in (47, 79):
        sym, v = ie[z]
        ours = X.first_ionization(z, relativistic=True)
        assert abs(ours - v.x) <= v.s, (sym, ours, v.x, v.s)


def test_the_exact_engine_moves_with_dirac_and_with_correlation() -> None:
    """Package regression pins (runs 2342 and 2344, move_energy with relativistic=True and
    observer.atoms.field.correlation.move_energy): copper's 4s to 3d is +0.068 eV with Dirac's equation (the engine
    stays, measured moves) and -3.461 eV with second-order correlation; chromium -1.010 eV (Dirac) and -2.406 eV
    (correlation)."""
    from physics.observer.atoms.field import correlation as C
    rcu = C.move_energy(29, l_max=4, relativistic=True)
    assert abs(rcu["delta_eV"] + 3.461) < 0.005 and abs(rcu["delta_field_eV"] - 0.068) < 0.005
    r = C.move_energy(24, l_max=4, relativistic=True)
    assert abs(r["delta_eV"] + 2.406) < 0.005 and abs(r["delta_field_eV"] + 1.010) < 0.005


def test_neon_second_order_all_electrons() -> None:
    """Package regression pin (run 2344): neon's all-electron second-order correlation at l_max 4, cut 40 Ha, with
    ALL_ELECTRONS_FROZEN disabling the 5 Ha core freeze so 1s is correlated: -0.32132 Ha."""
    from physics.observer.atoms.field import correlation as C
    ne = C.second_order(10, {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3)}, frozen=ALL_ELECTRONS_FROZEN)
    assert abs(ne["E2"] + 0.32132) < 2e-5


def test_first_ionization_takes_the_p_electron() -> None:
    """Package Hartree-Fock regression pins (observer.atoms.field.hartree_fock.first_ionization, the configurations
    averaged, no correlation): the first ionization of B to Ne and Al to Ar takes the outer p electron, not the s
    below it, giving the twelve values below in eV (NIST's energies are the target that follows). Taking the s electron
    instead put neon at more than twice its measured value.
    tolerance: 0.002 eV (~7e-5 Ha) covers SCF/basis convergence and 4-decimal rounding of the HF regression pins.
    Pure numerics (17.4 s cold): radial Hartree-Fock SCF solves for 12 open-shell p-row neutrals and cations (B-Ne, Al-Ar)."""
    ours = {5: 7.9386, 6: 10.8114, 7: 14.0032, 8: 11.8776, 9: 15.6556, 10: 19.8105,
            13: 5.4977, 14: 7.6593, 15: 10.0486, 16: 9.0386, 17: 11.7827, 18: 14.7661}
    for z, e in ours.items():
        assert abs(_hartree_fock(z) - e) < 0.002, (z, _hartree_fock(z))


P_ROWS = (*range(5, 11), *range(13, 19))


@lru_cache(maxsize=None)
def _hartree_fock(z: int) -> float:
    from physics.observer.atoms.field import hartree_fock as X
    return X.first_ionization(z)


def _p_row_ionizations() -> dict[int, tuple[str, float, float, float]]:
    """{Z: (symbol, Hartree-Fock, NIST, NIST's uncertainty)} on the p rows, in eV"""
    from physics.data import nist
    ie = nist.ionization_energies(0)
    return {z: (ie[z][0], _hartree_fock(z), ie[z][1].x, ie[z][1].s) for z in P_ROWS}


def _p_rows_today() -> str:
    off = {sym: 100 * (hf / nist - 1) for sym, hf, nist, _ in _p_row_ionizations().values()}
    lo, hi = min(off, key=off.get), max(off, key=off.get)
    below = sum(v < 0 for v in off.values())
    return (f"Hartree-Fock with no correlation lies below NIST on {below} of {len(off)}, by {-off[hi]:.1f} ({hi}) to "
            f"{-off[lo]:.1f} per cent ({lo}); the correlation is not in first_ionization")


@expected_failure(_p_rows_today)
def test_target_the_first_ionization_of_the_p_rows_is_nists() -> None:
    """Target (NIST ASD): the first ionization energies of B to Ne and Al to Ar from the package are NIST's within
    NIST's uncertainty."""
    for z, (sym, ours, nist, s) in _p_row_ionizations().items():
        assert abs(ours - nist) <= s, (sym, ours, nist)


def test_closed_shell_spin_symmetry_and_mp2_selection_rules_match_direct() -> None:
    """Guard: spin-paired Hartree-Fock matches _solve_direct on He, Be, Ne (same E to a part in 1e12, same eps keys and
    values within 1e-12, same fock/coef/orbitals shapes/length); selection-rule MP2 matches _second_order_direct on
    Be, B (open-shell), and Ne within 1e-12 Ha."""
    import numpy as np
    from physics.observer.atoms.field import correlation as C
    from physics.observer.atoms.field import hartree_fock as X
    for z, cfg in ((2, {"1s": (1, 1)}),
                   (4, {"1s": (1, 1), "2s": (1, 1)}),
                   (10, {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3)})):
        res = X.solve(z, cfg)
        ref = X._solve_direct(z, cfg)
        assert abs(res["E"] - ref["E"]) < 1e-12 * max(1.0, abs(ref["E"])), (z, res["E"], ref["E"])   # tolerance: rounding; neon's -128.5 E_h holds 13 digits after the point at most, and the two sums differ in order
        assert set(res["eps"]) == set(ref["eps"]), z
        for k in ref["eps"]:
            assert abs(res["eps"][k] - ref["eps"][k]) < 1e-12, (z, k, res["eps"][k], ref["eps"][k])
        assert set(res["fock"]) == set(ref["fock"]) and set(res["coef"]) == set(ref["coef"]), z
        for k in ref["fock"]:
            assert res["fock"][k].shape == ref["fock"][k].shape
            assert res["coef"][k].shape == ref["coef"][k].shape
            assert np.allclose(res["fock"][k], ref["fock"][k], atol=1e-12)
        assert len(res["orbitals"]) == len(ref["orbitals"])
    for z, cfg in ((4, {"1s": (1, 1), "2s": (1, 1)}),
                   (5, {"1s": (1, 1), "2s": (1, 1), "2p": (1, 0)}),
                   (10, {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3)})):
        st = X.solve(z, cfg)
        got = C._second_order_uncached(z, cfg, l_max=4, e_cut=40.0, frozen=5.0, relativistic=False, state=st)
        want = C._second_order_direct(z, cfg, l_max=4, e_cut=40.0, frozen=5.0, relativistic=False, state=st)
        assert abs(got["E2"] - want["E2"]) < 1e-12, (z, got["E2"], want["E2"])
        assert got["n_occ"] == want["n_occ"] and got["n_virtual"] == want["n_virtual"], z


def main() -> int:
    for t in (test_the_engine_on_hydrogen_and_helium, test_the_outliers_early_in_a_row_lie_below_the_threshold, test_exact_exchange_reaches_the_hartree_fock_limit_and_the_lithium_2p, test_dirac_one_electron_levels, test_second_order_correlation_on_helium_and_lithium, test_outlier_configurations_come_from_one_place, test_the_exact_engine_moves_chromium, test_exact_exchange_reaches_beryllium_and_argon, test_helium_and_lithium_ionization_with_exact_exchange, test_the_local_engine_moves_chromium_and_copper, test_target_ionization_of_silver_and_gold_with_dirac_is_nists, test_the_exact_engine_moves_with_dirac_and_with_correlation, test_neon_second_order_all_electrons, test_first_ionization_takes_the_p_electron,
              test_closed_shell_spin_symmetry_and_mp2_selection_rules_match_direct,
              test_target_the_first_ionization_of_the_p_rows_is_nists):
        out = t()
        print(f"xfail {t.__name__} -- {out[len('expected failure: '):]}" if isinstance(out, str) else f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
