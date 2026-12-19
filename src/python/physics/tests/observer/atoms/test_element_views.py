"""The elements in holons, waves, projection, lens, statistical and Newtonian views (run 2475)."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.observer.atoms import element_views as EV
from physics.observer.atoms import targets as atom_targets
from physics.tests.targets import run_module


def test_CRY_NEW_302_elements_waves() -> None:
    """Holds: for Z protons, N neutrons and Z electrons across all elements Z = 1..118, charges cancel
    Q = -f/6 + s2/30 = 0 with steady wave f = -3N and period-2 wave s2 = -15N."""
    for Z in range(1, 119):
        N = 0 if Z == 1 else round(1.5 * Z)
        el = EV.element_waves_and_projection(Z, N)
        assert el["Q"] == 0
        assert el["f"] == -3 * N
        assert el["s2"] == -15 * N


def test_CRY_NEW_303_elements_projection() -> None:
    """Holds: for Z protons, N neutrons and Z electrons, E_e = 12Z + 9N, E_o = 18Z + 6N, B = 15(2Z + N),
    Bu = 3(N - 2Z), and u = (N - 2Z)/(5(2Z + N)) (u = -1/15 on N = Z)."""
    for Z, N in ((1, 0), (2, 2), (6, 6), (26, 30), (79, 118)):
        el = EV.element_waves_and_projection(Z, N)
        assert el["E_e"] == 12 * Z + 9 * N and el["E_o"] == 18 * Z + 6 * N
        assert el["B"] == 15 * (2 * Z + N) and el["Bu"] == 3 * (N - 2 * Z)
        assert el["u"] == Fraction(N - 2 * Z, 5 * (2 * Z + N))
    assert EV.element_waves_and_projection(6, 6)["u"] == Fraction(-1, 15)


def test_CRY_NEW_305_elements_statistical() -> None:
    """Holds: Thomas-Fermi statistical atom E_TF(Z) = (3/(7 B0)) chi'(0) Z^(7/3) tracks Hartree-Fock energies
    (He, Be, Ne, Ar) from above with relative excess narrowing as Z grows; NIST noble-gas closures are
    [2, 10, 18, 36, 54, 86] (atom_targets.MEASURED_CLOSURES)."""
    cmp = EV.compare_tf_with_hf()
    assert tuple(cmp["closed_shells"]) == atom_targets.MEASURED_CLOSURES == (2, 10, 18, 36, 54, 86)
    ratios = [cmp["by_Z"][z]["E_TF"] / cmp["by_Z"][z]["E_HF"] for z in (2, 4, 10, 18)]
    assert all(r > 1.0 for r in ratios)
    assert ratios[0] > ratios[1] > ratios[2] > ratios[3]
    assert ratios[3] < 1.28


def test_CRY_NEW_306_elements_newtonian() -> None:
    """Holds: SymPy coordinate scaling r -> lam r proves classical bare Coulomb V -> V/lam -> -oo (no classical ground state),
    while the Thomas-Fermi screened potential Phi(r) = (Z/r) chi(r/b) decays faster than 1/r (x^3 chi(x) -> ~144)."""
    cl = EV.classical_collapse_and_screening()
    assert cl["coulomb_scaling_minus_one"] is True
    assert cl["tf_far_tail_x3_chi"] > 120.0
    assert cl["chi_decaying_monotone"] is True


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
