"""Run 2338: the energy engine (physics.matter.field) and the outlier pattern (physics.matter.valence.outliers)."""
from __future__ import annotations

import sys

from physics.matter import field as F
from physics.matter import valence as V


def test_the_engine_on_hydrogen_and_helium() -> None:
    """Hydrogen -0.457 Ha (local exchange leaves one electron's own field: the 9 per cent this approximation is known
    for); helium -2.7236 Ha; helium's 1s2s singlet above its triplet (sum rule), splitting 1.10 eV (measured 0.796)."""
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
    """Run 2340 (matter.exchange_field): hydrogen exact, helium and neon at the Hartree-Fock limit, lithium's 2s to 2p
    1.841 eV (measured 1.848), no electron meeting itself."""
    from physics.matter import exchange_field as X
    assert abs(X.solve(1, {"1s": (1, 0)})["E"] + 0.5) < 1e-8
    assert abs(X.solve(2, {"1s": (1, 1)})["E"] + 2.86168) < 1e-5
    assert abs(X.solve(10, {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3)})["E"] + 128.54710) < 2e-4
    li = X.solve(3, {"1s": (1, 1), "2s": (1, 0)})["E"]
    li2p = X.solve(3, {"1s": (1, 1), "2p": (1, 0)})["E"]
    assert abs(li2p + 7.365069) < 2e-5 and abs((li2p - li) * X.HARTREE_EV - 1.841) < 0.005


def test_dirac_one_electron_levels() -> None:
    """Run 2342: the engine's one-electron part with Dirac's equation (spin-free, exactly decoupled, c = 1/alpha from
    the ledger) gives Dirac's 1s, c^2 (sqrt(1 - (Z/c)^2) - 1), at Z = 20 to 1e-6 and at Z = 80 to 1e-4 relative."""
    import numpy as np
    from physics.matter import exchange_field as X
    c = X.light_speed()
    for z, tol in ((20, 1e-6), (80, 1e-4)):
        B = X.Basis(z, n_basis=46, zeta_max_per_z=30.0, relativistic=True).l(0)
        e = np.linalg.eigvalsh(B["X"].T @ B["h"] @ B["X"])[0]
        d = c * c * (np.sqrt(1 - (z / c) ** 2) - 1)
        assert abs((e - d) / d) < tol, (z, e, d)


def test_second_order_correlation_on_helium_and_lithium() -> None:
    """Run 2344 (matter.correlation): helium's second-order correlation -0.036666 Ha at l_max 4 (limit -0.0374); with it
    helium's ionization 24.45 eV and lithium's 5.383 (measured 24.587, 5.392)."""
    from physics.matter import correlation as C
    from physics.matter import exchange_field as X
    he = C.second_order(2, {"1s": (1, 1)}, l_max=4)
    assert abs(he["E2"] + 0.036666) < 2e-6
    hep = C.second_order(2, {"1s": (1, 0)})
    assert abs((hep["E"] - he["E"]) * X.HARTREE_EV - 24.42) < 0.05
    li = C.second_order(3, {"1s": (1, 1), "2s": (1, 0)}, frozen=1e9)
    lip = C.second_order(3, {"1s": (1, 1)}, frozen=1e9)
    assert abs((lip["E"] - li["E"]) * X.HARTREE_EV - 5.383) < 0.005


def main() -> int:
    for t in (test_the_outliers_early_in_a_row_lie_below_the_threshold, test_the_engine_on_hydrogen_and_helium,
              test_exact_exchange_reaches_the_hartree_fock_limit_and_the_lithium_2p,
              test_dirac_one_electron_levels, test_second_order_correlation_on_helium_and_lithium):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
