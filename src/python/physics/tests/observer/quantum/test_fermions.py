"""Run 2323: the swap sign from the sixteen's fermion modes (physics.observer.quantum.fermions)."""
from __future__ import annotations

import sys

import numpy as np
import scipy.sparse as sp

from physics.observer.quantum import fermions as F


def _ac(x, y):  # type: ignore[no-untyped-def]
    return x @ y + y @ x


def test_the_sixteens_two_modes_and_the_places_parity() -> None:
    """CRY-766's two modes (from Weil16's integer matrices) satisfy the full CAR, also with each other, and a place's
    parity (1 - 2 n_up)(1 - 2 n_down) anticommutes with both."""
    a, b = F.place_modes()
    one = np.eye(16)
    for m in (a, b):
        assert np.allclose(_ac(m, m.conj().T), one) and np.allclose(m @ m, 0)
    assert np.allclose(_ac(a, b), 0) and np.allclose(_ac(a, b.conj().T), 0)
    par = F.place_parity()
    assert np.allclose(par @ par, one) and np.allclose(_ac(par, a), 0) and np.allclose(_ac(par, b), 0)


def test_modes_at_different_places_anticommute() -> None:
    """With each place's parity carried past the earlier places, the modes of a net of three places (4096 states)
    satisfy {c_(x,s), c_(y,t)^dagger} = delta_xy delta_st and {c, c} = 0 exactly."""
    c = F.net_modes(3)
    n = 16 ** 3
    for x in range(3):
        for s in (F.UP, F.DOWN):
            for y in range(3):
                for t in (F.UP, F.DOWN):
                    target = sp.identity(n) if (x, s) == (y, t) else sp.csr_matrix((n, n))
                    assert abs(_ac(c[x][s], c[y][t].conj().T) - target).max() < 1e-12
                    assert abs(_ac(c[x][s], c[y][t])).max() < 1e-12


def test_the_modes_give_the_slater_determinant_and_the_swap_sign() -> None:
    """Electrons put in by the modes have the amplitude det[phi_k(x_j) delta(s_j, sigma_k)]; swapping two electrons
    (place and spin) flips the sign for every spin, same-spin pairs included, and two same-spin electrons at one place
    give zero."""
    rng = np.random.default_rng(1)
    orb = rng.normal(size=(3, 3))
    spins = (F.UP, F.UP, F.DOWN)
    for pos, es in [((0, 2, 1), (0, 0, 1)), ((1, 1, 0), (0, 1, 0)), ((1, 0, 2), (0, 1, 0)), ((2, 2, 0), (0, 0, 1))]:
        vals = np.array([[orb[k][x] for k in range(3)] for x in pos])
        m = F.mode_amplitude(orb, spins, pos, es)
        assert abs(m - float(F.amplitude(vals, spins, es))) < 1e-10
        sw = (pos[1], pos[0], pos[2]), (es[1], es[0], es[2])
        assert abs(F.mode_amplitude(orb, spins, *sw) + m) < 1e-10
    assert abs(F.mode_amplitude(orb, spins, (2, 2, 0), (0, 0, 1))) < 1e-12


def test_the_walkers_guide_takes_its_sign_from_the_modes() -> None:
    """The helium and lithium guides (observer.atoms.walkers.signed) now call fermions.amplitude: the triplets and same-spin pairs
    change sign under the swap of two electrons, the singlets and the bosonic three do not."""
    from physics.observer.atoms.walkers import signed as MB
    rng = np.random.default_rng(3)
    for Z, ne, states in [(2, 2, {"1s2s_3S": -1, "1s2p_3P": -1, "1s2s_1S": 1, "1s2p_1P": 1, "1s2": 1}),
                          (3, 3, {"4S": -1, "2S": -1, "2P": -1, "boson": 1})]:
        z1, tbl = MB.core_cusp_table(Z, 0.1)
        for st, sign in states.items():
            pts = tuple(rng.integers(-20, 21, size=(400, 3)) for _ in range(ne))
            psi = MB._psi_t_1e_he_li(pts, 64, Z, 0.1, st, z1, tbl)
            swapped = MB._psi_t_1e_he_li((pts[1], pts[0]) + pts[2:], 64, Z, 0.1, st, z1, tbl)
            assert np.allclose(swapped, sign * psi, atol=1e-12 * np.abs(psi).max())


def test_the_machines_order_is_put_in_and_any_order_gives_the_same_amplitudes() -> None:
    """The places are counted in the machine's order (config place_order); every order of three places gives the same
    amplitudes, so the put-in carries no number."""
    import itertools
    assert list(F.machine_order(np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0], [-1, 0, 0]]), 4)) == [0, 1, 4, 16, 48]
    rng = np.random.default_rng(2)
    orb = rng.normal(size=(3, 3))
    base = F.mode_amplitude(orb, (0, 0, 1), (0, 2, 1), (0, 0, 1))
    for p in itertools.permutations(range(3)):
        assert abs(F.mode_amplitude(orb, (0, 0, 1), (0, 2, 1), (0, 0, 1), order=p) - base) < 1e-12


def test_a_places_two_modes_are_spin_one_half() -> None:
    """The reading as code: S+ = up^dagger down, S- = down^dagger up, S_z = (n_up - n_down)/2 close as su(2); a singly
    occupied place has S^2 = 3/4, an empty or full one 0; two electrons put in by the modes as the triplet have S^2 = 2,
    as the singlet S^2 = 0."""
    sx, sy, sz = F.place_spin()
    assert np.allclose(sx @ sy - sy @ sx, 1j * sz) and np.allclose(sy @ sz - sz @ sy, 1j * sx)
    assert set(np.round(np.linalg.eigvalsh(sx @ sx + sy @ sy + sz @ sz), 9)) == {0.0, 0.75}
    X, Y, Z = F.net_spin(2)
    s2 = X @ X + Y @ Y + Z @ Z
    c, v = F.net_modes(2), F.net_vacuum(2)
    trip = c[0][F.UP].conj().T @ (c[1][F.UP].conj().T @ v)
    sing = c[0][F.UP].conj().T @ (c[1][F.DOWN].conj().T @ v) - c[0][F.DOWN].conj().T @ (c[1][F.UP].conj().T @ v)
    for st, want in ((trip, 2.0), (sing, 0.0)):
        st = st / np.linalg.norm(st)
        assert abs(np.vdot(st, s2 @ st).real - want) < 1e-12


def test_the_pairs_space_sign_is_read_from_the_modes() -> None:
    """Two electrons on two places: swapping their places flips the triplet and keeps the singlet (feynman_kac's exact
    two-electron sectors take this sign)."""
    assert F.space_sign("triplet") == -1 and F.space_sign("singlet") == 1


def main() -> int:
    tests = [test_the_sixteens_two_modes_and_the_places_parity, test_modes_at_different_places_anticommute,
             test_the_modes_give_the_slater_determinant_and_the_swap_sign, test_the_walkers_guide_takes_its_sign_from_the_modes,
             test_the_machines_order_is_put_in_and_any_order_gives_the_same_amplitudes, test_a_places_two_modes_are_spin_one_half,
             test_the_pairs_space_sign_is_read_from_the_modes]
    for t in tests:
        t()
        print("ok", t.__name__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
