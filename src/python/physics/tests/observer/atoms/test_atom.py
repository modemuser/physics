"""The electron shells (atom.py) against NIST: the mirror of test_nucleus.

    .venv/bin/python -m physics.tests.observer.atoms.test_atom

Three kinds, as in test_nucleus:
  data        the measured tables load and say what NIST says, with the error bars carried.
  holds       what the package gets right today, with the bound as a floor (the net atom of run 1933, its attraction put in).
  target      the measured table reached: each a test that states the target, marked an expected failure
              (physics.tests.targets) while the package does not reach it, the reason giving today's answer. When one
              passes, TargetReached is raised and its mark goes.
"""
from __future__ import annotations

import math
import sys

from physics.data import nist as atom
from physics.observer.atoms import on_the_net
from physics.observer.atoms import targets as atom_targets
from physics import config
from physics.tests.targets import expected_failure, run_module

SLOW: list[str] = []


# ------------------------------------------------------------------------------------------------ data

def test_hydrogen_ionization_energy_with_its_error_bar():
    """NIST ASD ver. 5.12 (Kramida, Ralchenko, Reader and NIST ASD Team 2024, DOI 10.18434/T4W30F;
    registry/data/nist_ionization_energies.csv): hydrogen's first ionization energy 13.598434599702(12) eV.
    tolerance: 1e-12 eV on value and 1e-13 eV on uncertainty verify exact table loading one digit past NIST's printed precision."""
    v = atom.ionization_energies(0)[1][1]
    assert abs(v.x - 13.598434599702) < 1e-12 and abs(v.s - 1.2e-11) < 1e-13


def test_every_element_through_hassium_has_a_first_ionization_energy():
    """NIST ASD lists neutral-atom first ionization energies for Z = 1..108 (H through Hs; none for 109..118)."""
    ie = atom.ionization_energies(0)
    assert set(ie) == set(range(1, 109)), sorted(set(range(1, 109)) ^ set(ie))


def test_shells_close_at_the_noble_gases():
    """Read from the data alone: after Z = 2, 10, 18, 36, 54, 86 the next element's ionization energy falls by more than half."""
    assert tuple(atom.closed_shells()) == atom_targets.MEASURED_CLOSURES


def test_error_bars_exclude_bohr():
    """Hydrogen's B_2/B_1 is 1/4 only to 3e-6: Bohr's ladder lies many error bars away. Targets are set by the error bar."""
    v = atom_targets.TARGETS[0].value()
    assert abs(v.x - 0.25) < 1e-5 and abs(v.pull(0.25)) > 5


def test_every_target_has_an_error_bar():
    for t in atom_targets.TARGETS:
        v = t.value()
        assert v.s > 0 and math.isfinite(v.s) and v.s < 1e-6 * abs(v.x) + 1e-10, (t.id, v)


# ------------------------------------------------------------------------------------------------ holds (attraction put in)

_NET: list[tuple[float, int]] = []


def _net() -> list[tuple[float, int]]:
    if not _NET:
        _NET.extend(on_the_net.net_atom(L=int(config.get("net_box_L")), a_B=float(config.get("a_B"))))
    return _NET


def test_net_atom_shells_one_then_one_plus_three():
    """Hydrogen's first two shells on the BCC net: multiplicities 1; 1 + 3 (2s, then 2p three times): run 1933, CRY-1569."""
    assert [c for _, c in _net()[:3]] == [1, 1, 3]


def test_net_atom_2p_within_four_percent_of_a_quarter():
    """2p over the continuum's ground: 0.2416 at L = 64 (1/4 in the continuum; 0.2537 at L = 192 in run 1933)."""
    e2p = _net()[2][0]
    assert abs(e2p - 0.25) < 0.04 * 0.25, e2p


def test_net_atom_core_deepens_the_ground_by_half():
    """The net's finite core deepens the 1s: 1.5013 E1c at a_B = 4 (run 1933). A floor: if this moves, the port is wrong.
    tolerance: 2e-3 covers 4-decimal rounding of the run-1933 L = 64 regression pin."""
    assert abs(_net()[0][0] - 1.5013) < 2e-3, _net()[0]


# ------------------------------------------------------------------------------------------------ holds (config cascade, slow)

def test_config_cascade_moves_net_atom_and_score():
    """Changing eps or net_potential in config cascades cleanly through info.py and atom_targets.score() (SLOW).
    Pure numerics (16.7 s cold): 3D L=64 Grassmann PCG net-atom solves under overridden config potential (down from 20.9 s)."""
    base_a01 = atom_targets.score()[0][4]
    with config.override(eps=0.5):
        half_a01 = atom_targets.score()[0][4]
    assert base_a01 is not None and half_a01 is not None
    assert abs(half_a01 - base_a01) > 0.05, (base_a01, half_a01)
    assert atom_targets.score()[0][4] == base_a01

    kernel_ground = on_the_net.net_atom(L=int(config.get("net_box_L")), k=8)[0][0]
    with config.override(net_potential='entropic', eps=0.6545):
        entropic_ground = on_the_net.net_atom(L=int(config.get("net_box_L")), k=8)[0][0]
    assert abs(entropic_ground - kernel_ground) > 0.1, (kernel_ground, entropic_ground)


def test_the_net_operator_on_its_two_sublattices_is_the_full_grid_operator():
    """The net is two simple cubic sublattices of side L/2 (even places, odd places shifted by (1, 1, 1)); Net.apply folds
    the symbol over the eight corners of the sublattices' momentum grid and transforms (L/2)^3 points twice instead of
    L^3 once. It equals the full-grid transform (Net._apply_full) for the walk's dispersion, the hop and a random real
    symbol, on boxes of side 4 to 64, to rounding; a side not divisible by four takes the full grid."""
    import numpy as np
    from physics.observer.spacetime.net import box
    for L in (4, 6, 8, 12, 16, 64):
        n = box(L)
        rng = np.random.default_rng(L)
        for sym in (n.dispersion(0.3), n.symbol(), rng.normal(size=n.symbol().shape)):
            p = rng.normal(size=n.n)
            fast, full = n.apply(sym, p), n._apply_full(sym, p)
            assert np.abs(fast - full).max() < 1e-12 * max(1.0, np.abs(full).max()), (L, np.abs(fast - full).max())


def test_one_score_solves_each_net_atom_once_and_reads_the_same_levels():
    """Within one score() each (k, Z) of the entropic atom is solved once and shared by A-01, A-02, A-04 (k = 14) and
    A-05 (k = 4, Z = 1, 2); the predictions are those of the direct solves, to the last bit."""
    from physics.observer.atoms import on_the_net, targets as T
    rows = {r[0]: r[4] for r in atom_targets.score()}
    assert T._LEVELS is None
    direct = {'A-01': T._predict_A01(), 'A-02': T._predict_A02(), 'A-04': T._predict_A04(), 'A-05': T._predict_A05()}
    assert all(rows[k] == v for k, v in direct.items()), (rows, direct)
    calls: list[tuple] = []
    real = T.net_atom_raw
    T.net_atom_raw = lambda **kw: calls.append((kw['k'], kw['Z'])) or real(**kw)
    try:
        atom_targets.score()
    finally:
        T.net_atom_raw = real
    assert sorted(calls) == [(4, 1), (4, 2), (14, 1)], calls
    assert on_the_net.net_atom_raw is real


# ------------------------------------------------------------------------------------------------ targets

def _entropic_today() -> str:
    rows = {r[0]: r for r in atom_targets.score()}
    parts = [f"{tid} = {rows[tid][4]:.4g} ({rows[tid][5]:+.2g} sigma)" for tid in ("A-01", "A-02", "A-04", "A-05")]
    return "entropic net atom at L = 64 (a_B ~ 2.6 sites): " + ", ".join(parts) + "; the discrete BCC lattice core"


@expected_failure(_entropic_today)
def test_target_entropic_net_atom_reaches_nist_targets() -> None:
    """Target (NIST ASD, A-01, A-02, A-04, A-05): hydrogen's B_2/B_1, B_3/B_1, Lamb shift (2s 1/2 - 2p 1/2)/B_1, and
    helium's B_1(He+)/B_1(H), from atom_targets.score() (entropic potential), within NIST's uncertainty."""
    rows = {r[0]: r for r in atom_targets.score()}
    for tid in ("A-01", "A-02", "A-04", "A-05"):
        _i, _nm, x, s, p, pull = rows[tid]
        assert p is not None and pull is not None and abs(pull) <= 1, (tid, p, x, s, pull)


@expected_failure("A-03 (fine structure), A-06 (deuterium against hydrogen) and A-07 (hydrogen ionization energy in eV) "
                  "have no predictor in atom_targets.TARGETS yet (predict is None)")
def test_target_open_atom_targets_match_nist() -> None:
    """Target (NIST ASD, A-03, A-06, A-07): hydrogen's fine structure (2p 3/2 - 2p 1/2)/B_1, deuterium against
    hydrogen B_1(D)/B_1(H), and hydrogen's first ionization energy (eV) from atom_targets.TARGETS within NIST's error."""
    for t in atom_targets.TARGETS:
        if t.id not in ("A-03", "A-06", "A-07"):
            continue
        v = t.value()
        assert t.predict is not None, (t.id, "no predictor yet")
        p = t.predict()
        assert abs(v.pull(p)) <= 1, (t.id, p, v.x, v.s, v.pull(p))


@expected_failure("atom_targets.predicted_closures() raises NotImplementedError (A-08: the shells 2, 8, 8, 18, 18, 32 "
                  "with closures 2, 10, 18, 36, 54, 86 are not yet derived from the screen)")
def test_target_shell_closures_come_from_the_screen() -> None:
    """Target (NIST ASD, A-08): the atomic numbers where the first ionization energy drops by more than half,
    atom.closed_shells() = (2, 10, 18, 36, 54, 86), come from the screen (atom_targets.predicted_closures)."""
    assert tuple(atom_targets.predicted_closures()) == tuple(atom.closed_shells())


def test_net_atom_ground_pins_the_put_ins() -> None:
    """The ground level (in units of E1c) is pinned for the three ways the strength is set; each pin is far inside what a
    1 per cent change of the put-in moves it, so a changed put-in cannot pass unseen. The values are what the code computes
    now (not a fit):
      a_B = None, kernel: g = pi/(tan m a_B) from config (a_B, mass_angle, g); 1% on g moves it by 1.75e-2; pinned to 1e-6.
      textbook Coulomb with the recoil from config mass_ratio_mp_me; 1% on m_p/m_e moves it by 9e-6; pinned to 1e-7."""
    a_B = float(config.get("a_B"))
    e_default = on_the_net.net_atom(L=32, a_B=None, k=3)[0][0]
    assert abs(e_default - 1.5037829079359732) < 1e-6
    e_coul = on_the_net.net_atom(L=32, a_B=a_B, k=3, potential="coulomb")[0][0]
    assert abs(e_coul - 1.5028449619717923) < 1e-7
    # the ledger's g is read when a_B is not given (and g differs from its default)
    with config.override(g=1.01 * float(config.get("g"))):
        e_g = on_the_net.net_atom(L=32, a_B=None, k=3)[0][0]
    assert abs(e_g - 1.5212880911425009) < 1e-6
    with config.override(mass_ratio_mp_me=1.01 * float(config.get("mass_ratio_mp_me"))):
        e_m = on_the_net.net_atom(L=32, a_B=a_B, k=3, potential="coulomb")[0][0]
    assert 1e-6 < abs(e_m - e_coul) < 1e-4


def test_the_electric_potential_is_the_kernel_potential_at_the_bohr_length_of_its_coupling() -> None:
    """Target (run 2796, ONE-512): the net atom's electric potential g_em Q_e Q_p K(r) is the kernel potential
    -g K(r), g = pi/(tan m a_B), at the Bohr length a_B = pi/(tan m g_em), and the ledger's a_B IS that length:
    a_B x tan(mass_angle) x electric_coupling = pi, the half turn (4 x 1 x pi/4 at the defaults).
    Exact: the charges' product Q_e Q_p = -1 in the package's fractions; the length in exact numbers (sympy, the
    settings as parts of the turn: a_B tan(m) (g_em/turn) = 1/2); the two potentials the same array, place by place.
    Either setting changed alone breaks it (PHYSICS_SET="electric_coupling=OfTurn(1/12)" or "a_B=6.0"); both moved
    along it keep it (PHYSICS_SET="electric_coupling=OfTurn(1/12);a_B=6.0")."""
    import numpy as np
    import sympy as sp
    from physics.config import OfTurn
    from physics.math import alphabet
    q_e, q_p = on_the_net.electron_and_proton_charges()
    assert q_e * q_p == -1 and q_e == -1, (q_e, q_p)
    # the ledger's Bohr length is the electric coupling's, exactly
    a_B = sp.Rational(float(config.get("a_B")))
    assert sp.simplify(on_the_net.electric_bohr_length_exact() - a_B) == 0, (on_the_net.electric_bohr_length_exact(), a_B)
    assert math.isclose(on_the_net.electric_bohr_length(), float(config.get("a_B")), rel_tol=4e-16)
    # the strength and the length are one function read both ways
    m = float(config.get("mass_angle"))
    assert math.isclose(on_the_net.bohr_length(m, on_the_net.kernel_strength(m, float(a_B))), float(a_B), rel_tol=4e-16)
    # the same potential, place by place: the kernel potential at the electric coupling's strength
    g_em = float(config.get("electric_coupling"))
    v_electric = on_the_net._build_net_operator(16, m, "electric", g_em, 0.0, "", 1)[6]
    v_kernel = on_the_net._build_net_operator(16, m, "kernel", g_em, 0.0, "", 1)[6]
    assert np.array_equal(v_electric, v_kernel) and float(v_kernel.min()) < 0
    # the mass angle is in the relation: at a twelfth and a sixth of the turn the length is 4 sqrt3 and 4/sqrt3 links
    part_g = sp.nsimplify(g_em / alphabet.turn(), rational=True)
    for part_m, tan in ((sp.Rational(1, 12), 1 / sp.sqrt(3)), (sp.Rational(1, 8), sp.Integer(1)),
                        (sp.Rational(1, 6), sp.sqrt(3))):
        assert sp.simplify(on_the_net.electric_bohr_length_exact(part_m) * tan * part_g - sp.Rational(1, 2)) == 0
        assert sp.simplify(sp.tan(part_m * alphabet.turn_exact()) - tan) == 0
    # one setting alone: broken; both along the relation: kept
    with config.override(electric_coupling=OfTurn(part_g / 2)):
        assert sp.simplify(on_the_net.electric_bohr_length_exact() - 2 * a_B) == 0
        with config.override(a_B=2 * float(config.get("a_B"))):
            assert sp.simplify(on_the_net.electric_bohr_length_exact() - sp.Rational(float(config.get("a_B")))) == 0
    with config.override(a_B=float(config.get("a_B")) / 2):
        assert sp.simplify(on_the_net.electric_bohr_length_exact() - 2 * sp.Rational(float(config.get("a_B")))) == 0


@expected_failure("run 2260 (ONE-019): the net atom with the electric potential (box of 32 links) gives B_2/B_1 = 0.10, "
                  "B_3/B_1 = -0.29 and B_1(He+)/B_1(H) = 8.7; in the box of 64, 0.177, 0.040 and 8.72: the lattice core")
def test_target_bohrs_ratios_from_the_net_atom_with_the_electric_potential():
    """Target: NIST's (and Bohr's) hydrogen ratios B_2/B_1 = 1/4, B_3/B_1 = 1/9 and helium's B_1(He+)/B_1(H) = 4, reached
    by the net atom with the electric potential (targets.score) within a per cent.
    tolerance: 0.01 (1 per cent) covers Bohr's ideal ratios before recoil/Lamb shifts and L = 32 box discretization (NIST error bars ~1e-6 are checked in test_target_entropic_net_atom_reaches_nist_targets)."""
    with config.override(net_box_L=32):  # L=32 for ~2s baseline speed (default L=64 takes ~20s cold; both fail due to the lattice core)
        rows = {r[0]: r for r in atom_targets.score(potential="electric")}
    for tid in ("A-01", "A-02", "A-05"):
        _i, _nm, x, _s, p, _pull = rows[tid]
        assert p is not None and abs(p / x - 1) < 0.01, (tid, p, x)


def test_lithiums_cloud_has_two_shells_and_without_the_swap_sign_one() -> None:
    """Target: lithium's ground state 1s^2 2s has two shells, the radial density D(r) = 4 pi r^2 rho peaked once inside
    one Bohr radius and once outside two. Run 2270 (ONE-053): the atom's shape from the signed walkers, forward
    walked for |psi|^2 (Atom.cloud, observer.atoms.walkers.cloud), here on a small box and a short run: the third electron sits
    several times further out than the second, D(r) has two peaks; the same three walkers without the swap sign
    (bosons) have one shell."""
    from physics.observer.atoms.atom import Atom
    from physics.observer.atoms.walkers import cloud
    kw = dict(n_walkers=300, t_burn_ry=0.5, t_meas_ry=1.5, n_blocks=8, substeps_per_block=8, forward_steps=8, seed=3)
    li = Atom(3).cloud(48, 0.2, "2S", 3, **kw)
    r = cloud.ranked_radii_bohr(li).mean(axis=0)
    assert r[2] > 4 * r[1], r
    pk = cloud.peaks(cloud.radial_profile(li))
    assert len(pk) == 2 and pk[0] < 1.0 < 2.0 < pk[1], pk
    assert cloud.effective_samples(li) > 0.1 * len(li.w_pure)
    shown = cloud.export_points(li, n_show=600)
    assert len(shown["pure"]) == len(shown["mixed"]) == 4 * 3 * (600 // 3)      # (x, y, z, rank) of three electrons
    bos = Atom(3).cloud(48, 0.2, "boson", 3, **kw)
    assert len(cloud.peaks(cloud.radial_profile(bos))) == 1
    assert cloud.ranked_radii_bohr(bos).mean(axis=0)[2] < 1.0


def main() -> int:
    return run_module(globals())


if __name__ == '__main__':
    sys.exit(main())
