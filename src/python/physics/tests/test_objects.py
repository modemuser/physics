"""The package's nouns as objects: a root, a nucleus, an atom, a molecule. Each object is a view of what its modules
compute; these tests check that the view and the module say the same."""
from __future__ import annotations

from physics.math import e8
from physics.math.e8 import Root
from physics.observer import dictionary


def test_a_root_adds_as_a_vector_and_reads_itself() -> None:
    """-r is the opposite root, a + b the sum, a @ b the inner product (2 on itself); its name is the
    observer's (dictionary.name), read off the one label set, checked across all 240 roots"""
    from physics.math import kind as particles
    for r in e8.ROOTS:
        assert isinstance(r, Root) and r @ r == 2 and -(-r) == r and r + (-r) == Root((0,) * 8)
        assert dictionary.name(r) == dictionary.name(particles.particle(r)) and r.charge == particles.particle(r).charge
        assert e8.neg(r) == -r and e8.INDEX[-r] == e8.INDEX[tuple(-x for x in r)]
    a, b = e8.ROOTS[0], e8.ROOTS[1]
    assert a + b == tuple(x + y for x, y in zip(a, b)) and a - b == tuple(x - y for x, y in zip(a, b))
    assert a @ b == e8.inner(a, b) and 2 * a == a + a
    from fractions import Fraction
    try:
        Root((Fraction(1, 2),) + (0,) * 7)
    except ValueError:
        pass
    else:
        raise AssertionError("a Root must refuse a fraction, not round it")


def test_the_seesaws_are_roots_with_their_opposites() -> None:
    """electron = -proton, neutrino = -neutron, place = proton + neutron (observer.nuclei.seesaws), as Root arithmetic
    across all deuteron slot pairs"""
    from physics.observer.nuclei import seesaws as S
    for k, l in S.deuterons():
        assert S.electron(k) == -S.proton(k) and S.neutrino(k) == -S.neutron(k)
        assert S.place(k, l) == S.proton(k) + S.neutron(l) == S.neutron(k) + S.proton(l)
        assert S.neutron(k) == S.proton(k) + S.w()


def test_a_nucleus_is_one_object_for_every_view() -> None:
    from physics.observer.nuclei import Nucleus, chart, few_body, spin_isospin
    from physics.data import iaea
    from physics.tests.observer.nuclei.test_few_body import X_D_FROM_BINDING
    he4 = Nucleus.named("helium-4")
    assert (he4.Z, he4.N, he4.A, he4.name) == (2, 2, 4, "helium-4")
    assert he4.measured() == iaea.ground_states()[(2, 2)] and he4.chart() == chart.binding(2, 2)
    assert he4.pull_per_pair() == spin_isospin.pull_per_pair(4, 2)
    assert Nucleus(1, 1).spin_isospin()["spin"] == 1.0                  # the deuteron's spin one
    assert Nucleus(26, 30).measured() is not None and Nucleus(1, 1).measured() is None   # the table starts at Z, N = 2
    deuteron_walk = Nucleus(1, 1).few_body(x_d=X_D_FROM_BINDING)
    assert deuteron_walk > 0.0 and deuteron_walk == few_body.light_nuclei(x_d=X_D_FROM_BINDING)["deuteron"]
    try:
        Nucleus(3, 3).few_body(x_d=X_D_FROM_BINDING)
        raise RuntimeError("few_body walked lithium-6")
    except ValueError:
        pass


def test_an_atom_is_one_object_for_every_view() -> None:
    from physics.observer.atoms import Atom, valence
    from physics.data import nist
    li = Atom(3)
    assert li.symbol == "Li" and li.ionization_measured() == nist.ionization_energies(0)[3][1]
    assert li.configuration() == valence.built_configuration(3) == {"1s": 2, "2s": 1}
    assert li.multiplicity() == 2


def test_a_molecule_is_one_object_for_every_view() -> None:
    from physics.observer.molecules import Molecule
    w = Molecule.water((2, 2, 0), (-2, 2, 0))
    assert w.electrons == 10 and abs(w.angle - 90.0) < 1e-12
    assert Molecule.hydrogen((2, 2, 0)).electrons == 2 and Molecule.hydrogen((2, 2, 0)).angle is None


def test_a_molecules_views_are_its_modules() -> None:
    """Target: Heitler and London's bond, the H2 singlet below the triplet and H2+'s gerade below its ungerade, through
    the object's views (Molecule.h2, Molecule.hartree_fock), which are the modules' own results on a small 16-site net
    (scaled down from config net_box_L for speed); and an odd number of electrons has no closed shell."""
    import math
    from physics import config
    from physics.observer.molecules import Molecule, hydrogen, water
    small_L = min(16, int(config.get("net_box_L")))
    m = Molecule.hydrogen((2, 2, 0))
    h = m.h2(L=small_L)
    direct = hydrogen.h2((2, 2, 0), small_L, None)
    # tolerance: rel_tol=1e-12 verifies direct delegation to hydrogen.h2 / water.hartree_fock
    assert h.keys() == direct.keys() and all(math.isclose(h[k], direct[k], rel_tol=1e-12, abs_tol=1e-15) for k in h), (h, direct)
    assert h["singlet"] < h["triplet"] and h["h2plus_g"] < h["h2plus_u"]
    hf = m.hartree_fock(L=small_L)
    assert math.isclose(hf["energy"], water.hartree_fock(m.nuclei, n_orb=1, L=small_L)["energy"], rel_tol=1e-12, abs_tol=1e-15)
    try:
        Molecule(((1, (0, 0, 0)),)).hartree_fock(L=small_L)
    except ValueError:
        pass
    else:
        raise AssertionError("one electron has no closed shell")


if __name__ == "__main__":
    for t in (test_a_root_adds_as_a_vector_and_reads_itself, test_the_seesaws_are_roots_with_their_opposites,
              test_a_nucleus_is_one_object_for_every_view, test_an_atom_is_one_object_for_every_view,
              test_a_molecule_is_one_object_for_every_view, test_a_molecules_views_are_its_modules):
        t()
        print("ok", t.__name__)
