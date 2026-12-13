"""The package's nouns as objects: a root, a nucleus, an atom, a molecule. Each object is a view of what its modules
compute; these tests check that the view and the module say the same."""
from __future__ import annotations

from physics import e8
from physics.e8 import Root


def test_a_root_adds_as_a_vector_and_reads_itself() -> None:
    """-r is the opposite root, a + b the sum, a @ b the inner product (2 on itself); r.name is the one label set's"""
    from physics import particles
    for r in e8.ROOTS[:40]:
        assert isinstance(r, Root) and r @ r == 2 and -(-r) == r and r + (-r) == Root((0,) * 8)
        assert r.name == particles.particle(r).name and r.charge == particles.particle(r).charge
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
    """electron = -proton, neutrino = -neutron, place = proton + neutron (nuclei.seesaws), as Root arithmetic"""
    from physics.nuclei import seesaws as S
    for k, l in S.deuterons()[:10]:
        assert S.electron(k) == -S.proton(k) and S.neutrino(k) == -S.neutron(k)
        assert S.place(k, l) == S.proton(k) + S.neutron(l) == S.neutron(k) + S.proton(l)
        assert S.neutron(k) == S.proton(k) + S.w()


def test_a_nucleus_is_one_object_for_every_view() -> None:
    from physics.nuclei import Nucleus, chart, measured, spin_isospin
    he4 = Nucleus.named("helium-4")
    assert (he4.Z, he4.N, he4.A, he4.name) == (2, 2, 4, "helium-4")
    assert he4.measured() == measured.ground_states()[(2, 2)] and he4.chart() == chart.binding(2, 2)
    assert he4.pull_per_pair() == spin_isospin.pull_per_pair(4, 2)
    assert Nucleus(1, 1).spin_isospin()["spin"] == 1.0                  # the deuteron's spin one
    assert Nucleus(26, 30).measured() is not None and Nucleus(1, 1).measured() is None   # the table starts at Z, N = 2


def test_an_atom_is_one_object_for_every_view() -> None:
    from physics.atoms import Atom, measured, valence
    li = Atom(3)
    assert li.symbol == "Li" and li.ionization_measured() == measured.ionization_energies(0)[3][1]
    assert li.configuration() == valence.built_configuration(3) == {"1s": 2, "2s": 1}
    assert li.multiplicity() == 2


def test_a_molecule_is_one_object_for_every_view() -> None:
    from physics.molecules import Molecule
    w = Molecule.water((2, 2, 0), (-2, 2, 0))
    assert w.electrons == 10 and abs(w.angle - 90.0) < 1e-12
    assert Molecule.hydrogen((2, 2, 0)).electrons == 2 and Molecule.hydrogen((2, 2, 0)).angle is None


if __name__ == "__main__":
    for t in (test_a_root_adds_as_a_vector_and_reads_itself, test_the_seesaws_are_roots_with_their_opposites,
              test_a_nucleus_is_one_object_for_every_view, test_an_atom_is_one_object_for_every_view,
              test_a_molecule_is_one_object_for_every_view):
        t()
        print("ok", t.__name__)
