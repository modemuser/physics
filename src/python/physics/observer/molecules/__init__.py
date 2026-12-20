"""Molecules: atoms bound on the net.

    molecule      Molecule(nuclei): one object for a molecule (water, hydrogen; Hartree-Fock on the net)
    hydrogen      the hydrogen molecule and its ion, H2 and H2+ (run 2334)
    water         water: ten electrons, an oxygen and two protons, closed-shell Hartree-Fock (run 2400)
"""
from physics.observer.molecules.molecule import Molecule  # noqa: F401  (the one object for a molecule)
