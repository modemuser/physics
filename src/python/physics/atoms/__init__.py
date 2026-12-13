"""Atoms: the electron shells, measured and built.

    atom          Atom(Z): one object for an atom, every view of it (measured, configuration, Hartree-Fock, cloud)
    measured      the measured shells (NIST): levels and ionization energies with their error bars
    on_the_net    the atom on the net: a light walker bound to a heavy site by the net's own Green function
    targets       the dimensionless measured numbers the structure must reach
    hydrogen      the minimal hydrogen atom, top down; the proton as a colour singlet
    recoil        the reduced mass, found from a coupled two-body walk
    valence       what an atom shows close up: its charge reaching out, its open modes, its spin
    walkers/      the atom by walking: path integrals (feynman_kac), signed walkers for helium and lithium (signed),
                  the atom's shape as a cloud (cloud)
    field/        the atom by its own field: self-consistent (self_consistent), Hartree-Fock with exact exchange
                  (hartree_fock), correlation at second order (correlation), the screened field and fill order (screened)
"""
from physics.atoms.atom import Atom  # noqa: F401  (the one object for an atom)
