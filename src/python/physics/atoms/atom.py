"""An atom: Z electrons around a nucleus of charge Z (or an ion), and everything the package computes or measured for
it, from one object.

    a = Atom(3)                          lithium
    a.symbol                             'Li'
    a.ionization_measured(charge=0)      NIST's ionization energy of the ion of that charge, eV, with its error bar
    a.configuration()                    the electrons level by level as the screened field fills them (atoms.valence)
    a.configuration_measured()           as NIST gives it
    a.multiplicity()                     2S + 1 from the modes (atoms.valence)
    a.hartree_fock(relativistic=False)   the first ionization energy, eV, Hartree-Fock (atoms.field.hartree_fock)
    a.cloud(L, alpha, state, n_e)        the atom's shape from signed walkers (atoms.walkers.cloud)

Each method is a view: the computation stays in its module, and nothing here adds a number.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class Atom:
    Z: int

    @property
    def symbol(self) -> str:
        from physics.atoms import measured
        return measured.ionization_energies(0)[self.Z][0]

    def ionization_measured(self, charge: int = 0) -> Any:
        from physics.atoms import measured
        return measured.ionization_energies(charge)[self.Z][1]

    def configuration(self) -> dict[str, int]:
        from physics.atoms import valence
        return valence.built_configuration(self.Z)

    def configuration_measured(self) -> dict[str, int]:
        from physics.atoms import valence
        return valence.measured_configuration(self.Z)

    def multiplicity(self) -> int:
        from physics.atoms import valence
        return valence.multiplicity(self.Z)

    def hartree_fock(self, relativistic: bool = False) -> float:
        from physics.atoms.field import hartree_fock
        return hartree_fock.first_ionization(self.Z, relativistic)

    def cloud(self, L: int, alpha: float, state: str, n_e: int, **kw: Any) -> Any:
        from physics.atoms.walkers import cloud
        return cloud.walker_cloud(L, self.Z, alpha, state, n_e, **kw)
