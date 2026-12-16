"""A molecule: nuclei at places of the net and the electrons that hold them, from one object.

    m = Molecule.water((2, 2, 0), (-2, 2, 0))     oxygen at the origin, the two protons at net sites
    m.hartree_fock()                              closed-shell Hartree-Fock on the net (observer.molecules.water.hartree_fock)
    m.angle                                       the bond angle, degrees
    Molecule.hydrogen((2, 2, 0)).h2()             H2+ and H2 with protons at the origin and at b (observer.molecules.hydrogen.h2)

Each method is a view: the computation stays in its module, and nothing here adds a number.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

Site = tuple[int, int, int]


@dataclass(frozen=True)
class Molecule:
    nuclei: tuple[tuple[int, Site], ...]        # (Z, site) for each nucleus

    @classmethod
    def water(cls, b1: Site, b2: Site) -> "Molecule":
        return cls(((8, (0, 0, 0)), (1, b1), (1, b2)))

    @classmethod
    def hydrogen(cls, b: Site) -> "Molecule":
        return cls(((1, (0, 0, 0)), (1, b)))

    @property
    def electrons(self) -> int:
        return sum(Z for Z, _ in self.nuclei)

    @property
    def angle(self) -> float | None:
        """the angle at the first nucleus between the next two, degrees (None with fewer than three nuclei)"""
        if len(self.nuclei) < 3:
            return None
        o, b1, b2 = (s for _, s in self.nuclei[:3])
        u = [x - y for x, y in zip(b1, o)]
        v = [x - y for x, y in zip(b2, o)]
        c = sum(x * y for x, y in zip(u, v)) / math.sqrt(sum(x * x for x in u) * sum(x * x for x in v))
        return math.degrees(math.acos(max(-1.0, min(1.0, c))))

    def hartree_fock(self, L: int | None = None, **kw: Any) -> dict[str, Any]:
        """closed-shell Hartree-Fock: two electrons an orbital"""
        from physics.observer.molecules import water
        if self.electrons % 2:
            raise ValueError("closed-shell Hartree-Fock needs an even number of electrons")
        return water.hartree_fock(self.nuclei, n_orb=self.electrons // 2, L=L, **kw)

    def h2(self, L: int | None = None, a_B: float | None = None) -> dict[str, float]:
        """H2+ and H2 (two protons only)"""
        from physics.observer.molecules import hydrogen
        (z1, s1), (z2, s2) = self.nuclei
        assert z1 == z2 == 1 and s1 == (0, 0, 0), "h2 takes protons at the origin and at b"
        return hydrogen.h2(s2, L, a_B)
