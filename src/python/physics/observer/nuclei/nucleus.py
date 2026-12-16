"""A nucleus: Z protons and N neutrons, and everything the package computes or measured for it, from one object.

    n = Nucleus(3, 4)            lithium-7
    n.name, n.A                  'lithium-7', 7
    n.measured()                 the measured binding, MeV (IAEA; None where not measured)
    n.chart()                    the binding from helium-4 units, MeV (observer.nuclei.chart), and n.chart_terms()
    n.spin_isospin()             A nucleons on touching slots (A <= 8): pull per pair and total in units of w, the
                                 ground state's spin and degeneracy (observer.nuclei.spin_isospin.touching)
    n.pull_per_pair()            the pull per pair, the SU(4) mean with a share s of the day's split
    n.few_body(x_d)              the light nuclei walking (deuteron, triton, helium-4): binding in units of kappa

Each method is a view: the computation stays in its module, and nothing here adds a number.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class Nucleus:
    Z: int
    N: int

    @property
    def A(self) -> int:
        return self.Z + self.N

    @property
    def name(self) -> str:
        from physics.observer import dictionary
        return dictionary.nucleus_name(self.A, self.Z)

    @classmethod
    def named(cls, name: str) -> "Nucleus":
        """Nucleus.named('helium-4')"""
        from physics.observer import dictionary
        lab = dictionary.nucleus(name)
        return cls(lab.Z, lab.A - lab.Z)

    def measured(self) -> float | None:
        from physics.data import iaea
        return iaea.ground_states().get((self.Z, self.N))

    def chart(self) -> float:
        from physics.observer.nuclei import chart
        return chart.binding(self.Z, self.N)

    def chart_terms(self) -> dict[str, float]:
        from physics.observer.nuclei import chart
        return chart.terms(self.Z, self.N)

    def spin_isospin(self) -> dict[str, Any]:
        from physics.observer.nuclei import spin_isospin
        return spin_isospin.touching(self.A, self.Z)

    def pull_per_pair(self) -> float:
        from physics.observer.nuclei import spin_isospin
        return spin_isospin.pull_per_pair(self.A, self.Z)

    def few_body(self, x_d: float) -> float:
        from physics.observer.nuclei import few_body
        key = {(1, 1): "deuteron", (1, 2): "triton", (2, 2): "helium-4"}.get((self.Z, self.N))
        if key is None:
            raise ValueError(f"few_body walks the deuteron, the triton and helium-4, not {self.name}")
        return few_body.light_nuclei(x_d)[key]
