"""Labels: the names people gave, put on what the machine outputs (13 Dec).

The machine runs from E8 alone and outputs structures: roots, grains, nuclei, numbers. A label is a typed function
that names one of them; it moves no output. A setting whose value does move outputs is a dial. The end goal: the code
runs by itself with labels only. `dials()` sorts the settings into the two by moving each one and watching a set of
the machine's outputs (`OUTPUTS`): what moves none of them is a label as far as those outputs see.

Levels, each with its own signature:

    RootLabel     a root of E8 on a slot              proton, neutron, electron, neutrino      Slot -> Root
    GrainLabel    two roots that act as one pixel     deuteron                                  (Slot, Slot) -> Root
    NucleusLabel  nucleons on touching pixels         helium-4 = (A, Z) = (4, 2)                () -> touching(A, Z)
    ReadingLabel  a machine number through the modem  a measured name with its value            () -> (machine, measured)

A deuteron is one root, the place its proton and neutron add to, and the first thing that arrives through the screen
as a body (CRY-NEW-188); helium-4 is two deuterons (CRY-NEW-186). Nucleus labels hold up to four grains (A <= 8),
where all pixels touch.
"""
from __future__ import annotations

import sys
from dataclasses import dataclass
from typing import Any, Callable

from physics import config
from physics.matter import seesaws

Root = tuple
Slot = frozenset


@dataclass(frozen=True)
class RootLabel:
    name: str
    make: Callable[[Slot], Root]

    def __call__(self, k: Slot) -> Root:
        return self.make(k)


@dataclass(frozen=True)
class GrainLabel:
    name: str
    parts: tuple[RootLabel, RootLabel]

    def __call__(self, k: Slot, l: Slot) -> Root:
        """the grain's root: its two roots added (for a deuteron, the place)"""
        a, b = self.parts[0](k), self.parts[1](l)
        return tuple(x + y for x, y in zip(a, b))

    def arrives_as(self, k: Slot, l: Slot) -> str:
        from physics.modem import screen
        return screen.arrives_as(self(k, l))["form"]


@dataclass(frozen=True)
class NucleusLabel:
    name: str
    A: int
    Z: int

    def machine(self) -> dict:
        """the machine's output this label names: A nucleons, Z protons, on touching pixels (seesaws.touching)"""
        return seesaws.touching(self.A, self.Z)

    def spin(self) -> float:
        return self.machine()["spin"]


@dataclass(frozen=True)
class ReadingLabel:
    name: str          # the setting
    machine: Any       # the machine number it is read as
    measured: Any      # the value people measured
    record: str        # where the modem's gap is worked out


PROTON = RootLabel("proton", seesaws.proton)
NEUTRON = RootLabel("neutron", seesaws.neutron)
ELECTRON = RootLabel("electron", seesaws.electron)
NEUTRINO = RootLabel("neutrino", seesaws.neutrino)
DEUTERON_GRAIN = GrainLabel("deuteron", (PROTON, NEUTRON))

ELEMENTS = ("hydrogen", "helium", "lithium", "beryllium", "boron", "carbon", "nitrogen", "oxygen")
_SPECIAL = {(1, 1): "proton", (2, 1): "deuteron", (3, 1): "triton"}


def nucleus_name(A: int, Z: int) -> str:
    return _SPECIAL.get((A, Z), f"{ELEMENTS[Z - 1]}-{A}")


def nucleus(name: str) -> NucleusLabel:
    """the label of a named nucleus up to four grains: nucleus('lithium-7') -> NucleusLabel('lithium-7', 7, 3)"""
    for A in range(2, 9):
        for Z in range(1, A):
            if nucleus_name(A, Z) == name:
                return NucleusLabel(name, A, Z)
    raise KeyError(name)


def readings() -> list[ReadingLabel]:
    """every measured real of the settings, as a label on its machine number"""
    out = []
    for name in config.measured_reals():
        nc = config.number_class(name)
        out.append(ReadingLabel(name, nc.machine, config.get(name), nc.record))
    return out


# ---------------------------------------------------------------- dials: settings that move the machine's outputs

def _outputs() -> dict[str, Callable[[], float]]:
    from physics.matter import few_body, nucleus as nu
    from physics.modem import projection
    from fractions import Fraction
    return {
        "walk scale": lambda: few_body.walk_scale(938.92)[0],
        "helium-4 pull": lambda: seesaws.touching(4, 2)["total"],
        "pull a pair, triton": lambda: seesaws.pull_per_pair(3, 1),
        "chart, carbon-12": lambda: nu.binding(6, 6),
        "fine structure at the hinge": lambda: float(projection.fine_structure(Fraction(-1, 4))),
        "strong coupling": lambda: float(projection.strong_coupling()),
    }


OUTPUTS = tuple(_outputs())


def _clear_caches() -> None:
    for name, mod in list(sys.modules.items()):
        if name.startswith("physics") and mod is not None:
            for obj in list(vars(mod).values()):
                if callable(getattr(obj, "cache_clear", None)):
                    obj.cache_clear()


def _evaluate(outputs: dict[str, Callable[[], float]]) -> dict[str, float]:
    _clear_caches()
    return {k: f() for k, f in outputs.items()}


def dials(names: list[str] | None = None, rel: float = 1e-3) -> dict[str, list[str]]:
    """for each numeric setting (int or float): the outputs that move when it moves (a float by the share rel, an int
    by one). An empty list: a label, as far as OUTPUTS see. Caches are cleared around each evaluation."""
    outputs = _outputs()
    base = _evaluate(outputs)
    out: dict[str, list[str]] = {}
    for s in config.SETTINGS.values() if names is None else [config.setting(n) for n in names]:
        v = s.value
        if isinstance(v, bool) or not isinstance(v, (int, float)):
            continue
        new = v + 1 if isinstance(v, int) else (v * (1 + rel) if v else rel)
        with config.override(**{s.name: new}):
            moved = _evaluate(outputs)
        out[s.name] = [k for k in outputs if abs(moved[k] - base[k]) > 1e-12 * max(1.0, abs(base[k]))]
    _clear_caches()
    return out
