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
    UnitLabel     a duration and what lives that long  tick, hour, day, year                     ticks; its letters
    CarrierLabel  a carrier of the tick and its charge hypercharge, weak isospin, colour, the ring   Root -> charge^2

The durations (13 Dec): the tick aleph (1 tick; the shares alpha, omega and the chronon chi), the hour gimel (10; colour,
its pair mu, xi), the day daleth (30; the holon rho), the year beth (120, four days, one frame on each link; the body,
delta). The carriers (run 2408, CRY-NEW-197): the tick's four carriers (modem.modulation) carry the four charges, on all
240 roots |P_d a|^2 = weight x charge^2: steady = hypercharge (6/5), two = weak isospin (2), three = colour (1), five =
the ring of five (rank 4). The hour's pair mu, xi are a root's coordinates on the carrier of three (`hour_pair`).

A deuteron is one root, the place its proton and neutron add to, and the first thing that arrives through the screen
as a body (CRY-NEW-188); helium-4 is two deuterons (CRY-NEW-186). Nucleus labels hold up to four grains (A <= 8),
where all pixels touch.
"""
from __future__ import annotations

import functools
import sys
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable

from physics import config
from physics.alphabet import ALEPH, BETH, DALETH, GIMEL
from physics.nuclei import seesaws
from physics.nuclei import spin_isospin
from physics.e8 import Root
from physics.counts import RANK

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
        return Root(a) + b

    def arrives_as(self, k: Slot, l: Slot) -> str:
        from physics.modem import screen
        return screen.arrives_as(self(k, l))["form"]


@dataclass(frozen=True)
class NucleusLabel:
    name: str
    A: int
    Z: int

    def machine(self) -> dict:
        """the machine's output this label names: A nucleons, Z protons, on touching pixels (spin_isospin.touching)"""
        return spin_isospin.touching(self.A, self.Z)

    def spin(self) -> float:
        return self.machine()["spin"]


@dataclass(frozen=True)
class ReadingLabel:
    name: str          # the setting
    machine: Any       # the machine number it is read as
    measured: Any      # the value people measured
    record: str        # where the modem's gap is worked out


@dataclass(frozen=True)
class UnitLabel:
    """a duration of the machine, in ticks, and what lives that long, with its letters"""
    name: str
    hebrew: str
    ticks: int
    thing: str
    greek: tuple[str, ...]


@dataclass(frozen=True)
class CarrierLabel:
    """a carrier of the tick (modem.modulation, period d) and the charge it carries: |P_d a|^2 = weight * charge^2"""
    name: str
    period: int
    rank: int
    charge: str
    weight: Fraction

    def squared(self, a: Root) -> Fraction:
        """the charge squared of root a, read off its part on this carrier"""
        from physics.modem import modulation
        return modulation.brightness_of(a, self.period) / self.weight


UNITS = (
    UnitLabel("tick", "ℵ", ALEPH, "chronon", ("α", "ω", "χ")),
    UnitLabel("hour", "ℷ", GIMEL, "colour", ("μ", "ξ")),
    UnitLabel("day", "ℸ", DALETH, "holon", ("ρ",)),
    UnitLabel("year", "ℶ", BETH, "body", ("δ",)),
)

CARRIERS = (
    CarrierLabel("steady", 1, 1, "hypercharge", Fraction(6, 5)),
    CarrierLabel("two", 2, 1, "weak isospin", Fraction(2)),
    CarrierLabel("three", 3, 2, "colour", Fraction(1)),
    CarrierLabel("five", 5, 4, "the ring of five", Fraction(1)),
)


# The storeys of the E series by their names (run 2521): E_n is the first n nodes of the T-shaped diagram (e8.en). A name
# moves nothing; E11 and E13 up have none yet.
STOREYS: dict[int, str] = {
    0: "the One", 1: "the chronon", 2: "the latch", 3: "the triangle", 4: "the hub", 5: "the four", 6: "the sixteen",
    7: "the families", 8: "the holon", 9: "the stack (the modem)", 10: "the web", 12: "space-time",
}


def carrier(charge: str) -> CarrierLabel:
    return next(c for c in CARRIERS if c.charge == charge)


@functools.lru_cache(maxsize=None)
def _hour_pair(a: Root) -> tuple[Fraction, Fraction]:
    """(mu, xi): root a's coordinates on the carrier of three, its colour, in the basis (g, w g) of one gluon root g
    and its image under the tick. The tick turns the pair as (mu, xi) -> (-xi, mu - xi), a third of a turn."""
    from physics import e8, particles
    from physics.machine import tick
    from physics.modem import modulation
    w = tick.tick_matrix()
    g = next(tuple(int(x) for x in p.root) for p in particles.all_particles() if p.name == "gluon")
    wg = tuple(int(x) for x in tick.act(w, g))
    v = modulation.piece(tuple(int(x) for x in a), 3)
    C = e8.CARTAN

    def ip(x: Root, y: Root) -> Fraction:
        return sum((Fraction(x[i]) * int(C[i][j]) * Fraction(y[j]) for i in range(RANK) for j in range(RANK)), Fraction(0))
    gg, gw, ww = ip(g, g), ip(g, wg), ip(wg, wg)
    bg, bw = ip(v, g), ip(v, wg)
    det = gg * ww - gw * gw
    mu, xi = (bg * ww - bw * gw) / det, (bw * gg - bg * gw) / det
    assert (3 * mu).denominator == 1 and (3 * xi).denominator == 1, (a, mu, xi)   # thirds, never finer
    return mu, xi


def hour_pair(a: Root) -> tuple[Fraction, Fraction]:
    """(mu, xi): root a's coordinates on the carrier of three, its colour, in the basis (g, w g) of one gluon root g
    and its image under the tick. The tick turns the pair as (mu, xi) -> (-xi, mu - xi), a third of a turn."""
    return _hour_pair(tuple(int(x) for x in a))


# ---- colour read off the machine's loop (moved from machine.loop on 14 Dec, run 2426: the machine reads no labels)

def colour(engine: "Any") -> tuple[Fraction, Fraction]:
    """The engine's total colour, the hour's pair (mu, xi) summed over its roots (physics.labels.hour_pair)."""
    mu = xi = Fraction(0)
    for r in engine.roots:
        a, b = hour_pair(r)
        mu, xi = mu + a, xi + b
    return mu, xi


def colour_by_window(roots: "Any", ticks: int | None = None) -> dict[str, list[tuple[int, Any]]]:
    """Run roots through the loop and read their total colour through each of the four windows."""
    from physics.machine.loop import DAY, HOUR, TICK, YEAR, Loop, Mean, Roots
    ticks = YEAR if ticks is None else ticks
    readers = [Mean(name, w, f=colour) for name, w in (("tick", TICK), ("hour", HOUR), ("day", DAY), ("year", YEAR))]
    loop = Loop(Roots(roots), readers).run(ticks)
    return {r.name: r.out for r in loop.readers}


def plate_colour(plate: Any) -> tuple[Fraction, Fraction]:
    """The total colour (mu, xi) of the chronons on a plate (machine.plate.Plate; its roots are indices into e8.ROOTS)."""
    from physics import e8
    mu = xi = Fraction(0)
    for i in plate.root:
        a, b = hour_pair(e8.ROOTS[int(i)])
        mu, xi = mu + a, xi + b
    return mu, xi


PROTON = RootLabel("proton", seesaws.proton)
NEUTRON = RootLabel("neutron", seesaws.neutron)
ELECTRON = RootLabel("electron", seesaws.electron)
NEUTRINO = RootLabel("neutrino", seesaws.neutrino)
DEUTERON_GRAIN = GrainLabel("deuteron", (PROTON, NEUTRON))

ELEMENTS = (
    "hydrogen", "helium", "lithium", "beryllium", "boron", "carbon", "nitrogen", "oxygen", "fluorine", "neon",
    "sodium", "magnesium", "aluminium", "silicon", "phosphorus", "sulfur", "chlorine", "argon", "potassium", "calcium",
    "scandium", "titanium", "vanadium", "chromium", "manganese", "iron", "cobalt", "nickel", "copper", "zinc",
    "gallium", "germanium", "arsenic", "selenium", "bromine", "krypton", "rubidium", "strontium", "yttrium", "zirconium",
    "niobium", "molybdenum", "technetium", "ruthenium", "rhodium", "palladium", "silver", "cadmium", "indium", "tin",
    "antimony", "tellurium", "iodine", "xenon", "caesium", "barium", "lanthanum", "cerium", "praseodymium", "neodymium",
    "promethium", "samarium", "europium", "gadolinium", "terbium", "dysprosium", "holmium", "erbium", "thulium", "ytterbium",
    "lutetium", "hafnium", "tantalum", "tungsten", "rhenium", "osmium", "iridium", "platinum", "gold", "mercury",
    "thallium", "lead", "bismuth", "polonium", "astatine", "radon", "francium", "radium", "actinium", "thorium",
    "protactinium", "uranium", "neptunium", "plutonium", "americium", "curium", "berkelium", "californium", "einsteinium", "fermium",
    "mendelevium", "nobelium", "lawrencium", "rutherfordium", "dubnium", "seaborgium", "bohrium", "hassium", "meitnerium", "darmstadtium",
    "roentgenium", "copernicium", "nihonium", "flerovium", "moscovium", "livermorium", "tennessine", "oganesson",
)
_SPECIAL = {
    (1, 1): "proton",
    (2, 1): "deuteron",
    (3, 1): "triton",
    (386, 146): "Maxium",  # number: Maxium, the table's last nucleus (Z = 146, N = 240, A = 386; CRY-NEW-506)
}


_IUPAC_ROOTS = {
    "0": "nil",
    "1": "un",
    "2": "bi",
    "3": "tri",
    "4": "quad",
    "5": "pent",
    "6": "hex",
    "7": "sept",
    "8": "oct",
    "9": "enn",
}


def _iupac_systematic_name(z: int) -> str:
    """Systematic IUPAC 1979 element name from decimal digits of atomic number Z."""
    roots = [_IUPAC_ROOTS[ch] for ch in str(z)]
    stem = ""
    for root in roots:
        if stem.endswith("enn") and root == "nil":
            stem += "il"
        else:
            stem += root
    if stem.endswith("i"):
        stem = stem[:-1]
    return f"{stem}ium"


def nucleus_name(A: int, Z: int) -> str:
    if (A, Z) in _SPECIAL:
        return _SPECIAL[(A, Z)]
    if 1 <= Z <= len(ELEMENTS):
        return f"{ELEMENTS[Z - 1]}-{A}"
    if Z > len(ELEMENTS):
        return f"{_iupac_systematic_name(Z)}-{A}"
    raise IndexError(f"invalid atomic number Z={Z}")


def element_z(name: str) -> int:
    """Atomic number Z (1..len(ELEMENTS)) of a named element (case-insensitive)."""
    return ELEMENTS.index(name.strip().lower()) + 1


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


# ---------------------------------------------------------------- the textbook's names for the roots, and the check

@dataclass(frozen=True)
class Multiplet:
    """one row of a textbook's table of the Standard Model (and of SU(5) and E8 beyond it): how a named field transforms.
    The machine does not read these: it reads the root (`reading`), and `check` sets the two side by side."""
    name: str
    chapter: str                       # where a textbook puts it
    hypercharge: tuple[Fraction, ...]  # Y, with Q = T3 + Y (two values only for SU(5)'s leptoquark X)
    weak_isospin: Fraction             # T: 1/2 a doublet, 0 a singlet, 1 the W's triplet
    colour: int                        # the colour representation's dimension: 1, 3 (or its conjugate), 8
    hand: int                          # +1 a left-handed field, -1 right-handed, 0 a gauge or ring root


_h = Fraction
TEXTBOOK: tuple[Multiplet, ...] = (
    Multiplet("Q", "quarks", (_h(1, 6),), _h(1, 2), 3, +1),           # the left-handed quark doublet (u, d)_L
    Multiplet("u", "quarks", (_h(2, 3),), _h(0), 3, -1),              # the right-handed up quark
    Multiplet("d", "quarks", (_h(-1, 3),), _h(0), 3, -1),             # the right-handed down quark
    Multiplet("Qbar", "quarks", (_h(-1, 6),), _h(1, 2), 3, -1),
    Multiplet("u^c", "quarks", (_h(-2, 3),), _h(0), 3, +1),
    Multiplet("d^c", "quarks", (_h(1, 3),), _h(0), 3, +1),
    Multiplet("L", "leptons", (_h(-1, 2),), _h(1, 2), 1, +1),         # the left-handed lepton doublet (nu, e)_L
    Multiplet("e", "leptons", (_h(-1),), _h(0), 1, -1),               # the right-handed electron
    Multiplet("Lbar", "leptons", (_h(1, 2),), _h(1, 2), 1, -1),
    Multiplet("e^c", "leptons", (_h(1),), _h(0), 1, +1),
    Multiplet("W", "the forces", (_h(0),), _h(1), 1, 0),              # the charged weak bosons
    Multiplet("gluon", "the forces", (_h(0),), _h(0), 8, 0),          # the gluons, a colour octet
    Multiplet("X", "beyond: SU(5)", (_h(5, 6), _h(-5, 6)), _h(1, 2), 3, 0),   # SU(5)'s leptoquark bosons
    Multiplet("ring", "beyond: E8", (_h(0),), _h(0), 1, 0),           # E8's ring of five beyond SU(5) x SU(5)
)
MULTIPLET: dict[str, Multiplet] = {m.name: m for m in TEXTBOOK}

_COLOUR_NORM = {1: Fraction(0), 3: Fraction(2, 3), 8: Fraction(2)}    # a colour weight's norm on the carrier of three


@dataclass(frozen=True)
class Reading:
    """what the machine reads off a root, with no name: charges from the day's thirty bits (E, O the bits on even and
    odd ticks, CRY-1559: Y = -(E + O)/6, T3 = (E - O)/30, Q = -(2E + 3O)/15), colour from the carrier of three, the
    hand from E8's grading by SU(5) x SU(5)"""
    hypercharge: Fraction
    weak_isospin: Fraction
    charge: Fraction
    colour: Fraction
    hand: int


@functools.lru_cache(maxsize=None)
def reading(r: Root) -> Reading:
    """What the machine reads off a root: a property of the root, not of its name (so cached per root, run 2445)."""
    from physics import particles
    from physics.nuclei import day_split
    E, O = day_split.eo(r)
    return Reading(Fraction(-(E + O), 6), Fraction(E - O, DALETH), Fraction(-(2 * E + 3 * O), 15),
                   carrier("colour").squared(r), particles.particle(r).hand)


@functools.lru_cache(maxsize=None)
def root_name(r: Root) -> str:
    """The one name of a root (rule 22b: names live in one place, every module reads them from here): the package's label
    set (physics.particles). +-u2 are the W pair; light is a reading of two W in opposite phase (machine.photon), not a
    root's name (run 2731)."""
    from physics import particles
    return particles.particle(Root(r)).name


def root_label(i: int) -> str:
    """The name of the root of index i (e8.ROOTS) with its places, as the observer writes it ('e 0', 'W'; run 2731: the
    machine carries no names, the plate's KIND is gone)."""
    from physics import e8, particles
    r = e8.ROOTS[int(i)]
    p = particles.particle(r)
    return root_name(r) + (' ' + ''.join(str(k) for k in p.places) if p.places else '')


def vertex_names(row: dict[str, Any]) -> dict[str, Any]:
    """A row of machine.plate.vertices with its roots named: a, b, c (with its period when it is one wave), d ('the
    empty pixel' for -1)."""
    out = dict(row)
    out['a'], out['b'] = root_label(row['a']), root_label(row['b'])
    out['c'] = root_label(row['c']) + (f" (period {row['period']})" if row.get('period') else '')
    out['d'] = root_label(row['d']) if row['d'] >= 0 else 'the empty pixel'
    return out


def check(name_of: Callable[[Root], str] | None = None) -> list[tuple[str, str, Root]]:
    """(chapter, what disagrees, root) for every root whose name's textbook row disagrees with the machine's reading of
    it. name_of(root) -> name; the default is the package's one label set (particles). An empty list: every name fits."""
    from physics import e8, particles
    name_of = name_of or (lambda r: particles.particle(r).name)
    out: list[tuple[str, str, Root]] = []
    for r in e8.ROOTS:
        m, x = MULTIPLET.get(name_of(r)), reading(r)
        if m is None:
            out.append(("names", f"{name_of(r)!r} is in no textbook row", r))
            continue
        if x.charge != x.weak_isospin + x.hypercharge:
            out.append(("electric charge", "Q != T3 + Y", r))
        if x.hypercharge not in m.hypercharge:
            out.append(("hypercharge", f"{m.name}: Y = {x.hypercharge}, the textbook {m.hypercharge}", r))
        if abs(x.weak_isospin) != m.weak_isospin:
            out.append(("weak isospin", f"{m.name}: T3 = {x.weak_isospin}, the textbook T = {m.weak_isospin}", r))
        if x.colour != _COLOUR_NORM[m.colour]:
            out.append(("colour", f"{m.name}: colour norm {x.colour}, the textbook a {m.colour}", r))
        if x.hand != m.hand:
            out.append(("hand", f"{m.name}: hand {x.hand}, the textbook {m.hand}", r))
    return out


NUCLEON_CHARGES = {"proton": Fraction(1), "neutron": Fraction(0), "electron": Fraction(-1), "neutrino": Fraction(0)}


def check_root_labels(labels: tuple[RootLabel, ...] = (PROTON, NEUTRON, ELECTRON, NEUTRINO)) -> list[tuple[str, Slot]]:
    """(label, slot) for every slot where a root label's charge, as the machine reads it, is not the textbook's"""
    return [(lab.name, k) for lab in labels for k in seesaws.all_slots()
            if reading(lab(k)).charge != NUCLEON_CHARGES[lab.name]]


# ---------------------------------------------------------------- dials: settings that move the machine's outputs

def _outputs() -> dict[str, Callable[[], float]]:
    from physics.nuclei import few_body
    from physics.nuclei import chart as nu
    from physics.modem import projection
    from fractions import Fraction
    return {
        "walk scale": lambda: few_body.walk_scale(few_body.nucleon_rest_energy())[0],
        "helium-4 pull": lambda: spin_isospin.touching(4, 2)["total"],
        "pull a pair, triton": lambda: spin_isospin.pull_per_pair(3, 1),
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
