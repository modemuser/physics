"""The dictionary's names: the names people gave, put on what the machine outputs (13 Dec; one part of the dictionary
since 18 Dec).

The machine runs from E8 alone and outputs structures: roots, grains, nuclei, numbers. A label is a typed name of one
of them; it moves no output. What is here is taken from outside, from the textbooks and the PDG: the fields' names,
the hadrons' quark entries and Monte Carlo numbers, the elements, the textbook's multiplets, the units and the
carriers. What the machine computes for each name (its charges, its baryon and lepton number, its colour and hand, a
hadron's roots and quark content, a nucleus's machine output) is the dictionary's other part, dictionary.numbers. This
part reads no setting and imports only the mathematics (physics.math), at any depth.

Levels, each with its own signature:

    KIND_NAMES    layer 1: a field, one a root kind   Q, u^c, e^c, d^c, L, conjugates, gluon, W  kind -> name
    NEUTRAL_NAMES layer 1: a Cartan direction         W3, B, photon, Z, the two neutral gluons   (numbers.neutral)
    HadronLabel   layer 2: quark entries              proton = u u d, pi+ = u dbar              -> quark names
    NucleusLabel  layer 3: Z protons, A - Z neutrons  helium-4 = (A, Z) = (4, 2)                -> nucleons
    AtomLabel     layer 4: a nucleus, Z electrons     hydrogen-1                                -> its nucleus
    UnitLabel     a duration and what lives that long  tick, hour, day, year                     ticks; its letters
    CarrierLabel  a carrier of the tick and its charge hypercharge, weak isospin, colour, the ring   period, weight

The durations (13 Dec): the tick aleph (1 tick; the shares alpha, omega and the chronon chi), the hour gimel (10; colour,
its pair mu, xi), the day daleth (30; the holon rho), the year beth (120, four days, one frame on each link; the body,
delta). The carriers (run 2408, CRY-NEW-197): the tick's four carriers (modem.modulation) carry the four charges, on all
240 roots |P_d a|^2 = weight x charge^2 (numbers.charge_squared): steady = hypercharge (6/5), two = weak isospin (2),
three = colour (1), five = the ring of five (rank 4). The hour's pair mu, xi are a root's coordinates on the carrier of
three (numbers.hour_pair).

The dictionary in layers (run 2736, 16 Dec): the machine names nothing (physics.math.kind gives each root its kind);
the observer names what it sees; here the names are put on the algebra's 248 (layer 1), and each higher layer's entries
are built from the layer below (a nucleon from its quarks, a nucleus from its nucleons, an atom from a nucleus and
electrons), never from a single root of a lower layer. What the nucleus picture (observer.nuclei.seesaws, CRY-1885) reads on
one root of a slot is that root's field: an Lbar root (the positron's and the antineutrino's field), an e^c root.
"""
from __future__ import annotations

import functools
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from physics.math.alphabet import ALEPH, BETH, DALETH, GIMEL
from physics.math.e8 import Root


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


# The storeys of the E series by their names (run 2521): E_n is the first n nodes of the T-shaped diagram (math.e8.en). A name
# moves nothing; E11 and E13 up have none yet.
STOREYS: dict[int, str] = {
    0: "the One", 1: "the chronon", 2: "the latch", 3: "the triangle", 4: "the hub", 5: "the four", 6: "the sixteen",
    7: "the families", 8: "the holon", 9: "the stack (the modem)", 10: "the web", 12: "space-time",
}


def carrier(charge: str) -> CarrierLabel:
    return next(c for c in CARRIERS if c.charge == charge)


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


# ================================================================ the dictionary in layers (run 2736, 16 Dec)
#
# Each layer's entries are built from entries of the layer below, never from a single root of a lower layer:
#   layer 1  the algebra: E8's 248 = the 240 roots (fields by the machine's kind) + the 8 Cartan directions (the
#            neutral gauge bosons); the charges and the conserved numbers as readings of a root
#   layer 2  hadrons: baryons (three quark entries) and mesons (a quark and an antiquark), colourless by triality
#   layer 3  nuclei: Z protons and N neutrons (layer 2 entries)
#   layer 4  atoms: a nucleus and Z electrons
# The machine (physics.math.kind) gives each root its kind (s, nc, nw); the names are here.

# ---------------------------------------------------------------- layer 1: the fields, one name a kind

KIND_NAMES: dict[tuple[int, int, int], str] = {
    (2, 1, 1): "Q", (2, 2, 0): "u^c", (2, 0, 2): "e^c", (-1, 1, 0): "d^c", (-1, 0, 1): "L",
    (-2, 1, 1): "Qbar", (-2, 2, 0): "u", (-2, 0, 2): "e", (1, 1, 0): "d", (1, 0, 1): "Lbar",
    (0, 2, 0): "gluon", (0, 0, 2): "W", (0, 1, 1): "X", (0, 0, 0): "ring",
}
_NAME_KINDS = {v: k for k, v in KIND_NAMES.items()}
CONJUGATE: dict[str, str] = {"Q": "Qbar", "u^c": "u", "e^c": "e", "d^c": "d", "L": "Lbar"}
CONJUGATE.update({v: k for k, v in list(CONJUGATE.items())})
TRIALITY: dict[int, str] = {1: "3", -1: "3bar"}     # the machine's triality (Particle.triality) on a colour triplet


def kind_of_name(name: str) -> tuple[int, int, int]:
    """the machine's kind of a field the dictionary names"""
    return _NAME_KINDS[name]


def name(r: Any, order: tuple[int, ...] | None = None) -> str:
    """the field's name of a root, or of a root's Particle (math.kind): its kind's entry. The root is read in the
    frames of the given order of the nine reflections (math.kind's written order when none is given); this part reads
    no setting: the name under the order in use is the numbers' (dictionary.name, run 2796)"""
    from physics.math import kind as particles
    if isinstance(r, particles.Particle):
        return KIND_NAMES[r.kind]
    return KIND_NAMES[(particles.particle(Root(r)) if order is None else particles.particle(Root(r), tuple(order))).kind]


def of(field: str, places: tuple[int, ...] | None = None, order: tuple[int, ...] | None = None) -> list[Any]:
    """every root's Particle (math.kind) that carries the name `field`, optionally on the given ring places, in the
    frames of the given order (the written order when none is given; the order in use: the numbers' dictionary.of)"""
    from physics.math import kind as particles
    k = kind_of_name(field)
    return particles.with_kind(k, places) if order is None else particles.with_kind(k, places, tuple(order))


# the textbook's fermions of each generation: (name, generation 1..3, the field's kind name, T3 of its left part)
QUARK_FLAVOURS = {"u": (1, +1), "c": (2, +1), "t": (3, +1), "d": (1, -1), "s": (2, -1), "b": (3, -1)}
LEPTON_FLAVOURS = {"e": (1, -1), "mu": (2, -1), "tau": (3, -1), "nu(e)": (1, +1), "nu(mu)": (2, +1), "nu(tau)": (3, +1)}
PDG_FERMION = {"d": 1, "u": 2, "s": 3, "c": 4, "b": 5, "t": 6, "e": 11, "nu(e)": 12, "mu": 13, "nu(mu)": 14,  # number: PDG Monte Carlo numbers, the catalogue's keys
               "tau": 15, "nu(tau)": 16}  # number: PDG Monte Carlo numbers, the catalogue's keys; the PDG's Monte Carlo numbers of the fermions named here
QUARK_CODE = {f: PDG_FERMION[f] for f in QUARK_FLAVOURS}


# ---------------------------------------------------------------- layer 2: hadrons, from layer 1's quark entries

@dataclass(frozen=True)
class HadronLabel:
    """a hadron: quark entries of layer 1 (an antiquark written with a bar, 'ubar'), its PDG number"""
    name: str
    quarks: tuple[str, ...]
    mcid: int

    @property
    def kind(self) -> str:
        return "baryon" if len(self.quarks) == 3 else "meson"


HADRONS: tuple[HadronLabel, ...] = (
    HadronLabel("proton", ("u", "u", "d"), 2212), HadronLabel("neutron", ("u", "d", "d"), 2112),  # number: PDG Monte Carlo numbers, the catalogue's keys
    HadronLabel("antiproton", ("ubar", "ubar", "dbar"), -2212), HadronLabel("antineutron", ("ubar", "dbar", "dbar"), -2112),  # number: PDG Monte Carlo numbers, the catalogue's keys
    HadronLabel("Delta++", ("u", "u", "u"), 2224), HadronLabel("Lambda", ("u", "d", "s"), 3122),  # number: PDG Monte Carlo numbers, the catalogue's keys
    HadronLabel("Sigma+", ("u", "u", "s"), 3222), HadronLabel("Xi0", ("u", "s", "s"), 3322),  # number: PDG Monte Carlo numbers, the catalogue's keys
    HadronLabel("Omega-", ("s", "s", "s"), 3334),  # number: PDG Monte Carlo numbers, the catalogue's keys
    HadronLabel("pi+", ("u", "dbar"), 211), HadronLabel("pi0", ("u", "ubar"), 111), HadronLabel("K+", ("u", "sbar"), 321),  # number: PDG Monte Carlo numbers, the catalogue's keys
    HadronLabel("K0", ("d", "sbar"), 311), HadronLabel("omega", ("u", "ubar"), 223), HadronLabel("phi", ("s", "sbar"), 333),  # number: PDG Monte Carlo numbers, the catalogue's keys
)
HADRON: dict[str, HadronLabel] = {h.name: h for h in HADRONS}
PACKAGE_HADRONS = {"p": "proton", "n": "neutron"}   # observer.particles.composites' short names


# ---------------------------------------------------------------- layer 3: nuclei, from layer 2's nucleons

@dataclass(frozen=True)
class NucleusLabel:
    """a nucleus: Z protons and A - Z neutrons (layer 2 entries)"""
    name: str
    A: int
    Z: int

    @property
    def nucleons(self) -> tuple[HadronLabel, ...]:
        return (HADRON["proton"],) * self.Z + (HADRON["neutron"],) * (self.A - self.Z)


NUCLEI: tuple[NucleusLabel, ...] = (NucleusLabel("deuteron", 2, 1), NucleusLabel("triton", 3, 1),
                                     NucleusLabel("helium-3", 3, 2), NucleusLabel("helium-4", 4, 2))


# ---------------------------------------------------------------- layer 4: atoms, from a nucleus and electrons

@dataclass(frozen=True)
class AtomLabel:
    """a neutral atom: a nucleus (layer 3) and Z electrons (layer 1)"""
    name: str
    nucleus: NucleusLabel


def atom(A: int, Z: int) -> AtomLabel:
    return AtomLabel(ELEMENTS[Z - 1] + f"-{A}", NucleusLabel(nucleus_name(A, Z), A, Z))


# ---------------------------------------------------------------- layer 5: solids, from atoms and the sixteen's modes

@dataclass(frozen=True)
class SolidLabel:
    """an entry of the solid's layer (run 2773): its name, where the package computes it, and what it is"""
    name: str
    where: str
    what: str


SOLIDS: tuple[SolidLabel, ...] = (
    SolidLabel("ion", "physics.observer.matter.thermo.ions",
               "an atom's nucleus with its closed core (atoms.valence.occupation, iaea); charge Z_v = Z - core and mass M"),
    SolidLabel("crystal", "physics.observer.matter.star",
               "ions on a lattice (star.madelung, star.shear_constants, data.solids)"),
    SolidLabel("conduction electron", "physics.observer.matter.thermo.ions",
               "the Z_v valence electrons per ion not held by the closed core (ions.electron_density, ions.fermi_speed)"),
    SolidLabel("phonon", "physics.observer.matter.thermo.ions",
               "a quantum of the ions' vibration (ions.sound_speed, ions.debye_temperature, superconductivity.ion_frequency)"),
    SolidLabel("plasmon", "physics.observer.matter.thermo.superconductivity",
               "a quantum of the electron gas's density oscillation (superconductivity.pair_interaction, Thomas-Fermi k_s)"),
    SolidLabel("cooper pair", "physics.observer.matter.thermo.superconductivity",
               "two conduction electrons bound in a spin singlet of charge 2 Q_e = -2 (pair_spin, pair_charge, cooper_binding)"),
    SolidLabel("superconductor", "physics.observer.matter.thermo.superconductivity",
               "a metal whose Cooper pairs condense below T_c (gap, critical_temperature, london_length_from_pairs)"),
)
SOLID: dict[str, SolidLabel] = {s.name: s for s in SOLIDS}


# ---------------------------------------------------------------- the observer's readings: entries pointing at the package

OBSERVABLES: dict[str, tuple[str, str]] = {          # name -> (where the package reads it, what it is)
    "energy": ("physics.modem.translation.energy", "E = m N; the Killing form <v, v> in modem.screen.photon.energy"),
    "momentum": ("physics.modem.translation.momentum", "p on E12's four links"),
    "angular momentum": ("physics.modem.translation.angular_momentum", "J3 of an su(2) of roots"),
    "mass": ("physics.modem.screen.meeting_rule.rest_energy", "m c^2 = h nu: how often a body's chronons meet"),
    "frequency": ("physics.modem.screen.photon.frequencies", "the tick's eigenvalues e^(2 pi i nu) on the Cartan"),
    "polarisation": ("physics.modem.screen.meeting_rule.Light", "the Cartan direction a light carries (pol)"),
    "phase": ("physics.observer.particles.phase_pairs", "the one shared i; the families' phase"),
    "distance": ("physics.modem.stack.links", "the move on E12's four links"),
    "own time": ("physics.modem.translation.own_time_rate", "d tau = N dt"),
    "spin": ("physics.modem.translation.x_spin.j_pair", "both turns of the link quaternion (not yet the textbook's)"),
    "parity": ("physics.observer.dictionary.parity_hand", "P reverses the hand"),
    "charge conjugation": ("physics.observer.dictionary.c_image", "every charge negated, the hand kept; CP is dictionary.cp"),
    "baryon number": ("physics.observer.dictionary.baryon_number", "a third of the triality on a root with a hand"),
    "lepton number": ("physics.observer.dictionary.lepton_number", "B - (B - L)"),
    "B - L": ("physics.observer.dictionary.b_minus_l", "the Cartan charge (4Y - X)/5"),
    "generation": ("physics.observer.dictionary.generation_places", "reading A; reading B is generations_reading_b"),
}
NEUTRAL_NAMES = ("W3", "B", "photon", "Z", "neutral gluon 3", "neutral gluon 8")   # the keys of numbers.neutral()
NEUTRAL_PDG = {"photon": 22, "Z": 23}  # number: PDG Monte Carlo numbers, the catalogue's keys; the PDG's numbers of the neutral bosons named here
FIELD_SET_NAMES = ("Higgs", "lepton doublet")   # the keys of numbers.FIELD_SETS


# ---------------------------------------------------------------- bodies sent into the machine by name (from modem.send)

BODIES = ("electron", "positron", "neutrino", "antineutrino", "proton", "antiproton", "neutron", "antineutron")


# ---------------------------------------------------------------- the textbook's names for the roots

@dataclass(frozen=True)
class Multiplet:
    """one row of a textbook's table of the Standard Model (and of SU(5) and E8 beyond it): how a named field transforms.
    The machine does not read these: it reads the root (numbers.reading), and numbers.check sets the two side
    by side."""
    name: str
    chapter: str                       # where a textbook puts it
    hypercharge: tuple[Fraction, ...]  # Y, with Q = T3 + Y (two values only for SU(5)'s leptoquark X)
    weak_isospin: Fraction             # T: 1/2 a doublet, 0 a singlet, 1 the W's triplet
    colour: tuple[str, ...]            # the colour representation: "1", "3", "3bar", "8" (both for SU(5)'s X)
    hand: int                          # +1 a left-handed field, -1 right-handed, 0 a gauge or ring root


_h = Fraction
TEXTBOOK: tuple[Multiplet, ...] = (
    Multiplet("Q", "quarks", (_h(1, 6),), _h(1, 2), ("3",), +1),           # the left-handed quark doublet (u, d)_L
    Multiplet("u", "quarks", (_h(2, 3),), _h(0), ("3",), -1),              # the right-handed up quark
    Multiplet("d", "quarks", (_h(-1, 3),), _h(0), ("3",), -1),             # the right-handed down quark
    Multiplet("Qbar", "quarks", (_h(-1, 6),), _h(1, 2), ("3bar",), -1),
    Multiplet("u^c", "quarks", (_h(-2, 3),), _h(0), ("3bar",), +1),
    Multiplet("d^c", "quarks", (_h(1, 3),), _h(0), ("3bar",), +1),
    Multiplet("L", "leptons", (_h(-1, 2),), _h(1, 2), ("1",), +1),         # the left-handed lepton doublet (nu, e)_L
    Multiplet("e", "leptons", (_h(-1),), _h(0), ("1",), -1),               # the right-handed electron
    Multiplet("Lbar", "leptons", (_h(1, 2),), _h(1, 2), ("1",), -1),
    Multiplet("e^c", "leptons", (_h(1),), _h(0), ("1",), +1),
    Multiplet("W", "the forces", (_h(0),), _h(1), ("1",), 0),              # the charged weak bosons
    Multiplet("gluon", "the forces", (_h(0),), _h(0), ("8",), 0),          # the gluons, a colour octet
    Multiplet("X", "beyond: SU(5)", (_h(5, 6), _h(-5, 6)), _h(1, 2), ("3", "3bar"), 0),   # SU(5)'s leptoquark bosons
    Multiplet("ring", "beyond: E8", (_h(0),), _h(0), ("1",), 0),           # E8's ring of five beyond SU(5) x SU(5)
)
MULTIPLET: dict[str, Multiplet] = {m.name: m for m in TEXTBOOK}

@functools.lru_cache(maxsize=None)
def root_name(r: Root, order: tuple[int, ...] | None = None) -> str:
    """The one name of a root (rule 22b: names live in one place, every module reads them from here): the package's label
    set (physics.math.kind), in the frames of the given order (the written order when none is given). +-u2 are the W
    pair; light is a reading of two W in opposite phase (modem.screen.meeting_rule), not a root's name (run 2731)."""
    return name(r, order)


def root_label(i: int, order: tuple[int, ...] | None = None) -> str:
    """The name of the root of index i (e8.ROOTS) with its places, as the observer writes it ('e 0', 'W'; run 2731: the
    machine carries no names, the raster's KIND is gone), in the frames of the given order."""
    from physics.math import e8, kind as particles
    r = e8.ROOTS[int(i)]
    p = particles.particle(r) if order is None else particles.particle(r, tuple(order))
    return root_name(r, order) + (' ' + ''.join(str(k) for k in p.places) if p.places else '')


def vertex_names(row: dict[str, Any], order: tuple[int, ...] | None = None) -> dict[str, Any]:
    """A row of modem.screen.raster.vertices with its roots named: a, b, c (with its period when it is one wave), d ('the
    empty pixel' for -1), in the frames of the given order."""
    out = dict(row)
    out['a'], out['b'] = root_label(row['a'], order), root_label(row['b'], order)
    out['c'] = root_label(row['c'], order) + (f" (period {row['period']})" if row.get('period') else '')
    out['d'] = root_label(row['d'], order) if row['d'] >= 0 else 'the empty pixel'
    return out
