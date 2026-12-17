"""Labels: the names people gave, put on what the machine outputs (13 Dec).

The machine runs from E8 alone and outputs structures: roots, grains, nuclei, numbers. A label is a typed function
that names one of them; it moves no output. A setting whose value does move outputs is a dial. The end goal: the code
runs by itself with labels only. `dials()` sorts the settings into the two by moving each one and watching a set of
the machine's outputs (`OUTPUTS`): what moves none of them is a label as far as those outputs see.

Levels, each with its own signature:

    KIND_NAMES    layer 1: a field, one a root kind   Q, u^c, e^c, d^c, L, conjugates, gluon, W  kind -> name
    neutral()     layer 1: a Cartan direction         W3, B, photon, Z, the two neutral gluons   -> h, <h, a> = charge
    HadronLabel   layer 2: quark entries              proton = u u d, pi+ = u dbar              -> roots, Q, B
    NucleusLabel  layer 3: Z protons, A - Z neutrons  helium-4 = (A, Z) = (4, 2)                -> nucleons, Q, B
    AtomLabel     layer 4: a nucleus, Z electrons     hydrogen-1                                -> Q = 0, L = Z
    ReadingLabel  a machine number through the modem  a measured name with its value            () -> (machine, measured)
    UnitLabel     a duration and what lives that long  tick, hour, day, year                     ticks; its letters
    CarrierLabel  a carrier of the tick and its charge hypercharge, weak isospin, colour, the ring   Root -> charge^2

The durations (13 Dec): the tick aleph (1 tick; the shares alpha, omega and the chronon chi), the hour gimel (10; colour,
its pair mu, xi), the day daleth (30; the holon rho), the year beth (120, four days, one frame on each link; the body,
delta). The carriers (run 2408, CRY-NEW-197): the tick's four carriers (modem.modulation) carry the four charges, on all
240 roots |P_d a|^2 = weight x charge^2: steady = hypercharge (6/5), two = weak isospin (2), three = colour (1), five =
the ring of five (rank 4). The hour's pair mu, xi are a root's coordinates on the carrier of three (`hour_pair`).

The dictionary in layers (run 2736, 16 Dec): the machine names nothing (physics.math.kind gives each root its kind);
the observer names what it sees; here the names are put on the algebra's 248 (layer 1), and each higher layer's entries
are built from the layer below (a nucleon from its quarks, a nucleus from its nucleons, an atom from a nucleus and
electrons), never from a single root of a lower layer. What the nucleus picture (observer.nuclei.seesaws, CRY-1885) reads on
one root of a slot is that root's field: an Lbar root (the positron's and the antineutrino's field), an e^c root.
"""
from __future__ import annotations

import functools
import types
from collections.abc import Mapping
import sys
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable

from physics import config
from physics.math.alphabet import ALEPH, BETH, DALETH, GIMEL
from physics.observer.nuclei import spin_isospin
from physics.math import e8
from physics.math.e8 import Root
from physics.math.counts import RANK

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


# The storeys of the E series by their names (run 2521): E_n is the first n nodes of the T-shaped diagram (math.e8.en). A name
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
    from physics.math import e8, kind as particles
    from physics.machine import tick
    from physics.modem import modulation
    w = tick.tick_matrix()
    g = next(tuple(int(x) for x in p.root) for p in particles.all_particles() if KIND_NAMES[p.kind] == "gluon")
    wg = tuple(int(x) for x in e8.act(w, g))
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


# ---- colour read off the machine's loop (moved from modem.modulation.loop on 14 Dec, run 2426: the machine reads no labels)

def colour(engine: "Any") -> tuple[Fraction, Fraction]:
    """The engine's total colour, the hour's pair (mu, xi) summed over its roots (physics.observer.dictionary.hour_pair)."""
    mu = xi = Fraction(0)
    for r in engine.roots:
        a, b = hour_pair(r)
        mu, xi = mu + a, xi + b
    return mu, xi


def colour_by_window(roots: "Any", ticks: int | None = None) -> dict[str, list[tuple[int, Any]]]:
    """Run roots through the loop and read their total colour through each of the four windows."""
    from physics.modem.modulation.loop import DAY, HOUR, TICK, YEAR, Loop, Mean, Roots
    ticks = YEAR if ticks is None else ticks
    readers = [Mean(name, w, f=colour) for name, w in (("tick", TICK), ("hour", HOUR), ("day", DAY), ("year", YEAR))]
    loop = Loop(Roots(roots), readers).run(ticks)
    return {r.name: r.out for r in loop.readers}


def raster_colour(raster: Any) -> tuple[Fraction, Fraction]:
    """The total colour (mu, xi) of the chronons on a raster (modem.screen.raster.Raster; its roots are indices into e8.ROOTS)."""
    from physics.math import e8
    mu = xi = Fraction(0)
    for i in raster.root:
        a, b = hour_pair(e8.ROOTS[int(i)])
        mu, xi = mu + a, xi + b
    return mu, xi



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


def name(r: Any) -> str:
    """the field's name of a root, or of a root's Particle (math.kind): its kind's entry"""
    from physics.math import kind as particles
    return KIND_NAMES[r.kind if isinstance(r, particles.Particle) else particles.particle(Root(r)).kind]


def of(field: str, places: tuple[int, ...] | None = None) -> list[Any]:
    """every root's Particle (math.kind) that carries the name `field`, optionally on the given ring places (the
    observer's lookup; the machine and the math use math.kind.with_kind)"""
    from physics.math import kind as particles
    return particles.with_kind(kind_of_name(field), places)


def ring_place_set_aside() -> int:
    """the ring place k0 the families leave out (config: a put-in until the mathematics picks one)"""
    return int(config.get("ring_place_set_aside"))


def generation_places() -> tuple[int, ...]:
    """reading A (CRY-1548): the generations are the ring's places other than k0, in the order the tick carries them
    (w takes place p to p + 1 on the e^c roots: modem.translation.families_from_the_side.place_cycle)"""
    k0 = ring_place_set_aside()
    return tuple((k0 + i) % 5 for i in range(1, 5))


# the textbook's fermions of each generation: (name, generation 1..3, the field's kind name, T3 of its left part)
QUARK_FLAVOURS = {"u": (1, +1), "c": (2, +1), "t": (3, +1), "d": (1, -1), "s": (2, -1), "b": (3, -1)}
LEPTON_FLAVOURS = {"e": (1, -1), "mu": (2, -1), "tau": (3, -1), "nu(e)": (1, +1), "nu(mu)": (2, +1), "nu(tau)": (3, +1)}
PDG_FERMION = {"d": 1, "u": 2, "s": 3, "c": 4, "b": 5, "t": 6, "e": 11, "nu(e)": 12, "mu": 13, "nu(mu)": 14,  # number: PDG Monte Carlo numbers, the catalogue's keys
               "tau": 15, "nu(tau)": 16}  # number: PDG Monte Carlo numbers, the catalogue's keys; the PDG's Monte Carlo numbers of the fermions named here
QUARK_CODE = {f: PDG_FERMION[f] for f in QUARK_FLAVOURS}


def fermion_roots(flavour: str, hand: int = 0) -> list[Root]:
    """Reading A: the roots of a quark or lepton of the textbook (PDG name), generation g at the g-th place of
    generation_places(): the left part (the doublet member, T3 = +-1/2: Q at the place, L on {place, k0}) and the right
    part (u or d at the place; e on {place}), hand +1 the left, -1 the right, 0 both; every colour."""
    from physics.math import kind as particles
    k0 = ring_place_set_aside()
    g, up = (QUARK_FLAVOURS | LEPTON_FLAVOURS)[flavour]
    pl = generation_places()[g - 1]
    quark = flavour in QUARK_FLAVOURS
    pair = {pl, k0}
    left = [p.root for p in particles.with_kind(kind_of_name("Q" if quark else "L"))
            if p.T3 == Fraction(up, 2) and set(p.places) == ({pl} if quark else pair)]
    rk, rp = (("u", {pl}) if up > 0 else ("d", pair)) if quark else (("e", {pl}) if up < 0 else (None, None))
    right = [] if rk is None else [p.root for p in particles.with_kind(kind_of_name(rk)) if set(p.places) == rp]
    return left if hand == 1 else right if hand == -1 else left + right


def generations_reading_a() -> dict[int, dict[str, list[Root]]]:
    """reading A: for each family j (the ring places other than k0), its sixteen kinds' left-handed roots: Q(j), u^c(j),
    e^c(j), d^c({j, k0}), L({j, k0})"""
    from physics.math import kind as particles
    k0 = ring_place_set_aside()
    out: dict[int, dict[str, list[Root]]] = {}
    for g, pl in enumerate(generation_places(), 1):
        fam = [p for p in particles.all_particles() if particles.in_family(p, k0) and p.hand == 1
               and (p.places == (pl,) or set(p.places) == {pl, k0})]
        out[g] = {}
        for p in fam:
            out[g].setdefault(KIND_NAMES[p.kind], []).append(p.root)
    return out


def generations_reading_b() -> dict[int, dict[str, list[Root]]]:
    """reading B (CRY-213, CRY-1548): the copies of SO(10) x SU(4) (physics.observer.particles.copies): each copy's sixteen"""
    from physics.observer.particles import copies
    out: dict[int, dict[str, list[Root]]] = {}
    for r in e8.ROOTS:
        lab = copies.label(r)
        if lab.copy is not None and lab.copy > 0:
            out.setdefault(lab.copy, {}).setdefault(lab.kind, []).append(Root(r))
    return out


# the Higgs: the L-shaped roots on a pair of ring places without k0 (the families' L is on pairs holding k0)
def higgs_roots() -> list[Root]:
    """the Higgs doublets (1, 2)_(1/2): the Lbar roots on the six pairs of places that leave out k0 (their conjugates,
    the L roots there, are (1, 2)_(-1/2), the conjugate doublet). Found: math.kind.invariants.lepton gives them L = 0"""
    from physics.math import kind as particles
    k0 = ring_place_set_aside()
    return [p.root for p in particles.with_kind(kind_of_name("Lbar")) if k0 not in p.places]


def lepton_doublet_roots() -> list[Root]:
    """the lepton doublets: the L roots whose pair holds k0 (four families)"""
    from physics.math import kind as particles
    k0 = ring_place_set_aside()
    return [p.root for p in particles.with_kind(kind_of_name("L")) if k0 in p.places]


# ---------------------------------------------------------------- layer 1: the conserved numbers of a root

def baryon_number(r: Root) -> Fraction:
    """B = triality/3 on a root with a hand (a quark +1/3, an antiquark -1/3), 0 on the rest (the X too: it changes B)"""
    from physics.math import kind as particles
    p = particles.particle(Root(r))
    return Fraction(p.triality, 3) if p.hand else Fraction(0)


def b_minus_l(r: Root) -> Fraction:
    """B - L, the Cartan charge (4Y - X)/5 on the four families leaving out k0 (particles.b_minus_l)"""
    from physics.math import kind as particles
    return particles.b_minus_l(particles.particle(Root(r)), ring_place_set_aside())


def lepton_number(r: Root) -> Fraction:
    """L = B - (B - L)"""
    return baryon_number(r) - b_minus_l(r)


def cp(r: Root) -> Root:
    """CP: the root's negation, every charge negated and the hand reversed (a left particle to a right antiparticle)"""
    return -Root(r)


def parity_hand(r: Root) -> int:
    """P reverses the hand: the image of a root under P has hand -hand (a Weyl field's (1/2, 0) to (0, 1/2))"""
    from physics.math import kind as particles
    return -particles.particle(Root(r)).hand


def c_image(r: Root) -> tuple[Fraction, Fraction, Fraction, int]:
    """C alone: every charge negated, the hand kept: (Q, T3, Y, hand) a field must carry to be the C image of r"""
    x = reading(r)
    return (-x.charge, -x.weak_isospin, -x.hypercharge, x.hand)


# ---------------------------------------------------------------- layer 1: the Cartan directions, the neutral bosons

def _form(u: Any, v: Any) -> Fraction:
    """E8's form on vectors with fractions (simple-root coordinates, e8.CARTAN)"""
    C = e8.CARTAN
    return sum((Fraction(u[i]) * int(C[i][j]) * Fraction(v[j]) for i in range(RANK) for j in range(RANK)), Fraction(0))


@functools.lru_cache(maxsize=1)
def _basis() -> tuple[tuple[Root, ...], tuple[tuple[Fraction, ...], ...]]:
    import numpy as np
    chosen: list[Root] = []
    for r in e8.ROOTS:
        if np.linalg.matrix_rank(np.array(chosen + [r], dtype=float)) > len(chosen):
            chosen.append(r)
        if len(chosen) == RANK:
            break
    G = [[_form(a, e) for e in [tuple(int(i == j) for j in range(RANK)) for i in range(RANK)]] for a in chosen]
    return tuple(chosen), tuple(tuple(row) for row in e8.exact_inverse(G))


def direction(charge: Callable[[Root], Fraction]) -> tuple[Fraction, ...]:
    """the Cartan direction h of a charge linear in the root: <h, a> = charge(a) on all 240 roots (checked)"""
    roots, inv = _basis()
    c = [Fraction(charge(a)) for a in roots]
    h = tuple(sum((inv[i][k] * c[k] for k in range(RANK)), Fraction(0)) for i in range(RANK))
    bad = [a for a in e8.ROOTS if _form(h, a) != Fraction(charge(a))]
    if bad:
        raise ValueError(f"the charge is not linear in the root ({len(bad)} roots off)")
    return h


def _colour_t3(r: Root) -> Fraction:
    from physics.math import kind as particles
    f = particles.particle(Root(r)).force
    return Fraction(f[0] - f[1], 2)


def _colour_y(r: Root) -> Fraction:
    """the colour hypercharge Y_c = 2 T8/sqrt3 = (w0 + w1 - 2 w2)/3, rational"""
    from physics.math import kind as particles
    f = particles.particle(Root(r)).force
    return Fraction(f[0] + f[1] - 2 * f[2], 3)


@functools.lru_cache(maxsize=1)
def weinberg_angle() -> Fraction:
    """sin^2 theta_W = Tr T3^2 / Tr Q^2 over the algebra's roots (the trace form; SU(5)'s 3/8 at unification)"""
    xs = [reading(r) for r in e8.ROOTS]
    return sum((x.weak_isospin ** 2 for x in xs), Fraction(0)) / sum((x.charge ** 2 for x in xs), Fraction(0))


@functools.lru_cache(maxsize=1)
def neutral() -> Mapping[str, tuple[Fraction, ...]]:
    """the eight Cartan directions the textbook names (unnormalised, as charges: <h, a> is the coupling on root a):
    W3 the weak isospin's, B the hypercharge's (the steady carrier), photon = W3 + B (Q), Z = W3 - sin^2 theta_W Q
    (the neutral current T3 - sin^2 theta_W Q), the two neutral gluons (T3 and Y of colour), and the ring's four"""
    s2 = weinberg_angle()
    w3 = direction(lambda a: reading(a).weak_isospin)
    b = direction(lambda a: reading(a).hypercharge)
    photon = tuple(x + y for x, y in zip(w3, b))
    z = tuple(x - s2 * q for x, q in zip(w3, photon))
    return types.MappingProxyType({"W3": w3, "B": b, "photon": photon, "Z": z,
                                   "neutral gluon 3": direction(_colour_t3), "neutral gluon 8": direction(_colour_y)})


NEUTRAL_PDG = {"photon": 22, "Z": 23}  # number: PDG Monte Carlo numbers, the catalogue's keys; the PDG's numbers of the neutral bosons named here


def meeting_direction(a: Root) -> tuple[Fraction, ...]:
    """the Cartan element a root meets its opposite in, [E_a, E_-a] = H_a: the direction a itself (simply laced)"""
    return tuple(Fraction(x) for x in a)


def parallel(u: Any, v: Any) -> bool:
    return _form(u, v) ** 2 == _form(u, u) * _form(v, v)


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

    def roots(self) -> list[Root]:
        return list(_hadron_roots(self.quarks, self.kind))

    def charge(self) -> Fraction:
        return sum((reading(r).charge for r in self.roots()), Fraction(0))

    def baryon_number(self) -> Fraction:
        return sum((baryon_number(r) for r in self.roots()), Fraction(0))

    def lepton_number(self) -> Fraction:
        return sum((lepton_number(r) for r in self.roots()), Fraction(0))


@functools.lru_cache(maxsize=None)
def _hadron_roots(quarks: tuple[str, ...], kind: str) -> tuple[Root, ...]:
    """one root a quark: the left part of each quark entry (an antiquark its negation), one colour each (a baryon's
    three colours; a meson's quark and antiquark of one colour): colourless by construction"""
    from physics.math import kind as particles
    out: list[Root] = []
    for i, q in enumerate(quarks):
        bar = q.endswith("bar")
        flav = q[:-3] if bar else q
        c = i if kind == "baryon" else 0
        r = next(x for x in fermion_roots(flav, 1) if particles.particle(x).colour[c] == 1)
        out.append(-Root(r) if bar else Root(r))
    return tuple(out)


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

    def charge(self) -> Fraction:
        p, n = HADRON["proton"], HADRON["neutron"]
        return self.Z * p.charge() + (self.A - self.Z) * n.charge()

    def baryon_number(self) -> Fraction:
        p, n = HADRON["proton"], HADRON["neutron"]
        return self.Z * p.baryon_number() + (self.A - self.Z) * n.baryon_number()

    def machine(self) -> dict:
        """the machine's output this label names: A nucleons, Z protons, on touching pixels (spin_isospin.touching)"""
        return spin_isospin.touching(self.A, self.Z)

    def spin(self) -> float:
        return self.machine()["spin"]


NUCLEI: tuple[NucleusLabel, ...] = (NucleusLabel("deuteron", 2, 1), NucleusLabel("triton", 3, 1),
                                     NucleusLabel("helium-3", 3, 2), NucleusLabel("helium-4", 4, 2))


# ---------------------------------------------------------------- layer 4: atoms, from a nucleus and electrons

@dataclass(frozen=True)
class AtomLabel:
    """a neutral atom: a nucleus (layer 3) and Z electrons (layer 1)"""
    name: str
    nucleus: NucleusLabel

    @property
    def electrons(self) -> list[Root]:
        """Z electrons: the left electron of the first generation (one root each)"""
        e = fermion_roots("e", 1)[0]
        return [e] * self.nucleus.Z

    def charge(self) -> Fraction:
        e = fermion_roots("e", 1)[0]
        return self.nucleus.charge() + self.nucleus.Z * reading(e).charge

    def lepton_number(self) -> Fraction:
        e = fermion_roots("e", 1)[0]
        return self.nucleus.Z * lepton_number(e)

    def baryon_number(self) -> Fraction:
        return self.nucleus.baryon_number()


def atom(A: int, Z: int) -> AtomLabel:
    return AtomLabel(ELEMENTS[Z - 1] + f"-{A}", NucleusLabel(nucleus_name(A, Z), A, Z))


# ---------------------------------------------------------------- layer 5: solids, from atoms and the sixteen's modes

@dataclass(frozen=True)
class SolidLabel:
    """an entry of the solid's layer (run 2773): its name, where the package computes it, and what it is"""
    name: str
    where: str
    what: str


@dataclass(frozen=True)
class IonLabel:
    """an ion of a solid: a neutral atom less its valence electrons (nucleus plus closed shells)"""
    symbol: str
    Z: int
    core: int
    valence: int
    mass_kg: float


def ion(symbol: str) -> IonLabel:
    """the ion label of element `symbol`, built from observer.matter.thermo.ions (atoms.valence + iaea)"""
    import importlib
    from physics.data import iaea
    ions = importlib.import_module("physics.observer.matter.thermo.ions")
    return IonLabel(symbol, iaea.element_z(symbol), ions.core_electrons(symbol), ions.valence(symbol), ions.ion_mass(symbol))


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


# ---------------------------------------------------------------- the observer's readings: entries pointing at the modem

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
    "charge conjugation": ("physics.observer.dictionary.c_image", "every charge negated, the hand kept; CP is labels.cp"),
    "baryon number": ("physics.observer.dictionary.baryon_number", "a third of the triality on a root with a hand"),
    "lepton number": ("physics.observer.dictionary.lepton_number", "B - (B - L)"),
    "B - L": ("physics.observer.dictionary.b_minus_l", "the Cartan charge (4Y - X)/5"),
    "generation": ("physics.observer.dictionary.generation_places", "reading A; reading B is generations_reading_b"),
}
NEUTRAL_NAMES = ("W3", "B", "photon", "Z", "neutral gluon 3", "neutral gluon 8")
FIELD_SETS: dict[str, Callable[[], list[Root]]] = {"Higgs": higgs_roots, "lepton doublet": lepton_doublet_roots}


# ---------------------------------------------------------------- bodies sent into the machine by name (from modem.send)

BODIES = ("electron", "positron", "neutrino", "antineutrino", "proton", "antiproton", "neutron", "antineutron")


def body_roots(label: str, slot: int = 0, choice: int = 0) -> list[Root]:
    """The roots of a body the observer sends by name (moved here from modem.Modem.send, run 2736: the modem names
    nothing). `slot` picks one of the nucleus picture's ten slots (observer.nuclei.seesaws), `choice` one of the quark triples
    of a nucleon (seesaws.quark_triples: three quark roots, layer 2). A lepton is the slot's one root: the L root of
    the slot's pair, a lepton doublet only on the four slots that hold the ring place set aside (lepton_doublet_roots),
    a Higgs doublet's on the other six. Only whole bodies: no naked quark is sent."""
    from physics.observer.nuclei import seesaws as S
    assert label in BODIES, f"the dictionary has no body {label!r}; it sends {BODIES}"
    assert isinstance(slot, int) and isinstance(choice, int)
    k = S.all_slots()[slot]
    base = label.removeprefix("anti")
    if base in ("proton", "neutron"):
        roots = list(S.quark_triples(k, base[0])[choice])
    else:
        roots = [{"electron": S.electron, "positron": lambda s: -Root(S.electron(s)), "neutrino": S.neutrino}[base](k)]
    if label.startswith("anti"):
        roots = [-Root(r) for r in roots]
    return roots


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

_COLOUR_NORM = {"1": Fraction(0), "3": Fraction(2, 3), "3bar": Fraction(2, 3), "8": Fraction(2)}   # norm on the carrier of three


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
    from physics.math import kind as particles
    from physics.observer.nuclei import day_split
    E, O = day_split.eo(r)
    return Reading(Fraction(-(E + O), 6), Fraction(E - O, DALETH), Fraction(-(2 * E + 3 * O), 15),
                   carrier("colour").squared(r), particles.particle(r).hand)


@functools.lru_cache(maxsize=None)
def root_name(r: Root) -> str:
    """The one name of a root (rule 22b: names live in one place, every module reads them from here): the package's label
    set (physics.math.kind). +-u2 are the W pair; light is a reading of two W in opposite phase (modem.screen.meeting_rule), not a
    root's name (run 2731)."""
    return name(r)


def root_label(i: int) -> str:
    """The name of the root of index i (e8.ROOTS) with its places, as the observer writes it ('e 0', 'W'; run 2731: the
    machine carries no names, the raster's KIND is gone)."""
    from physics.math import e8, kind as particles
    r = e8.ROOTS[int(i)]
    p = particles.particle(r)
    return root_name(r) + (' ' + ''.join(str(k) for k in p.places) if p.places else '')


def vertex_names(row: dict[str, Any]) -> dict[str, Any]:
    """A row of modem.screen.raster.vertices with its roots named: a, b, c (with its period when it is one wave), d ('the
    empty pixel' for -1)."""
    out = dict(row)
    out['a'], out['b'] = root_label(row['a']), root_label(row['b'])
    out['c'] = root_label(row['c']) + (f" (period {row['period']})" if row.get('period') else '')
    out['d'] = root_label(row['d']) if row['d'] >= 0 else 'the empty pixel'
    return out


def check(name_of: Callable[[Root], str] | None = None,
          read: Callable[[Root], Any] | None = None) -> list[tuple[str, str, Root]]:
    """(chapter, what disagrees, root) for every root whose name's textbook row disagrees with the machine's reading of
    it. name_of(root) -> name; the default is the package's one label set (particles). read(root) -> a Reading; the
    default is the standard order's (`reading`); math.e8.orders.reading reads it in any order of the nine reflections
    (run 2775). An empty list: every name fits."""
    from physics.math import e8, kind as particles
    name_of = name_of or name
    read = read or reading
    out: list[tuple[str, str, Root]] = []
    for r in e8.ROOTS:
        m, x = MULTIPLET.get(name_of(r)), read(r)
        if m is None:
            out.append(("names", f"{name_of(r)!r} is in no textbook row", r))
            continue
        if x.charge != x.weak_isospin + x.hypercharge:
            out.append(("electric charge", "Q != T3 + Y", r))
        if x.hypercharge not in m.hypercharge:
            out.append(("hypercharge", f"{m.name}: Y = {x.hypercharge}, the textbook {m.hypercharge}", r))
        if abs(x.weak_isospin) != m.weak_isospin:
            out.append(("weak isospin", f"{m.name}: T3 = {x.weak_isospin}, the textbook T = {m.weak_isospin}", r))
        if x.colour not in {_COLOUR_NORM[c] for c in m.colour}:
            out.append(("colour", f"{m.name}: colour norm {x.colour}, the textbook a {m.colour}", r))
        t = getattr(x, "triality", particles.particle(r).triality)
        if t and TRIALITY[t] not in m.colour:
            out.append(("colour", f"{m.name}: triality {t}, the textbook a {m.colour}", r))
        if x.hand != m.hand:
            out.append(("hand", f"{m.name}: hand {x.hand}, the textbook {m.hand}", r))
    return out




# ---------------------------------------------------------------- dials: settings that move the machine's outputs

def _outputs() -> dict[str, Callable[[], float]]:
    from physics.observer.nuclei import few_body
    from physics.observer.nuclei import chart as nu
    from physics.modem import projection
    from physics.modem.projection.reading_point import reading_point
    return {
        "walk scale": lambda: few_body.walk_scale(few_body.nucleon_rest_energy())[0],
        "helium-4 pull": lambda: spin_isospin.touching(4, 2)["total"],
        "pull a pair, triton": lambda: spin_isospin.pull_per_pair(3, 1),
        "chart, carbon-12": lambda: nu.binding(6, 6),
        "fine structure at the hinge": lambda: float(projection.fine_structure(reading_point())),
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
