"""Properties: what the observer reads off what it names (split from the dictionary, 18 Dec).

The dictionary (physics.observer.dictionary) holds the names and nothing else: it reads no setting and imports only
the mathematics. Everything that reads a setting or computes through the machine, the modem or the applications lives
here, beside it (the owner, 18 Dec: "the split between names and properties is a good one"; the procedure: names carry
no settings). Before the split one module did both, so every module that imported the dictionary only to say a name
was counted as reading the nuclear chart's settings (run 2795: chart_layer reached 188 test modules through it).

    charges of a root      reading, charge_squared (a carrier's), hour_pair and the colour read off a loop or a raster
    the families           ring_place_set_aside (a put-in), generation_places, fermion_roots, the two readings of the
                           generations, the Higgs and lepton doublets (FIELD_SETS)
    conserved numbers      baryon_number, b_minus_l, lepton_number, charge (of a root or of a label), cp, parity_hand,
                           c_image
    the Cartan directions  direction, weinberg_angle, neutral, meeting_direction, parallel
    the labels' contents   roots (a hadron's quark roots), electrons (an atom's), machine and spin (a nucleus's),
                           ion (a solid's ion), body_roots (a body sent by name)
    the check              check: every root's name against the machine's reading of it
    the catalogue          readings: every measured real of the settings on its machine number; dials: the settings
                           that move a set of the machine's outputs (OUTPUTS)

Every import past the mathematics and the names is inside the function that needs it, so importing this module reads
no setting either: a setting is read where a property is computed.
"""
from __future__ import annotations

import functools
import sys
import types
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable

from physics import config
from physics.math import e8
from physics.math.alphabet import DALETH
from physics.math.counts import RANK
from physics.math.e8 import Root
from physics.observer import dictionary
from physics.observer.dictionary import (AtomLabel, CarrierLabel, HADRON, HadronLabel, KIND_NAMES, LEPTON_FLAVOURS,
                                         MULTIPLET, NucleusLabel, QUARK_FLAVOURS, TRIALITY, carrier, kind_of_name, name)


# ---------------------------------------------------------------- a carrier's charge, and the hour's pair

def charge_squared(c: CarrierLabel, a: Root) -> Fraction:
    """the charge squared of root a, read off its part on carrier c (modem.modulation, period d): |P_d a|^2 / weight"""
    from physics.modem import modulation
    return modulation.brightness_of(a, c.period) / c.weight


@functools.lru_cache(maxsize=None)
def _hour_pair(a: Root) -> tuple[Fraction, Fraction]:
    """(mu, xi): root a's coordinates on the carrier of three, its colour, in the basis (g, w g) of one gluon root g
    and its image under the tick. The tick turns the pair as (mu, xi) -> (-xi, mu - xi), a third of a turn."""
    from physics.math import kind as particles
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
    """The engine's total colour, the hour's pair (mu, xi) summed over its roots (hour_pair)."""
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
    mu = xi = Fraction(0)
    for i in raster.root:
        a, b = hour_pair(e8.ROOTS[int(i)])
        mu, xi = mu + a, xi + b
    return mu, xi


# ---------------------------------------------------------------- the families: the ring place set aside

def ring_place_set_aside() -> int:
    """the ring place k0 the families leave out (config: a put-in until the mathematics picks one)"""
    return int(config.get("ring_place_set_aside"))


def generation_places() -> tuple[int, ...]:
    """reading A (CRY-1548): the generations are the ring's places other than k0, in the order the tick carries them
    (w takes place p to p + 1 on the e^c roots: modem.translation.families_from_the_side.place_cycle)"""
    k0 = ring_place_set_aside()
    return tuple((k0 + i) % 5 for i in range(1, 5))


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


FIELD_SETS: dict[str, Callable[[], list[Root]]] = dict(zip(dictionary.FIELD_SET_NAMES, (higgs_roots, lepton_doublet_roots)))


# ---------------------------------------------------------------- the conserved numbers of a root, and of a label

def baryon_number(x: Any) -> Fraction:
    """B. Of a root: triality/3 on a root with a hand (a quark +1/3, an antiquark -1/3), 0 on the rest (the X too: it
    changes B). Of a hadron: the sum over its quark roots; of a nucleus: Z protons and A - Z neutrons; of an atom: its
    nucleus's."""
    if isinstance(x, HadronLabel):
        return sum((baryon_number(r) for r in roots(x)), Fraction(0))
    if isinstance(x, NucleusLabel):
        p, n = HADRON["proton"], HADRON["neutron"]
        return x.Z * baryon_number(p) + (x.A - x.Z) * baryon_number(n)
    if isinstance(x, AtomLabel):
        return baryon_number(x.nucleus)
    from physics.math import kind as particles
    p = particles.particle(Root(x))
    return Fraction(p.triality, 3) if p.hand else Fraction(0)


def b_minus_l(r: Root) -> Fraction:
    """B - L, the Cartan charge (4Y - X)/5 on the four families leaving out k0 (particles.b_minus_l)"""
    from physics.math import kind as particles
    return particles.b_minus_l(particles.particle(Root(r)), ring_place_set_aside())


def lepton_number(x: Any) -> Fraction:
    """L. Of a root: B - (B - L). Of a hadron: the sum over its quark roots; of an atom: Z times an electron's."""
    if isinstance(x, HadronLabel):
        return sum((lepton_number(r) for r in roots(x)), Fraction(0))
    if isinstance(x, AtomLabel):
        return x.nucleus.Z * lepton_number(electron())
    return baryon_number(x) - b_minus_l(x)


def charge(x: Any) -> Fraction:
    """Q. Of a root: its reading's charge. Of a hadron: the sum over its quark roots; of a nucleus: Z protons and A - Z
    neutrons; of an atom: its nucleus and Z electrons."""
    if isinstance(x, HadronLabel):
        return sum((reading(r).charge for r in roots(x)), Fraction(0))
    if isinstance(x, NucleusLabel):
        p, n = HADRON["proton"], HADRON["neutron"]
        return x.Z * charge(p) + (x.A - x.Z) * charge(n)
    if isinstance(x, AtomLabel):
        return charge(x.nucleus) + x.nucleus.Z * reading(electron()).charge
    return reading(x).charge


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


# ---------------------------------------------------------------- the Cartan directions, the neutral bosons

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
    (the neutral current T3 - sin^2 theta_W Q), the two neutral gluons (T3 and Y of colour), and the ring's four.
    The keys are the dictionary's NEUTRAL_NAMES."""
    s2 = weinberg_angle()
    w3 = direction(lambda a: reading(a).weak_isospin)
    b = direction(lambda a: reading(a).hypercharge)
    photon = tuple(x + y for x, y in zip(w3, b))
    z = tuple(x - s2 * q for x, q in zip(w3, photon))
    return types.MappingProxyType(dict(zip(dictionary.NEUTRAL_NAMES,
                                           (w3, b, photon, z, direction(_colour_t3), direction(_colour_y)))))


def meeting_direction(a: Root) -> tuple[Fraction, ...]:
    """the Cartan element a root meets its opposite in, [E_a, E_-a] = H_a: the direction a itself (simply laced)"""
    return tuple(Fraction(x) for x in a)


def parallel(u: Any, v: Any) -> bool:
    return _form(u, v) ** 2 == _form(u, u) * _form(v, v)


# ---------------------------------------------------------------- the labels' contents: hadrons, nuclei, atoms, ions

def roots(h: HadronLabel) -> list[Root]:
    """a hadron's roots: one root a quark entry (the left part; an antiquark its negation), one colour each"""
    return list(_hadron_roots(h.quarks, h.kind))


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


def electron() -> Root:
    """the left electron of the first generation (one root)"""
    return fermion_roots("e", 1)[0]


def electrons(a: AtomLabel) -> list[Root]:
    """an atom's Z electrons: the left electron of the first generation (one root each)"""
    return [electron()] * a.nucleus.Z


def machine(n: NucleusLabel) -> dict:
    """the machine's output a nucleus label names: A nucleons, Z protons, on touching pixels (spin_isospin.touching)"""
    from physics.observer.nuclei import spin_isospin
    return spin_isospin.touching(n.A, n.Z)


def spin(n: NucleusLabel) -> float:
    return machine(n)["spin"]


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


def body_roots(label: str, slot: int = 0, choice: int = 0) -> list[Root]:
    """The roots of a body the observer sends by name (moved here from modem.Modem.send, run 2736: the modem names
    nothing). `slot` picks one of the nucleus picture's ten slots (observer.nuclei.seesaws), `choice` one of the quark triples
    of a nucleon (seesaws.quark_triples: three quark roots, layer 2). A lepton is the slot's one root: the L root of
    the slot's pair, a lepton doublet only on the four slots that hold the ring place set aside (lepton_doublet_roots),
    a Higgs doublet's on the other six. Only whole bodies: no naked quark is sent."""
    from physics.observer.nuclei import seesaws as S
    assert label in dictionary.BODIES, f"the dictionary has no body {label!r}; it sends {dictionary.BODIES}"
    assert isinstance(slot, int) and isinstance(choice, int)
    k = S.all_slots()[slot]
    base = label.removeprefix("anti")
    if base in ("proton", "neutron"):
        out = list(S.quark_triples(k, base[0])[choice])
    else:
        out = [{"electron": S.electron, "positron": lambda s: -Root(S.electron(s)), "neutrino": S.neutrino}[base](k)]
    if label.startswith("anti"):
        out = [-Root(r) for r in out]
    return out


# ---------------------------------------------------------------- what the machine reads off a root, and the check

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
                   charge_squared(carrier("colour"), r), particles.particle(r).hand)


def check(name_of: Callable[[Root], str] | None = None,
          read: Callable[[Root], Any] | None = None) -> list[tuple[str, str, Root]]:
    """(chapter, what disagrees, root) for every root whose name's textbook row disagrees with the machine's reading of
    it. name_of(root) -> name; the default is the package's one label set (dictionary.name). read(root) -> a Reading;
    the default is the standard order's (`reading`); math.e8.orders.reading reads it in any order of the nine
    reflections (run 2775). An empty list: every name fits."""
    from physics.math import kind as particles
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


# ---------------------------------------------------------------- the observer's readings: the measured reals

@dataclass(frozen=True)
class ReadingLabel:
    name: str          # the setting
    machine: Any       # the machine number it is read as
    measured: Any      # the value people measured
    record: str        # where the modem's gap is worked out


def readings() -> list[ReadingLabel]:
    """every measured real of the settings, as a label on its machine number"""
    out = []
    for n in config.measured_reals():
        nc = config.number_class(n)
        out.append(ReadingLabel(n, nc.machine, config.get(n), nc.record))
    return out


# ---------------------------------------------------------------- dials: settings that move the machine's outputs

OUTPUTS = ("walk scale", "helium-4 pull", "pull a pair, triton", "chart, carbon-12", "fine structure at the hinge",
           "strong coupling")


def _outputs() -> dict[str, Callable[[], float]]:
    from physics.observer.nuclei import few_body, spin_isospin
    from physics.observer.nuclei import chart as nu
    from physics.modem import projection
    from physics.modem.projection.reading_point import reading_point
    out = {
        "walk scale": lambda: few_body.walk_scale(few_body.nucleon_rest_energy())[0],
        "helium-4 pull": lambda: spin_isospin.touching(4, 2)["total"],
        "pull a pair, triton": lambda: spin_isospin.pull_per_pair(3, 1),
        "chart, carbon-12": lambda: nu.binding(6, 6),
        "fine structure at the hinge": lambda: float(projection.fine_structure(reading_point())),
        "strong coupling": lambda: float(projection.strong_coupling()),
    }
    assert tuple(out) == OUTPUTS, (tuple(out), OUTPUTS)
    return out


def _clear_caches() -> None:
    for n, mod in list(sys.modules.items()):
        if n.startswith("physics") and mod is not None:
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
