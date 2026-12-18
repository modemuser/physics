"""The dictionary audit (run 2735, CRY-NEW-531): what is missing from the dictionary, and what is wrong in it.

Three sides (16 Dec): the machine (E8, the tick) names nothing; the modem translates; the observer names what it sees.
Between them the dictionary, physics.observer.dictionary (to be renamed 'the dictionary'), maps the observer's names onto roots,
sets of roots, relations of roots and readings. Each test here states a target from established physics with its
source; a target the dictionary does not reach is an expected failure naming the entry. The fixes are the next run:
nothing here changes the dictionary.

1. Completeness: every particle of the PDG's table (physics.data.pdg_mc: the fundamentals, their antiparticles, the
   hadrons the package names), every quantum number a textbook assigns, every conserved quantity and the observer's
   basic readings has an entry in the dictionary (`_entries`: every name the dictionary holds).
2. Correctness: each entry's values read off the machine equal the textbook's on every state (PDG's charges and
   hadron numbers; Slansky 1981, Phys. Rep. 79, 1, Tables 30 and 52, for SU(5) and E8 > SU(5) x SU(5)).
3. One name, one place: no module outside the dictionary gives a root or a relation a particle's name, and no root carries
   two names.
4. Uniqueness: where two invariants of the machine could carry one name, both are tested.
"""
from __future__ import annotations

import ast
import dataclasses
import functools
import os
import sys
import types
from collections import Counter
from fractions import Fraction

from physics.math import e8, kind as P
from physics.observer import dictionary
from physics import config, sides
from physics.data import pdg_mc
from physics.math.e8 import inner
from physics.observer.nuclei import seesaws as S
from physics.tests.targets import expected_failure, run_module

F = Fraction
FIVE = range(5)                                   # the ring's five places, each a choice of the place set aside


# ---------------------------------------------------------------- what the dictionary holds

def _named(v: object) -> list[str]:
    if dataclasses.is_dataclass(v) and not isinstance(v, type):
        return [getattr(v, f) for f in ("name", "charge", "thing") if isinstance(getattr(v, f, None), str)]
    return []


@functools.lru_cache(maxsize=1)
def _entries() -> frozenset[str]:
    """Every name the dictionary holds, lower case: its labels' names, its dicts' and tuples' string keys and values,
    the fields of the numbers' Reading, and the ledger's measured readings (config.readings, held by the dictionary
    until 18 Dec: a view of the ledger, kept among the entries so the audit's counts stay as they were)."""
    out: set[str] = set()
    for k, v in vars(dictionary).items():
        if k.startswith("_") or isinstance(v, (types.ModuleType, type)):
            continue
        out.update(_named(v))
        if isinstance(v, (tuple, list)):
            for x in v:
                out.update([x] if isinstance(x, str) else _named(x))
        if isinstance(v, dict):
            for x in list(v) + list(v.values()):
                out.update([x] if isinstance(x, str) else _named(x))
    out.update(f.name for f in dataclasses.fields(dictionary.Reading))
    out.update(r.name for r in config.readings())
    out.update(dictionary.NEUTRAL_NAMES)
    return frozenset(s.lower().replace("_", " ") for s in out)


def _has(*spellings: str) -> bool:
    return any(s.lower() in _entries() for s in spellings)


def _pdg(mcid: int) -> pdg_mc.State:
    """a state of the PDG's table by its Monte Carlo number (the source of every particle tested here)"""
    return next(s for s in pdg_mc.states() if s.mcid == mcid)


def _roots(name: str, t3: Fraction | None = None) -> list:
    return [p.root for p in P.all_particles() if dictionary.name(p) == name and (t3 is None or p.T3 == t3)]


# ================================================================ 1. completeness: the PDG's particles

def test_entry_gluon() -> None:
    """PDG 21, g: the dictionary names the gluons"""
    assert _pdg(21).name == "g" and _has("g", "gluon")


def test_entry_the_eight_gluons() -> None:
    """Slansky Table 30: the gluons are SU(3)'s adjoint, eight states; the dictionary names all eight"""
    assert sum(1 for p in P.all_particles() if dictionary.name(p) == "gluon") + sum(1 for n in _entries() if "neutral gluon" in n) == 8


def test_entry_photon() -> None:
    """PDG 22, gamma: the photon has an entry"""
    assert _pdg(22).name == "gamma" and _has("gamma", "photon", "light")


def test_entry_w() -> None:
    """PDG 24, W"""
    assert _pdg(24).name == "W" and _has("W")


def test_entry_z() -> None:
    """PDG 23, Z"""
    assert _pdg(23).name == "Z" and _has("Z", "Z boson")


def test_entry_higgs() -> None:
    """PDG 25, H"""
    assert _pdg(25).name == "H" and _has("H", "Higgs")


def test_entry_electron() -> None:
    """PDG 11, e"""
    assert _pdg(11).name == "e" and _has("e", "electron")


def test_entry_electron_neutrino() -> None:
    """PDG 12, nu(e)"""
    assert _pdg(12).name == "nu(e)" and _has("nu(e)", "neutrino")


def test_entry_muon() -> None:
    """PDG 13, mu"""
    assert _pdg(13).name == "mu" and _has("mu", "muon")


def test_entry_muon_neutrino() -> None:
    """PDG 14, nu(mu)"""
    assert _pdg(14).name == "nu(mu)" and _has("nu(mu)", "muon neutrino")


def test_entry_tau() -> None:
    """PDG 15, tau"""
    assert _pdg(15).name == "tau" and _has("tau", "tau lepton")


def test_entry_tau_neutrino() -> None:
    """PDG 16, nu(tau)"""
    assert _pdg(16).name == "nu(tau)" and _has("nu(tau)", "tau neutrino")


def test_entry_up_and_down_quarks() -> None:
    """PDG 2 and 1, u and d: the dictionary's u and d (and Q, their doublet)"""
    assert (_pdg(2).name, _pdg(1).name) == ("u", "d") and _has("u") and _has("d") and _has("Q")


def test_entry_strange_quark() -> None:
    """PDG 3, s"""
    assert _pdg(3).name == "s" and _has("s", "strange")


def test_entry_charm_quark() -> None:
    """PDG 4, c"""
    assert _pdg(4).name == "c" and _has("c", "charm")


def test_entry_bottom_quark() -> None:
    """PDG 5, b"""
    assert _pdg(5).name == "b" and _has("b", "bottom")


def test_entry_top_quark() -> None:
    """PDG 6, t"""
    assert _pdg(6).name == "t" and _has("t", "top")


def test_entry_the_first_familys_antiparticles() -> None:
    """the antiparticles of e, nu(e), u, d (PDG -11, -12, -2, -1): the conjugate fields e^c, Lbar, u^c, Qbar, d^c"""
    assert all(_has(n) for n in ("e^c", "Lbar", "u^c", "d^c", "Qbar"))


def test_entry_antiproton() -> None:
    """PDG -2212, the antiproton (pdg_mc.states lists particles; antiparticles take -mcid, opposite charge and B)"""
    assert _pdg(2212).name == "p" and _has("antiproton", "pbar", "p bar")
    anti = dictionary.HADRON["antiproton"]
    assert anti.mcid == -2212
    assert dictionary.charge(anti) == -_pdg(2212).charge
    assert dictionary.baryon_number(anti) == pdg_mc.baryon_number(-2212) == -1


def test_entry_proton_neutron_deuteron() -> None:
    """PDG 2212 and 2112, p and n, and the deuteron"""
    assert (_pdg(2212).name, _pdg(2112).name) == ("p", "n") and _has("proton") and _has("neutron") and _has("deuteron")


def _hadrons_without_entry() -> list[str]:
    from physics.observer.particles import composites
    english = {"p": "proton", "n": "neutron"}
    return [h for h in composites.HADRONS if not _has(h, english.get(h, h))]


def test_entry_every_hadron_the_package_names() -> None:
    """every hadron the package builds (observer.particles.composites.HADRONS, each with its PDG id) has an entry"""
    assert not _hadrons_without_entry()


# ================================================================ 1. completeness: quantum numbers

def test_entry_electric_charge_weak_isospin_hypercharge_colour_hand() -> None:
    """Q, T3, Y, colour and the hand (chirality): entries of the dictionary (dictionary.Reading, the carriers)"""
    assert all(_has(n) for n in ("charge", "weak isospin", "hypercharge", "colour", "hand"))


def test_entry_baryon_number() -> None:
    assert _has("baryon number", "B")


def test_entry_lepton_number() -> None:
    assert _has("lepton number", "L number")


def test_entry_b_minus_l() -> None:
    assert _has("B - L", "b minus l", "B-L")


def test_entry_spin() -> None:
    assert _has("spin")


def test_entry_parity() -> None:
    assert _has("parity", "P")


def test_entry_charge_conjugation() -> None:
    assert _has("charge conjugation", "C", "conjugate")


def test_entry_generation() -> None:
    assert _has("generation", "family", "flavour")


# ================================================================ 1. completeness: conserved quantities and readings

def test_entry_energy() -> None:
    assert _has("energy")


def test_entry_momentum() -> None:
    assert _has("momentum")


def test_entry_angular_momentum() -> None:
    assert _has("angular momentum")


def test_charge_weak_isospin_and_hypercharge_are_kept() -> None:
    """the conserved charges are entries, and each is kept: Q, T3, Y read off a + b are the sums, for every pair of
    roots whose sum is a root (the textbook's conservation at every vertex)"""
    roots = {tuple(r) for r in e8.ROOTS}
    for a in e8.ROOTS:
        for b in e8.ROOTS:
            c = tuple(x + y for x, y in zip(a, b))
            if c in roots:
                x, y, z = dictionary.reading(a), dictionary.reading(b), dictionary.reading(c)
                assert (z.charge, z.weak_isospin, z.hypercharge) == (x.charge + y.charge, x.weak_isospin + y.weak_isospin,
                                                                     x.hypercharge + y.hypercharge)


def test_entry_mass() -> None:
    assert _has("mass", "rest energy")


def test_entry_frequency() -> None:
    assert _has("frequency")


def test_entry_polarisation() -> None:
    assert _has("polarisation", "polarization")


def test_entry_phase() -> None:
    assert _has("phase")


def test_entry_time() -> None:
    """a time: the durations tick, hour, day, year (dictionary.UNITS)"""
    assert _has("time", "tick", "duration")


def test_entry_distance() -> None:
    assert _has("distance", "length")


# ================================================================ 2. correctness: charges against the PDG

def test_the_fundamentals_charges_are_pdgs() -> None:
    """PDG's charges (pdg_mc) on every root of each field: u = u and Q's T3 = +1/2, d = d and Q's -1/2, e = e and L's
    -1/2, nu(e) = L's +1/2, W+ = W's T3 = +1, g = gluon; the conjugate roots carry minus the charge"""
    states = {2: _roots("u") + _roots("Q", F(1, 2)), 1: _roots("d") + _roots("Q", F(-1, 2)),
              11: _roots("e") + _roots("L", F(-1, 2)), 12: _roots("L", F(1, 2)), 24: _roots("W", F(1)), 21: _roots("gluon")}
    for mc, rs in states.items():
        assert rs and {dictionary.reading(r).charge for r in rs} == {_pdg(mc).charge}, mc
        assert {dictionary.reading(tuple(-x for x in r)).charge for r in rs} == {-_pdg(mc).charge}, mc


def test_the_nucleon_labels_carry_pdgs_charges() -> None:
    """the dictionary's proton and neutron (layer 2) and its electron and neutrino (layer 1, every root) read PDG's
    charges (2212, 2112, 11, 12)"""
    assert dictionary.charge(dictionary.HADRON["proton"]) == _pdg(2212).charge and dictionary.charge(dictionary.HADRON["neutron"]) == _pdg(2112).charge
    for f, mc in (("e", 11), ("nu(e)", 12)):
        assert {dictionary.reading(r).charge for r in dictionary.fermion_roots(f)} == {_pdg(mc).charge}, f


# ---------------------------------------------------------------- Slansky: the roots of each name and their Y

# Slansky 1981, Table 30: SU(5) > SU(3) x SU(2) x U(1), Y with Q = T3 + Y: (colour dim, weak dim, Y) of each piece
SU5_10 = {"Q": (3, 2, F(1, 6)), "u^c": (3, 1, F(-2, 3)), "e^c": (1, 1, F(1))}
SU5_5B = {"d^c": (3, 1, F(1, 3)), "L": (1, 2, F(-1, 2))}
SU5_24 = {"gluon": (8, 1, F(0)), "W": (1, 3, F(0)), "X": (3, 2, F(-5, 6))}     # and the X's conjugate, (3b, 2, 5/6)
# Slansky Table 52 (E8 > SU(5) x SU(5)): 248 = (24, 1) + (1, 24) + (10, 5) + (5b, 10) + (10b, 5b) + (5, 10b)
RING = {"10": 5, "5b": 10}


def test_slanskys_branching_counts_the_roots_of_each_name() -> None:
    """the number of roots of each name, and their hypercharges, are Slansky's: a piece (c, w, Y) of the 10 times the
    ring's 5, of the 5b times the ring's 10, conjugates alike; the adjoint 24 less its four Cartan directions
    (gluon 8 - 2, W 3 - 1, X 6 + 6), the ring's 24 less four"""
    want: dict[str, tuple[int, set]] = {}
    for rep, pieces in (("10", SU5_10), ("5b", SU5_5B)):
        for n, (c, w, y) in pieces.items():
            want[n] = (c * w * RING[rep], {y})
            want[dictionary.CONJUGATE[n]] = (c * w * RING[rep], {-y})
    (c, w, y) = SU5_24["X"]
    want.update(gluon=(SU5_24["gluon"][0] - 2, {F(0)}), W=(SU5_24["W"][1] - 1, {F(0)}), X=(2 * c * w, {y, -y}),
                ring=(24 - 4, {F(0)}))
    got: dict[str, tuple[int, set]] = {}
    for p in P.all_particles():
        n, ys = got.get(dictionary.name(p), (0, set()))
        got[dictionary.name(p)] = (n + 1, ys | {dictionary.reading(p.root).hypercharge})
    assert got == want


def test_the_machine_tells_three_from_three_bar() -> None:
    """Slansky: Q, u, d are colour triplets, u^c, d^c, Qbar anti-triplets; the machine's triality (the colour weight's
    sum mod 3) takes one value on the first three names and the other on the second three"""
    tri = {n: {sum(P.particle(r).force[:3]) % 3 for r in _roots(n)} for n in ("Q", "u", "d", "u^c", "d^c", "Qbar")}
    assert tri["Q"] == tri["u"] == tri["d"] and tri["u^c"] == tri["d^c"] == tri["Qbar"]
    assert len(tri["Q"]) == 1 and tri["Q"] != tri["u^c"] and tri["Q"] | tri["u^c"] == {1, 2}


def test_the_dictionary_tells_three_from_three_bar() -> None:
    """Slansky: u is a 3, u^c a 3bar; the dictionary's rows say so"""
    assert dictionary.MULTIPLET["u"].colour != dictionary.MULTIPLET["u^c"].colour
    assert dictionary.MULTIPLET["Q"].colour != dictionary.MULTIPLET["Qbar"].colour


# ---------------------------------------------------------------- the nucleus's labels against the textbook

def _baryon(r) -> Fraction:
    from physics.math.kind import invariants
    return invariants.baryon([P.particle(tuple(int(x) for x in r))])


def _lepton(r, k0: int) -> Fraction:
    from physics.math.kind import invariants
    return invariants.lepton([P.particle(tuple(int(x) for x in r))], k0)


def test_the_proton_has_the_proton_baryon_number() -> None:
    """PDG 2212: the proton is a baryon, B = 1 (pdg_mc.baryon_number); the dictionary's proton (three quark entries)
    has it"""
    assert dictionary.baryon_number(dictionary.HADRON["proton"]) == pdg_mc.baryon_number(2212)


def test_the_neutron_has_the_neutron_baryon_number() -> None:
    """PDG 2112: B = 1 on the dictionary's neutron"""
    assert dictionary.baryon_number(dictionary.HADRON["neutron"]) == pdg_mc.baryon_number(2112)


def test_the_deuteron_has_baryon_number_two() -> None:
    """the deuteron is two nucleons, B = 2 pdg_mc.baryon_number(2212): the dictionary's deuteron (layer 3)"""
    d = dictionary.nucleus("deuteron")
    assert (d.A, d.Z) == (2, 1) and dictionary.baryon_number(d) == 2 * pdg_mc.baryon_number(2212)


def _charged_leptons() -> list:
    return [r for f in ("e", "mu", "tau") for r in dictionary.fermion_roots(f)]


def test_every_electron_root_has_lepton_number_one() -> None:
    """the textbook's charged leptons have L = 1: every root the dictionary names e, mu or tau, and every charged root of
    its lepton doublets"""
    rs = _charged_leptons() + [r for r in dictionary.lepton_doublet_roots() if dictionary.reading(r).charge == -1]
    assert rs and {_lepton(r, dictionary.ring_place_set_aside()) for r in rs} == {1}


def test_every_neutrino_root_has_lepton_number_one() -> None:
    """the textbook's neutrinos have L = 1 on every root named nu(e), nu(mu), nu(tau) and the neutral doublet roots"""
    rs = [r for f in ("nu(e)", "nu(mu)", "nu(tau)") for r in dictionary.fermion_roots(f)]
    rs += [r for r in dictionary.lepton_doublet_roots() if dictionary.reading(r).charge == 0]
    assert rs and {_lepton(r, dictionary.ring_place_set_aside()) for r in rs} == {1}


def test_the_conjugate_of_the_electron_is_the_positron() -> None:
    """PDG: the antiparticle of the electron (11) is the positron (-11): Q = +1, B = 0, L = -1; it is a lepton, never
    a root of the dictionary's proton"""
    proton = {tuple(r) for r in dictionary.roots(dictionary.HADRON["proton"])}
    for r in dictionary.fermion_roots("e"):
        c = dictionary.cp(r)
        assert (dictionary.reading(c).charge, dictionary.baryon_number(c), dictionary.lepton_number(c)) == (-_pdg(11).charge, 0, -1)
        assert tuple(c) not in proton


# ---------------------------------------------------------------- spin against the textbook

def _spin_family(p: P.Particle) -> bool:
    """a fermion of the textbook: a root of the families (a hand); the gauge roots (gluon, W, X) and the ring have none"""
    return p.hand != 0


@expected_failure("x_spin.j_pair reads every root of E8 as (1/2, 1/2), a four-vector: the 200 family roots are not "
                  "Weyl spinors")
def test_spin_by_the_two_turns_is_the_textbooks() -> None:
    """the textbook's Lorentz representations: a left-handed fermion (1/2, 0), a right-handed (0, 1/2), a gauge boson
    (1/2, 1/2); read by both turns of the link quaternion (modem.translation.x_spin.j_pair) on all 240 roots"""
    from physics.modem.translation import x_spin
    for p in P.all_particles():
        if dictionary.name(p) == "ring":
            continue
        want = (F(1, 2), F(0)) if p.hand == 1 else (F(0), F(1, 2)) if p.hand == -1 else (F(1, 2), F(1, 2))
        assert x_spin.j_pair(p.root) == want, dictionary.name(p)


@expected_failure("the year's link amplitude (spin 1/2 by the left turn) is non-zero on the 12 X roots too: by it the "
                  "X, a gauge boson of spin 1, has spin 1/2")
def test_spin_one_half_by_the_year_amplitude_is_the_fermions() -> None:
    """modem.translation.walk_spin: a non-zero year amplitude is a chronon of spin 1/2; the textbook's spin 1/2 roots are exactly
    the 200 family roots"""
    from physics.modem.translation import walk_spin
    for p in P.all_particles():
        assert any(walk_spin.year_amplitude(p.root)) == _spin_family(p), dictionary.name(p)


# ================================================================ 3. one name, one place

NAMES = frozenset({"photon", "gamma", "light", "gluon", "gluons", "Higgs", "electron", "positron", "muon", "neutrino",
                   "antineutrino", "proton", "antiproton", "neutron", "deuteron", "triton", "pion", "kaon", "quark",
                   "lepton", "u^c", "d^c", "e^c", "Qbar", "Lbar", "ring"})
LETTERS = frozenset({"W", "Z", "X", "H", "Q", "L", "e", "u", "d"})   # counted only where a root's name is read by them
DICTIONARY = "physics.observer.dictionary"


def _reads_a_name(parent: ast.AST | None) -> bool:
    """a one-letter constant names a particle where it is compared with a .name or passed to particles.of"""
    if isinstance(parent, ast.Compare):
        return any(isinstance(x, ast.Attribute) and x.attr == "name" for x in [parent.left] + parent.comparators)
    if isinstance(parent, ast.Call):
        f = parent.func
        return (isinstance(f, ast.Attribute) and f.attr == "of") or (isinstance(f, ast.Name) and f.id == "of")
    return False


@functools.lru_cache(maxsize=1)
def _names_outside() -> tuple[tuple[str, int, str], ...]:
    """(module, line, name) for every string constant in a package module outside the dictionary that is a particle's
    name: a word of NAMES anywhere, a letter of LETTERS where it reads a root's name (the data modules excepted: their
    names are the measurement's own; the dictionary is one package since 18 Dec, its names and its numbers, which look
    things up by the names, both excepted)"""
    out = []
    for m, path in sorted(sides.modules().items()):
        if m == DICTIONARY or m.startswith(DICTIONARY + ".") or m.startswith("physics.data"):
            continue
        tree = ast.parse(open(path).read())
        parent = {c: n for n in ast.walk(tree) for c in ast.iter_child_nodes(n)}
        for n in ast.walk(tree):
            if isinstance(n, ast.Constant) and isinstance(n.value, str):
                v = n.value.strip()
                if v in NAMES or (v in LETTERS and _reads_a_name(parent.get(n))):
                    out.append((m, n.lineno, v))
    return tuple(out)


def _outside_summary(rows) -> str:
    by = Counter(m for m, _, _ in rows)
    return f"{len(rows)} names in {len(by)} modules: " + ", ".join(f"{m} {c}" for m, c in by.most_common())


@expected_failure(lambda: "particle names outside the dictionary, " + _outside_summary(_names_outside()))
def test_no_module_outside_the_dictionary_names_a_particle() -> None:
    """rule 22b: names live in one place, the dictionary; no other module of the package holds a particle's name"""
    assert not _names_outside()


def _machine_side_names() -> tuple:
    return tuple(r for r in _names_outside() if sides.side(r[0]) in ("math", "machine", "modem"))


@expected_failure(lambda: "the machine and the modem hold particle names, " + _outside_summary(_machine_side_names())
                  + ": the word 'light' for the one rule's null pair (modem.screen.photon.kind_of, the raster's annihilation "
                  "mode, the chronons' event, the screen's null form); the fields' names are gone (run 2736)")
def test_the_machine_names_nothing() -> None:
    """Three sides (16 Dec): the machine (math, machine) and the modem name nothing; a particle's name is never a
    string of theirs"""
    assert not _machine_side_names()


OBSERVERS_WORDS = ("photon", "light", "universe", "particle", "atom", "nucleus", "electron", "quark", "gluon",
                   "higgs", "body", "bodies", "space", "spacetime")


def _machine_modules_named_by_the_observer() -> tuple[str, ...]:
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    found = []
    for folder in ("machine", "math/e8"):
        for f in sorted(os.listdir(os.path.join(root, folder))):
            stem = f[:-3] if f.endswith(".py") else ""
            if stem and any(w in stem.split("_") for w in OBSERVERS_WORDS):
                found.append(f"{folder}/{f}")
    return tuple(found)


def test_no_machine_module_bears_an_observers_name() -> None:
    """Three sides (16 Dec): the machine names nothing, and that holds for its modules' names too: machine/chronon.py
    is a root carried by w, named by what it is in E8: the chronon (what the modem keeps of the chronons, their bits and
    undo stacks, is modem/screen/chronons.py since run 2771); 'photon' is the observer's word for a null pair. A machine module is named by what it is in E8."""
    assert not _machine_modules_named_by_the_observer()


def test_the_machine_names_no_field() -> None:
    """Three sides (run 2736): no field of the textbook (Slansky's names, the gauge bosons, the leptons, quarks and
    nucleons) is a string of a module on the machine's or the modem's side; the machine's Particle carries its kind
    (s, nc, nw) and the dictionary the names (dictionary.KIND_NAMES)"""
    assert not [r for r in _machine_side_names() if r[2] != "light"]
    assert set(dictionary.KIND_NAMES) == set(P.KINDS) and len(set(dictionary.KIND_NAMES.values())) == len(P.KINDS)
    assert all(P.particle(r).kind in dictionary.KIND_NAMES for r in e8.ROOTS)


# which textbook fields hold each fermion the dictionary names (Slansky Table 30): its left part and its right part
FIELDS = {"u": {"Q", "u"}, "c": {"Q", "u"}, "t": {"Q", "u"}, "d": {"Q", "d"}, "s": {"Q", "d"}, "b": {"Q", "d"},
          "e": {"L", "e"}, "mu": {"L", "e"}, "tau": {"L", "e"}, "nu(e)": {"L"}, "nu(mu)": {"L"}, "nu(tau)": {"L"},
          "Higgs": {"Lbar"}, "lepton doublet": {"L"}}


def _two_names() -> list[tuple[str, str]]:
    out = [(f, dictionary.root_name(r)) for f in dictionary.PDG_FERMION for r in dictionary.fermion_roots(f)]
    out += [(n, dictionary.root_name(r)) for n, f in dictionary.FIELD_SETS.items() for r in f()]
    return sorted({(a, b) for a, b in out if b not in FIELDS[a]})


def test_no_root_carries_two_names() -> None:
    """a root the dictionary names a quark, a lepton, the Higgs or a lepton doublet carries, by its kind, a field the
    textbook puts that particle in (a nucleon is three roots: no root is named proton)"""
    assert not _two_names()
    assert not [h for h in dictionary.HADRONS if h.name in dictionary.KIND_NAMES.values()]


@expected_failure("the proton has two entries: the dictionary's (u u d at the first generation's ring place) and "
                  "observer.particles.composites.HADRONS['p'] (u u d at ring place 0, the place the families set aside)")
def test_the_proton_has_one_entry() -> None:
    """one name, one place: the package defines the proton once"""
    from physics.observer.particles import composites
    assert not ("p" in composites.HADRONS and _has("proton"))


def test_one_module_is_the_dictionary() -> None:
    """after the rename one module of the package is the dictionary, and the observer's readings are in it"""
    assert [m for m in sides.modules() if m.split(".")[-1] == "dictionary"] == ["physics.observer.dictionary"]


# ================================================================ 5. the layers (run 2736): each built from the one below

# ---------------------------------------------------------------- layer 1: the Cartan directions, the neutral bosons

def test_the_weinberg_angle_is_su5s() -> None:
    """Georgi and Glashow 1974: in SU(5) at unification sin^2 theta_W = Tr T3^2 / Tr Q^2 = 3/8; the machine's 240 roots
    give it: Tr T3^2 = 30, Tr Q^2 = 80"""
    assert dictionary.weinberg_angle() == F(3, 8)


def test_w3_is_the_meeting_of_the_w_pair() -> None:
    """[E_a, E_-a] = H_a: the W pair (+-u2) meets in H_(u2), which is the weak isospin's Cartan direction W3"""
    from physics.modem.screen import raster as raster
    u2 = tuple(int(x) for x in raster.U2)
    assert P.particle(u2).kind == P.KIND_GAUGE_WEAK
    assert dictionary.parallel(dictionary.meeting_direction(u2), dictionary.neutral()["W3"])


def _norm2(v) -> F:
    return dictionary._form(v, v)


def test_the_photon_is_sin_w3_plus_cos_b() -> None:
    """the textbook photon A = sin(theta_W) W3 + cos(theta_W) B and Z = cos(theta_W) W3 - sin(theta_W) B, W3 and B
    the weak isospin's and the hypercharge's directions (B the steady carrier's): A and Z are orthogonal, A's share of
    W3 is sin^2 theta_W = 3/8, and A couples by PDG's charge to every root of u, d, e, nu(e), W+"""
    n, s2 = dictionary.neutral(), dictionary.weinberg_angle()
    A, Z, W3, B = n["photon"], n["Z"], n["W3"], n["B"]
    assert dictionary._form(W3, B) == 0 and dictionary._form(A, Z) == 0
    assert dictionary._form(A, W3) ** 2 / (_norm2(A) * _norm2(W3)) == s2
    assert dictionary._form(A, B) ** 2 / (_norm2(A) * _norm2(B)) == 1 - s2
    for f, mc in (("u", 2), ("d", 1), ("e", 11), ("nu(e)", 12)):
        assert {dictionary._form(A, r) for r in dictionary.fermion_roots(f)} == {_pdg(mc).charge}, f
    assert {dictionary._form(A, r) for r in _roots("W", F(1))} == {_pdg(24).charge}
    assert _pdg(22).name == "gamma" and _pdg(23).name == "Z" and dictionary.NEUTRAL_PDG == {"photon": 22, "Z": 23}


def test_the_z_couples_to_t3_minus_sin2_q() -> None:
    """the textbook's neutral current: the Z couples to T3 - sin^2 theta_W Q on every root"""
    Z, s2 = dictionary.neutral()["Z"], dictionary.weinberg_angle()
    for r in e8.ROOTS:
        x = dictionary.reading(r)
        assert dictionary._form(Z, r) == x.weak_isospin - s2 * x.charge


@expected_failure("the machine's light (run 2728: the W pair +-u2, the null movers, met) is H_(u2) = W3 alone, not "
                  "the photon A = sin(theta_W) W3 + cos(theta_W) B")
def test_the_machines_light_is_the_photon() -> None:
    """the photon is one Cartan direction, A = sin(theta_W) W3 + cos(theta_W) B: the light the machine makes (the
    null movers' pair met, [E_a, E_-a] = H_a) lies along it"""
    from physics.math import e8 as E8
    from physics.modem.screen import photon
    a = E8.ROOTS[photon.null_movers()[0]]
    assert dictionary.parallel(dictionary.meeting_direction(a), dictionary.neutral()["photon"])


def test_the_two_neutral_gluons_complete_the_octet() -> None:
    """Slansky: the gluons are SU(3)'s eight; six are roots, two the Cartan directions of colour (T3 and T8 of
    SU(3)): orthogonal to each other and to W3 and B, and with the six roots the octet's eight"""
    n = dictionary.neutral()
    g3, g8 = n["neutral gluon 3"], n["neutral gluon 8"]
    for x in (g3, g8):
        assert dictionary._form(x, n["W3"]) == dictionary._form(x, n["B"]) == 0
    assert dictionary._form(g3, g8) == 0 and _norm2(g3) and _norm2(g8)
    assert len(_roots("gluon")) + 2 == SU5_24["gluon"][0]


# ---------------------------------------------------------------- layer 1: the Higgs, the lepton doublets

def test_the_higgs_doublet_has_the_textbooks_quantum_numbers() -> None:
    """the textbook Higgs doublet is (1, 2)_(1/2): colourless, T = 1/2, Y = +1/2, charges +1 and 0; every root the
    dictionary names Higgs has them, and its conjugate is the lepton-shaped (1, 2)_(-1/2)"""
    hs = dictionary.higgs_roots()
    assert hs and all(dictionary.reading(r).colour == 0 and abs(dictionary.reading(r).weak_isospin) == F(1, 2)
                      and dictionary.reading(r).hypercharge == F(1, 2) for r in hs)
    assert {dictionary.reading(r).charge for r in hs} == {F(1), F(0)}
    assert {_lepton(r, dictionary.ring_place_set_aside()) for r in hs} == {0}


@expected_failure(lambda: f"the dictionary's Higgs is {len(dictionary.higgs_roots()) // 2} doublets (the Lbar roots on "
                  "the pairs of ring places without k0), the Standard Model's one")
def test_one_higgs_doublet() -> None:
    """the Standard Model has one Higgs doublet, and the PDG lists one Higgs boson (25), no other neutral or charged
    scalar: the dictionary's Higgs is one doublet, two roots"""
    assert [s.mcid for s in pdg_mc.states() if s.name == "H"] == [25]
    assert len(dictionary.higgs_roots()) == 2


# ---------------------------------------------------------------- layer 1: B, L, B - L, C, P, CP

def test_baryon_number_is_a_third_of_triality() -> None:
    """the textbook's B: +1/3 on a quark (u, d and their left doublet Q), -1/3 on an antiquark, 0 on leptons and gauge
    bosons; the dictionary's B (a third of the machine's triality on a root with a hand) on every root"""
    want = {"Q": F(1, 3), "u": F(1, 3), "d": F(1, 3), "Qbar": F(-1, 3), "u^c": F(-1, 3), "d^c": F(-1, 3)}
    for r in e8.ROOTS:
        assert dictionary.baryon_number(r) == want.get(dictionary.name(r), F(0)), dictionary.name(r)


def test_b_minus_l_is_the_textbooks_on_the_families() -> None:
    """B - L on SO(10)'s 16 (Fritzsch and Minkowski 1975): Q 1/3, u^c -1/3, d^c -1/3, L -1, e^c +1, conjugates
    opposite; the dictionary's (4Y - X)/5 on the four families, and L = 1 on the leptons, 0 on the quarks"""
    want = {"Q": F(1, 3), "u^c": F(-1, 3), "d^c": F(-1, 3), "L": F(-1), "e^c": F(1)}
    k0 = dictionary.ring_place_set_aside()
    for p in P.all_particles():
        if P.in_family(p, k0):
            n = dictionary.name(p.root)
            assert dictionary.b_minus_l(p.root) == (want[n] if n in want else -want[dictionary.CONJUGATE[n]]), n


def test_cp_is_the_roots_negation() -> None:
    """CP takes a left-handed particle to a right-handed antiparticle with every charge negated (the textbook; Landau
    1957): the root's negation does that on all 240 roots, a 3 to a 3bar"""
    for r in e8.ROOTS:
        x, y = dictionary.reading(r), dictionary.reading(dictionary.cp(r))
        assert (y.charge, y.weak_isospin, y.hypercharge, y.hand) == (-x.charge, -x.weak_isospin, -x.hypercharge, -x.hand)
        assert P.particle(dictionary.cp(r)).triality == -P.particle(r).triality


def test_parity_is_violated_maximally() -> None:
    """Lee and Yang 1956, Wu 1957: the W couples only to left-handed particles and right-handed antiparticles, the
    doublets: every family root a W root meets (a + w a root) is a doublet (T = 1/2), never a singlet"""
    for w in _roots("W"):
        for p in P.all_particles():
            c = tuple(x + y for x, y in zip(p.root, w))
            if p.hand and c in set(e8.ROOTS):
                assert dictionary.MULTIPLET[dictionary.name(p.root)].weak_isospin == F(1, 2), dictionary.name(p.root)
                assert dictionary.parity_hand(p.root) == -p.hand


def test_c_alone_is_violated() -> None:
    """Wu 1957: C alone is no symmetry: the C image of the left-handed electron (a left-handed positron in the
    doublet, Q = +1, T3 = +1/2, Y = +1/2, hand +1) is carried by no root"""
    e_left = next(r for r in dictionary.fermion_roots("e", 1))
    image = dictionary.c_image(e_left)
    assert not [r for r in e8.ROOTS if (dictionary.reading(r).charge, dictionary.reading(r).weak_isospin,
                                        dictionary.reading(r).hypercharge, dictionary.reading(r).hand) == image]


# ---------------------------------------------------------------- layer 1: generations, readings A and B

def _gauge_numbers(fam: dict) -> list:
    return sorted((dictionary.reading(r).charge, dictionary.reading(r).weak_isospin, dictionary.reading(r).hypercharge,
                   dictionary.reading(r).colour) for rs in fam.values() for r in rs)


def test_the_generations_carry_the_first_ones_numbers_reading_a() -> None:
    """PDG: mu and tau carry the electron's charges, c and t the up quark's, s and b the down quark's; reading A
    (CRY-1548: the ring's places) gives every family the first family's (Q, T3, Y, colour) on its sixteen, and its
    flavour entries PDG's charges"""
    gs = dictionary.generations_reading_a()
    assert all(_gauge_numbers(g) == _gauge_numbers(gs[1]) for g in gs.values())
    for f, mc in dictionary.PDG_FERMION.items():
        assert {dictionary.reading(r).charge for r in dictionary.fermion_roots(f)} == {_pdg(mc).charge}, f


def _pdg_generations() -> int:
    """the PDG's charged leptons e, mu, tau (11, 13, 15): three generations (no fourth charged lepton, 17)"""
    return sum(1 for mc in (11, 13, 15, 17) if any(s.mcid == mc for s in pdg_mc.states()))


@expected_failure(lambda: f"reading A has {len(dictionary.generations_reading_a())} families (the ring places other than "
                  f"k0), the PDG {_pdg_generations()}")
def test_reading_a_has_the_pdgs_generations() -> None:
    assert len(dictionary.generations_reading_a()) == _pdg_generations()


def test_the_generations_carry_the_first_ones_numbers_reading_b() -> None:
    """reading B (the copies, observer.particles.copies): every copy's sixteen carry the first copy's charges (its own frame)"""
    from physics.observer.particles import copies
    gs = dictionary.generations_reading_b()
    nums = {c: sorted((copies.label(r).charge, copies.label(r).T3, copies.label(r).Y) for rs in g.values() for r in rs)
            for c, g in gs.items()}
    assert all(v == nums[1] for v in nums.values())


@expected_failure(lambda: f"reading B has {len(dictionary.generations_reading_b())} copies, the PDG {_pdg_generations()}")
def test_reading_b_has_the_pdgs_generations() -> None:
    assert len(dictionary.generations_reading_b()) == _pdg_generations()


# ---------------------------------------------------------------- layer 2: hadrons from quark entries

def _quark_code(q: str) -> int:
    return -dictionary.QUARK_CODE[q[:-3]] if q.endswith("bar") else dictionary.QUARK_CODE[q]


def test_every_hadron_is_built_from_quark_entries() -> None:
    """layer 2: a baryon is three quark entries, a meson a quark and an antiquark (layer 1), colourless by triality;
    its Q and B are its quarks' sums and PDG's (pdg_mc: charge, baryon_number, the numbering scheme's quark content;
    a flavourless neutral meson is a superposition, so only its flavourlessness is compared)"""
    from physics.math.kind import invariants
    for h in dictionary.HADRONS:
        assert all(q.removesuffix("bar") in dictionary.QUARK_FLAVOURS for q in h.quarks), h.name
        assert len(h.quarks) == (3 if h.kind == "baryon" else 2)
        ps = [P.particle(r) for r in dictionary.roots(h)]
        assert invariants.is_colourless(ps) and sum(p.triality for p in ps) % 3 == 0, h.name
        assert dictionary.charge(h) == (1 if h.mcid > 0 else -1) * _pdg(abs(h.mcid)).charge and dictionary.baryon_number(h) == pdg_mc.baryon_number(h.mcid), h.name
        got, want = sorted(_quark_code(q) for q in h.quarks), sorted(pdg_mc.quarks(h.mcid))
        flavourless = lambda c: len(c) == 2 and c[0] == -c[1]
        assert got == want or (flavourless(got) and flavourless(want)), (h.name, got, want)
        assert dictionary.lepton_number(h) == 0


def test_no_gauge_boson_is_a_hadron() -> None:
    """a gauge boson is never a hadron: the photon, Z and neutral gluons are layer 1 (Cartan directions), and the W
    pair met as two opposite roots is no quark and antiquark (no triality, no hand)"""
    from physics.modem.screen import raster as raster
    names = {h.name for h in dictionary.HADRONS}
    assert not names & set(dictionary.NEUTRAL_NAMES) and not names & set(dictionary.KIND_NAMES.values())
    u2 = tuple(int(x) for x in raster.U2)
    assert P.particle(u2).triality == P.particle(u2).hand == 0
    assert all(P.particle(r).hand and P.particle(r).triality for h in dictionary.HADRONS for r in dictionary.roots(h))


# ---------------------------------------------------------------- layers 3 and 4: nuclei and atoms

def _observed() -> list[tuple[int, int]]:
    from physics.data import iaea
    return sorted((Z, N) for Z, N in iaea.observed() if 1 <= Z <= len(dictionary.ELEMENTS))


def test_every_nucleus_is_built_from_nucleons() -> None:
    """layer 3: a nucleus is Z protons and N neutrons (layer 2 entries); its Q = Z and B = A = Z + N, IAEA's for
    every nuclide the IAEA has seen"""
    for Z, N in _observed():
        nu = dictionary.NucleusLabel(dictionary.nucleus_name(Z + N, Z), Z + N, Z)
        assert {n.name for n in nu.nucleons} <= {"proton", "neutron"} and len(nu.nucleons) == Z + N
        assert dictionary.charge(nu) == Z and dictionary.baryon_number(nu) == Z + N, (Z, N)


def test_every_atom_is_a_nucleus_and_electrons() -> None:
    """layer 4: an atom is a nucleus (layer 3) and Z electrons (layer 1): neutral, L = Z, B = A, for every element the
    IAEA lists"""
    for Z, N in _observed():
        a = dictionary.atom(Z + N, Z)
        assert dictionary.charge(a) == 0 and dictionary.lepton_number(a) == Z and dictionary.baryon_number(a) == Z + N, (Z, N)


# ---------------------------------------------------------------- the observer's readings point at the modem

def test_every_reading_entry_points_at_the_package() -> None:
    """energy, momentum, angular momentum, mass, frequency, polarisation, phase, distance, own time, spin, parity, C,
    B, L, B - L, generation: each entry names a function or module of the package that reads it"""
    import importlib
    expected = {
        "energy", "momentum", "angular momentum", "mass", "frequency", "polarisation", "phase",
        "distance", "own time", "spin", "parity", "charge conjugation", "baryon number",
        "lepton number", "B - L", "generation",
    }
    assert expected <= set(dictionary.OBSERVABLES), sorted(expected - set(dictionary.OBSERVABLES))
    for n, (path, _) in dictionary.OBSERVABLES.items():
        parts = path.split(".")
        for i in range(len(parts), 0, -1):
            try:
                obj = importlib.import_module(".".join(parts[:i]))
            except ImportError:
                continue
            for a in parts[i:]:
                obj = getattr(obj, a)
            break
        else:
            raise AssertionError(n)


# ================================================================ 4. uniqueness: two invariants for one name

def test_weak_isospin_is_half_the_period_two_clock() -> None:
    """T3 by two invariants, equal on all 240 roots: the day's bits (E - O)/30 and <a, u2>/2 on the period-2 clock
    (w u2 = -u2); and their square is the carrier of two (dictionary.carrier('weak isospin'))"""
    from physics.modem.screen import raster as raster
    u2 = tuple(int(x) for x in raster.U2)
    for r in e8.ROOTS:
        t3 = dictionary.reading(r).weak_isospin
        assert t3 == F(inner(r, u2), 2) == P.particle(r).T3
        assert dictionary.charge_squared(dictionary.carrier("weak isospin"), r) == t3 ** 2


def test_hypercharge_by_four_invariants() -> None:
    """Y by four invariants, equal on all 240 roots: the day sum -(E + O)/6, the SU(5) weight (particles), the steady
    carrier |P_1 a|^2 = (6/5) Y^2, and the screen's depth 6Y mod 5 (modem.screen.layers, run 2729)"""
    from physics.modem.screen import layers
    for r in e8.ROOTS:
        y = dictionary.reading(r).hypercharge
        assert y == P.particle(r).Y and dictionary.charge_squared(dictionary.carrier("hypercharge"), r) == y ** 2
        assert layers.depth(r) == (6 * y) % 5


def test_charge_by_the_day_is_t3_plus_y() -> None:
    """Q by two invariants: the day's bits -(2E + 3O)/15 (observer.nuclei.day_split.charge) and T3 + Y of the SU(5) weight"""
    from physics.observer.nuclei import day_split
    for r in e8.ROOTS:
        assert day_split.charge(r) == dictionary.reading(r).charge == P.particle(r).charge


def test_the_composite_proton_carries_pdgs_numbers() -> None:
    """the second invariant named proton (observer.particles.composites.HADRONS['p'], u u d one a colour) has PDG's charge
    and baryon number (2212) and is colourless; likewise the neutron (2112)"""
    from physics.observer.particles import composites
    from physics.math.kind import invariants
    for name, mc in (("p", 2212), ("n", 2112)):
        qs = composites.quark_roots(name)
        assert invariants.charge(qs) == _pdg(mc).charge and invariants.baryon(qs) == pdg_mc.baryon_number(mc)
        assert invariants.is_colourless(qs)


# ================================================================ the solid's layer (the owner, 16 Dec: a gap a report names
# becomes targets and names: run 2749 found no ions, no phonons, no cutoff of the package's own)

_SOLID = {
    "ion": "an atom's nucleus with its closed core, the solid's heavy body (Kittel ISSP ch. 1)",
    "crystal": "ions at the points of a lattice (Kittel ch. 1; Bravais)",
    "conduction electron": "the electrons the ions do not hold: the metal's electron gas (Kittel ch. 6)",
    "phonon": "a quantum of the ions' vibration, acoustic and optical branches (Kittel ch. 4-5)",
    "plasmon": "a quantum of the electron gas's density oscillation (Kittel ch. 14)",
    "cooper pair": "two conduction electrons bound through the ions, spin singlet, charge 2e (Cooper 1956)",
    "superconductor": "a metal whose Cooper pairs condense below T_c (Kittel ch. 10)",
}


def _solid_missing() -> list[str]:
    return [w for w in _SOLID if not _has(w)]


def test_entry_the_solids_layer() -> None:
    """The dictionary names the solid's objects on the structure's own (a layer above the atoms): """ + \
        "; ".join(f"{k}: {v}" for k, v in _SOLID.items()) + """. Each name sits on what the package computes: the ion on
    the atom's nucleus and closed shells (atoms), the phonon on the ions' vibration, the Cooper pair on
    observer.matter.thermo.superconductivity's pair of the sixteen's two fermion modes."""
    assert not _solid_missing()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
