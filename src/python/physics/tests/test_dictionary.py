"""The dictionary audit (run 2735, CRY-NEW-531): what is missing from the dictionary, and what is wrong in it.

Three sides (16 Dec): the machine (E8, the tick) names nothing; the modem translates; the observer names what it sees.
Between them the dictionary, physics.labels (to be renamed 'the dictionary'), maps the observer's names onto roots,
sets of roots, relations of roots and readings. Each test here states a target from established physics with its
source; a target the dictionary does not reach is an expected failure naming the entry. The fixes are the next run:
nothing here changes labels.py.

1. Completeness: every particle of the PDG's table (physics.data.pdg_mc: the fundamentals, their antiparticles, the
   hadrons the package names), every quantum number a textbook assigns, every conserved quantity and the observer's
   basic readings has an entry in the dictionary (`_entries`: every name labels.py holds).
2. Correctness: each entry's values read off the machine equal the textbook's on every state (PDG's charges and
   hadron numbers; Slansky 1981, Phys. Rep. 79, 1, Tables 30 and 52, for SU(5) and E8 > SU(5) x SU(5)).
3. One name, one place: no module outside labels.py gives a root or a relation a particle's name, and no root carries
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

from physics import e8, labels, particles as P, sides
from physics.data import pdg_mc
from physics.e8 import inner
from physics.nuclei import seesaws as S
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
    the fields of its Reading, and the measured readings."""
    out: set[str] = set()
    for k, v in vars(labels).items():
        if k.startswith("_") or isinstance(v, (types.ModuleType, type)):
            continue
        out.update(_named(v))
        if isinstance(v, (tuple, list)):
            for x in v:
                out.update([x] if isinstance(x, str) else _named(x))
        if isinstance(v, dict):
            for x in list(v) + list(v.values()):
                out.update([x] if isinstance(x, str) else _named(x))
    out.update(f.name for f in dataclasses.fields(labels.Reading))
    out.update(r.name for r in labels.readings())
    return frozenset(s.lower().replace("_", " ") for s in out)


def _has(*spellings: str) -> bool:
    return any(s.lower() in _entries() for s in spellings)


def _pdg(mcid: int) -> pdg_mc.State:
    """a state of the PDG's table by its Monte Carlo number (the source of every particle tested here)"""
    return next(s for s in pdg_mc.states() if s.mcid == mcid)


def _roots(name: str, t3: Fraction | None = None) -> list:
    return [p.root for p in P.all_particles() if p.name == name and (t3 is None or p.T3 == t3)]


# ================================================================ 1. completeness: the PDG's particles

def test_entry_gluon() -> None:
    """PDG 21, g: the dictionary names the gluons"""
    assert _pdg(21).name == "g" and _has("g", "gluon")


@expected_failure("the dictionary names six gluon roots; the octet's two neutral gluons (Cartan directions of SU(3)) "
                  "have no entry")
def test_entry_the_eight_gluons() -> None:
    """Slansky Table 30: the gluons are SU(3)'s adjoint, eight states; the dictionary names all eight"""
    assert sum(1 for p in P.all_particles() if p.name == "gluon") + sum(1 for n in _entries() if "neutral gluon" in n) == 8


@expected_failure("photon: no entry; light lives in machine.photon (kind_of, run 2728) and modem.dictionary, not in "
                  "the dictionary")
def test_entry_photon() -> None:
    """PDG 22, gamma: the photon has an entry"""
    assert _pdg(22).name == "gamma" and _has("gamma", "photon", "light")


def test_entry_w() -> None:
    """PDG 24, W"""
    assert _pdg(24).name == "W" and _has("W")


@expected_failure("Z: no entry (a Cartan direction; the carriers 'two' and 'steady' hold W3 and B, found, not added)")
def test_entry_z() -> None:
    """PDG 23, Z"""
    assert _pdg(23).name == "Z" and _has("Z", "Z boson")


@expected_failure("Higgs: no entry (the L roots off the ring place set aside are Higgs-like doublets by "
                  "particles.invariants.lepton; mass_law_guesses.higgs_shaped; found, not added)")
def test_entry_higgs() -> None:
    """PDG 25, H"""
    assert _pdg(25).name == "H" and _has("H", "Higgs")


def test_entry_electron() -> None:
    """PDG 11, e"""
    assert _pdg(11).name == "e" and _has("e", "electron")


def test_entry_electron_neutrino() -> None:
    """PDG 12, nu(e)"""
    assert _pdg(12).name == "nu(e)" and _has("nu(e)", "neutrino")


@expected_failure("muon: no entry, no generation in the dictionary (the ring places carry it in reading A, "
                  "CRY-1548; found, not added)")
def test_entry_muon() -> None:
    """PDG 13, mu"""
    assert _pdg(13).name == "mu" and _has("mu", "muon")


@expected_failure("muon neutrino: no entry (no generation)")
def test_entry_muon_neutrino() -> None:
    """PDG 14, nu(mu)"""
    assert _pdg(14).name == "nu(mu)" and _has("nu(mu)", "muon neutrino")


@expected_failure("tau: no entry (no generation)")
def test_entry_tau() -> None:
    """PDG 15, tau"""
    assert _pdg(15).name == "tau" and _has("tau", "tau lepton")


@expected_failure("tau neutrino: no entry (no generation)")
def test_entry_tau_neutrino() -> None:
    """PDG 16, nu(tau)"""
    assert _pdg(16).name == "nu(tau)" and _has("nu(tau)", "tau neutrino")


def test_entry_up_and_down_quarks() -> None:
    """PDG 2 and 1, u and d: the dictionary's u and d (and Q, their doublet)"""
    assert (_pdg(2).name, _pdg(1).name) == ("u", "d") and _has("u") and _has("d") and _has("Q")


@expected_failure("strange quark: no entry (hadrons.STRANGE is the d of another ring place, outside the dictionary)")
def test_entry_strange_quark() -> None:
    """PDG 3, s"""
    assert _pdg(3).name == "s" and _has("s", "strange")


@expected_failure("charm quark: no entry (no generation)")
def test_entry_charm_quark() -> None:
    """PDG 4, c"""
    assert _pdg(4).name == "c" and _has("c", "charm")


@expected_failure("bottom quark: no entry (no generation)")
def test_entry_bottom_quark() -> None:
    """PDG 5, b"""
    assert _pdg(5).name == "b" and _has("b", "bottom")


@expected_failure("top quark: no entry (no generation)")
def test_entry_top_quark() -> None:
    """PDG 6, t"""
    assert _pdg(6).name == "t" and _has("t", "top")


def test_entry_the_first_familys_antiparticles() -> None:
    """the antiparticles of e, nu(e), u, d (PDG -11, -12, -2, -1): the conjugate fields e^c, Lbar, u^c, Qbar, d^c"""
    assert all(_has(n) for n in ("e^c", "Lbar", "u^c", "d^c", "Qbar"))


@expected_failure("antiproton: no entry; the conjugate of the dictionary's proton root is its electron root "
                  "(seesaws: electron(k) = -proton(k))")
def test_entry_antiproton() -> None:
    """PDG -2212, the antiproton"""
    assert _pdg(2212).name == "p" and _has("antiproton", "pbar", "p bar")


def test_entry_proton_neutron_deuteron() -> None:
    """PDG 2212 and 2112, p and n, and the deuteron"""
    assert (_pdg(2212).name, _pdg(2112).name) == ("p", "n") and _has("proton") and _has("neutron") and _has("deuteron")


def _hadrons_without_entry() -> list[str]:
    from physics.particles import composites
    english = {"p": "proton", "n": "neutron"}
    return [h for h in composites.HADRONS if not _has(h, english.get(h, h))]


@expected_failure(lambda: "the hadrons the package names in particles.composites.HADRONS without an entry: "
                  + ", ".join(_hadrons_without_entry()))
def test_entry_every_hadron_the_package_names() -> None:
    """every hadron the package builds (particles.composites.HADRONS, each with its PDG id) has an entry"""
    assert not _hadrons_without_entry()


# ================================================================ 1. completeness: quantum numbers

def test_entry_electric_charge_weak_isospin_hypercharge_colour_hand() -> None:
    """Q, T3, Y, colour and the hand (chirality): entries of the dictionary (labels.Reading, the carriers)"""
    assert all(_has(n) for n in ("charge", "weak isospin", "hypercharge", "colour", "hand"))


@expected_failure("baryon number: no entry; it lives by name in particles.invariants.baryon")
def test_entry_baryon_number() -> None:
    assert _has("baryon number", "B")


@expected_failure("lepton number: no entry; it lives in particles.invariants.lepton, which needs a ring place set "
                  "aside")
def test_entry_lepton_number() -> None:
    assert _has("lepton number", "L number")


@expected_failure("B - L: no entry; a Cartan direction in particles.b_minus_l once a ring place is set aside")
def test_entry_b_minus_l() -> None:
    assert _has("B - L", "b minus l", "B-L")


@expected_failure("spin: no entry (modem.x_spin.j_pair and modem.walk_spin.year_amplitude read spins, found, not added)")
def test_entry_spin() -> None:
    assert _has("spin")


@expected_failure("parity: no entry (the machine's half turn of the CPT test, tests/machine/test_cpt, might carry it)")
def test_entry_parity() -> None:
    assert _has("parity", "P")


@expected_failure("charge conjugation: no entry; the root's negation (particles.Particle.conjugate, CONJUGATE) is "
                  "outside the dictionary")
def test_entry_charge_conjugation() -> None:
    assert _has("charge conjugation", "C", "conjugate")


@expected_failure("generation: no entry (readings A and B of CRY-1548: the ring's places or the seats)")
def test_entry_generation() -> None:
    assert _has("generation", "family", "flavour")


# ================================================================ 1. completeness: conserved quantities and readings

@expected_failure("energy: no entry; it lives in machine.photon.energy (the Killing form), modem.momentum and "
                  "modem.dictionary")
def test_entry_energy() -> None:
    assert _has("energy")


@expected_failure("momentum: no entry; it lives in modem.momentum (p(c) on E12's four links)")
def test_entry_momentum() -> None:
    assert _has("momentum")


@expected_failure("angular momentum: no entry; it lives in modem.angular_momentum (J3 of an su(2) of roots)")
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
                x, y, z = labels.reading(a), labels.reading(b), labels.reading(c)
                assert (z.charge, z.weak_isospin, z.hypercharge) == (x.charge + y.charge, x.weak_isospin + y.weak_isospin,
                                                                     x.hypercharge + y.hypercharge)


@expected_failure("mass: no entry (machine.photon.rest_energy, modem.momentum.m2, particles.masses read masses)")
def test_entry_mass() -> None:
    assert _has("mass", "rest energy")


@expected_failure("frequency: no entry (machine.photon.frequencies: the tick's eigenvalues e^(2 pi i nu) on the Cartan)")
def test_entry_frequency() -> None:
    assert _has("frequency")


@expected_failure("polarisation: no entry (machine.photon's Light carries H = +-a)")
def test_entry_polarisation() -> None:
    assert _has("polarisation", "polarization")


@expected_failure("phase: no entry (the one shared i; the families' phase in particles.phase_pairs)")
def test_entry_phase() -> None:
    assert _has("phase")


def test_entry_time() -> None:
    """a time: the durations tick, hour, day, year (labels.UNITS)"""
    assert _has("time", "tick", "duration")


@expected_failure("distance: no entry (modem.durations.link_map and modem.links carry the move on E12's links)")
def test_entry_distance() -> None:
    assert _has("distance", "length")


# ================================================================ 2. correctness: charges against the PDG

def test_the_fundamentals_charges_are_pdgs() -> None:
    """PDG's charges (pdg_mc) on every root of each field: u = u and Q's T3 = +1/2, d = d and Q's -1/2, e = e and L's
    -1/2, nu(e) = L's +1/2, W+ = W's T3 = +1, g = gluon; the conjugate roots carry minus the charge"""
    states = {2: _roots("u") + _roots("Q", F(1, 2)), 1: _roots("d") + _roots("Q", F(-1, 2)),
              11: _roots("e") + _roots("L", F(-1, 2)), 12: _roots("L", F(1, 2)), 24: _roots("W", F(1)), 21: _roots("gluon")}
    for mc, rs in states.items():
        assert rs and {labels.reading(r).charge for r in rs} == {_pdg(mc).charge}, mc
        assert {labels.reading(tuple(-x for x in r)).charge for r in rs} == {-_pdg(mc).charge}, mc


def test_the_nucleon_labels_carry_pdgs_charges() -> None:
    """on all ten slots the dictionary's proton, neutron, electron and neutrino roots read PDG's charges (2212, 2112,
    11, 12)"""
    for lab, mc in ((labels.PROTON, 2212), (labels.NEUTRON, 2112), (labels.ELECTRON, 11), (labels.NEUTRINO, 12)):
        assert {labels.reading(lab(k)).charge for k in S.all_slots()} == {_pdg(mc).charge}, lab.name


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
            want[P.CONJUGATE[n]] = (c * w * RING[rep], {-y})
    (c, w, y) = SU5_24["X"]
    want.update(gluon=(SU5_24["gluon"][0] - 2, {F(0)}), W=(SU5_24["W"][1] - 1, {F(0)}), X=(2 * c * w, {y, -y}),
                ring=(24 - 4, {F(0)}))
    got: dict[str, tuple[int, set]] = {}
    for p in P.all_particles():
        n, ys = got.get(p.name, (0, set()))
        got[p.name] = (n + 1, ys | {labels.reading(p.root).hypercharge})
    assert got == want


def test_the_machine_tells_three_from_three_bar() -> None:
    """Slansky: Q, u, d are colour triplets, u^c, d^c, Qbar anti-triplets; the machine's triality (the colour weight's
    sum mod 3) takes one value on the first three names and the other on the second three"""
    tri = {n: {sum(P.particle(r).force[:3]) % 3 for r in _roots(n)} for n in ("Q", "u", "d", "u^c", "d^c", "Qbar")}
    assert tri["Q"] == tri["u"] == tri["d"] and tri["u^c"] == tri["d^c"] == tri["Qbar"]
    assert len(tri["Q"]) == 1 and tri["Q"] != tri["u^c"] and tri["Q"] | tri["u^c"] == {1, 2}


@expected_failure("the dictionary's colour row is a dimension, 3 for u and for u^c alike: it does not tell the "
                  "triplet from the anti-triplet (labels.Multiplet.colour)")
def test_the_dictionary_tells_three_from_three_bar() -> None:
    """Slansky: u is a 3, u^c a 3bar; the dictionary's rows say so"""
    assert labels.MULTIPLET["u"].colour != labels.MULTIPLET["u^c"].colour
    assert labels.MULTIPLET["Q"].colour != labels.MULTIPLET["Qbar"].colour


# ---------------------------------------------------------------- the nucleus's labels against the textbook

def _baryon(r) -> Fraction:
    from physics.particles import invariants
    return invariants.baryon([P.particle(tuple(int(x) for x in r))])


def _lepton(r, k0: int) -> Fraction:
    from physics.particles import invariants
    return invariants.lepton([P.particle(tuple(int(x) for x in r))], k0)


@expected_failure("the dictionary's proton is an Lbar root (an antilepton doublet's charged state, the positron's "
                  "field): baryon number 0 on all ten slots")
def test_the_proton_root_has_the_proton_baryon_number() -> None:
    """PDG 2212: the proton is a baryon, B = 1 (pdg_mc.baryon_number); every root the dictionary names proton has it"""
    assert {_baryon(labels.PROTON(k)) for k in S.all_slots()} == {pdg_mc.baryon_number(2212)}


@expected_failure("the dictionary's neutron is the neutral Lbar root (the antineutrino's field): baryon number 0")
def test_the_neutron_root_has_the_neutron_baryon_number() -> None:
    """PDG 2112: B = 1 on every root the dictionary names neutron"""
    assert {_baryon(labels.NEUTRON(k)) for k in S.all_slots()} == {pdg_mc.baryon_number(2112)}


@expected_failure("the deuteron's grain is an e^c root: baryon number 0, not 2")
def test_the_deuteron_grain_has_baryon_number_two() -> None:
    """the deuteron is two nucleons, B = 2 pdg_mc.baryon_number(2212) on every grain"""
    assert {_baryon(labels.DEUTERON_GRAIN(k, l)) for k, l in S.deuterons()} == {2 * pdg_mc.baryon_number(2212)}


@expected_failure("the electron is named on all ten slots of L; for every ring place set aside, six of the ten are "
                  "the Higgs-like doublets with lepton number 0 (particles.invariants.lepton), four the electron")
def test_every_electron_root_has_lepton_number_one() -> None:
    """the textbook's electron has L = 1; there is one ring place k0 set aside for which every root the dictionary
    names electron has L = 1"""
    assert any({_lepton(labels.ELECTRON(k), k0) for k in S.all_slots()} == {1} for k0 in FIVE)


@expected_failure("the neutrino is named on all ten slots of L; six of them are Higgs-like for every k0")
def test_every_neutrino_root_has_lepton_number_one() -> None:
    """the textbook's neutrino has L = 1 for some ring place k0 set aside, on every root named neutrino"""
    assert any({_lepton(labels.NEUTRINO(k), k0) for k in S.all_slots()} == {1} for k0 in FIVE)


@expected_failure("C: the conjugate of the dictionary's electron root is its proton root, electron(k) = -proton(k) "
                  "(nuclei.seesaws)")
def test_the_conjugate_of_the_electron_is_not_the_proton() -> None:
    """PDG: the antiparticle of the electron (11) is the positron (-11), a lepton with B = 0; of the proton (2212) the
    antiproton. No root the dictionary names proton is the conjugate of a root it names electron"""
    electrons = {tuple(int(x) for x in labels.ELECTRON(k)) for k in S.all_slots()}
    assert not any(tuple(-int(x) for x in labels.PROTON(k)) in electrons for k in S.all_slots())


# ---------------------------------------------------------------- spin against the textbook

def _spin_family(p: P.Particle) -> bool:
    """a fermion of the textbook: a root of the families (a hand); the gauge roots (gluon, W, X) and the ring have none"""
    return p.hand != 0


@expected_failure("x_spin.j_pair reads every root of E8 as (1/2, 1/2), a four-vector: the 200 family roots are not "
                  "Weyl spinors")
def test_spin_by_the_two_turns_is_the_textbooks() -> None:
    """the textbook's Lorentz representations: a left-handed fermion (1/2, 0), a right-handed (0, 1/2), a gauge boson
    (1/2, 1/2); read by both turns of the link quaternion (modem.x_spin.j_pair) on all 240 roots"""
    from physics.modem import x_spin
    for p in P.all_particles():
        if p.name == "ring":
            continue
        want = (F(1, 2), F(0)) if p.hand == 1 else (F(0), F(1, 2)) if p.hand == -1 else (F(1, 2), F(1, 2))
        assert x_spin.j_pair(p.root) == want, p.name


@expected_failure("the year's link amplitude (spin 1/2 by the left turn) is non-zero on the 12 X roots too: by it the "
                  "X, a gauge boson of spin 1, has spin 1/2")
def test_spin_one_half_by_the_year_amplitude_is_the_fermions() -> None:
    """modem.walk_spin: a non-zero year amplitude is a chronon of spin 1/2; the textbook's spin 1/2 roots are exactly
    the 200 family roots"""
    from physics.modem import walk_spin
    for p in P.all_particles():
        assert any(walk_spin.year_amplitude(p.root)) == _spin_family(p), p.name


# ================================================================ 3. one name, one place

NAMES = frozenset({"photon", "gamma", "light", "gluon", "gluons", "Higgs", "electron", "positron", "muon", "neutrino",
                   "antineutrino", "proton", "antiproton", "neutron", "deuteron", "triton", "pion", "kaon", "quark",
                   "lepton", "u^c", "d^c", "e^c", "Qbar", "Lbar", "ring"})
LETTERS = frozenset({"W", "Z", "X", "H", "Q", "L", "e", "u", "d"})   # counted only where a root's name is read by them
DICTIONARY = "physics.labels"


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
    names are the measurement's own)"""
    out = []
    for m, path in sorted(sides.modules().items()):
        if m == DICTIONARY or m.startswith("physics.data"):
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
                  + "; physics.particles, the source of every root's name (_name), stands on the machine's side")
def test_the_machine_names_nothing() -> None:
    """Three sides (16 Dec): the machine (math, machine) and the modem name nothing; a particle's name is never a
    string of theirs"""
    assert not _machine_side_names()


# which textbook fields hold each particle the dictionary names on one root (Slansky Table 30; a baryon is no field)
FIELDS = {"electron": {"L", "e"}, "neutrino": {"L"}, "proton": set(), "neutron": set(), "deuteron": set()}


def _two_names() -> list[tuple[str, str]]:
    out = []
    for lab in (labels.PROTON, labels.NEUTRON, labels.ELECTRON, labels.NEUTRINO):
        out += [(lab.name, labels.root_name(tuple(int(x) for x in lab(k)))) for k in S.all_slots()]
    out += [("deuteron", labels.root_name(tuple(int(x) for x in labels.DEUTERON_GRAIN(k, l)))) for k, l in S.deuterons()]
    return sorted({(a, b) for a, b in out if b not in FIELDS[a]})


@expected_failure(lambda: "roots with two names: " + ", ".join(f"{a} = {b}" for a, b in _two_names()))
def test_no_root_carries_two_names() -> None:
    """a root named proton, neutron, electron, neutrino or deuteron carries, by the one label set, a field the textbook
    puts that particle in"""
    assert not _two_names()


@expected_failure("the proton has two entries: labels.PROTON (one Lbar root a slot) and particles.composites.HADRONS['p'] "
                  "(three Q roots, u u d, one a colour)")
def test_the_proton_has_one_entry() -> None:
    """one name, one place: the package defines the proton once"""
    from physics.particles import composites
    assert not ("p" in composites.HADRONS and _has("proton"))


@expected_failure("two modules are called the dictionary: physics.labels (to be renamed) and physics.modem.dictionary "
                  "(own time, redshift, velocity, energy, heat)")
def test_one_module_is_the_dictionary() -> None:
    """after the rename one module of the package is the dictionary, and the observer's readings are in it"""
    assert [m for m in sides.modules() if m.split(".")[-1] == "dictionary"] == ["physics.dictionary"]


# ================================================================ 4. uniqueness: two invariants for one name

def test_weak_isospin_is_half_the_period_two_clock() -> None:
    """T3 by two invariants, equal on all 240 roots: the day's bits (E - O)/30 and <a, u2>/2 on the period-2 clock
    (w u2 = -u2); and their square is the carrier of two (labels.carrier('weak isospin'))"""
    from physics.machine import plate
    u2 = tuple(int(x) for x in plate.U2)
    for r in e8.ROOTS:
        t3 = labels.reading(r).weak_isospin
        assert t3 == F(inner(r, u2), 2) == P.particle(r).T3
        assert labels.carrier("weak isospin").squared(r) == t3 ** 2


def test_hypercharge_by_four_invariants() -> None:
    """Y by four invariants, equal on all 240 roots: the day sum -(E + O)/6, the SU(5) weight (particles), the steady
    carrier |P_1 a|^2 = (6/5) Y^2, and the screen's depth 6Y mod 5 (modem.layers, run 2729)"""
    from physics.modem import layers
    for r in e8.ROOTS:
        y = labels.reading(r).hypercharge
        assert y == P.particle(r).Y and labels.carrier("hypercharge").squared(r) == y ** 2
        assert layers.depth(r) == (6 * y) % 5


def test_charge_by_the_day_is_t3_plus_y() -> None:
    """Q by two invariants: the day's bits -(2E + 3O)/15 (nuclei.day_split.charge) and T3 + Y of the SU(5) weight"""
    from physics.nuclei import day_split
    for r in e8.ROOTS:
        assert day_split.charge(r) == labels.reading(r).charge == P.particle(r).charge


def test_the_composite_proton_carries_pdgs_numbers() -> None:
    """the second invariant named proton (particles.composites.HADRONS['p'], u u d one a colour) has PDG's charge
    and baryon number (2212) and is colourless; likewise the neutron (2112)"""
    from physics.particles import composites, invariants
    for name, mc in (("p", 2212), ("n", 2112)):
        qs = composites.quark_roots(name)
        assert invariants.charge(qs) == _pdg(mc).charge and invariants.baryon(qs) == pdg_mc.baryon_number(mc)
        assert invariants.is_colourless(qs)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
