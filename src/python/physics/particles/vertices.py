"""Meetings of three: the corners of Feynman diagrams in E8 (run 2280).

In E8's algebra [E_a, E_b] = N E_(a+b) whenever a + b is a root, so three roots with a + b + c = 0 meet: two lines in,
one out, the corner of a Feynman diagram. There are 240 x 56 / 6 = 2240 such triples, 1120 up to the conjugate corner
(every root replaced by its opposite). A root with its opposite meets a Cartan element instead: the diagonal corners
(photon and Z, physics.light).

Labels are physics.particles (one set: Q, u^c, e^c, d^c, L and their conjugates Qbar, u, e, d, Lbar; gluon, W, X;
ring). `table()` groups the triples into rows by the names that meet;
`SM_ROWS` is the Standard Model's list of corners, written once as a target, and `compare()` sets each row of the
table beside it: in the Standard Model, in it with one matter root read as the Higgs, or beyond it. Nothing here is
fitted: the rows are counted, the target is the textbook's list.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache
from typing import Any

from physics.e8 import ROOTS, Root, inner
from physics.particles import Particle, particle

CONJ: dict[str, str] = {"Q": "Qbar", "u^c": "u", "d^c": "d", "L": "Lbar", "e^c": "e"}
CONJ.update({v: k for k, v in list(CONJ.items())})
BOSONS = {"gluon", "W", "X", "ring"}


def _neg(r: Root) -> Root:
    return tuple(-x for x in r)


@lru_cache(maxsize=None)
def triples() -> tuple[tuple[Root, Root, Root], ...]:
    """Every unordered {a, b, c} of roots with a + b + c = 0."""
    rs = set(ROOTS)
    out: set[tuple[Root, Root, Root]] = set()
    for a in ROOTS:
        for b in ROOTS:
            if inner(a, b) == -1:
                c = _neg(tuple(x + y for x, y in zip(a, b)))
                assert c in rs
                out.add(tuple(sorted((a, b, c))))  # type: ignore[arg-type]
    return tuple(sorted(out))


def conj_kind(k: str) -> str:
    return CONJ.get(k, k)


def row_key(kinds: list[str]) -> tuple[str, ...]:
    """The row of a corner: its kinds, the conjugate corner in the same row."""
    a = tuple(sorted(kinds))
    b = tuple(sorted(conj_kind(k) for k in kinds))
    return min(a, b)


@dataclass
class Row:
    kinds: tuple[str, ...]
    count: int = 0
    same_family: int = 0
    examples: list[tuple[Particle, Particle, Particle]] = field(default_factory=lambda: list[tuple[Particle, Particle, Particle]]())
    charges: Counter[tuple[str, ...]] = field(default_factory=lambda: Counter[tuple[str, ...]]())


def _family(p: Particle) -> Any:
    """A matter root's family on the ring: its place a (a 10 or 10b) or its pair of places (a 5b or 5); None off matter."""
    if p.name in BOSONS:
        return None
    return p.places[0] if len(p.places) == 1 else p.places


def table() -> dict[tuple[str, ...], Row]:
    rows: dict[tuple[str, ...], Row] = {}
    for t in triples():
        ls = [particle(r) for r in t]
        key = row_key([x.name for x in ls])
        row = rows.setdefault(key, Row(key))
        row.count += 1
        fams = {str(_family(x)) for x in ls if _family(x) is not None}
        mat = [x for x in ls if x.name not in BOSONS]
        if len(mat) >= 2 and len(fams) == 1:
            row.same_family += 1
        row.charges[tuple(sorted(f"{x.name}({x.charge})" for x in ls))] += 1
        if len(row.examples) < 3:
            row.examples.append((ls[0], ls[1], ls[2]))
    return rows


# ---- the Standard Model's corners, as a target (particles' names, conjugates in the same row) --------------------
# status: 'SM' a corner of the Standard Model; 'SM, Higgs' a Yukawa (mass) corner with one matter root read as the
# Higgs doublet; 'beyond' not in the Standard Model, with what it would do.
SM_ROWS: dict[tuple[str, ...], tuple[str, str]] = {
    row_key(["gluon", "gluon", "gluon"]): ("SM", "three gluons meet (the gluon's self-coupling)"),
    row_key(["gluon", "Q", "Qbar"]): ("SM", "a gluon turns the colour of a left quark"),
    row_key(["gluon", "u^c", "u"]): ("SM", "a gluon turns the colour of a right up quark"),
    row_key(["gluon", "d^c", "d"]): ("SM", "a gluon turns the colour of a right down quark"),
    row_key(["W", "Q", "Qbar"]): ("SM", "the W turns a left down quark into a left up quark"),
    row_key(["W", "L", "Lbar"]): ("SM", "the W turns a left electron into a neutrino"),
    row_key(["Q", "u^c", "Lbar"]): ("SM, Higgs", "up-type mass corner Q u^c H_u (Lbar read as the Higgs)"),
    row_key(["Q", "d^c", "L"]): ("SM, Higgs", "down-type mass corner Q d^c H_d (L read as the Higgs); also a leptoquark corner if d^c is read as a colour triplet"),
    row_key(["L", "e^c", "L"]): ("SM, Higgs", "lepton mass corner L e^c H_d (one L read as the Higgs)"),
    row_key(["W", "X", "X"]): ("beyond", "the W meets the X (GUT gauge self-coupling)"),
    row_key(["gluon", "X", "X"]): ("beyond", "a gluon meets the X (GUT gauge self-coupling)"),
    row_key(["X", "X", "gluon"]): ("beyond", "GUT gauge self-coupling"),
    row_key(["X", "Q", "u"]): ("beyond", "the X turns a quark into an antiquark: baryon number changes (proton decay)"),
    row_key(["X", "Q", "e"]): ("beyond", "the X turns a quark into a positron: leptoquark (proton decay)"),
    row_key(["X", "d^c", "Lbar"]): ("beyond", "the X turns a right down quark into a lepton: leptoquark"),
    row_key(["X", "L", "d"]): ("beyond", "leptoquark"),
    row_key(["ring", "ring", "ring"]): ("beyond", "three family bosons meet"),
    row_key(["ring", "Q", "Qbar"]): ("beyond", "a neutral family boson turns a left quark of one family into another (flavour-changing neutral corner)"),
    row_key(["ring", "u^c", "u"]): ("beyond", "flavour-changing neutral corner (right up quarks)"),
    row_key(["ring", "e^c", "e"]): ("beyond", "flavour-changing neutral corner (right electrons)"),
    row_key(["ring", "d^c", "d"]): ("beyond", "flavour-changing neutral corner (right down quarks)"),
    row_key(["ring", "L", "Lbar"]): ("beyond", "flavour-changing neutral corner (left leptons)"),
    row_key(["Q", "Q", "d"]): ("beyond", "two quarks meet a colour-triplet: baryon number changes"),
    row_key(["u^c", "e^c", "d"]): ("beyond", "colour-triplet corner: baryon and lepton number change"),
    row_key(["u^c", "d^c", "d^c"]): ("beyond", "three right quarks: baryon number changes"),
}


def compare() -> list[tuple[tuple[str, ...], int, int, str, str]]:
    """Each row of the table beside the target: (names, count, same-family count, status, sentence)."""
    out: list[tuple[tuple[str, ...], int, int, str, str]] = []
    for key, row in sorted(table().items(), key=lambda kv: -kv[1].count):
        status, text = SM_ROWS.get(key, ("unmapped", ""))
        out.append((key, row.count, row.same_family, status, text))
    return out


def meets(boson: str) -> Counter[str]:
    """Which names a boson's roots meet (turn into something else)."""
    c: Counter[str] = Counter()
    for t in triples():
        ks = [particle(r).name for r in t]
        if boson in ks:
            i = ks.index(boson)
            for j, k in enumerate(ks):
                if j != i and k != boson:
                    c[k] += 1
    return c


def diagonal_rows() -> list[tuple[str, Fraction, Fraction]]:
    """The diagonal corners per name: (name, photon charge Q, Z charge T3 - (3/8) Q)."""
    seen: dict[str, tuple[set[Fraction], set[Fraction]]] = defaultdict(lambda: (set(), set()))
    for r in ROOTS:
        lab = particle(r)
        name = f"{lab.name}(Q={lab.charge})"
        seen[name][0].add(lab.charge)
        seen[name][1].add(lab.T3 - Fraction(3, 8) * lab.charge)
    return [(k, min(v[0]), min(v[1])) if len(v[0]) == 1 and len(v[1]) == 1 else (k, Fraction(999), Fraction(999))
            for k, v in sorted(seen.items())]


def yukawa_families() -> dict[str, Counter[str]]:
    """In each mass corner, do the two fermions (the root read as the Higgs left out) share a family?

    The ten (Q, u^c, e^c) carry one family a of five, the five-bar (d^c, L) a pair {b, c} (Particle.places). 'same'
    means equal places (ten with ten), 'inside' that the ten's family lies in the five-bar's pair."""
    out: dict[str, Counter[str]] = defaultdict(Counter)
    plan = {row_key(["Q", "u^c", "Lbar"]): ("up", ("L", "Lbar")), row_key(["Q", "d^c", "L"]): ("down", ("L", "Lbar")),
            row_key(["L", "e^c", "L"]): ("lepton", ("L", "Lbar"))}
    for t in triples():
        ls = [particle(r) for r in t]
        key = row_key([x.name for x in ls])
        if key not in plan:
            continue
        name, higgs = plan[key]
        hs = [i for i, x in enumerate(ls) if x.name in higgs]
        for h in hs[:1] if name != "lepton" else hs:
            g = [ls[i].places for i in range(3) if i != h]
            if len(g[0]) == 1 and len(g[1]) == 1:
                out[name]["same" if g[0] == g[1] else "different"] += 1
            else:
                one = [x[0] for x in g if len(x) == 1]
                two = [x for x in g if len(x) == 2]
                if one and two:
                    out[name]["inside" if one[0] in two[0] else "outside"] += 1
                else:
                    out[name]["pair-pair " + ("share" if set(two[0]) & set(two[1]) else "disjoint")] += 1
    return dict(out)
