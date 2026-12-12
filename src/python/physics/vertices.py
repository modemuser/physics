"""Meetings of three: the corners of Feynman diagrams in E8 (run 2280).

In E8's algebra [E_a, E_b] = N E_(a+b) whenever a + b is a root, so three roots with a + b + c = 0 meet: two lines in,
one out, the corner of a Feynman diagram. There are 240 x 56 / 6 = 2240 such triples, 1120 up to the conjugate corner
(every root replaced by its opposite). A root with its opposite meets a Cartan element instead: the diagonal corners
(photon and Z, physics.light).

`corners(reading)` lists every triple with its labels; `table(reading)` groups them into rows by the kinds that meet;
`SM_ROWS` is the Standard Model's list of corners, written once as a target, and `compare()` sets each row of the
table beside it: in the Standard Model, in it with one matter root read as the Higgs, or beyond it. Nothing here is
fitted: the rows are counted, the target is the textbook's list.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache
from typing import Any, Callable, cast

from .e8 import ROOTS, Root, inner
from .labels import Label, old_label, tick_frame_label

LABELLERS: dict[str, Callable[[Root], Label]] = {"tick": tick_frame_label, "old": old_label}

CONJ: dict[str, str] = {"Q": "Qbar", "u^c": "ubar(u)", "d^c": "dbar", "L": "Lbar", "e^c": "ebar"}
CONJ.update({v: k for k, v in list(CONJ.items())})
BOSONS = {"gluon", "W", "X", "nu^c/singlet"}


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


def tick_kind(lab: Label) -> str:
    """Tick's-frame kind with the lepton doublet split by charge for reading."""
    return lab.kind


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
    examples: list[tuple[Label, Label, Label]] = field(default_factory=lambda: list[tuple[Label, Label, Label]]())
    charges: Counter[tuple[str, ...]] = field(default_factory=lambda: Counter[tuple[str, ...]]())


def _family(lab: Label) -> Any:
    g: object = lab.generation
    if g is None:
        return None
    if isinstance(g, tuple):
        t = cast(tuple[object, ...], g)
        if t and t[0] in ("1", "2"):
            return t[1]
    return abs(g) if isinstance(g, int) else repr(cast(object, g))


def table(reading: str = "tick") -> dict[tuple[str, ...], Row]:
    lab = LABELLERS[reading]
    rows: dict[tuple[str, ...], Row] = {}
    for t in triples():
        ls = [lab(r) for r in t]
        key = row_key([x.kind for x in ls])
        row = rows.setdefault(key, Row(key))
        row.count += 1
        fams = {str(_family(x)) for x in ls if x.kind not in BOSONS and _family(x) is not None}
        mat = [x for x in ls if x.kind not in BOSONS]
        if len(mat) >= 2 and len(fams) == 1:
            row.same_family += 1
        row.charges[tuple(sorted(f"{x.kind}({x.charge})" for x in ls))] += 1
        if len(row.examples) < 3:
            row.examples.append((ls[0], ls[1], ls[2]))
    return rows


# ---- the Standard Model's corners, as a target (tick's-frame kinds, conjugates in the same row) --------------------
# status: 'SM' a corner of the Standard Model; 'SM, Higgs' a Yukawa (mass) corner with one matter root read as the
# Higgs doublet; 'beyond' not in the Standard Model, with what it would do.
SM_ROWS: dict[tuple[str, ...], tuple[str, str]] = {
    row_key(["gluon", "gluon", "gluon"]): ("SM", "three gluons meet (the gluon's self-coupling)"),
    row_key(["gluon", "Q", "Qbar"]): ("SM", "a gluon turns the colour of a left quark"),
    row_key(["gluon", "u^c", "ubar(u)"]): ("SM", "a gluon turns the colour of a right up quark"),
    row_key(["gluon", "d^c", "dbar"]): ("SM", "a gluon turns the colour of a right down quark"),
    row_key(["W", "Q", "Qbar"]): ("SM", "the W turns a left down quark into a left up quark"),
    row_key(["W", "L", "Lbar"]): ("SM", "the W turns a left electron into a neutrino"),
    row_key(["Q", "u^c", "Lbar"]): ("SM, Higgs", "up-type mass corner Q u^c H_u (Lbar read as the Higgs)"),
    row_key(["Q", "d^c", "L"]): ("SM, Higgs", "down-type mass corner Q d^c H_d (L read as the Higgs); also a leptoquark corner if d^c is read as a colour triplet"),
    row_key(["L", "e^c", "L"]): ("SM, Higgs", "lepton mass corner L e^c H_d (one L read as the Higgs)"),
    row_key(["W", "X", "X"]): ("beyond", "the W meets the X (GUT gauge self-coupling)"),
    row_key(["gluon", "X", "X"]): ("beyond", "a gluon meets the X (GUT gauge self-coupling)"),
    row_key(["X", "X", "gluon"]): ("beyond", "GUT gauge self-coupling"),
    row_key(["X", "Q", "ubar(u)"]): ("beyond", "the X turns a quark into an antiquark: baryon number changes (proton decay)"),
    row_key(["X", "Q", "ebar"]): ("beyond", "the X turns a quark into a positron: leptoquark (proton decay)"),
    row_key(["X", "d^c", "Lbar"]): ("beyond", "the X turns a right down quark into a lepton: leptoquark"),
    row_key(["X", "L", "dbar"]): ("beyond", "leptoquark"),
    row_key(["nu^c/singlet", "nu^c/singlet", "nu^c/singlet"]): ("beyond", "three family bosons meet"),
    row_key(["nu^c/singlet", "Q", "Qbar"]): ("beyond", "a neutral family boson turns a left quark of one family into another (flavour-changing neutral corner)"),
    row_key(["nu^c/singlet", "u^c", "ubar(u)"]): ("beyond", "flavour-changing neutral corner (right up quarks)"),
    row_key(["nu^c/singlet", "e^c", "ebar"]): ("beyond", "flavour-changing neutral corner (right electrons)"),
    row_key(["nu^c/singlet", "d^c", "dbar"]): ("beyond", "flavour-changing neutral corner (right down quarks)"),
    row_key(["nu^c/singlet", "L", "Lbar"]): ("beyond", "flavour-changing neutral corner (left leptons)"),
    row_key(["Q", "Q", "dbar"]): ("beyond", "two quarks meet a colour-triplet: baryon number changes"),
    row_key(["u^c", "e^c", "dbar"]): ("beyond", "colour-triplet corner: baryon and lepton number change"),
    row_key(["u^c", "d^c", "d^c"]): ("beyond", "three right quarks: baryon number changes"),
}


_OLD_LEFT = {"e", "nu", "u", "d"}
_OLD_RIGHT = {"e^c", "nu^c", "u^c", "d^c"}
_QUARK = {"u", "d", "u^c", "d^c"}


def _old_status(key: tuple[str, ...]) -> tuple[str, str]:
    """Old labels: the Standard-Model status of a row by rules on its kinds (matter names, '-' the antiparticle)."""
    bos = [k for k in key if k.lstrip("-") not in _OLD_LEFT | _OLD_RIGHT]
    mat = [k.lstrip("-") for k in key if k.lstrip("-") in _OLD_LEFT | _OLD_RIGHT]
    if not mat:
        if bos == ["gluon"] * 3:
            return "SM", "three gluons meet"
        if sorted(bos) == ["Higgs_10_6", "Higgs_10_6", "W_boson"]:
            return "SM, Higgs", "the W meets two Higgs roots"
        return "beyond", "bosons beyond the Standard Model meet"
    b = bos[0]
    if b == "gluon":
        return ("SM", "a gluon turns a quark's colour") if all(m in _QUARK for m in mat) else ("beyond", "gluon on a lepton")
    if b == "W_boson":
        return ("SM", "the W turns one left fermion into its partner") if all(m in _OLD_LEFT for m in mat) else ("beyond", "W on a right fermion")
    if b == "Higgs_10_6":
        left = [m for m in mat if m in _OLD_LEFT]
        right = [m for m in mat if m in _OLD_RIGHT]
        same = len({m in _QUARK for m in mat}) == 1
        if len(left) == 1 and len(right) == 1 and same:
            return "SM, Higgs", "mass corner: a left and a right fermion meet the Higgs"
        return "beyond", "Higgs-shaped root with two left or two right fermions"
    if b == "room_carrier":
        return "beyond", "neutral family boson (flavour-changing neutral corner)"
    if b == "leptoquark_3_2":
        return "beyond", "leptoquark (proton decay)"
    return "beyond", "colour-triplet / (10, 6) root (baryon or lepton number changes)"


def compare(reading: str = "tick") -> list[tuple[tuple[str, ...], int, int, str, str]]:
    """Each row of the table beside the target: (kinds, count, same-family count, status, sentence)."""
    out: list[tuple[tuple[str, ...], int, int, str, str]] = []
    for key, row in sorted(table(reading).items(), key=lambda kv: -kv[1].count):
        status, text = SM_ROWS.get(key, ("unmapped", "")) if reading == "tick" else _old_status(key)
        out.append((key, row.count, row.same_family, status, text))
    return out


def meets(boson: str, reading: str = "tick") -> Counter[str]:
    """Which kinds a boson's roots meet (turn into something else)."""
    lab = LABELLERS[reading]
    c: Counter[str] = Counter()
    for t in triples():
        ls = [lab(r) for r in t]
        ks = [x.kind for x in ls]
        if boson in ks:
            i = ks.index(boson)
            for j, x in enumerate(ls):
                if j != i and x.kind != boson:
                    c[x.kind] += 1
    return c


def diagonal_rows() -> list[tuple[str, Fraction, Fraction]]:
    """The diagonal corners per kind: (kind, photon charge Q, Z charge T3 - (3/8) Q), tick's frame."""
    seen: dict[str, tuple[set[Fraction], set[Fraction]]] = defaultdict(lambda: (set(), set()))
    for r in ROOTS:
        lab = tick_frame_label(r)
        name = f"{lab.kind}(Q={lab.charge})"
        seen[name][0].add(lab.charge)
        seen[name][1].add(lab.T3 - Fraction(3, 8) * lab.charge)
    return [(k, min(v[0]), min(v[1])) if len(v[0]) == 1 and len(v[1]) == 1 else (k, Fraction(999), Fraction(999))
            for k, v in sorted(seen.items())]


def yukawa_families() -> dict[str, Counter[str]]:
    """Tick's frame: in each mass corner, do the two fermions (the root read as the Higgs left out) share a family?

    The ten (Q, u^c, e^c) carry one family a of five, the five-bar (d^c, L) a pair {b, c}. 'same' means equal labels
    (ten with ten), 'inside' that the ten's family lies in the five-bar's pair."""
    out: dict[str, Counter[str]] = defaultdict(Counter)
    plan = {row_key(["Q", "u^c", "Lbar"]): ("up", ("L", "Lbar")), row_key(["Q", "d^c", "L"]): ("down", ("L", "Lbar")),
            row_key(["L", "e^c", "L"]): ("lepton", ("L", "Lbar"))}
    for t in triples():
        ls = [tick_frame_label(r) for r in t]
        key = row_key([x.kind for x in ls])
        if key not in plan:
            continue
        name, higgs = plan[key]
        hs = [i for i, x in enumerate(ls) if x.kind in higgs]
        for h in hs[:1] if name != "lepton" else hs:
            f = [ls[i] for i in range(3) if i != h]
            g = [x.generation for x in f]
            if g[0][0] == "1" and g[1][0] == "1":
                out[name]["same" if g[0][1] == g[1][1] else "different"] += 1
            else:
                one = [x[1] for x in g if x[0] == "1"]
                two = [x[1] for x in g if x[0] == "2"]
                if one and two:
                    out[name]["inside" if one[0] in two[0] else "outside"] += 1
                else:
                    out[name]["pair-pair " + ("share" if set(two[0]) & set(two[1]) else "disjoint")] += 1
    return dict(out)
