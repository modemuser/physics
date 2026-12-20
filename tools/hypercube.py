"""Draw the cube of physics over the four base units, into site/hypercube/index.html.

    python tools/hypercube.py [--site site]

write(path) produces one self-contained page (inline script and style, no network); build_site(site_dir) wraps it
with the site navigation bar and theme toggle into <site_dir>/hypercube/index.html. The page has three views, one
radio group between them, and every coordinate and number comes from the package (physics.math.units through
physics.observer.si, physics.math.cube, physics.math.tree, physics.modem.modulation.mass_scale):
  * "bits", the page's first view: the tesseract over the base units (T, L, M, bit) (run 2769), read as duration,
    length, mass and the bit (the owner, 17 Dec: "I want the tesseract to be length, duration, mass, and bit"), drawn as the
    SI's: four axes, six rotation planes, the 4-D perspective. The tesseract [-1, 1]^4: its bit = 0 slice is the cube
    whose corners are D3's dual doubled (si.dual_shortest) and whose edge midpoints are D3's twelve roots
    (si.lattice_roots); the axes T, L, M doubled at +-2 e_i; the bit's axis is in the lattice (si.in_lattice), k_B at
    +-e_bit, the centres of the cells bit = +-1. Every law sits at bit = 0 (cube.in_bits: k_B leaves every law), a
    result shown inside it; every quantity of cube.QUANTITIES sits at its exponent vector, those with a bit (entropy,
    information, temperature as an energy per bit) off bit = 0. The yellow figure is the switches c, hbar, G, k_B, each
    on or off: 2^4 corners, the images of {0, 1}^4 under their vectors (si.root), the c-free ones at
    (0, cube.over_axes(switches, "bit")), named by views_sheet.OKUN (k_B off) and views_sheet.corners() (k_B on);
  * "SI", as the SI draws it: (T, L, M, Theta), the kelvin a base unit. The constants span D4; the corners (+-1/2)^4,
    doubled, in two classes of triality, the axes doubled, the 24 roots at the tesseract's square faces; laws at
    cube.LAWS with k_B. Six rotation planes; its cube of switches hbar, G, k_B at cube.over_axes;
  * "tick", from 0 and 1 (anchor #tick), a family tree, flat and 2-D, no tesseract (the owner, 17 Dec: "I have a simple
    picture like a tree in mind"; 18 Dec: "So first 0, and then the first distinction is a 1. And with 0 and 1, we have
    both the bit and the tick at the same time"): tree.tick_and_bit_tree to the generation where the last law is whole,
    the 0 on top, the 1 below it with its box (what sits in the cell tick^0 bit^0), the tick and the bit together
    below the 1, one row a generation, each node its cell read as a fraction (bit/tick, tick/bit, tick², tick·bit,
    1/tick) with its quantities and laws, each edge from its two parents with x or /; a wide row counts its unnamed
    nodes. The path tick, bit, area, mass is lit with
    its values in SI (si.tick_seconds, si.in_si; the proton through mass_scale, run 2778).
The bits and SI views have an invert button: the drawing moves into the switches' own basis (c, hbar/c, G/c^2, k_B),
the yellow figure square at the centre and ours around it, skewed by the inverse Gram matrix (invert()).
The page states each law that moves between the SI's frame and bits: its corner and place in each.

The lift of a law: a group hbar^a G^b k_B^d of the cube (c = 1) is taken with the power of c that makes each constant
a root or, over the bit, k_B its axis (si.C_POWER, si.SI_C_POWER). The constants' vectors have no T, so the group
lands in the hyperplane T = 0, at (0, cube.over_axes(group, frame)). The group is taken primitive with its first
nonzero exponent positive (as cube.positive_roots_filled), so a law and its inverse share a place.
"""
from __future__ import annotations

import argparse
import html
import json
import math
import pathlib
import re
import sys
from fractions import Fraction
from itertools import product

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src" / "python"))
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

from physics.observer.sheets import cheatsheet, views_sheet  # noqa: E402
from physics.math import cube, tree  # noqa: E402
from physics.observer import si      # noqa: E402
from site_words import sw, sw_html  # noqa: E402

OUT = ROOT / "site" / "hypercube" / "index.html"
FRAMES = {"bits": (si.AXES, "bit"), "SI": (si.SI_AXES, "SI")}     # view: (axes over units, frame of cube)
VIEWS = ("bits", "SI", "tick")
PLANES = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]          # both tesseracts: six rotation planes
SWITCHES = ("c", "hbar", "G", "k_B")                               # the bits view's yellow figure: 2^4 corners
AXIS_SYMBOL = {"T": "T", "L": "L", "M": "M", "Theta": "Θ", "bit": "bit"}
AXIS_WORD = {"T": "duration", "L": "length", "M": "mass", "bit": "bit"}
CONST_SYMBOL = {"hbar": "ħ", "G": "G", "k_B": "k_B", "c": "c"}
LAW_DISPLAY = {"Schroedinger": "Schrödinger", "Ampere": "Ampère", "alpha_G": "α_G"}
SUP = str.maketrans("0123456789-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁻")
CHARGE_LAWS = ("Coulomb", "Ampere", "von Klitzing")
PLACE_KIND = {"root": "root", "doubled axis": "axis", "origin": "origin", "neither": "between"}
PLACE_WORD = {"root": "on a root", "doubled axis": "on a doubled axis", "origin": "at the origin",
              "neither": "off the lattice"}
LADDER = (("tick", "time"), ("bit", "entropy"), ("length", "length"), ("mass", "mass"))   # step: its quantity


def _pow(sym: str, k: int) -> str:
    return sym if k == 1 else sym + str(k).translate(SUP)


def _ratio(num: list[str], den: list[str]) -> str:
    top = " ".join(num) or "1"
    if not den:
        return top
    bottom = den[0] if len(den) == 1 else "(" + " ".join(den) + ")"
    return f"{top}/{bottom}"


def exponents(v, axes: tuple = si.AXES) -> dict[str, Fraction]:
    """a vector over the axes as a product of powers of hbar, G, k_B, c (as si.to_standard, for any vector)"""
    inv = si._inverse(si._rows(axes))
    power = si.SI_C_POWER if axes == si.SI_AXES else si.C_POWER
    v = [Fraction(x) for x in v]
    coeffs = {n: sum(v[j] * inv[j][i] for j in range(4)) for i, n in enumerate(si.CONSTANTS)}
    out = {n: x for n, x in coeffs.items() if x and n != "c"}
    cpow = coeffs["c"] + sum(x * power[n] for n, x in out.items())
    if cpow:
        out["c"] = cpow
    return out


def monomial(v, axes: tuple = si.AXES) -> str:
    """the product of constants at v, with a square root where the exponents are halves"""
    e = exponents(v, axes)
    if any(x.denominator != 1 for x in e.values()):
        assert all((2 * x).denominator == 1 for x in e.values())
        return "√(" + monomial([2 * Fraction(x) for x in v], axes) + ")"
    order = ("hbar", "G", "k_B", "c")
    num = [_pow(CONST_SYMBOL[n], int(e[n])) for n in order if e.get(n, 0) > 0]
    den = [_pow(CONST_SYMBOL[n], -int(e[n])) for n in order if e.get(n, 0) < 0]
    return _ratio(num, den)


def units(v, axes: tuple = si.AXES) -> str:
    """the vector read as a unit over the axes"""
    num = [_pow(AXIS_SYMBOL[n], int(x)) for n, x in zip(axes, v) if x > 0]
    den = [_pow(AXIS_SYMBOL[n], -int(x)) for n, x in zip(axes, v) if x < 0]
    return _ratio(num, den)


def _ints(v) -> tuple[int, ...]:
    assert all(Fraction(x).denominator == 1 for x in v), v
    return tuple(int(x) for x in v)


def _groups(name: str, frame: str) -> list[tuple[int, int, int]]:
    """the law's groups (exponents of hbar, G, k_B): as written (the SI's frame) or in bits (cube.in_bits)"""
    return [e for e, _, _ in cube.in_bits(name)] if frame == "bit" else [e for e, _ in cube.LAWS[name]]


def law_place(name: str, view: str = "bits") -> list[tuple[int, int, int, int]]:
    """the places of a law's groups over the view's axes: primitive, first exponent positive, T = 0"""
    axes, frame = FRAMES[view]
    out = []
    for e in _groups(name, frame):
        p = cube.primitive(e)
        if any(p):
            p = p if next(x for x in p if x) > 0 else tuple(-x for x in p)
        assert sum(x * si.root(n, axes)[0] for x, n in zip(p, cube.AXES)) == 0      # the c-powers leave no time
        out.append((0,) + tuple(cube.over_axes(p, frame)))
    return out


def _shape(v) -> str:
    s = sorted(abs(x) for x in v)
    return "root" if s == [0, 0, 1, 1] else "axis" if s == [0, 0, 0, 2] else "origin" if not any(s) else "between"


def view(name: str) -> dict:
    """one view of the page: its points, edges, caps, figure of switches, equations and Planck units"""
    axes, frame = FRAMES[name]
    bits = name == "bits"
    sym = [AXIS_SYMBOL[a] for a in axes]
    words = [AXIS_WORD[a] for a in axes] if bits else sym
    points: list[dict] = []
    index: dict[tuple, int] = {}

    def add(v, kind, **kw) -> dict:
        v = _ints(v)
        p = {"id": len(points), "kind": kind, "v": list(v), "units": units(v, axes), "product": monomial(v, axes),
             "label": "", "names": [], "laws": [], "quantities": []}
        p.update(kw)
        points.append(p)
        index[(kind, v)] = p["id"]
        return p

    if bits:                                           # the tesseract [-1, 1]^4 over (T, L, M, bit)
        corners = [h for h in product((1, -1), repeat=4)]
        dual = {tuple(int(2 * x) for x in v) for v in si.dual_shortest(axes)}
        assert {h[:3] + (0,) for h in corners} == dual  # its bit = 0 slice: the cube of D3's dual, doubled
        for cls in ("even", "odd"):
            for h in (h for h in corners if (sum(x < 0 for x in h) % 2 == 0) == (cls == "even")):
                add(h, "corner-" + cls, names=[f"corner of the tesseract [−1, 1]⁴ ({cls} number of minus signs), "
                                               f"over a corner of D3's dual doubled, at bit {'+' if h[3] > 0 else '−'}1"])
    else:
        corners = [v for v in si.dual_shortest(axes) if sum(1 for x in v if x) > 1]
        for cls in ("even", "odd"):
            for h in sorted((v for v in corners if (sum(1 for x in v if x < 0) % 2 == 0) == (cls == "even")),
                            reverse=True):
                add([2 * x for x in h], "corner-" + cls,
                    names=[f"corner of D4's dual's shortest vectors, doubled ({cls} class of triality)"])
    for i, s in product(range(4), (1, -1)):
        u = tuple(s * int(i == j) for j in range(4))
        sign = "+" if s > 0 else "−"
        if si.in_lattice(u, axes):                         # the bit: an axis of the lattice itself, not doubled
            add(u, "bit", label=monomial(u, axes), constant=True,
                names=[f"the axis {sign}{sym[i]} is in the lattice: {sym[i]} = {monomial(u, axes)}, length one, "
                       "no square root; the centre of the tesseract's cell bit = " + sign + "1"])
            continue
        planck = monomial(u, axes)
        add([2 * x for x in u], "axis", label=sign + words[i],
            names=[f"axis {sign}{sym[i]}, doubled; the axis itself, {sign}{sym[i]} = {planck}, is in the dual only"])
    constants = {}
    for n in si.CONSTANTS:
        r = si.root(n, axes)
        constants[r] = constants[tuple(-x for x in r)] = n
    lattice = "D4" if name == "SI" else "D3 + Z"
    for r in sorted(si.lattice_roots(axes), reverse=True):
        is_const = r in constants
        add(r, "root", label=monomial(r, axes) if is_const else "", constant=is_const,
            names=[f"root of {lattice}" + (": a constant with its power of c" if is_const else "")])
    roots = set(si.lattice_roots(axes))

    cids = [p["id"] for p in points if p["kind"].startswith("corner")]
    edges = [[a, b] for k, a in enumerate(cids) for b in cids[k + 1:]
             if sum(x != y for x, y in zip(points[a]["v"], points[b]["v"])) == 1]
    for a, b in edges:
        m = tuple((x + y) // 2 for x, y in zip(points[a]["v"], points[b]["v"]))
        if m not in roots:
            add(m, "mid", names=["edge midpoint of the tesseract"])
    caps = [[index[("axis", tuple(p["v"]))], c] for p in points if p["kind"] == "axis"
            for c in cids if sum(x * y for x, y in zip(points[c]["v"], p["v"])) == 2]

    between = []
    for law in cube.LAWS:
        for v in law_place(law, name):
            kind = _shape(v)
            if kind in ("between", "origin") and (kind, v) not in index:
                add(v, kind, names=["no constant: pure counting" if kind == "origin" else
                                    "corner law on no root and no doubled axis" if cube.is_corner_law(law, frame == "bit")
                                    else "in-between law: a group with an exponent beyond 1"])
            p = points[index[(kind, v)]]
            if law not in p["laws"]:
                p["laws"].append(law)
            if kind == "between" and law not in between:
                between.append(law)
        assert PLACE_KIND[cube.place_on_axes(law, frame, bits=frame == "bit")] in {_shape(v) for v in law_place(law, name)}

    hbar_root = si.root("hbar", axes)
    assert si.charge_squared_root() == hbar_root
    alpha = si.pure_numbers(("e", "eps_0", "hbar", "c"))
    assert alpha == [{"e": 2, "eps_0": -1, "hbar": -1, "c": -1}], alpha
    ph = points[index[("root", hbar_root)]]
    ph["alpha"] = "α"
    ph["names"].append("e²/ε₀ sits here too (charge squared, with its power of c): e²/(4π ε₀) = α ħ c")
    assert all(law in ph["laws"] for law in CHARGE_LAWS)

    if bits:                                           # the quantities at their exponent vectors over (T, L, M, bit)
        at = {}
        for p in points:
            at.setdefault(tuple(p["v"]), p)
        for q, e in cube.QUANTITIES.items():
            v = tuple(dict(zip(cube.UNITS, e))[a] for a in axes)
            p = at.get(v) or add(v, "quantity", names=[])
            at[v] = p
            p["quantities"].append(q)
        # the yellow figure: c, hbar, G, k_B switched on or off, the image of {0, 1}^4 under their vectors
        named = {c.u: c.names for c in views_sheet.corners()}
        for s in product((0, 1), repeat=4):
            v = tuple(sum(x * si.root(n, axes)[i] for x, n in zip(s, SWITCHES)) for i in range(4))
            c = si.root("c", axes)
            assert v == tuple(s[0] * c[i] + w for i, w in enumerate((0,) + tuple(cube.over_axes(s[1:], frame))))
            u = tuple(x - 1 for x in s)
            word = views_sheet.OKUN[u] if not s[3] else " / ".join(named[u])
            label = " ".join(CONST_SYMBOL[n] for x, n in zip(s, SWITCHES) if x) or word
            add(v, "switch", label=label, key=" ".join(n for x, n in zip(s, SWITCHES) if x), word=word, s=list(s),
                names=[f"corner of the cube of physics: {word}" if word else "corner of the cube of physics",
                       "the image of the switches c, ħ/c, G/c², k_B"])
    else:
        for key, (word, _tex) in cheatsheet.CUBE_CORNERS.items():
            switched = set(key.split()) - {"c"}
            s = tuple(int(a in switched) for a in cube.AXES)
            label = " ".join(CONST_SYMBOL[a] for a in cube.AXES if a in switched) or "c = 1"
            add((0,) + tuple(cube.over_axes(s, frame)), "switch", label=label, key=key, word=word, s=list(s),
                names=[f"corner of the cube of switches: {word}",
                       f"the image of the switches under cube.over_axes ({frame})"])
    sws = [p for p in points if p["kind"] == "switch"]
    switch_edges = [[a["id"], b["id"]] for k, a in enumerate(sws) for b in sws[k + 1:]
                    if sum(x != y for x, y in zip(a["s"], b["s"])) == 1]

    out_inv = invert(points, axes)
    equations = [f"{monomial(si.root(n, axes), axes)} = {units(si.root(n, axes), axes)}" for n in si.CONSTANTS]
    planck = [f"{AXIS_SYMBOL[n]} = {monomial([int(n == m) for m in axes], axes)}" for n in axes]
    layers = {"corner-even": "corners, even class", "corner-odd": "corners, odd class", "axis": "axes (doubled)",
              "root": "constants", "laws": "laws", "between": "in-between laws", "mid": "edge midpoints",
              "caps": "caps" if bits else "24-cell caps", "switch": "cube of physics" if bits else "cube of switches",
              "edges": "tesseract edges"}
    if bits:
        layers["quantities"] = "quantities"
    counts = {k: sum(p["kind"] == k for p in points) for k in
              ("corner-even", "corner-odd", "axis", "bit", "root", "mid", "origin", "between", "switch", "quantity")}
    out = {"frame": name, "axes": words, "sym": sym, "dims": 4, "planes": PLANES,
           "points": points, "edges": edges, "caps": caps, "switch_edges": switch_edges,
           "equations": equations, "planck": planck, "between": between, "layers": layers, "counts": counts,
           "key": _key(name, counts), "invert": out_inv}
    if bits:                                           # the slice bit = 0, where every law sits: the cube of D3's dual
        mids = [p for p in points if p["kind"] == "mid" and p["v"][3] == 0]
        out["slice"] = [[a["id"], b["id"]] for k, a in enumerate(mids) for b in mids[k + 1:]
                        if sum(x != y for x, y in zip(a["v"], b["v"])) == 1]
        out["slice_label"] = sw("hc.slice")
        out["gram"] = [[sum(x * y for x, y in zip(si.root(m, axes), si.root(n, axes))) for n in SWITCHES]
                       for m in SWITCHES]
    return out


def invert(points: list[dict], axes: tuple) -> dict:
    """the switches' own basis (the owner, 17 Dec: "an invert button that puts the yellow tesseract nicely ordered in the
    center and our nicely ordered cube around it"): every point v = sum_i s_i root_i (c, hbar/c, G/c^2, k_B, si.root)
    gets w = s - centre, the centre the yellow figure's own, so the yellow corners are {-1/2, 1/2}^4 (in the SI's frame,
    where c stays on, {0} x {-1/2, 1/2}^3). The switches' Gram matrix is not the identity: drawn in w, ours carries
    its inverse, the skew the yellow figure had before."""
    inv = si._inverse([[Fraction(x) for x in si.root(n, axes)] for n in SWITCHES])
    coords = lambda v: [sum(Fraction(v[j]) * inv[j][i] for j in range(4)) for i in range(4)]
    yellow = [coords(p["v"]) for p in points if p["kind"] == "switch"]
    centre = [sum(y[i] for y in yellow) / len(yellow) for i in range(4)]
    for p in points:
        s = coords(p["v"])
        assert [sum(s[i] * si.root(n, axes)[j] for i, n in enumerate(SWITCHES)) for j in range(4)] == list(p["v"])
        p["w"] = [float(x - c) for x, c in zip(s, centre)]
    gram = [[Fraction(sum(x * y for x, y in zip(si.root(m, axes), si.root(n, axes)))) for n in SWITCHES]
            for m in SWITCHES]
    ours = si._inverse(gram)
    return {"basis": list(SWITCHES), "sym": [monomial(si.root(n, axes), axes) for n in SWITCHES],
            "centre": [float(x) for x in centre], "gram": [[int(x) for x in r] for r in gram],
            "gram_ours": [[str(x) for x in r] for r in ours]}


def _sup(base: str, x) -> str:
    """base^{x} for the canvas and the tooltips, the minus as a minus sign"""
    return f"{base}^{{{str(x).replace('-', '−')}}}"


def _alpha_G() -> tuple[float, float]:
    """the gravitational coupling as the proton reads it, and bare (the machine's 2^-127 at the hinge), as run 2778's
    targets compute them (physics.tests.modem.modulation.test_mass_scale)"""
    from physics.tests.modem.modulation.test_mass_scale import _alpha_G_bare, _alpha_G_read
    return _alpha_G_read(), float(_alpha_G_bare())


def ladder() -> list[dict]:
    """the ladder from the tick (the owner, 17 Dec: "from just ticks to bits, and then to length, which is a tick as well,
    and to mass"): each step's place in the bits tesseract (its quantity's exponent vector), its formula, its
    generation in the tree of the tick and the bit (run 2778) and its value in SI from the package"""
    from physics.data import codata
    from physics.modem.modulation import mass_scale
    gen = {n.cell: n.generation for n in tree.tick_and_bit_tree(TREE_DEPTH)}
    g = lambda q: gen[cube.over_tick_and_bit(q)]
    read, bare = _alpha_G()
    per_bit = float(cube.horizon_area_per_nat()) * math.log(2)
    values = {
        "tick": {"formula": "t_P = √(ħG/c⁵)", "value": si.tick_seconds(), "unit": "s",
                 "says": "one step of time; its powers are the duration axis"},
        "bit": {"formula": "k_B ln 2; one bit of horizon = 4 ln 2 (c·tick)²", "value": si.in_si("bit"), "unit": "J/K",
                "says": "a tick carrying a bit; on a horizon a bit is an area",
                "area_ticks": per_bit, "area_m2": per_bit * si.in_si("L") ** 2, "area_generation": g("area")},
        "length": {"formula": "c·tick", "value": si.in_si("L"), "unit": "m",
                   "says": "one link a tick: a length is a tick as well"},
        "mass": {"formula": "m_P = √(ħc/G); m_p = m_P √α_G", "value": si.in_si("M"), "unit": "kg",
                 "says": "1/tick, one over the tick: the Planck mass; the proton through gravity's coupling",
                 "alpha_G": read, "alpha_G_bare": bare,
                 "proton": si.in_si("M") * mass_scale.body_over_planck(read),
                 "proton_bare": si.in_si("M") * mass_scale.body_over_planck(bare),
                 "proton_codata": codata.value("proton mass")[0]},
    }
    out = []
    for step, q in LADDER:
        v = [dict(zip(cube.UNITS, cube.QUANTITIES[q]))[a] for a in si.AXES]
        out.append({"step": step, "quantity": q, "v": v, "generation": g(q), **values[step]})
    return out


TREE_DEPTH = 5                     # the generation where the last law (Hawking's luminosity) is whole; 4 when the tick
                                   # was the root, one more since the 0 and the 1 come first (18 Dec)
ROW_SHOW_ALL = 6                   # a row of at most this many nodes shows them all; a wider one counts its unnamed
BOX_W, GAP, ROW_GAP, PAD = 150, 14, 46, 16
FONT = {"cell": (13, 17), "note": (10.5, 13.5), "q": (11, 14), "law": (10, 12.5), "val": (10.5, 13.5)}  # size, line height
CHAR_W = {"cell": 7.6, "note": 6.0, "q": 6.2, "law": 5.5, "val": 6.0}          # a wide average, to wrap safely
OP_SIGN = {"times": "×", "over": "÷"}
TREE_STEPS = {(1, 0): "tick", (0, 1): "bit", (2, 0): "area", (-1, 0): "mass"}


def cell_text(cell) -> str:
    """tick^a bit^k as math that reads (the owner, 18 Dec: "Tick over bit, bit over tick"): a product over a product,
    tick, bit, tick², tick·bit, tick/bit, bit/tick, 1/tick, 1/(tick·bit); 1 for tick⁰ bit⁰ and 0 for the root, no cell;
    an exponent only for a power"""
    if cell == tree.ZERO:
        return "0"
    part = lambda name, x: name if x == 1 else name + str(x).translate(SUP)
    up = "·".join(part(n, x) for n, x in zip(("tick", "bit"), cell) if x > 0)
    down = [part(n, -x) for n, x in zip(("tick", "bit"), cell) if x < 0]
    if not down:
        return up or "1"
    return f"{up or '1'}/{down[0] if len(down) == 1 else '(' + '·'.join(down) + ')'}"


def _data_cell(cell) -> str:
    """a cell as the page's data-cell attribute: "1,0" for the tick, "0,0" for the 1, "" for the 0"""
    return ",".join(str(x) for x in cell)


def _wrap(text: str, kind: str, width: float = BOX_W - 14) -> list[str]:
    n = max(8, int(width / CHAR_W[kind]))
    lines, cur = [], ""
    for word in text.split(" "):
        if cur and len(cur) + 1 + len(word) > n:
            lines.append(cur)
            cur = word
        else:
            cur = (cur + " " + word).strip()
    return lines + ([cur] if cur else [])


def _sci_text(x: float, unit: str, digits: int = 4) -> str:
    m, e = f"{x:.{digits - 1}e}".split("e")
    return f"{m} × 10{str(int(e)).translate(SUP)} {unit}"


def _path_values(steps: dict) -> dict[tuple, tuple[list[dict], list[str]]]:
    """the lit nodes' values (from the ladder: CODATA through the package) and the lines that print them"""
    t, b, L, m = steps["tick"], steps["bit"], steps["length"], steps["mass"]
    return {
        (1, 0): ([{"name": "t_P", "value": t["value"], "unit": "s"}, {"name": "c·tick", "value": L["value"], "unit": "m"}],
                 [f"t_P = {_sci_text(t['value'], 's')}", "length c·tick", f"= {_sci_text(L['value'], 'm')}"]),
        (0, 1): ([{"name": "k_B ln 2", "value": b["value"], "unit": "J/K"}],
                 ["k_B ln 2", f"= {_sci_text(b['value'], 'J/K')}"]),
        (2, 0): ([{"name": "one bit of horizon", "value": b["area_m2"], "unit": "m²"}],
                 ["one bit of horizon:", "4 ln 2 (c·tick)² =", _sci_text(b["area_m2"], "m²")]),
        (-1, 0): ([{"name": "m_P", "value": m["value"], "unit": "kg"}, {"name": "m_p", "value": m["proton"], "unit": "kg"}],
                  [f"m_P = {_sci_text(m['value'], 'kg')}", "proton m_p = m_P √α_G", f"= {_sci_text(m['proton'], 'kg', 6)}"]),
    }


def tree_layout(steps: list[dict]) -> dict:
    """tree.tick_and_bit_tree to TREE_DEPTH drawn flat: the 0 on top, the 1 below it, the tick and the bit together
    below the 1, then one row a generation. A row of at most ROW_SHOW_ALL nodes shows them all; a wider one shows its
    named nodes (a quantity or a law there) and counts the rest. Each node is a box with its cell, its quantities, its
    laws (the 0 says it is nothing, the 1 that its box holds what follows); each edge runs from a parent to the node's
    operation (× or ÷), which sits just above it, and a root's branches (the 1 of the 0, the tick and the bit of the 1)
    are dashed; the path tick, bit, area, mass is lit with its values."""
    laws_at = tree.first_generation_of_laws(TREE_DEPTH)
    assert max(max(laws_at.values()), tree.first_generation_of_quantities(TREE_DEPTH)["mass"]) == TREE_DEPTH
    nodes = tree.tick_and_bit_tree(TREE_DEPTH)
    values = _path_values({x["step"]: x for x in steps})
    named = lambda n: bool(n.quantities or n.laws)
    rows: list[list] = []
    for g in range(TREE_DEPTH + 1):
        row = sorted((n for n in nodes if n.generation == g), key=lambda n: (n.cell != tree.TICK, n.cell))
        shown = row if len(row) <= ROW_SHOW_ALL else [n for n in row if named(n)]
        rest = [n for n in row if n not in shown]
        rows.append([("node", n) for n in shown] + ([("rest", rest)] if rest else []))

    def lines(kind, item) -> list[list[str]]:
        if kind == "rest":
            return [["q", sw("hc.unnamed", n=len(item))]]
        out = [["cell", cell_text(item.cell)]]
        if item.cell == tree.ZERO:
            out += [["note", x] for x in _wrap(sw("hc.zero"), "note")]
        if item.cell == tree.ONE:
            out += [["note", x] for x in _wrap(sw("hc.one_box"), "note")]
        if item.quantities:
            out += [["q", x] for x in _wrap(", ".join(item.quantities), "q")]
        if item.laws:
            out += [["law", x] for x in _wrap(", ".join(LAW_DISPLAY.get(x, x) for x in item.laws), "law")]
        if item.cell in values:
            out += [["val", x] for x in values[item.cell][1]]
        return out

    widths = [len(r) * BOX_W + (len(r) - 1) * GAP for r in rows]
    W = max(widths) + 2 * PAD
    out_nodes, collapsed, y = [], [], PAD
    for g, row in enumerate(rows):
        boxes = [(kind, item, lines(kind, item)) for kind, item in row]
        h_row = max(10 + sum(FONT[k][1] for k, _ in ls) for _, _, ls in boxes)
        x0 = (W - widths[g]) / 2
        for i, (kind, item, ls) in enumerate(boxes):
            x = x0 + i * (BOX_W + GAP)
            h = 10 + sum(FONT[k][1] for k, _ in ls)
            if kind == "rest":
                collapsed.append({"generation": g, "count": len(item), "cells": [list(n.cell) for n in item],
                                  "x": x, "y": y, "w": BOX_W, "h": h, "lines": ls})
                continue
            n = item
            d = {"cell": list(n.cell), "generation": n.generation,
                 "parents": None if n.parents is None else [list(n.parents[0]), list(n.parents[1]), n.parents[2]],
                 "branch_of": None if n.branch_of is None else list(n.branch_of),
                 "quantities": list(n.quantities), "laws": list(n.laws), "text": cell_text(n.cell),
                 "x": x, "y": y, "w": BOX_W, "h": h, "lines": ls, "path": n.cell in TREE_STEPS}
            if n.cell in TREE_STEPS:
                d["step"] = TREE_STEPS[n.cell]
                d["values"] = values[n.cell][0]
            out_nodes.append(d)
        y += h_row + ROW_GAP
    at = {tuple(n["cell"]): n for n in out_nodes}
    edges = []
    for n in out_nodes:
        if not n["parents"]:
            continue
        l, r, op = n["parents"]
        for par in ([l] if l == r else [l, r]):
            assert tuple(par) in at, (n["cell"], par)
            edges.append({"from": par, "to": n["cell"], "op": op, "path": n["path"] and at[tuple(par)]["path"]})
    branches = [{"from": n["branch_of"], "to": n["cell"]} for n in out_nodes if n["branch_of"] is not None]
    return {"depth": TREE_DEPTH, "nodes": out_nodes, "collapsed": collapsed, "edges": edges,
            "branches": branches, "width": W, "height": y - ROW_GAP + PAD}


def tree_svg(t: dict) -> str:
    """the tree as one flat SVG: edges under, operations and boxes over"""
    e = lambda x: html.escape(str(x), quote=True)
    at = {tuple(n["cell"]): n for n in t["nodes"]}
    out = [f'<svg id="tree" viewBox="0 0 {t["width"]:g} {t["height"]:g}" width="{t["width"]:g}" '
           f'height="{t["height"]:g}" role="img" aria-label="{e(sw("hc.view_tick"))}">']
    op_y = lambda n: n["y"] - 20                         # the operation's pill sits just above its node
    for br in t["branches"]:                             # the roots' branches: the 1 of the 0, the tick and the bit of the 1
        a, b = at[tuple(br["from"])], at[tuple(br["to"])]
        out.append(f'<line class="branch" data-from="{_data_cell(a["cell"])}" data-to="{_data_cell(b["cell"])}" '
                   f'x1="{a["x"] + BOX_W / 2:g}" y1="{a["y"] + a["h"]:g}" x2="{b["x"] + BOX_W / 2:g}" y2="{b["y"]:g}"/>')
    for ed in t["edges"]:
        a, b = at[tuple(ed["from"])], at[tuple(ed["to"])]
        out.append(f'<line class="edge{" path" if ed["path"] else ""}" data-from="{a["cell"][0]},{a["cell"][1]}" '
                   f'data-to="{b["cell"][0]},{b["cell"][1]}" data-op="{ed["op"]}" x1="{a["x"] + BOX_W / 2:g}" '
                   f'y1="{a["y"] + a["h"]:g}" x2="{b["x"] + BOX_W / 2:g}" y2="{op_y(b):g}"/>')
    for n in t["nodes"]:
        if not n["parents"]:
            continue
        l, r, op = n["parents"]
        label = f"{cell_text(l)} {OP_SIGN[op]} {cell_text(r)}"
        w = len(label) * 6.2 + 12
        cx, cy = n["x"] + BOX_W / 2, op_y(n)
        out.append(f'<g class="op{" path" if n["path"] else ""}" data-to="{n["cell"][0]},{n["cell"][1]}" data-op="{op}">'
                   f'<line x1="{cx:g}" y1="{cy:g}" x2="{cx:g}" y2="{n["y"]:g}"/>'
                   f'<rect x="{cx - w / 2:g}" y="{cy - 8:g}" width="{w:g}" height="16" rx="8"/>'
                   f'<text x="{cx:g}" y="{cy + 4:g}" text-anchor="middle">{e(label)}</text></g>')

    def body(lines, x, y) -> list[str]:
        out, yy = [], y + 6
        for kind, text in lines:
            size, lh = FONT[kind]
            yy += lh
            out.append(f'<text class="{kind}" x="{x + 7:g}" y="{yy - (lh - size) / 2 - 2:g}">{e(text)}</text>')
        return out

    for n in t["nodes"]:
        c = _data_cell(n["cell"])
        tip = "; ".join([n["text"]] + n["quantities"] + [LAW_DISPLAY.get(x, x) for x in n["laws"]])
        step = f' data-step="{n["step"]}"' if n.get("step") else ""
        out.append(f'<g class="node{" path" if n["path"] else ""}" data-cell="{c}" data-generation="{n["generation"]}"'
                   f'{step}><title>{e(tip)}</title>'
                   f'<rect x="{n["x"]:g}" y="{n["y"]:g}" width="{n["w"]:g}" height="{n["h"]:g}" rx="5"/>'
                   + "".join(body(n["lines"], n["x"], n["y"])) + "</g>")
    for k in t["collapsed"]:
        tip = ", ".join(cell_text(c) for c in k["cells"])
        out.append(f'<g class="unnamed" data-generation="{k["generation"]}" data-count="{k["count"]}">'
                   f'<title>{e(tip)}</title><rect x="{k["x"]:g}" y="{k["y"]:g}" width="{k["w"]:g}" '
                   f'height="{k["h"]:g}" rx="5"/>' + "".join(body(k["lines"], k["x"], k["y"])) + "</g>")
    for g in range(t["depth"] + 1):
        ys = [n["y"] for n in t["nodes"] if n["generation"] == g] or [k["y"] for k in t["collapsed"] if k["generation"] == g]
        out.append(f'<text class="gen" x="4" y="{ys[0] + 14:g}">{g}</text>')
    out.append("</svg>")
    return "".join(out)


def tick_view(bits: dict) -> dict:
    """from 0 and 1, a family tree (the owner, 17 Dec: "I have a simple picture like a tree in mind"; 18 Dec: "So first 0,
    and then the first distinction is a 1"): flat and 2-D, no tesseract; the ladder's values light the path tick, bit,
    area, mass"""
    steps = ladder()
    key = [["--ladder", "the path from the tick: the bit, the area, the mass, with their values"],
           ["--ladder", "dashed: a branch, the 1 of the 0, the tick and the bit of the 1"],
           ["--muted", "× a product, ÷ a quotient of the two parents, just above each node"],
           ["--faint", "the rest of a wide row, counted: cells no quantity or law names"]]
    return {"frame": "tick", "axes": [], "sym": [], "dims": 0, "planes": [], "points": [], "edges": [], "caps": [],
            "switch_edges": [], "layers": {}, "counts": {}, "key": key, "ladder": steps, "tree": tree_layout(steps)}


def _key(name: str, c: dict) -> list[list[str]]:
    if name == "SI":
        return [["--even", f"{c['corner-even']} corners (±1,±1,±1,±1), even number of minus signs"],
                ["--odd", f"{c['corner-odd']} corners, odd number of minus signs"],
                ["--axis", f"{c['axis']} axes, doubled, at ±2e<sub>i</sub>"],
                ["--root", f"{c['root']} roots ±e<sub>i</sub>±e<sub>j</sub>: the square faces; the constants labelled"],
                ["--law", "a ring: laws sit there (names beside)"], ["--alpha", "α: charge on ħ's root"],
                ["--between", f"{c['between']} in-between places, off the lattice"],
                ["--mid", f"{c['mid']} edge midpoints"],
                ["--switch", f"{c['switch']} corners of the cube of switches (standard view)"]]
    return [["--even", f"{c['corner-even']} corners (±1,±1,±1,±1) over (duration, length, mass, bit), even number of "
                       "minus signs"],
            ["--odd", f"{c['corner-odd']} corners, odd number of minus signs"],
            ["--axis", f"{c['axis']} axes duration, length, mass, doubled, at ±2e<sub>i</sub>"],
            ["--bit", f"{c['bit']} ends of the bit's axis, ±e<sub>bit</sub>: k<sub>B</sub>, the centres of the cells "
                      "bit = ±1"],
            ["--root", f"{c['root']} roots ±e<sub>i</sub>±e<sub>j</sub> at bit = 0: the square faces; the constants "
                       "labelled"],
            ["--law", "a ring: laws sit there (names beside), all at bit = 0; the origin is pure counting"],
            ["--alpha", "α: charge on ħ's root"],
            ["--between", f"{c['between']} in-between place, off the lattice"],
            ["--bit", "quantities with a bit, off bit = 0 (names beside)"],
            ["--switch", f"{c['switch']} corners of the cube of physics, c, ħ, G, k<sub>B</sub> on or off"]]


def _corner_name(s) -> str:
    return " ".join(CONST_SYMBOL[a] for a, x in zip(cube.AXES, s) if x) or "1"


def moves() -> list[dict]:
    """each law whose corner changes when written in bits: its corner and place in the SI's frame and in bits, and
    its powers of ln 2 (k_B^n -> (ln 2)^-n)"""
    out = []
    for n in cube.LAWS:
        if cube.corner(n) == cube.corner(n, bits=True):
            continue
        out.append({"law": n,
                    "si": {"corner": _corner_name(cube.corner(n)), "place": cube.place_on_axes(n, "SI"),
                           "v": [list(v) for v in law_place(n, "SI")]},
                    "bits": {"corner": _corner_name(cube.corner(n, bits=True)),
                             "place": cube.place_on_axes(n, "bit", bits=True), "v": [list(v) for v in law_place(n, "bits")]},
                    "ln2": [g for _, _, g in cube.in_bits(n)]})
    return out


def data() -> dict:
    views = {v: view(v) for v in FRAMES}
    views["tick"] = tick_view(views["bits"])
    assert tuple(views) == VIEWS
    return {"open": "bits", "views": views, "moves": moves(), "law_display": LAW_DISPLAY}


def _moves_table(d: dict) -> str:
    def cell(m: dict) -> str:
        c = "pure counting, no constant" if m["corner"] == "1" else m["corner"].replace("k_B", "k<sub>B</sub>")
        return f"{c}, {PLACE_WORD[m['place']]}"

    rows = ["<tr><th>law</th><th>in the SI's frame</th><th>in bits</th><th>k<sub>B</sub> becomes</th></tr>"]
    for m in d["moves"]:
        name = d["law_display"].get(m["law"], m["law"]).replace("-", "–").replace("α_G", "α<sub>G</sub>")
        ln2 = ", ".join(f"(ln 2)<sup>{'−' if g < 0 else ''}{abs(g)}</sup>" for g in m["ln2"] if g) or "1"
        rows.append(f"<tr><td>{name}</td><td>{cell(m['si'])}</td><td>{cell(m['bits'])}</td><td>{ln2}</td></tr>")
    return '<table id="moves">' + "".join(rows) + "</table>"


def _sci(x: float, unit: str, digits: int = 4) -> str:
    """x as a × 10^n with the unit, for the captions"""
    m, e = f"{x:.{digits - 1}e}".split("e")
    return f"{m} × 10<sup>{str(int(e)).replace('-', '−')}</sup> {unit}"


def _formula(f: str) -> str:
    return html.escape(f, quote=False).replace("k_B", "k<sub>B</sub>").replace("m_P", "m<sub>P</sub>") \
        .replace("m_p", "m<sub>p</sub>").replace("t_P", "t<sub>P</sub>").replace("α_G", "α<sub>G</sub>")


def _ladder_html(d: dict) -> str:
    rows = []
    for k, s in enumerate(d["views"]["tick"]["ladder"], 1):
        value = _sci(s["value"], s["unit"])
        more = ""
        if s["step"] == "bit":
            more = (f"; one bit of horizon is {s['area_ticks']:.4f} (c·tick)², {_sci(s['area_m2'], 'm²')} "
                    f"(the area, generation {s['area_generation']})")
        if s["step"] == "mass":
            more = (f"; the proton, m<sub>P</sub> √α<sub>G</sub> with α<sub>G</sub> as the proton reads the machine's "
                    f"2<sup>−127</sup>: {_sci(s['proton'], 'kg', 6)} (CODATA {_sci(s['proton_codata'], 'kg', 6)}; "
                    f"the bare 2<sup>−127</sup> gives {_sci(s['proton_bare'], 'kg')})")
        cell = {"tick": "1,0", "bit": "0,1", "length": "1,0", "mass": "-1,0"}[s["step"]]
        rows.append(f'<li data-step="{s["step"]}" data-cell="{cell}"><b>{s["step"]}</b> (generation {s["generation"]}): '
                    f'<span class="eq">{_formula(s["formula"])}</span> = {value}{more}. '
                    f'<span class="muted">{html.escape(s["says"], quote=False)}.</span></li>')
    return '<ol id="ladder">' + "".join(rows) + "</ol>"


def _cap(key: str, **values) -> str:
    return html.escape(sw(key, **values), quote=False).replace("k_B", "k<sub>B</sub>")


def _roots() -> dict[str, str]:
    """the tree's 0 and 1, as the site words write them"""
    return {"zero": cell_text(tree.ZERO), "one": cell_text(tree.ONE)}


def _matrix(m) -> str:
    return "(" + "; ".join(" ".join(str(x).replace("-", "−") for x in r) for r in m) + ")"


def render(d: dict) -> str:
    from site_common import site_wrap_css
    blob = json.dumps(d, ensure_ascii=False).replace("</", "<\\/")
    sub = lambda xs: ", &nbsp; ".join(e.replace("k_B", "k<sub>B</sub>") for e in xs)
    g = d["views"]["bits"]["gram"]
    b = d["views"]["bits"]
    off = sorted({q for p in b["points"] if p["v"][3] for q in p["quantities"]})
    rep = {"%%DATA%%": blob, "%%EQ_BITS%%": sub(b["equations"]),
           "%%PLANCK_BITS%%": sub(b["planck"]), "%%EQ_SI%%": sub(d["views"]["SI"]["equations"]),
           "%%PLANCK_SI%%": sub(d["views"]["SI"]["planck"]), "%%MOVES%%": _moves_table(d),
           "%%GRAM_BITS%%": "(" + "; ".join(" ".join(str(x) for x in r) for r in g) + ")",
           "%%VIEW_BITS%%": sw_html("hc.view_bits"), "%%VIEW_SI%%": sw_html("hc.view_si"),
           "%%VIEW_TICK%%": sw_html("hc.view_tick"), "%%CAP_BITS%%": _cap("hc.cap_bits"),
           "%%CAP_TICK%%": _cap("hc.cap_tick", **_roots()), "%%LADDER%%": _ladder_html(d),
           "%%H1_TICK%%": sw_html("hc.h1_tick", **_roots()).replace("&#x27;", "'"),
           "%%LEAD%%": sw_html("lead.cube"),
           "%%TICK_ROOTS%%": _cap("hc.tick_roots", **_roots()), "%%TICK_PAIR%%": _cap("hc.tick_pair", **_roots()),
           "%%TICK_GROWS%%": _cap("hc.tick_grows"),
           "%%TICK_CELLS%%": _cap("hc.tick_cells", area=cell_text((2, 0)), mass=cell_text((-1, 0))),
           "%%TICK_LAST%%": _cap("hc.tick_last", depth=d["views"]["tick"]["tree"]["depth"]),
           "%%OFF_BIT%%": ", ".join(off), "%%ORIGIN%%": html.escape(views_sheet.OKUN[(-1, -1, -1, -1)]),
           "%%SITE_WRAP%%": site_wrap_css(), "%%TREE%%": tree_svg(d["views"]["tick"]["tree"]),
           "%%INVERT%%": sw_html("hc.invert"), "%%INVERT_CAP%%": _cap("hc.invert_cap"),
           "%%INVERT_HONEST%%": _cap("hc.invert_honest"),
           "%%GRAM_SI%%": _matrix(d["views"]["SI"]["invert"]["gram"]),
           "%%GRAM_OURS_BITS%%": _matrix(b["invert"]["gram_ours"]),
           "%%GRAM_OURS_SI%%": _matrix(d["views"]["SI"]["invert"]["gram_ours"]),
           "%%WHY_FOUR%%": _cap("hc.why_four"),
           "%%WHY_TWO%%": re.sub(r"\^(\w)", r"<sup>\1</sup>", _cap("hc.why_two"))}
    out = TEMPLATE
    for k, v in rep.items():
        out = out.replace(k, v)
    return out


def write(path: pathlib.Path = OUT) -> pathlib.Path:
    path = pathlib.Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(render(data()), encoding="utf-8")
    return path


def _follow_site_theme(raw: str) -> str:
    """A page whose palette follows only the system theme (@media (prefers-color-scheme: dark) { :root { ... } }) made
    to follow the site's theme button as well: data-theme on <html> wins over the system."""
    m = re.search(r"@media \(prefers-color-scheme: dark\) \{\s*:root \{(.*?)\}\s*\}", raw, re.S)
    if not m:
        return raw
    dark = m.group(1)
    rule = ("@media (prefers-color-scheme: dark) {\n  :root:not([data-theme=\"light\"]) {" + dark + "}\n}\n"
            ":root[data-theme=\"dark\"] {" + dark + "}")
    return raw[:m.start()] + rule + raw[m.end():]


def render_site(d: dict) -> str:
    tools_dir = str(pathlib.Path(__file__).resolve().parent)
    if tools_dir not in sys.path:
        sys.path.insert(0, tools_dir)
    from site_common import SITE_TITLE, insert_site_nav, section_line  # noqa: E402

    raw = render(d)
    if SITE_TITLE not in raw:
        raw = re.sub(
            r"<title>(.*?)</title>",
            lambda m: f"<title>{m.group(1)} — {html.escape(SITE_TITLE)}</title>",
            raw,
            count=1,
        )
    subbar = section_line("tools", "hypercube", prefix="../")
    return insert_site_nav(_follow_site_theme(raw), active="tools", prefix="../", subbar=subbar)


def build_site(site_dir: pathlib.Path | str = ROOT / "site", d: dict | None = None) -> pathlib.Path:
    out = pathlib.Path(site_dir) / "hypercube" / "index.html"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(render_site(data() if d is None else d), encoding="utf-8")
    return out


TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>The cube of physics as a hypercube</title>
<style>
:root {
  --bg: #fbfbf9; --fg: #222; --muted: #777; --faint: #c8c8c4; --panel: #f1f1ed; --edge: #8a8a86;
  --even: #2f6fb0; --odd: #c7672a; --axis: #2e8b57; --root: #6b4fa0; --law: #444; --between: #9a9a9a;
  --alpha: #c0392b; --switch: #b08a1e; --mid: #b9b9b4; --cap: #d8d4c8; --bit: #0f8b8d; --ladder: #d0342c;
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #17181a; --fg: #e4e4e0; --muted: #9a9a96; --faint: #444; --panel: #222326; --edge: #8c8c88;
    --even: #6fa8e0; --odd: #e8935a; --axis: #5cc488; --root: #b29be0; --law: #d6d6d2; --between: #8a8a8a;
    --alpha: #ff7b6b; --switch: #e0bd4f; --mid: #555; --cap: #3d3b35; --bit: #4fd1d3; --ladder: #ff6a5c;
  }
}
* { box-sizing: border-box; }
body { margin: 0; background: var(--bg); color: var(--fg); font: 14px/1.45 system-ui, sans-serif; }
%%SITE_WRAP%%
main.site-wrap { display: grid; grid-template-columns: minmax(0, 1fr) 300px; gap: 12px; padding-top: 12px; }
main.site-wrap.flat { grid-template-columns: minmax(0, 1fr); }
@media (max-width: 900px) { main.site-wrap { grid-template-columns: minmax(0, 1fr); } }
section, aside, .cap { min-width: 0; }
h1 { overflow-wrap: anywhere; }
h1 { font-size: 18px; font-weight: 600; margin: 4px 0 8px; }
#stage { position: relative; background: var(--panel); border-radius: 6px; min-height: 520px; }
canvas { width: 100%; max-width: 100%; height: 72vh; min-height: 520px; display: block; cursor: grab; }
.tree-scroll { overflow-x: auto; background: var(--panel); border-radius: 6px; padding: 6px 0; }
#tree { display: block; width: 100%; min-width: 900px; height: auto; font-family: system-ui, sans-serif; }
#tree .edge { stroke: var(--edge); stroke-width: 1; opacity: .55; }
#tree .edge.path { stroke: var(--ladder); stroke-width: 2.2; opacity: 1; }
#tree line.branch { stroke: var(--ladder); stroke-width: 2.2; stroke-dasharray: 5 4; }
#tree .op line { stroke: var(--edge); stroke-width: 1; opacity: .55; }
#tree .op rect { fill: var(--bg); stroke: var(--faint); }
#tree .op text { font-size: 10px; fill: var(--muted); }
#tree .op.path rect { stroke: var(--ladder); }
#tree .op.path text { fill: var(--ladder); }
#tree .node rect, #tree .unnamed rect { fill: var(--bg); stroke: var(--edge); }
#tree .node.path rect { stroke: var(--ladder); stroke-width: 2.2; }
#tree .node.focus rect { fill: var(--panel); stroke-width: 3.5; }
#tree .unnamed rect { stroke: var(--faint); stroke-dasharray: 3 3; }
#tree .unnamed text { fill: var(--muted); font-style: italic; }
#tree text.cell { font-size: 13px; font-weight: 600; fill: var(--fg); }
#tree text.q { font-size: 11px; fill: var(--fg); }
#tree text.law { font-size: 10px; font-style: italic; fill: var(--muted); }
#tree text.note { font-size: 10.5px; font-style: italic; fill: var(--muted); }
#tree text.val { font-size: 10.5px; fill: var(--ladder); }
#tree text.gen { font-size: 11px; fill: var(--muted); }
#moves { display: block; overflow-x: auto; max-width: 100%; }
#tip { position: absolute; pointer-events: none; background: var(--bg); color: var(--fg); border: 1px solid var(--faint);
  border-radius: 4px; padding: 6px 8px; font-size: 12px; max-width: 340px; display: none; box-shadow: 0 2px 6px rgba(0,0,0,.15); }
#tip b { font-weight: 600; }
aside { font-size: 13px; }
fieldset { border: 1px solid var(--faint); border-radius: 6px; margin: 0 0 10px; padding: 6px 10px 8px; }
legend { color: var(--muted); padding: 0 4px; }
label { display: flex; align-items: center; gap: 6px; margin: 2px 0; }
.sl { display: grid; grid-template-columns: 72px 1fr 44px; align-items: center; gap: 6px; }
.sl span:last-child { color: var(--muted); font-variant-numeric: tabular-nums; text-align: right; }
input[type=range] { width: 100%; }
button { font: inherit; background: var(--bg); color: var(--fg); border: 1px solid var(--edge); border-radius: 4px;
  padding: 3px 10px; cursor: pointer; margin: 2px 4px 2px 0; }
.sw { display: inline-block; width: 11px; height: 11px; border-radius: 50%; }
.cap { grid-column: 1 / -1; max-width: 980px; color: var(--fg); }
.cap p { margin: 6px 0; }
.cap p.inv { border-left: 3px solid var(--switch); padding-left: 8px; }
body:not(.inverted) .cap p.inv { display: none; }
.cap .lead { font-weight: 600; }
.eq { font-family: "STIX Two Math", "Cambria Math", serif; font-size: 15px; }
.muted { color: var(--muted); }
[hidden] { display: none !important; }
#moves, #ticks { border-collapse: collapse; margin: 6px 0; font-size: 13px; }
#ticks { border-collapse: collapse; margin: 6px 0; font-size: 13px; }
#ticks th, #ticks td, #moves th, #moves td { text-align: left; padding: 2px 10px 2px 0; border-bottom: 1px solid var(--faint); }
#moves th, #ticks th { color: var(--muted); font-weight: 500; }
#ladder li { margin: 4px 0; cursor: pointer; }
#ladder li.lit b { color: var(--ladder); }
</style>
</head>
<body>
<main class="site-wrap">
<section>
<h1 data-view="bits" hidden>The cube of physics as a tesseract over length, duration, mass and the bit</h1>
<h1 data-view="SI">The cube of physics as the SI draws it, over time, length, mass and temperature</h1>
<h1 data-view="tick" hidden>%%H1_TICK%%</h1>
<p class="lead">%%LEAD%%</p>
<div id="stage"><canvas id="c"></canvas><div id="tip"></div></div>
<div class="tree-scroll" data-view="tick" hidden>%%TREE%%</div>
</section>
<aside>
<fieldset><legend>base units</legend>
<label><input type="radio" name="frame" value="bits"> %%VIEW_BITS%%</label>
<label><input type="radio" name="frame" value="SI" checked> %%VIEW_SI%%</label>
<label><input type="radio" name="frame" value="tick"> %%VIEW_TICK%%</label>
</fieldset>
<fieldset id="motion"><legend>motion</legend>
<button id="play">pause</button><button id="std">standard view</button><button id="reset">reset</button>
<button id="invert" aria-pressed="false">%%INVERT%%</button>
<div class="sl" id="p4row"><span>4D</span><input id="p4" aria-label="4D perspective" type="range" min="0" max="0.4" step="0.01" value="0.22"><span id="p4v"></span></div>
</fieldset>
<fieldset id="planes"><legend>rotation planes (radians)</legend><div id="angles"></div></fieldset>
<fieldset id="layerset"><legend>layers</legend><div id="layers"></div></fieldset>
<fieldset><legend>key</legend><div id="key"></div>
<p class="muted" id="hint" style="margin:6px 0 0">Drag to turn the 3D view, wheel to zoom, hover a point for its place, names and laws.</p>
</fieldset>
</aside>
<div class="cap" id="hc-explain" data-view="bits">
<p class="lead">%%CAP_BITS%%.</p>
<p>Our base units are length L, duration T, mass M and the bit. Entropy and information are counted in bits, and a
temperature is an energy per bit, ε = k<sub>B</sub>T ln 2, Landauer's energy of one bit; the kelvin is then
M L² T⁻² bit⁻¹. The constants, each with the power of c that makes it so, are over the base units</p>
<p class="eq">%%EQ_BITS%%</p>
<p>c, ħ/c and G/c² are roots ±e<sub>i</sub> ± e<sub>j</sub> over (T, L, M), and k<sub>B</sub> is the bit's own axis, of
length one, not a root. The four have determinant −2, all of the 2 in c, ħ and G, and span D<sub>3</sub> ⊕ ℤ. Drawn as
the SI's frame is drawn, they make a tesseract [−1, 1]<sup>4</sup> over (T, L, M, bit) with the same six rotation planes.
Its slice bit = 0 is the cube [−1, 1]³ over (T, L, M): its eight corners are twice the shortest vectors (±½)³ of
D<sub>3</sub>'s dual and its twelve edge midpoints are the twelve roots, which sit on the tesseract's square faces. The
axes T, L and M are in the dual only; doubled, at ±2e<sub>i</sub>, they are the apexes of caps over the tesseract's
cells. The bit is in the lattice itself: k<sub>B</sub> sits at ±e<sub>bit</sub>, the centres of the two cells
bit = ±1.</p>
<p>Written in bits, every law loses k<sub>B</sub>, its power going into a power of ln 2
(k<sub>B</sub><sup>n</sup> → (ln 2)<sup>−n</sup>), and the cube folds onto its ħ–G face. So every law lies in the slice
bit = 0, and in it in the plane T = 0: on ħ's or G's root, on a doubled axis (the squared Planck groups, and Hawking's
temperature and the Bekenstein–Hawking entropy on the mass axis), or at the origin, where the ideal gas, Boltzmann's
factor and equipartition are pure counting. Only Hawking's luminosity and lifetime stay in between. Coulomb, Ampère and
von Klitzing sit on ħ's root with α in between: e²/(4π ε<sub>0</sub>) = α ħ c. The laws that move, from the SI's frame
to bits:</p>
%%MOVES%%
<p>What sits off bit = 0 is what counts bits: the quantities with a power of the bit (%%OFF_BIT%%). Entropy and
information sit at k<sub>B</sub>'s own place, +e<sub>bit</sub>: Boltzmann's S = k<sub>B</sub> ln W and the
Bekenstein–Hawking entropy, a horizon's area in bits, are counts there. Temperature, an energy per bit, sits at
M L² T⁻² bit⁻¹, one step below, where Landauer's k<sub>B</sub>T ln 2 is the energy of one bit. A law is a pure number
and has no bit; the quantities it relates do.</p>
<p>Drawn in the tesseract, in yellow, is the cube of physics with c, ħ, G and k<sub>B</sub> each switched on or off:
the image of {0, 1}<sup>4</sup> under c, ħ/c, G/c² and k<sub>B</sub>, Gram matrix %%GRAM_BITS%%. With k<sub>B</sub>
off its eight corners are Okun's, from %%ORIGIN%% at the origin to the theory of everything; with k<sub>B</sub> on they
are lifted one step along the bit. The standard view looks along T, with all six angles at zero. The axes rotated into
the standard view, written over the constants, are the Planck units and the bit:</p>
<p class="eq">%%PLANCK_BITS%%</p>
<p class="inv">%%INVERT_CAP%% Their Gram matrix is %%GRAM_BITS%%; drawn in their basis, ours has its inverse,
%%GRAM_OURS_BITS%%. %%INVERT_HONEST%%</p>
<p class="muted">Generated from the package (units, cube, views sheet); every coordinate is exact.</p>
</div>
<div class="cap" id="hc-explain-si" data-view="SI" hidden>
<p>This is the SI's frame, the kelvin a base unit in place of the bit. The four axes are time T, length L, mass M and
temperature Θ, each of length one, the centres of the tesseract [−1, 1]<sup>4</sup>'s eight cubic cells. The constants,
each with the power of c that makes it so, are roots ±e<sub>i</sub> ± e<sub>j</sub> of D<sub>4</sub> over them:</p>
<p class="eq">%%EQ_SI%%</p>
<p>They sit at the centres of the 24 square faces of the tesseract [−1, 1]<sup>4</sup>. Its 16 corners
(±1, ±1, ±1, ±1) are twice the corners (±½)<sup>4</sup> of D<sub>4</sub>'s dual: two classes of eight, an even and an
odd number of minus signs.
The axes, doubled, sit at ±2e<sub>i</sub>, the apexes of caps over the eight cubic cells; with the 16 corners they are
the 24 vertices of a 24-cell, whose 24 octahedral cells are centred on the roots. Triality carries the axes to the even
corners, the even to the odd, the odd back to the axes. Over the bit the corners leave the dual and triality goes: it
belongs to this frame.</p>
<p>A law sits at the vector of its dimensionless group. A group ħ<sup>a</sup> G<sup>b</sup> k<sub>B</sub><sup>d</sup> of the
three-dimensional cube (c = 1) is taken here with the power of c that makes each constant a root, c<sup>−a−2b−2d</sup>;
the three roots have no T, so every law lands in the hyperplane T = 0, at the cube's own place over (L, M, Θ). The group
is taken primitive with its first exponent positive, so a law and its inverse share a place. Squared Planck groups
(Planck length and mass, COW, α<sub>G</sub>, Chandrasekhar) sit on doubled axes; the in-between laws (Stefan–Boltzmann,
Hawking's luminosity and lifetime, the thermal wavelength) and Jeans sit off the lattice, grey, at their own coordinates.
Coulomb, Ampère and von Klitzing sit on ħ's root with α in between: e²/(4π ε<sub>0</sub>) = α ħ c.</p>
<p>The standard view looks along T, with all six angles at zero: the hyperplane T = 0 is then the cube of the switches
ħ, G, k<sub>B</sub> with c = 1, drawn as the image of {0, 1}<sup>3</sup> (a parallelepiped: k<sub>B</sub> is not at right
angles to ħ and G). The axes rotated into the standard view, written over the constants, are the Planck units:</p>
<p class="eq">%%PLANCK_SI%%</p>
<p class="inv">%%INVERT_CAP%% Here c stays on, so the yellow figure is a cube at c = 0 in the switches' coordinates. Their
Gram matrix is %%GRAM_SI%%; drawn in their basis, ours has its inverse, %%GRAM_OURS_SI%%. %%INVERT_HONEST%%</p>
<p class="muted">Generated from the package (units, cube, cheatsheet); every coordinate is exact.</p>
</div>
<div class="cap" id="hc-explain-tick" data-view="tick" hidden>
<p class="lead">%%CAP_TICK%%.</p>
<p>%%WHY_FOUR%% %%WHY_TWO%%</p>
<p>%%TICK_ROOTS%% %%TICK_PAIR%% %%TICK_GROWS%% %%TICK_CELLS%% %%TICK_LAST%%</p>
%%LADDER%%
<p class="muted">Generated from the package (cube, tree, si, mass scale); every node is the tree's, every number
computed from the constants.</p>
</div>
</main>
<script type="application/json" id="data">%%DATA%%</script>
<script type="application/json" id="hc-labels">[]</script>
<script>
"use strict";
const D = JSON.parse(document.getElementById("data").textContent);
let view = "SI", V = D.views[view], P = V.points;
const ang = [0, 0, 0, 0, 0, 0];                               // one angle a plane of the view (V.planes)
const SPIN = 0.15;
const LAYERS = [
  ["corner-even", "corners, even class", false, "--even"], ["corner-odd", "corners, odd class", false, "--odd"],
  ["axis", "axes (doubled)", false, "--axis"], ["root", "constants", true, "--root"],
  ["laws", "laws", false, "--law"], ["between", "in-between laws", false, "--between"],
  ["mid", "edge midpoints", false, "--mid"], ["caps", "caps", false, "--cap"],
  ["switch", "cube of switches", true, "--switch"], ["edges", "edges", true, "--edge"],
  ["quantities", "quantities", true, "--bit"]];
const on = {};
let playing = true, yaw = 0.5, pitch = 0.28, zoom = 1, persp4 = 0.22, tween = null, drag = null, hover = -1;
let inv = 0, invTo = 0, invTimer = 0;                                       // invert: 0 our basis, 1 the switches' own
window.__hcInv = 0;
// a reader who asks for less motion gets the standard view standing still; play starts it; invert jumps
const REDUCED = !!(window.matchMedia && matchMedia("(prefers-reduced-motion: reduce)").matches);
if (REDUCED) playing = false;
const ASK = new URLSearchParams(location.search);
if (ASK.has("still")) playing = false;                         // a check: the view standing still
let drawn = [];                                                // the label boxes of this frame (window.__hcLabels)
const cv = document.getElementById("c"), ctx = cv.getContext("2d"), tip = document.getElementById("tip");
const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
const lawName = n => D.law_display[n] || n;
const html = s => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/k_B/g, "k<sub>B</sub>")
  .replace(/\^\{([^}]*)\}/g, "<sup>$1</sup>");

function buildControls() {
  const a = document.getElementById("angles");
  ang.forEach((_, i) => {
    const row = document.createElement("div"); row.className = "sl";
    row.innerHTML = `<span></span><input type="range" aria-label="rotation plane" min="${-Math.PI}" max="${Math.PI}" step="0.001" value="0"><span>0.00</span>`;
    const inp = row.querySelector("input");
    inp.addEventListener("input", () => { ang[i] = +inp.value; tween = null; });
    a.appendChild(row);
  });
  const l = document.getElementById("layers");
  LAYERS.forEach(([id, text, dflt, col]) => {
    on[id] = dflt;
    const row = document.createElement("label");
    row.dataset.layer = id;
    row.innerHTML = `<input type="checkbox" ${dflt ? "checked" : ""}> <span class="sw" style="background:var(${col})"></span> <span class="lt">${text}</span>`;
    row.querySelector("input").addEventListener("change", e => { on[id] = e.target.checked; });
    l.appendChild(row);
  });
  document.querySelectorAll('input[name=frame]').forEach(r => r.addEventListener("change", e => setView(e.target.value)));
  document.getElementById("play").onclick = () => { playing = !playing; tween = null; syncPlay(); };
  document.getElementById("std").onclick = standardView;
  document.getElementById("reset").onclick = () => { tween = { to: [0.6, 0.25, 0, 0, 0, 0.4], yaw: 0.55, pitch: 0.32, t: 0 }; };
  const p4 = document.getElementById("p4");
  p4.addEventListener("input", () => { persp4 = +p4.value; });
  document.getElementById("invert").onclick = () => setInvert(invTo === 0);
  document.querySelectorAll("#ladder li").forEach(li => li.addEventListener("click", () => {
    const lit = !li.classList.contains("lit");
    document.querySelectorAll("#ladder li").forEach(x => x.classList.remove("lit"));
    document.querySelectorAll("#tree g.node").forEach(g => g.classList.remove("focus"));
    if (!lit) return;
    li.classList.add("lit");
    const g = document.querySelector(`#tree g.node[data-cell="${li.dataset.cell}"]`);
    if (g) g.classList.add("focus");
  }));
}
function setInvert(onOff, jump) {                              // the switches' basis, or ours again
  invTo = onOff ? 1 : 0;
  clearTimeout(invTimer);
  if (jump || REDUCED) { inv = invTo; window.__hcInv = inv; }
  else invTimer = setTimeout(() => { inv = invTo; window.__hcInv = inv; }, 1100);   // done, frames or not
  const b = document.getElementById("invert");
  b.setAttribute("aria-pressed", onOff ? "true" : "false");
  document.body.classList.toggle("inverted", onOff);
  if (onOff) {                                                 // the yellow figure shown, at the standard view
    on.switch = true;
    document.querySelectorAll("#layers input")[LAYERS.findIndex(l => l[0] === "switch")].checked = true;
    if (jump || REDUCED) { tween = null; ang.fill(0); } else tween = { to: [0, 0, 0, 0, 0, 0], yaw: 0.5, pitch: 0.28, t: 0 };
  }
  planeLabels();
}
function planeLabels() {                                       // the planes named by the axes drawn: ours, or the switches
  const sym = invTo && V.invert ? V.invert.sym : V.sym;
  document.querySelectorAll("#angles .sl").forEach((row, i) => {
    const pl = V.planes[i];
    row.hidden = !pl;
    row.querySelector("span").textContent = pl ? sym[pl[0]] + " " + sym[pl[1]] : "";
    if (pl) row.querySelector("input").setAttribute("aria-label", "rotation in the " + sym[pl[0]] + "–" + sym[pl[1]] + " plane");
  });
}
function at(p) {                                               // a point's place, between our basis and the switches'
  if (!inv || !p.w) return p.v;
  const e = inv * inv * (3 - 2 * inv);
  return p.v.map((x, i) => x + e * (p.w[i] - x));
}
function setView(v) {                                          // the one switch: bits, the SI's frame, the tick
  view = v; V = D.views[v]; P = V.points; hover = -1; tip.style.display = "none";
  document.querySelectorAll("[data-view]").forEach(e => { e.hidden = e.dataset.view !== v; });
  document.querySelectorAll('input[name=frame]').forEach(r => { r.checked = r.value === v; });
  const flat = !!V.tree;                                       // the tick's tree: flat, no tesseract, no motion
  document.getElementById("stage").hidden = flat;
  document.getElementById("motion").hidden = flat;
  document.getElementById("hint").hidden = flat;
  const sc = document.querySelector(".tree-scroll"), tk = document.querySelector('#tree g.node[data-cell="0,0"] rect');
  if (flat && sc && tk) {                                      // a narrow screen scrolls the tree: the 1 in the middle
    const a = sc.getBoundingClientRect(), b = tk.getBoundingClientRect();
    sc.scrollLeft += (b.left + b.width / 2) - (a.left + a.width / 2);
  }
  document.querySelector("main").classList.toggle("flat", flat);
  planeLabels();
  document.getElementById("planes").hidden = V.planes.length === 0;
  document.getElementById("p4row").hidden = V.dims !== 4;
  document.getElementById("layerset").hidden = Object.keys(V.layers).length === 0;
  document.querySelectorAll("#layers label").forEach(row => {
    const t = V.layers[row.dataset.layer];
    row.hidden = !t;
    if (t) row.querySelector(".lt").textContent = t;
  });
  document.getElementById("key").innerHTML = V.key
    .map(([c, t]) => `<div><span class="sw" style="background:var(${c})"></span> ${t}</div>`).join("");
}
function syncPlay() { document.getElementById("play").textContent = playing ? "pause" : "play"; }
function syncSliders() {
  document.querySelectorAll("#angles .sl").forEach((row, i) => {
    let v = ((ang[i] + Math.PI) % (2 * Math.PI) + 2 * Math.PI) % (2 * Math.PI) - Math.PI;
    ang[i] = v;
    row.querySelector("input").value = v;
    row.querySelector("span:last-child").textContent = v.toFixed(2);
  });
  document.getElementById("p4v").textContent = persp4.toFixed(2);
}
function standardView() {
  on.switch = true;
  document.querySelectorAll("#layers input")[LAYERS.findIndex(l => l[0] === "switch")].checked = true;
  tween = { to: [0, 0, 0, 0, 0, 0], yaw: 0.5, pitch: 0.28, t: 0 };
}
function rot() {                                               // the view's rotation, dims x dims, from its planes
  const n = V.dims, m = [...Array(n)].map((_, i) => [...Array(n)].map((_, j) => +(i === j)));
  V.planes.forEach(([i, j], k) => {
    const c = Math.cos(ang[k]), s = Math.sin(ang[k]);
    const ri = m[i].slice(), rj = m[j].slice();
    for (let q = 0; q < n; q++) { m[i][q] = c * ri[q] - s * rj[q]; m[j][q] = s * ri[q] + c * rj[q]; }
  });
  return m;
}
function project(m, v, W, H) {
  const n = V.dims, q = m.map(row => row.reduce((a, x, j) => a + x * v[j], 0));
  let x, y, z, f4 = 1;
  if (n === 4) {
    f4 = 1 / Math.max(0.25, 1 - persp4 * q[0]);                // perspective from 4D along the T slot
    x = q[1] * f4; y = q[2] * f4; z = q[3] * f4;               // (L, M, Θ) slots
  } else {
    x = q[1]; y = q[2]; z = q[0];
  }
  const cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch);
  let x1 = cy * x + sy * z, z1 = -sy * x + cy * z;
  let y1 = cp * y - sp * z1, z2 = sp * y + cp * z1;
  const f3 = 16 / (16 - z2);
  const s = zoom * (1 + 0.25 * inv * inv * (3 - 2 * inv)) * Math.min(W, H) / 7.5;   // inverted: the unit figure closer
  return { x: W / 2 + s * f3 * x1, y: H / 2 - s * f3 * y1, z: z2, f: f3 * f4 };
}
function runs(t) {                                             // "k_B" a lowered B, "G^{1/2}" a raised 1/2
  const out = [], re = /_(\w)|\^\{([^}]*)\}/g;
  let i = 0, m;
  while ((m = re.exec(t))) {
    if (m.index > i) out.push([t.slice(i, m.index), 0]);
    out.push(m[1] !== undefined ? [m[1], 3] : [m[2], -5]);
    i = re.lastIndex;
  }
  if (i < t.length) out.push([t.slice(i), 0]);
  return out;
}
function text(t, x, y, centre) {
  const font = ctx.font, small = font.replace(/(\d+)px/, (m, n) => Math.round(n * 0.75) + "px");
  const parts = runs(t);
  if (centre) {
    let w = 0;
    for (const [s, dy] of parts) { ctx.font = dy ? small : font; w += ctx.measureText(s).width; }
    x -= w / 2;
  }
  let tw = 0;
  for (const [s, dy] of parts) { ctx.font = dy ? small : font; tw += ctx.measureText(s).width; }
  ctx.font = font;
  const px = +font.match(/(\d+)px/)[1];
  drawn.push({ t, x: centre ? x : x, y: y - px / 2 - 1, w: tw, h: px + 2 });
  ctx.textAlign = "left";
  for (const [s, dy] of parts) {
    ctx.font = dy ? small : font;
    ctx.fillText(s, x, y + dy);
    x += ctx.measureText(s).width;
  }
  ctx.font = font;
}
function visible(p) {
  if (p.kind === "quantity") return on.quantities;
  if (p.kind === "bit") return on.root || (on.quantities && p.quantities.length > 0);
  if (p.kind === "origin") return on.laws;
  if (p.kind === "root") return on.root || (on.laws && p.laws.length > 0);
  if (p.kind === "axis") return on.axis || (on.laws && p.laws.length > 0);
  return !!on[p.kind];
}
let scr = [];
let pending = [];                                              // the labels asked for in this frame
function ask(lines, x, y, r, prio) { pending.push({ lines, x, y, r, prio }); }
function px(font) { return +font.match(/(\d+)px/)[1]; }
function textWidth(t, font) {
  const small = font.replace(/(\d+)px/, (m, n) => Math.round(n * 0.75) + "px");
  let w = 0;
  for (const [s, dy] of runs(t)) { ctx.font = dy ? small : font; w += ctx.measureText(s).width; }
  return w;
}
function hit(a, b) { return a.x < b.x + b.w && b.x < a.x + a.w && a.y < b.y + b.h && b.y < a.y + a.h; }
function placeLabels(W, H, taken) {                            // highest rank first: the 8 places around the point,
  pending.sort((a, b) => b.prio - a.prio);                     // then nudged up and down; a label that fits nowhere goes
  for (const L of pending) {
    const hs = L.lines.map(([, f]) => px(f) + 3), h = hs.reduce((a, b) => a + b, 0);
    const w = Math.max(...L.lines.map(([t, f]) => textWidth(t, f))) + 2, g = L.r + 3;
    const spots = [[g, -h / 2], [-g - w, -h / 2], [-w / 2, -g - h], [-w / 2, g],
                   [g, -g - h], [-g - w, -g - h], [g, g], [-g - w, g]];
    let box = null;
    for (let k = 0; k <= 8 && !box; k++) {
      const shift = k === 0 ? 0 : (k % 2 ? 1 : -1) * Math.ceil(k / 2) * h * 0.75;
      for (const [dx, dy] of spots) {
        const c = { x: L.x + dx, y: L.y + dy + shift, w, h };
        if (c.x < 1 || c.y < 1 || c.x + w > W - 1 || c.y + h > H - 1) continue;
        if (!taken.some(o => hit(c, o))) { box = c; break; }
      }
    }
    if (!box) continue;
    taken.push(box);
    let y = box.y;
    ctx.textBaseline = "middle";
    L.lines.forEach(([t, f, col], k) => { ctx.font = f; ctx.fillStyle = col; text(t, box.x + 1, y + hs[k] / 2); y += hs[k]; });
  }
  pending = [];
}
function treeLabels() {                                       // the tree's text boxes, for a check
  drawn = [...document.querySelectorAll("#tree text")].map(t => {
    const r = t.getBoundingClientRect();
    return { t: t.textContent, x: r.left, y: r.top, w: r.width, h: r.height };
  }).filter(b => b.w > 0);
}
function draw() {
  if (V.tree) { if (ASK.has("labels")) { treeLabels(); window.__hcLabels = drawn; expose(); } return; }
  const dpr = window.devicePixelRatio || 1, W = cv.clientWidth, H = cv.clientHeight;
  if (cv.width !== W * dpr || cv.height !== H * dpr) { cv.width = W * dpr; cv.height = H * dpr; }
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.clearRect(0, 0, W, H);
  drawn = []; pending = [];
  const m = rot();
  scr = P.map(p => project(m, at(p), W, H));
  const line = (a, b, col, w, alpha) => {
    ctx.strokeStyle = col; ctx.globalAlpha = alpha; ctx.lineWidth = w;
    ctx.beginPath(); ctx.moveTo(scr[a].x, scr[a].y); ctx.lineTo(scr[b].x, scr[b].y); ctx.stroke(); ctx.globalAlpha = 1;
  };
  if (on.caps) V.caps.forEach(([a, b]) => line(a, b, css("--cap"), 1, 0.9));
  if (on.edges) V.edges.forEach(([a, b]) => line(a, b, css("--edge"), 1.2, 0.75));
  if (on.switch) V.switch_edges.forEach(([a, b]) => line(a, b, css("--switch"), 1.6, 0.9));
  if (V.slice && on.edges) {                                   // the slice bit = 0, where every law sits
    ctx.setLineDash([6, 4]);
    V.slice.forEach(([a, b]) => line(a, b, css("--law"), 1.4, 0.8));
    ctx.setLineDash([]);
    const top = V.slice.flat().reduce((i, j) => scr[j].y < scr[i].y ? j : i);
    ask([[V.slice_label, "italic 12px system-ui, sans-serif", css("--law")]], scr[top].x, scr[top].y, 2, 75);
  }
  const order = P.map((p, i) => i).filter(i => visible(P[i])).sort((a, b) => scr[a].z - scr[b].z);
  const colour = { "corner-even": "--even", "corner-odd": "--odd", axis: "--axis", root: "--root", mid: "--mid",
                   between: "--between", switch: "--switch", bit: "--bit", origin: "--law", quantity: "--muted" };
  for (const i of order) {
    const p = P[i], s = scr[i];
    const r = { "corner-even": 4.5, "corner-odd": 4.5, axis: 5, bit: 5, root: 3.6, mid: 2, origin: 3, between: 2.6, switch: 3.2, quantity: 2.6 }[p.kind] * Math.sqrt(s.f);
    const bitq = on.quantities && p.quantities.length > 0 && p.v[3] !== 0;     // a quantity with a bit: off bit = 0
    const showDot = p.kind === "root" ? on.root : p.kind === "axis" ? on.axis : true;
    if (showDot) {
      ctx.fillStyle = css(bitq ? "--bit" : colour[p.kind]);
      ctx.globalAlpha = p.kind === "mid" ? 0.8 : 1;
      ctx.beginPath(); ctx.arc(s.x, s.y, r, 0, 2 * Math.PI); ctx.fill(); ctx.globalAlpha = 1;
    }
    if (on.laws && p.laws.length && p.kind !== "between") {
      ctx.strokeStyle = css("--law"); ctx.lineWidth = 1;
      ctx.beginPath(); ctx.arc(s.x, s.y, r + 3, 0, 2 * Math.PI); ctx.stroke();
    }
    if (p.label && ((p.kind === "root" && on.root) || (p.kind === "axis" && on.axis) || p.kind === "bit" || p.kind === "switch")) {
      const sw = p.kind === "switch";
      ask([[p.label, sw ? "bold 12px system-ui, sans-serif" : "12px system-ui, sans-serif", css(colour[p.kind])]],
          s.x, s.y, r, sw ? 80 : 60);
    }
    if (p.alpha && (on.root || on.laws)) ask([["α", "bold 13px serif", css("--alpha")]], s.x, s.y, r, 55);
    if (on.laws && p.laws.length && (p.kind !== "between" || on.between)) {
      const names = p.laws.map(lawName);
      const t = names.length > 3 ? names.slice(0, 3).join(", ") + ` +${names.length - 3}` : names.join(", ");
      ask([[t, "11px system-ui, sans-serif", css(p.kind === "between" ? "--between" : "--law")]], s.x, s.y, r, 50);
    }
    if (bitq) ask([[p.quantities.join(", "), "italic 11px system-ui, sans-serif", css("--bit")]], s.x, s.y, r, 40);
  }
  placeLabels(W, H, []);
  window.__hcLabels = drawn; expose();
  if (hover >= 0 && visible(P[hover])) {
    const s = scr[hover];
    ctx.strokeStyle = css("--fg"); ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.arc(s.x, s.y, 9, 0, 2 * Math.PI); ctx.stroke();
  }
}
function expose() {                                            // a check reads the label boxes from the page
  if (ASK.has("labels")) document.getElementById("hc-labels").textContent = JSON.stringify(drawn);
}
function frac(x) { return x < 0 ? "−" + (-x) : String(x); }
function showTip(i, mx, my) {
  if (i < 0) { tip.style.display = "none"; return; }
  const p = P[i];
  const rows = [`<b>(${p.v.map(frac).join(", ")})</b> over (${V.axes.join(", ")})`];
  if (invTo && p.w) rows.push(`(${p.w.map(frac).join(", ")}) over the switches (${V.invert.sym.map(html).join(", ")}), centred`);
  if (p.label) rows.push(`<b>${html(p.label)}</b>`);
  rows.push(`unit ${html(p.units)} &nbsp;=&nbsp; ${html(p.product)}`);
  if (p.quantities && p.quantities.length) rows.push("quantities: " + p.quantities.map(html).join(", "));
  p.names.forEach(n => rows.push(html(n)));
  if (p.laws.length) rows.push("laws: " + p.laws.map(lawName).map(html).join(", "));
  tip.innerHTML = rows.join("<br>");
  tip.style.display = "block";
  const st = document.getElementById("stage").getBoundingClientRect();
  tip.style.left = Math.min(mx + 14, st.width - 350) + "px";
  tip.style.top = (my + 14) + "px";
}
cv.addEventListener("mousemove", e => {
  const r = cv.getBoundingClientRect(), mx = e.clientX - r.left, my = e.clientY - r.top;
  if (drag) {
    yaw += (e.clientX - drag.x) * 0.008; pitch += (e.clientY - drag.y) * 0.008;
    pitch = Math.max(-1.5, Math.min(1.5, pitch)); drag = { x: e.clientX, y: e.clientY }; return;
  }
  let best = -1, bd = 12 * 12;
  P.forEach((p, i) => {
    if (V.tree || !visible(p) || !scr[i]) return;
    const d = (scr[i].x - mx) ** 2 + (scr[i].y - my) ** 2;
    if (d < bd || (d === bd && best >= 0 && scr[i].z > scr[best].z)) { bd = d; best = i; }
  });
  hover = best; showTip(best, mx, my);
});
cv.addEventListener("mouseleave", () => { hover = -1; showTip(-1); drag = null; });
cv.addEventListener("mousedown", e => { drag = { x: e.clientX, y: e.clientY }; cv.style.cursor = "grabbing"; });
window.addEventListener("mouseup", () => { drag = null; cv.style.cursor = "grab"; });
cv.addEventListener("wheel", e => { e.preventDefault(); zoom *= Math.exp(-e.deltaY * 0.001); zoom = Math.max(0.3, Math.min(5, zoom)); }, { passive: false });
let last = performance.now();
function tick(now) {
  const dt = Math.min(0.05, (now - last) / 1000); last = now;
  if (tween) {
    if (!tween.from) tween.from = { ang: ang.slice(), yaw, pitch };
    tween.t = Math.min(1, tween.t + dt / 1.2);
    const k = 1 - Math.pow(1 - tween.t, 3), f = tween.from;
    for (let i = 0; i < 6; i++) {
      let d = tween.to[i] - f.ang[i]; d = Math.atan2(Math.sin(d), Math.cos(d));
      ang[i] = f.ang[i] + d * k;
    }
    yaw = f.yaw + (tween.yaw - f.yaw) * k; pitch = f.pitch + (tween.pitch - f.pitch) * k;
    if (tween.t >= 1) tween = null;
  } else if (playing) {
    yaw += SPIN * dt;
  }
  if (inv !== invTo) {                                         // the change of basis, a second long
    inv = invTo > inv ? Math.min(invTo, inv + dt) : Math.max(invTo, inv - dt);
    window.__hcInv = inv;
  }
  syncSliders();
  draw();
  requestAnimationFrame(tick);
}
buildControls();
setView(location.hash === "#bits" ? "bits" : location.hash === "#tick" ? "tick" : view);
syncPlay();
if (location.hash === "#standard") { standardView(); tween = null; ang.fill(0); yaw = 0.5; pitch = 0.28; }
if (ASK.has("invert")) setInvert(true, true);                  // a check, or a link: the switches' basis at once
syncSliders(); draw();                                         // the first frame at once, before any animation frame
requestAnimationFrame(tick);
</script>
</body>
</html>
"""


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=str(ROOT / "site"), help="Site output root (writes <site>/hypercube/index.html)")
    a = ap.parse_args(argv)
    d = data()
    p = build_site(a.site, d)
    try:
        rel = p.resolve().relative_to(ROOT.resolve())
    except ValueError:
        rel = p
    for name, v in d["views"].items():
        if "tree" in v:
            print(f"wrote {rel} ({name}): the tree to generation {v['tree']['depth']}, {len(v['tree']['nodes'])} nodes "
                  f"drawn, {sum(k['count'] for k in v['tree']['collapsed'])} counted")
            continue
        print(f"wrote {rel} ({name}): " + ", ".join(f"{k} {n}" for k, n in v["counts"].items() if n)
              + f", edges {len(v['edges'])}, caps {len(v['caps'])}")
    print(f"laws that move into bits: {len(d['moves'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
