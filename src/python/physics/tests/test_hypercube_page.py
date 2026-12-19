"""The hypercube page (tools/hypercube.py): the cube of physics drawn over the base units. The page opens on the
bits tesseract over (T, L, M, bit), read as duration, length, mass and the bit, the base units since run 2769 (the owner, 17
Dec: "I want the tesseract to be length, duration, mass, and bit"), drawn as the SI view's tesseract is: four axes, six
rotation planes, the same 4-D perspective. The laws all sit at bit = 0 (k_B leaves every law, run 2769), a result shown
inside it; entropy, information, temperature as an energy per bit sit off it. The yellow figure of the switches c, hbar,
G, k_B (2^4 corners) is drawn inside it, the origin named as Okun names it. One switch of three shows the SI's tesseract
over (T, L, M, Theta), unchanged, or the tree from 0 and 1, flat and 2-D (the owner, 17 Dec: "I have a simple picture like a
tree in mind"; 18 Dec: "the root is actually a 0. And then the first distinction is the 1"): tree.tick_and_bit_tree as a
family tree, its cells read as fractions (bit/tick, tick/bit, tick², tick·bit), its path tick, bit, area, mass lit with
values from the package. An invert button draws the bits and SI views in the switches' own basis. The
page is written into a temporary folder and its embedded data checked against the package (units, cube, tree, si,
cheatsheet, views_sheet, mass_scale)."""
from __future__ import annotations

import importlib.util
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from itertools import product

from fractions import Fraction

from physics.observer.sheets import cheatsheet, views_sheet
from physics.math import alphabet, cube, tree
from physics.observer import si

ROOT = pathlib.Path(__file__).resolve().parents[4]
# the public-text phrases the page must not hold, spelled in pieces so this file does not hold them either
PHRASES = ("a reading, not " + "proven", "not " + "shown", "looks " + "like", "not " + "derived", "to" + "wer",
           "core " + "paper", "the-" + "one", "/Us" + "ers/", "ho" + "ok", "ni" + "ght")
BITS_LAWS_ON_HBAR = {"Stefan-Boltzmann", "thermal wavelength", "Unruh", "Wien", "Planck's law", "Bekenstein bound"}


def _page() -> tuple[str, dict]:
    spec = importlib.util.spec_from_file_location("hypercube_tool", ROOT / "tools" / "hypercube.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    with tempfile.TemporaryDirectory() as tmp:
        html = mod.write(pathlib.Path(tmp) / "hypercube.html").read_text(encoding="utf-8")
    blob = re.search(r'<script type="application/json" id="data">(.*?)</script>', html, re.S).group(1)
    return html, json.loads(blob.replace("<\\/", "</"))


def _sw(key: str) -> str:
    sys.path.insert(0, str(ROOT / "tools"))
    from site_words import sw
    return sw(key)


def _at(v: dict, kind: str) -> dict[tuple, dict]:
    return {tuple(p["v"]): p for p in v["points"] if p["kind"] == kind}


def _caption(html: str, view: str) -> str:
    m = re.search(rf'<div class="cap" id="[\w-]+" data-view="{view}"[^>]*>(.*?)</div>', html, re.S)
    assert m, view
    return re.sub(r"<[^>]+>", "", m.group(1))


# ---- the bits tesseract: the base units (T, L, M, bit), the page's first view ----

AXIS_WORDS = ["duration", "length", "mass", "bit"]               # over si.AXES = (T, L, M, bit)
SWITCHES = ("c", "hbar", "G", "k_B")


def _over_axes(q: str) -> tuple[int, int, int, int]:
    """a quantity of cube.QUANTITIES, over cube.UNITS (M, L, T, bit), as a vector over si.AXES (T, L, M, bit)"""
    v = dict(zip(cube.UNITS, cube.QUANTITIES[q]))
    return tuple(v[a] for a in si.AXES)


def _visible_text(html: str) -> str:
    body = re.sub(r"<(script|style)\b.*?</\1>", " ", html, flags=re.S)
    return re.sub(r"<[^>]+>", " ", body)


def test_the_page_opens_on_the_bits_tesseract_with_one_switch_of_three_views() -> None:
    """Target (the owner, 17 Dec: "I want the tesseract to be length, duration, mass, and bit ... and maybe on the same page
    ... how we can get from just ticks to bits"): the page opens on the tesseract over (T, L, M, bit), its axes read
    duration, length, mass and bit; one radio group of three shows the SI's tesseract over (T, L, M, Theta) or the
    ladder from the tick (anchor #tick). Since the owner's 18 Dec ("I want the SI thing to be the default because it's very
    pretty") the script starts in the SI's view and the bits tesseract is at #bits (tools/test_hypercube.py)."""
    html, d = _page()
    assert d["open"] == "bits" and list(d["views"]) == ["bits", "SI", "tick"]
    assert d["views"]["bits"]["axes"] == AXIS_WORDS and d["views"]["bits"]["sym"] == list(si.AXES)
    assert d["views"]["SI"]["axes"] == ["T", "L", "M", "Θ"]
    assert 'let view = "SI"' in html and 'location.hash === "#tick"' in html and '"#bits"' in html
    assert html.count('name="frame"') == 3                       # one switch: three choices, nothing more
    for key in ("hc.view_bits", "hc.view_si", "hc.view_tick"):
        assert _sw(key) in html, key
    assert _sw("hc.view_bits") == "length, duration, mass and the bit" and _sw("hc.view_tick") == "from the tick"


def test_the_bits_view_is_a_tesseract_drawn_as_the_sis() -> None:
    """Target (the owner, 17 Dec: "the tesseract to be length, duration, mass, and bit"): four dimensions, the six rotation
    planes of the SI's view, the same 4-D perspective slider. The tesseract [-1, 1]^4 over (T, L, M, bit): 16 corners
    (+-1)^4 in two classes by the number of minus signs, 32 edges, 32 edge midpoints; the bit = 0 slice is the cube
    [-1, 1]^3 over (T, L, M) whose corners are D3's dual doubled (si.dual_shortest)."""
    html, d = _page()
    b, s = d["views"]["bits"], d["views"]["SI"]
    assert b["dims"] == s["dims"] == 4 and b["planes"] == s["planes"] and len(b["planes"]) == 6
    assert 'id="p4"' in html and "V.dims !== 4" in html
    even, odd = _at(b, "corner-even"), _at(b, "corner-odd")
    assert set(even) | set(odd) == set(product((-1, 1), repeat=4)) and len(even) == len(odd) == 8
    assert all(sum(x < 0 for x in v) % 2 == 0 for v in even)
    pts = b["points"]
    assert len(b["edges"]) == 32 and all(sum(x != y for x, y in zip(pts[i]["v"], pts[j]["v"])) == 1 for i, j in b["edges"])
    mids = {tuple((x + y) // 2 for x, y in zip(pts[i]["v"], pts[j]["v"])) for i, j in b["edges"]}
    assert set(_at(b, "mid")) == mids and len(mids) == 32
    dual = {tuple(int(2 * x) for x in v) for v in si.dual_shortest(si.AXES)}
    assert {v for v in mids if v[3] == 0} == dual                 # the slice bit = 0: the cube of D3's dual, doubled


def test_the_bits_views_axes_roots_and_bit_are_the_packages() -> None:
    """Over (T, L, M, bit) the constants span D3 + Z (si.lattice_roots: twelve roots at the tesseract's square faces,
    bit = 0). The axes T, L, M are in the dual only and drawn doubled at +-2 e_i, read +-duration, +-length, +-mass;
    the bit's axis is in the lattice (si.in_lattice): k_B at +-e_bit, the centres of the two cells bit = +-1."""
    _, d = _page()
    b = d["views"]["bits"]
    unit = lambda i, s: tuple(s * int(i == j) for j in range(4))
    ax = _at(b, "axis")
    assert set(ax) == {tuple(2 * x for x in unit(i, s)) for i in range(3) for s in (1, -1)}
    assert {p["label"] for p in ax.values()} == {s + n for s in "+−" for n in AXIS_WORDS[:3]}
    bit = _at(b, "bit")
    assert set(bit) == {unit(3, 1), unit(3, -1)} and all(si.in_lattice(v) for v in bit)
    assert bit[unit(3, 1)]["label"] == "k_B" and bit[unit(3, -1)]["label"] == "1/k_B"
    roots = _at(b, "root")
    assert set(roots) == set(si.lattice_roots(si.AXES)) and len(roots) == 12 and all(v[3] == 0 for v in roots)
    pts = b["points"]
    assert len(b["caps"]) == 48 and all(sum(x * y for x, y in zip(pts[a]["v"], pts[c]["v"])) == 2 for a, c in b["caps"])


def test_the_bits_views_constants_sit_on_their_roots_and_the_bit_on_its_axis() -> None:
    """c = L/T, hbar/c = L M, G/c^2 = L/M on roots (si.root), k_B = bit on the bit's axis, with their inverses; the axes
    turned into the standard view are the Planck units and the bit is k_B with no square root."""
    html, d = _page()
    b = d["views"]["bits"]
    places = {**_at(b, "root"), **_at(b, "bit")}
    labels = {"c": "c", "hbar": "ħ/c", "G": "G/c²", "k_B": "k_B"}
    inverse = {"c": "1/c", "hbar": "c/ħ", "G": "c²/G", "k_B": "1/k_B"}
    for n in si.CONSTANTS:
        r = si.root(n)
        assert places[r]["label"] == labels[n] and places[r]["constant"]
        assert places[tuple(-x for x in r)]["label"] == inverse[n]
    assert b["equations"] == ["c = L/T", "ħ/c = L M", "G/c² = L/M", "k_B = bit"]
    assert "k<sub>B</sub> = bit" in html
    assert b["planck"] == ["T = √(ħ G/c⁵)", "L = √(ħ G/c³)", "M = √(ħ c/G)", "bit = k_B"]


def test_in_bits_every_law_sits_at_bit_zero_where_the_cube_puts_it() -> None:
    """Target (run 2769, cube.in_bits): written in bits every law loses k_B and the cube folds onto its hbar-G face.
    Each law sits at (0, cube.over_axes(its group in bits)) with T = 0 and bit = 0, on the kind of place
    cube.place_on_axes(law, bits=True) names: the ideal gas, Boltzmann's factor and equipartition at the origin (pure
    counting); Stefan-Boltzmann, the thermal wavelength, Unruh, Wien, Planck's law and the Bekenstein bound on hbar's
    root; Hawking's temperature and the Bekenstein-Hawking entropy on the doubled mass axis; Jeans on G's root; only
    Hawking's luminosity and lifetime in between; alpha stays on hbar's root. The caption says the laws sit at bit = 0."""
    html, d = _page()
    b = d["views"]["bits"]
    kind = {"root": "root", "doubled axis": "axis", "origin": "origin", "neither": "between"}
    assert {law for p in b["points"] for law in p["laws"]} == set(cube.LAWS)
    for law in cube.LAWS:
        k = kind[cube.place_on_axes(law, "bit", bits=True)]
        for e, _, _ in cube.in_bits(law):
            p = cube.primitive(e)
            if any(p):
                p = p if next(x for x in p if x) > 0 else tuple(-x for x in p)
            v = (0,) + tuple(cube.over_axes(p, "bit"))
            assert law in _at(b, k)[v]["laws"], (law, k, v)
    assert all(p["v"][0] == 0 and p["v"][3] == 0 for p in b["points"] if p["laws"])
    assert set(_at(b, "origin")[(0, 0, 0, 0)]["laws"]) == {"ideal gas", "Boltzmann factor", "equipartition"}
    hb = _at(b, "root")[si.root("hbar")]
    assert BITS_LAWS_ON_HBAR <= set(hb["laws"]) and hb.get("alpha") == "α"
    assert {"Hawking temperature", "Bekenstein-Hawking", "Planck mass"} <= set(_at(b, "axis")[(0, 0, 2, 0)]["laws"])
    assert "Jeans" in _at(b, "root")[si.root("G")]["laws"]
    assert {law for p in _at(b, "between").values() for law in p["laws"]} == {"Hawking luminosity", "Hawking lifetime"}
    assert "bit zero" in _sw("hc.cap_bits") and _sw("hc.cap_bits").replace("k_B", "kB") in _caption(html, "bits")
    # the slice bit = 0 is drawn: the twelve edges of the cube over (T, L, M) through the tesseract's edge midpoints
    sl = b["slice"]
    assert len(sl) == 12 and all(pts[i]["v"][3] == 0 == pts[j]["v"][3] for i, j in sl for pts in [b["points"]])
    assert b["slice_label"] == _sw("hc.slice") == "bit zero, where every law sits"


def test_the_quantities_with_a_bit_sit_off_bit_zero() -> None:
    """Target (run 2769, cube.QUANTITIES over (M, L, T, bit)): every quantity sits at its exponent vector. Entropy and
    information sit at k_B's place, +e_bit (Boltzmann's S = k_B ln W, Bekenstein-Hawking's S in bits); temperature, an
    energy per bit (Landauer's eps = k_B T ln 2), at M L^2 T^-2 bit^-1 = cube.KELVIN. These, and only quantities with a
    bit exponent, sit off bit = 0, where no law sits; the caption names Landauer and Bekenstein-Hawking."""
    html, d = _page()
    b = d["views"]["bits"]
    where = {q: tuple(p["v"]) for p in b["points"] for q in p.get("quantities", [])}
    assert set(where) == set(cube.QUANTITIES)
    assert all(where[q] == _over_axes(q) for q in cube.QUANTITIES)
    off = {q for q, v in where.items() if v[3]}
    assert off == {q for q in cube.QUANTITIES if cube.QUANTITIES[q][3]}
    assert {"entropy", "information", "temperature", "energy per bit"} <= off
    assert where["entropy"] == where["information"] == si.root("k_B") == (0, 0, 0, 1)
    assert where["temperature"] == where["energy per bit"] == (-2, 2, 1, -1)
    assert not any(p["laws"] for p in b["points"] if p["v"][3])
    cap = _caption(html, "bits")
    assert "Landauer" in cap and "Bekenstein–Hawking" in cap and "information" in cap


def test_the_yellow_figure_is_drawn_inside_the_bits_tesseract() -> None:
    """Target (Okun 1991; views_sheet.OKUN; the SI view's figure of switches): the switches c, hbar, G, k_B, each on or
    off: the 2^4 corners are the images of {0, 1}^4 under the four vectors c, hbar/c, G/c^2, k_B (si.root), the c-free
    ones at (0, cube.over_axes(switches, "bit")) as the SI view's figure is at (0, cube.over_axes(switches, "SI")); 32
    edges each switching one constant on. With k_B off, each corner is named as Okun names it; the origin's label is
    its name, Okun's Newtonian mechanics; with k_B on, the views sheet's names. The Gram matrix is on the page."""
    html, d = _page()
    b = d["views"]["bits"]
    sw = [p for p in b["points"] if p["kind"] == "switch"]
    assert len(sw) == 16 and {tuple(p["s"]) for p in sw} == set(product((0, 1), repeat=4))
    names = {c.u: c.names for c in views_sheet.corners()}
    for p in sw:
        s = tuple(p["s"])
        v = tuple(sum(x * si.root(n)[i] for x, n in zip(s, SWITCHES)) for i in range(4))
        assert tuple(p["v"]) == v, p
        c = si.root("c")
        assert tuple(p["v"]) == tuple(s[0] * c[i] + w for i, w in enumerate((0,) + tuple(cube.over_axes(s[1:], "bit"))))
        u = tuple(x - 1 for x in s)
        assert p["word"] == (views_sheet.OKUN[u] if not s[3] else " / ".join(names[u]))
        assert p["key"] == " ".join(n for x, n in zip(s, SWITCHES) if x)
    origin = next(p for p in sw if not any(p["s"]))
    assert origin["label"] == views_sheet.OKUN[(-1, -1, -1, -1)] == "NM, Newtonian mechanics"
    assert len(b["switch_edges"]) == 32
    pts = b["points"]
    assert all(sum(x != y for x, y in zip(pts[i]["s"], pts[j]["s"])) == 1 for i, j in b["switch_edges"])
    g = [[sum(x * y for x, y in zip(si.root(m), si.root(n))) for n in SWITCHES] for m in SWITCHES]
    assert b["gram"] == g == [[2, 1, 1, 0], [1, 2, 0, 0], [1, 0, 2, 0], [0, 0, 0, 1]]
    assert "Okun" in _caption(html, "bits")


def test_no_label_reads_none() -> None:
    """Target (the owner, 17 Dec: "The center is now called none"): no corner, point or table cell on the page reads
    "none"; the origin of the switches carries its physical name."""
    html, d = _page()
    for name, v in d["views"].items():
        assert not [p for p in v["points"] if p.get("label", "").strip().lower() == "none"], name
    assert not re.search(r"\bnone\b", _visible_text(html), re.I)


def test_the_bit_frame_speaks_of_the_bit_and_energy_per_bit() -> None:
    """Words: the base unit is the bit, and a temperature an energy per bit, eps = k_B T ln 2; the bits view's title
    names length, duration, mass and the bit, not temperature; the sheets' words for the page name the bit."""
    html, _ = _page()
    cap = _caption(html, "bits")
    assert "the bit" in cap and "energy per bit" in cap and "D3" in cap.replace("<sub>", "").replace("₃", "3")
    title = re.search(r'<h1 data-view="bits"[^>]*>(.*?)</h1>', html, re.S).group(1)
    assert "length, duration, mass and the bit" in title and "temperature" not in title and "tesseract" in title
    si_title = re.search(r'<h1 data-view="SI"[^>]*>(.*?)</h1>', html, re.S).group(1)
    assert "as the SI draws it" in si_title and "temperature" in si_title
    for key in ("sh.ts_cube", "sh.cube_desc"):
        assert "bit" in _sw(key), key


# ---- from the tick: the ladder tick, bit, length, mass through the bits tesseract ----

LADDER = ("tick", "bit", "length", "mass")


def _gen(q: str) -> int:
    t = {n.cell: n.generation for n in tree.tick_and_bit_tree(5)}
    return t[cube.over_tick_and_bit(q)]


def _cell_text(cell) -> str:
    """a cell as a fraction that reads (procedure/papers.md, 18 Dec): the 0 for no cell, 1, tick, bit/tick, tick/bit,
    tick², tick·bit, 1/tick, 1/(tick·bit); an exponent only for a power"""
    if cell == ():
        return "0"
    sup = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")
    part = lambda name, x: name if x == 1 else name + str(x).translate(sup)
    up = "·".join(part(n, x) for n, x in zip(("tick", "bit"), cell) if x > 0)
    down = [part(n, -x) for n, x in zip(("tick", "bit"), cell) if x < 0]
    if not down:
        return up or "1"
    return f"{up or '1'}/{down[0] if len(down) == 1 else '(' + '·'.join(down) + ')'}"


def _data_cell(cell) -> str:
    return ",".join(str(x) for x in cell)


NODE_RE = r'<g class="node[^"]*" data-cell="([-\d,]*)" data-generation="(\d+)"'


def _named(n) -> bool:
    return bool(n.quantities or n.laws)


def test_from_0_and_1_is_a_flat_tree_of_the_tick_and_the_bit() -> None:
    """Target (the owner, 17 Dec: "from the tick, like I have a simple picture like a tree in mind ... Why is it in this, I
    don't know, 4D, 5D space?"; 18 Dec: "So first 0, and then the first distinction is a 1. And with 0 and 1, we have both
    the bit and the tick at the same time"): the third view is tree.tick_and_bit_tree drawn as a family tree, flat and
    2-D: the 0 at the top (generation 0), the 1 below it (generation 1), the tick and the bit together in one row
    (generation 2), then each generation a row. Every node drawn is the
    tree's (cell, generation, parents, quantities, laws); a row too wide shows its named nodes and the rest as a
    count; the depth reaches the mass and every law (tree.first_generation_of_laws). No 4-D drawing: the tick view has
    no points, no planes, no 4-D perspective."""
    html, d = _page()
    t = d["views"]["tick"]
    tr = t["tree"]
    depth = tr["depth"]
    nodes = tree.tick_and_bit_tree(depth)
    assert depth == max(max(tree.first_generation_of_laws(depth).values()),
                        tree.first_generation_of_quantities(depth)["mass"])
    drawn = {tuple(n["cell"]): n for n in tr["nodes"]}
    whole = {n.cell: n for n in nodes}
    assert set(drawn) <= set(whole)
    assert {c for c, n in whole.items() if _named(n)} <= set(drawn)        # every named node is drawn
    for c, n in drawn.items():
        m = whole[c]
        assert n["generation"] == m.generation and n["quantities"] == list(m.quantities) and n["laws"] == list(m.laws)
        assert n["parents"] == (None if m.parents is None else [list(m.parents[0]), list(m.parents[1]), m.parents[2]])
        assert n["text"] == _cell_text(c)
    # the rest of each generation is a count, and nothing is lost
    for g in range(depth + 1):
        row = [n for n in nodes if n.generation == g]
        shown = [c for c, n in drawn.items() if n["generation"] == g]
        counted = sum(k["count"] for k in tr["collapsed"] if k["generation"] == g)
        assert len(shown) + counted == len(row), g
        assert all(not _named(whole[tuple(c)]) for k in tr["collapsed"] if k["generation"] == g for c in k["cells"])
    assert drawn[()]["generation"] == 0 and drawn[(0, 0)]["generation"] == 1
    assert drawn[(1, 0)]["generation"] == drawn[(0, 1)]["generation"] == 2
    assert drawn[()]["y"] < drawn[(0, 0)]["y"] < drawn[(1, 0)]["y"] == drawn[(0, 1)]["y"] < min(
        n["y"] for n in tr["nodes"] if n["generation"] == 3)
    assert depth == 5
    # rows: each generation one row, top to bottom
    ys = {g: {n["y"] for n in tr["nodes"] if n["generation"] == g} for g in range(depth + 1)}
    assert all(len(v) == 1 for v in ys.values()) and [min(ys[g]) for g in range(depth + 1)] == sorted(min(v) for v in ys.values())
    # the SVG carries the same nodes
    svg = re.search(r'<svg id="tree"[^>]*>(.*?)</svg>', html, re.S)
    assert svg, "the tree is drawn as one flat SVG"
    cells = re.findall(NODE_RE, svg.group(1))
    assert {c: int(g) for c, g in cells} == {_data_cell(c): n["generation"] for c, n in drawn.items()}
    sys.path.insert(0, str(ROOT / "tools"))
    from site_words import sw
    for k in tr["collapsed"]:
        m = re.search(rf'<g class="unnamed" data-generation="{k["generation"]}" data-count="{k["count"]}">(.*?)</g>',
                      svg.group(1), re.S)
        assert m and sw("hc.unnamed", n=k["count"]) in m.group(1), k
    # no 4-D: the tick view has no points to project, no rotation planes, no 4-D perspective
    assert t["points"] == [] and t["planes"] == [] and t["dims"] == 0


def test_every_edge_of_the_tree_is_its_parents_operation() -> None:
    """Target (tree.Node.parents, tree.Node.branch_of): each node after the tick and the bit is drawn with edges from its
    two parents (one edge when the two are one node), and the edge carries "×" for times and "÷" for over; the 1 hangs
    from the 0 as the first distinction, and the tick and the bit both hang from the 1, branches, not operations."""
    html, d = _page()
    tr = d["views"]["tick"]["tree"]
    drawn = {tuple(n["cell"]): n for n in tr["nodes"]}
    sign = {"times": "×", "over": "÷"}
    want = set()
    for c, n in drawn.items():
        if n["parents"]:
            l, r, op = n["parents"]
            want |= {(tuple(l), c, op), (tuple(r), c, op)}
    got = {(tuple(e["from"]), tuple(e["to"]), e["op"]) for e in tr["edges"]}
    assert got == want
    assert all(tuple(e["from"]) in drawn for e in tr["edges"])          # every parent of a drawn node is drawn
    svg = re.search(r'<svg id="tree"[^>]*>(.*?)</svg>', html, re.S).group(1)
    for c, n in drawn.items():
        if n["parents"]:
            l, r, op = n["parents"]
            m = re.search(rf'<g class="op[^"]*" data-to="{c[0]},{c[1]}" data-op="(\w+)">(.*?)</g>', svg, re.S)
            assert m and m.group(1) == op, c
            assert re.sub(r"<[^>]+>", "", m.group(2)).strip() == f"{_cell_text(l)} {sign[op]} {_cell_text(r)}", c
    assert tr["branches"] == [{"from": [], "to": [0, 0]}, {"from": [0, 0], "to": [1, 0]}, {"from": [0, 0], "to": [0, 1]}]
    lines = re.findall(r'<line class="branch" data-from="([-\d,]*)" data-to="([-\d,]*)"', svg)
    assert lines == [("", "0,0"), ("0,0", "1,0"), ("0,0", "0,1")]


def test_the_tree_lights_the_path_to_length_area_and_mass_with_the_packages_values() -> None:
    """Targets (CODATA through physics.observer.si; cube.horizon_area_per_nat; mass_scale, run 2778): the path from the
    tick is lit: the tick, whose cell a length c tick shares (t_P = si.tick_seconds(), l_P = si.in_si("L")); the bit
    (k_B ln 2); the area tick x tick, one bit of horizon = 4 ln 2 (c tick)^2; the mass 1/tick, m_P =
    si.in_si("M") and the proton m_p = m_P sqrt(alpha_G) (mass_scale.body_over_planck)."""
    import math
    from physics.modem.modulation import mass_scale
    from physics.tests.modem.modulation.test_mass_scale import _alpha_G_read
    html, d = _page()
    tr = d["views"]["tick"]["tree"]
    lit = {tuple(n["cell"]): n for n in tr["nodes"] if n.get("path")}
    assert set(lit) == {(1, 0), (0, 1), (2, 0), (-1, 0)}
    assert {lit[c]["step"] for c in lit} == {"tick", "bit", "area", "mass"}
    assert "length" in lit[(1, 0)]["quantities"] and "area" in lit[(2, 0)]["quantities"] and "mass" in lit[(-1, 0)]["quantities"]
    val = {(c, v["name"]): v["value"] for c, n in lit.items() for v in n["values"]}
    assert val[((1, 0), "t_P")] == si.tick_seconds() and val[((1, 0), "c·tick")] == si.in_si("L")
    assert val[((0, 1), "k_B ln 2")] == si.in_si("bit")
    area = float(cube.horizon_area_per_nat()) * math.log(2)
    assert val[((2, 0), "one bit of horizon")] == area * si.in_si("L") ** 2
    assert val[((-1, 0), "m_P")] == si.in_si("M")
    assert val[((-1, 0), "m_p")] == si.in_si("M") * mass_scale.body_over_planck(_alpha_G_read())
    lit_edges = {(tuple(e["from"]), tuple(e["to"])) for e in tr["edges"] if e.get("path")}
    assert lit_edges == {((1, 0), (2, 0)), ((1, 0), (-1, 0))}
    svg = re.search(r'<svg id="tree"[^>]*>(.*?)</svg>', html, re.S).group(1)
    for c in lit:
        assert re.search(rf'<g class="node path" data-cell="{c[0]},{c[1]}"', svg), c


def test_the_tick_view_says_why_the_bits_view_is_four_dimensional() -> None:
    """Target (the owner, 17 Dec: "Why is it so complicated? Why is it in this, I don't know, 4D, 5D space?"): one plain
    sentence: the bits view has four base units, so a quantity's exponents are four numbers; the tree needs two, with c
    and hbar counts every cell is tick^a bit^k."""
    html, _ = _page()
    cap = _caption(html, "tick")
    assert _sw("hc.why_four") in cap and _sw("hc.why_two").replace("^a", "a").replace("^k", "k") in cap.replace("^", "")
    sys.path.insert(0, str(ROOT / "tools"))
    from site_words import sw
    assert sw("hc.cap_tick", zero="0", one="1") in cap


def test_the_1s_box_shows_what_sits_in_it() -> None:
    """Target (the owner, 18 Dec: "we have a whole box for 1. But I don't know the contents of the box"): the 1's node is
    drawn with the box's words (hc.one_box) and every quantity and law of the cell tick^0 bit^0: the pure number,
    action, velocity and the eighteen laws that are pure numbers in bits, Dirac's, Schrödinger's and Heisenberg's among
    them. The 0's node says it is nothing (hc.zero)."""
    html, d = _page()
    one = next(n for n in d["views"]["tick"]["tree"]["nodes"] if n["cell"] == [0, 0])
    node = {n.cell: n for n in tree.tick_and_bit_tree(5)}[tree.ONE]
    assert one["quantities"] == ["pure number", "action", "velocity"] and len(one["laws"]) == 18
    svg = re.search(r'<svg id="tree"[^>]*>(.*?)</svg>', html, re.S).group(1)
    box = re.search(r'<g class="node[^"]*" data-cell="0,0"[^>]*>(.*?)</g>', svg, re.S).group(1)
    text = " ".join(re.findall(r'<text class="(?:q|law|note)"[^>]*>(.*?)</text>', box)).replace("&#x27;", "'")
    assert _sw("hc.one_box") in text.replace("  ", " ")
    flat = text.replace(" ", "")
    for name in list(node.quantities) + [{"Schroedinger": "Schrödinger", "Ampere": "Ampère"}.get(x, x) for x in node.laws]:
        assert name.replace(" ", "") in flat, name
    root = re.search(r'<g class="node[^"]*" data-cell=""[^>]*>(.*?)</g>', svg, re.S).group(1)
    assert ">0</text>" in root and _sw("hc.zero") in root


NEGATIVE_POWER = re.compile(r"(?:tick|bit)\s*(?:⁻|\^\s*\{?\s*[-−]|<sup>\s*[-−])|minus one|to the minus", re.I)


def test_the_tick_view_reads_its_cells_as_fractions() -> None:
    """Target (the owner, 18 Dec, on "a tick to the minus one": "it doesn't read very nice, does it? Use some math in there.
    Tick over bit, bit over tick"; procedure/papers.md): no label of the tick view says "to the minus one" or writes a
    negative power of the tick or the bit. Cells read as fractions and products: bit/tick, tick/bit, tick², tick·bit,
    1/tick where nothing else reads, 1/(tick·bit); an exponent only for a power. Node labels, operations, the ladder's
    formulas and words, the h1 and the caption."""
    html, d = _page()
    assert {c: _cell_text(c) for c in [(), (0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (1, -1), (-1, 1), (-1, 0), (0, -1),
                                       (-1, -1), (-4, 0), (-2, 1)]} == {
        (): "0", (0, 0): "1", (1, 0): "tick", (0, 1): "bit", (2, 0): "tick²", (1, 1): "tick·bit", (1, -1): "tick/bit",
        (-1, 1): "bit/tick", (-1, 0): "1/tick", (0, -1): "1/bit", (-1, -1): "1/(tick·bit)", (-4, 0): "1/tick⁴",
        (-2, 1): "bit/tick²"}
    tr = d["views"]["tick"]["tree"]
    assert all(n["text"] == _cell_text(tuple(n["cell"])) for n in tr["nodes"])
    svg = re.search(r'<svg id="tree"[^>]*>(.*?)</svg>', html, re.S).group(1)
    h1 = re.search(r'<h1 data-view="tick"[^>]*>(.*?)</h1>', html, re.S).group(1)
    ladder = " ".join(s["formula"] + " " + s["says"] for s in d["views"]["tick"]["ladder"])
    for where, text in (("tree", svg), ("h1", h1), ("caption", _caption(html, "tick")), ("ladder", ladder),
                        ("key", json.dumps(d["views"]["tick"]["key"], ensure_ascii=False)),
                        ("ladder list", re.search(r'<ol id="ladder">.*?</ol>', html, re.S).group(0))):
        assert not NEGATIVE_POWER.search(text), (where, NEGATIVE_POWER.search(text).group(0))


def test_the_tick_views_title_starts_from_0_and_1() -> None:
    """Target (the owner, 18 Dec: "So these are the roots of our universe based on 0 and 1"): the tick view's h1 is the
    site word hc.h1_tick, filled with the tree's own 0 and 1, and reads "From 0 and 1: ..."."""
    html, _ = _page()
    h1 = re.search(r'<h1 data-view="tick"[^>]*>(.*?)</h1>', html, re.S).group(1)
    sys.path.insert(0, str(ROOT / "tools"))
    from site_words import sw
    assert h1 == sw("hc.h1_tick", zero="0", one="1").replace("&", "&amp;") and h1.startswith("From 0 and 1: ")


# ---- invert: the switches' own basis ----

def _solve(rows: list[tuple], v: tuple) -> tuple[Fraction, ...]:
    """s with v = sum_i s_i rows[i], by Gaussian elimination over the rationals"""
    n = len(rows)
    a = [[Fraction(rows[i][j]) for i in range(n)] + [Fraction(v[j])] for j in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c])
        a[c], a[p] = a[p], a[c]
        a[c] = [x / a[c][c] for x in a[c]]
        for r in range(n):
            if r != c and a[r][c]:
                a[r] = [x - a[r][c] * y for x, y in zip(a[r], a[c])]
    return tuple(a[i][n] for i in range(n))


def test_invert_puts_the_switches_square_at_the_centre_and_ours_around_them() -> None:
    """Target (the owner, 17 Dec: "an invert button that puts the yellow tesseract nicely ordered in the center and our
    nicely ordered cube around it"): inverted, the coordinates are the switches' own, c, hbar/c, G/c^2, k_B
    (si.root), centred on the yellow figure. The yellow corners are then exactly {-1/2, 1/2}^4 in the bits view
    ({0} x {-1/2, 1/2}^3 in the SI's, where c stays on), every one of its edges a unit vector along one axis, so equal
    in any face-on view; every point of ours is the inverse map of its original place, minus the same centre."""
    import math
    _, d = _page()
    for name, axes in (("bits", si.AXES), ("SI", si.SI_AXES)):
        v = d["views"][name]
        inv = v["invert"]
        assert inv["basis"] == list(SWITCHES)
        rows = [si.root(n, axes) for n in SWITCHES]
        yellow = [p for p in v["points"] if p["kind"] == "switch"]
        s = [_solve(rows, tuple(p["v"])) for p in yellow]
        centre = tuple(sum(x[i] for x in s) / len(s) for i in range(4))
        assert inv["centre"] == [float(x) for x in centre]
        for p in v["points"]:
            assert p["w"] == [float(x - c) for x, c in zip(_solve(rows, tuple(p["v"])), centre)], (name, p["v"])
        w = {tuple(Fraction(x) for x in p["w"]) for p in yellow}
        h = Fraction(1, 2)
        if name == "bits":
            assert w == set(product((-h, h), repeat=4))
        else:
            assert w == {(0,) + x for x in product((-h, h), repeat=3)}
        pts = v["points"]
        for i, j in v["switch_edges"]:
            e = [a - b for a, b in zip(pts[i]["w"], pts[j]["w"])]
            assert sorted(abs(x) for x in e) == [0, 0, 0, 1], e
        if name == "bits":                                  # face-on: the Coxeter plane of the 4-cube, every edge equal
            face = [(math.cos(k * alphabet.half_turn() / 4), math.sin(k * alphabet.half_turn() / 4)) for k in range(4)]
            drawn = lambda e: math.hypot(sum(x * f[0] for x, f in zip(e, face)), sum(x * f[1] for x, f in zip(e, face)))
            lens = [drawn([a - b for a, b in zip(pts[i]["w"], pts[j]["w"])]) for i, j in v["switch_edges"]]
            assert max(lens) - min(lens) < 1e-12
            before = [drawn([a - b for a, b in zip(pts[i]["v"], pts[j]["v"])]) for i, j in v["switch_edges"]]
            assert max(before) - min(before) > 0.1           # before inverting it was not square


def test_invert_says_which_one_is_square() -> None:
    """Target (honesty, the Gram matrix of the switches is not the identity): after inverting ours carries the skew the
    yellow one had (its Gram matrix the inverse); the caption says in one sentence that one of the two is square and
    which one is the choice of basis; the button is labelled with its site word and starts unpressed."""
    html, d = _page()
    g = d["views"]["bits"]["gram"]
    assert g != [[int(i == j) for j in range(4)] for i in range(4)]
    for name in ("bits", "SI"):
        assert _sw("hc.invert_honest") in _caption(html, name), name
    m = re.search(r'<button id="invert"[^>]*aria-pressed="false"[^>]*>(.*?)</button>', html)
    assert m and m.group(1) == _sw("hc.invert") == "invert"


def test_the_ladders_generations_are_the_trees() -> None:
    """Target (run 2778, tree.tick_and_bit_tree; the owner, 18 Dec: the 0, then the 1, then the tick and the bit together):
    the tick and the bit are generation 2, the length c tick a tick as well (generation 2, the tick's own cell), the
    mass 1/tick generation 3; the bit's horizon area (c tick)², tick², generation 3."""
    _, d = _page()
    steps = {s["step"]: s for s in d["views"]["tick"]["ladder"]}
    for step, q in zip(LADDER, ("time", "entropy", "length", "mass")):
        assert steps[step]["generation"] == _gen(q), step
    assert [steps[s]["generation"] for s in LADDER] == [2, 2, 2, 3]
    assert steps["bit"]["area_generation"] == _gen("area") == 3


def test_the_ladders_numbers_are_the_packages() -> None:
    """Targets (CODATA through physics.observer.si; cube.horizon_area_per_nat; mass_scale, run 2778): the tick
    t_P = sqrt(hbar G/c^5) = si.tick_seconds(); the bit k_B ln 2 = si.in_si("bit") J/K, one bit of horizon 4 ln 2
    (c tick)^2; the length c tick = si.in_si("L"); the mass m_P = sqrt(hbar c/G) = si.in_si("M"), and the proton's
    m_p = m_P sqrt(alpha_G), alpha_G the machine's 2^-127 read by the proton, CODATA's m_p within the mass's share of
    G's uncertainty."""
    import math
    from physics.data import codata
    from physics.modem.modulation import mass_scale
    from physics.tests.modem.modulation.test_mass_scale import _alpha_G_bare, _alpha_G_read, _sigma_mass
    _, d = _page()
    s = {x["step"]: x for x in d["views"]["tick"]["ladder"]}
    assert s["tick"]["value"] == si.tick_seconds() and s["tick"]["unit"] == "s"
    assert s["bit"]["value"] == si.in_si("bit") and s["bit"]["unit"] == "J/K"
    assert s["bit"]["area_ticks"] == float(cube.horizon_area_per_nat()) * math.log(2)
    assert s["bit"]["area_m2"] == s["bit"]["area_ticks"] * si.in_si("L") ** 2
    assert s["length"]["value"] == si.in_si("L") and s["length"]["unit"] == "m"
    assert abs(s["length"]["value"] / (si.value("c") * si.tick_seconds()) - 1) < 1e-15
    assert s["mass"]["value"] == si.in_si("M") and s["mass"]["unit"] == "kg"
    assert s["mass"]["proton"] == si.in_si("M") * mass_scale.body_over_planck(_alpha_G_read())
    assert s["mass"]["proton_bare"] == si.in_si("M") * mass_scale.body_over_planck(_alpha_G_bare())
    assert abs(s["mass"]["proton"] / codata.value("proton mass")[0] - 1) < _sigma_mass()
    assert [x["formula"] for x in d["views"]["tick"]["ladder"]] == [
        "t_P = √(ħG/c⁵)", "k_B ln 2; one bit of horizon = 4 ln 2 (c·tick)²", "c·tick", "m_P = √(ħc/G); m_p = m_P √α_G"]

# ---- the SI's frame: the tesseract as the SI draws it ----

def test_the_sis_frame_corners_axes_roots_and_edges_are_the_packages() -> None:
    """16 corners: the two classes of corners (+-1/2)^4 of triality, doubled; 8 axes doubled at +-2 e_i; the 24 roots
    of D4 at the square faces; 32 edges between corners that differ in one coordinate; 32 edge midpoints."""
    _, d = _page()
    s = d["views"]["SI"]
    cls = si.shortest_classes()
    double = lambda vs: {tuple(int(2 * x) for x in v) for v in vs}
    assert set(_at(s, "corner-even")) == double(cls["even corners"]) and len(_at(s, "corner-even")) == 8
    assert set(_at(s, "corner-odd")) == double(cls["odd corners"]) and len(_at(s, "corner-odd")) == 8
    lk = _at(s, "axis")
    assert set(lk) == double(cls["axes"])
    assert {p["label"] for p in lk.values()} == {s + n for s in "+−" for n in ("T", "L", "M", "Θ")}
    assert set(_at(s, "root")) == set(si.lattice_roots(si.SI_AXES)) and len(_at(s, "root")) == 24
    pts = s["points"]
    assert len(s["edges"]) == 32 and all(
        sum(x != y for x, y in zip(pts[a]["v"], pts[b]["v"])) == 1 for a, b in s["edges"])
    assert set(_at(s, "mid")) == {v for v in product((-1, 0, 1), repeat=4) if sum(x * x for x in v) == 3}
    assert len(s["caps"]) == 64                                   # 32 + 64 = the 24-cell's 96 edges


def test_the_sis_frame_constants_sit_on_their_roots_with_the_equations() -> None:
    """c = L/T, hbar/c = L M, G/c^2 = L/M, k_B/c^2 = M/Theta, and their inverses, labelled at si.root(name)."""
    html, d = _page()
    s = d["views"]["SI"]
    roots = _at(s, "root")
    labels = {"c": "c", "hbar": "ħ/c", "G": "G/c²", "k_B": "k_B/c²"}
    inverse = {"c": "1/c", "hbar": "c/ħ", "G": "c²/G", "k_B": "c²/k_B"}
    for n in si.CONSTANTS:
        r = si.root(n, si.SI_AXES)
        assert roots[r]["label"] == labels[n] and roots[r]["constant"]
        assert roots[tuple(-x for x in r)]["label"] == inverse[n]
    assert s["equations"] == ["c = L/T", "ħ/c = L M", "G/c² = L/M", "k_B/c² = M/Θ"]
    for eq in ("c = L/T", "ħ/c = L M", "G/c² = L/M", "k<sub>B</sub>/c² = M/Θ"):
        assert eq in html, eq
    assert s["planck"][1] == "L = √(ħ G/c³)" and s["planck"][2] == "M = √(ħ c/G)"


def test_the_sis_frame_laws_sit_where_the_cube_puts_them_with_alpha_on_hbars_root() -> None:
    """Every law of cube.LAWS is on the SI's view: root laws on their root, the squared Planck groups on doubled axes,
    the in-between laws and Jeans off the lattice at their own coordinates (T = 0 for all), alpha on hbar's root."""
    _, d = _page()
    s = d["views"]["SI"]
    roots, lk, between = _at(s, "root"), _at(s, "axis"), _at(s, "between")
    placed = {law for p in s["points"] for law in p["laws"]}
    assert placed == set(cube.LAWS)
    assert set(roots[(0, 0, 1, 1)]["laws"]) == {"Hawking temperature", "Bekenstein-Hawking"}
    assert {"Unruh", "Wien", "Bekenstein bound"} <= set(roots[(0, 1, 0, 1)]["laws"])
    assert roots[(0, 1, 0, -1)]["laws"] == []                     # G k_B: the empty root
    assert lk[(0, 2, 0, 0)]["laws"] == ["Planck length"]
    assert set(lk[(0, 0, 2, 0)]["laws"]) == {"Planck mass", "COW", "alpha_G", "Chandrasekhar"}
    assert all(cube.place_on_axes(law, "SI") == "doubled axis" for p in lk.values() for law in p["laws"])
    assert between[(0, 3, -1, 4)]["laws"] == ["Stefan-Boltzmann"] and between[(0, 1, -2, 1)]["laws"] == ["Jeans"]
    assert {law for p in between.values() for law in p["laws"]} == {
        n for n in cube.LAWS if cube.place_on_axes(n, "SI") == "neither"}
    assert all(p["v"][0] == 0 for p in s["points"] if p["laws"])
    hb = roots[si.root("hbar", si.SI_AXES)]
    assert hb.get("alpha") == "α" and {"Coulomb", "Ampere", "von Klitzing"} <= set(hb["laws"])


def test_the_sis_frame_cube_of_switches_carries_the_cheat_sheets_corners() -> None:
    """The SI's standard view: the eight corners of cheatsheet.CUBE_CORNERS at cube.over_axes(..., "SI") of their
    switches, twelve edges, each switching one constant on; the page names it the SI's frame."""
    html, d = _page()
    sw = [p for p in d["views"]["SI"]["points"] if p["kind"] == "switch"]
    assert {p["key"] for p in sw} == set(cheatsheet.CUBE_CORNERS)
    assert all(p["word"] == cheatsheet.CUBE_CORNERS[p["key"]][0] for p in sw)
    assert all(tuple(p["v"]) == (0,) + tuple(cube.over_axes(tuple(p["s"]), "SI")) for p in sw)
    assert len(d["views"]["SI"]["switch_edges"]) == 12
    assert "triality" in _caption(html, "SI").lower() and "SI's frame" in _caption(html, "SI")


def test_the_page_is_self_contained_and_its_script_parses() -> str | None:
    html, _ = _page()
    assert "http://" not in html and "https://" not in html and "<link" not in html
    assert "prefers-color-scheme" in html and "standard view" in html
    low = html.lower()
    assert not [p for p in PHRASES if p.lower() in low]
    node = shutil.which("node")
    if not node:
        return "skip"
    script = re.findall(r"<script>(.*?)</script>", html, re.S)[0]
    with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False) as f:
        f.write(script)
    try:
        subprocess.run([node, "--check", f.name], check=True, capture_output=True)
    finally:
        pathlib.Path(f.name).unlink()
    return None


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            res = fn()
            print("skip" if res == "skip" else "ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
