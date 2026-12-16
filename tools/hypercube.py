"""Draw the cube of physics over the four base units, into site/hypercube/index.html.

    python tools/hypercube.py [--site site]

write(path) produces one self-contained page (inline script and style, no network); build_site(site_dir) wraps it
with the site navigation bar and theme toggle into <site_dir>/hypercube/index.html. The page has two views, one
switch between them, and every coordinate comes from the package (physics.math.units through physics.observer.si,
physics.math.cube):
  * "bits", the page's first view: the base units (T, L, M, bit) (run 2769). The constants span D3 + Z: twelve roots
    (si.lattice_roots), the bit's axis in the lattice itself (si.in_lattice: k_B, length one), the dual's shortest
    vectors the eight corners (+-1/2)^3 over (T, L, M) (si.dual_shortest), drawn doubled as the cube [-1, 1]^3 whose
    edge midpoints are the roots; laws at cube.in_bits, where k_B has left every law;
  * "SI", as the SI draws it: (T, L, M, Theta), the kelvin a base unit. The constants span D4; the corners (+-1/2)^4,
    doubled, in two classes of triality, the axes doubled, the 24 roots at the tesseract's square faces; laws at
    cube.LAWS with k_B.
In both, the axes not in the lattice are drawn doubled at +-2 e_i, the apexes of caps over the cells (in bits a rhombic
dodecahedron, in the SI's frame a 24-cell), and the cube of switches hbar, G, k_B sits at cube.over_axes.
The page states each law that moves between the two: its corner and place in the SI's frame and in bits.

The lift of a law: a group hbar^a G^b k_B^d of the cube (c = 1) is taken with the power of c that makes each constant
a root or, over the bit, k_B its axis (si.C_POWER, si.SI_C_POWER). The constants' vectors have no T, so the group
lands in the hyperplane T = 0, at (0, cube.over_axes(group, frame)). The group is taken primitive with its first
nonzero exponent positive (as cube.positive_roots_filled), so a law and its inverse share a place.
"""
from __future__ import annotations

import argparse
import html
import json
import pathlib
import re
import sys
from fractions import Fraction
from itertools import product

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src" / "python"))
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

from physics.observer.sheets import cheatsheet  # noqa: E402
from physics.math import cube  # noqa: E402
from physics.observer import si      # noqa: E402
from site_words import sw_html  # noqa: E402

OUT = ROOT / "site" / "hypercube" / "index.html"
FRAMES = {"bits": (si.AXES, "bit"), "SI": (si.SI_AXES, "SI")}     # view: (axes over units, frame of cube)
AXIS_SYMBOL = {"T": "T", "L": "L", "M": "M", "Theta": "Θ", "bit": "bit"}
CONST_SYMBOL = {"hbar": "ħ", "G": "G", "k_B": "k_B", "c": "c"}
LAW_DISPLAY = {"Schroedinger": "Schrödinger", "Ampere": "Ampère", "alpha_G": "α_G"}
SUP = str.maketrans("0123456789-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁻")
CHARGE_LAWS = ("Coulomb", "Ampere", "von Klitzing")
PLACE_KIND = {"root": "root", "doubled axis": "axis", "origin": "origin", "neither": "between"}
PLACE_WORD = {"root": "on a root", "doubled axis": "on a doubled axis", "origin": "at the origin",
              "neither": "off the lattice"}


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
    """one view of the page: its points, edges, caps, cube of switches, equations and Planck units"""
    axes, frame = FRAMES[name]
    sym = [AXIS_SYMBOL[a] for a in axes]
    points: list[dict] = []
    index: dict[tuple, int] = {}

    def add(v, kind, **kw) -> dict:
        v = _ints(v)
        p = {"id": len(points), "kind": kind, "v": list(v), "units": units(v, axes), "product": monomial(v, axes),
             "label": "", "names": [], "laws": []}
        p.update(kw)
        points.append(p)
        index[(kind, v)] = p["id"]
        return p

    dual = "D4's dual" if name == "SI" else "D3's dual"
    corners = [v for v in si.dual_shortest(axes) if sum(1 for x in v if x) > 1]
    for cls in ("even", "odd"):
        for h in sorted((v for v in corners if (sum(1 for x in v if x < 0) % 2 == 0) == (cls == "even")), reverse=True):
            note = f" ({cls} class of triality)" if name == "SI" else f" ({cls} number of minus signs)"
            add([2 * x for x in h], "corner-" + cls, names=[f"corner of {dual}'s shortest vectors, doubled{note}"])
    for i, s in product(range(4), (1, -1)):
        u = tuple(s * int(i == j) for j in range(4))
        sign = "+" if s > 0 else "−"
        if si.in_lattice(u, axes):                         # the bit: an axis of the lattice itself, not doubled
            add(u, "bit", label=monomial(u, axes), constant=True,
                names=[f"the axis {sign}{sym[i]} is in the lattice: {sym[i]} = {monomial(u, axes)}, length one, "
                       "no square root"])
            continue
        planck = monomial(u, axes)
        add([2 * x for x in u], "axis", label=sign + sym[i],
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

    for key, (word, _tex) in cheatsheet.CUBE_CORNERS.items():
        switched = set(key.split()) - {"c"}
        s = tuple(int(a in switched) for a in cube.AXES)
        label = " ".join(CONST_SYMBOL[a] for a in cube.AXES if a in switched) or "c = 1"
        add((0,) + tuple(cube.over_axes(s, frame)), "switch", label=label, key=key, word=word, s=list(s),
            names=[f"corner of the cube of switches: {word}", f"the image of the switches under cube.over_axes ({frame})"])
    sw = [p for p in points if p["kind"] == "switch"]
    switch_edges = [[a["id"], b["id"]] for k, a in enumerate(sw) for b in sw[k + 1:]
                    if sum(x != y for x, y in zip(a["s"], b["s"])) == 1]

    equations = [f"{monomial(si.root(n, axes), axes)} = {units(si.root(n, axes), axes)}" for n in si.CONSTANTS]
    planck = [f"{AXIS_SYMBOL[n]} = {monomial([int(n == m) for m in axes], axes)}" for n in axes]
    cells = "rhombic dodecahedron caps" if name == "bits" else "24-cell caps"
    layers = {"corner-even": "corners, even class", "corner-odd": "corners, odd class", "axis": "axes (doubled)",
              "root": "constants", "laws": "laws", "between": "in-between laws", "mid": "edge midpoints",
              "caps": cells, "switch": "cube of switches", "edges": "tesseract edges" if name == "SI" else "cube edges"}
    if not any(p["kind"] == "mid" for p in points):
        del layers["mid"]
    counts = {k: sum(p["kind"] == k for p in points) for k in
              ("corner-even", "corner-odd", "axis", "bit", "root", "mid", "origin", "between", "switch")}
    return {"frame": name, "axes": sym, "points": points, "edges": edges, "caps": caps, "switch_edges": switch_edges,
            "equations": equations, "planck": planck, "between": between, "layers": layers, "counts": counts,
            "key": _key(name, counts)}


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
    return [["--even", f"{c['corner-even']} corners (±1,±1,±1) over (T, L, M), even number of minus signs"],
            ["--odd", f"{c['corner-odd']} corners, odd number of minus signs"],
            ["--axis", f"{c['axis']} axes T, L, M, doubled, at ±2e<sub>i</sub>"],
            ["--bit", f"{c['bit']} ends of the bit's axis, ±e<sub>bit</sub>: k<sub>B</sub>, in the lattice"],
            ["--root", f"{c['root']} roots ±e<sub>i</sub>±e<sub>j</sub>: the cube's edge midpoints; the constants labelled"],
            ["--law", "a ring: laws sit there (names beside); the origin is pure counting"],
            ["--alpha", "α: charge on ħ's root"],
            ["--between", f"{c['between']} in-between place, off the lattice"],
            ["--switch", f"{c['switch']} corners of the cube of switches (standard view)"]]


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
    return {"open": "bits", "views": {v: view(v) for v in FRAMES}, "moves": moves(), "law_display": LAW_DISPLAY}


def _moves_table(d: dict) -> str:
    def cell(m: dict) -> str:
        c = "none: pure counting" if m["corner"] == "1" else m["corner"].replace("k_B", "k<sub>B</sub>")
        return f"{c}, {PLACE_WORD[m['place']]}"

    rows = ["<tr><th>law</th><th>in the SI's frame</th><th>in bits</th><th>k<sub>B</sub> becomes</th></tr>"]
    for m in d["moves"]:
        name = d["law_display"].get(m["law"], m["law"]).replace("-", "–").replace("α_G", "α<sub>G</sub>")
        ln2 = ", ".join(f"(ln 2)<sup>{'−' if g < 0 else ''}{abs(g)}</sup>" for g in m["ln2"] if g) or "1"
        rows.append(f"<tr><td>{name}</td><td>{cell(m['si'])}</td><td>{cell(m['bits'])}</td><td>{ln2}</td></tr>")
    return '<table id="moves">' + "".join(rows) + "</table>"


def render(d: dict) -> str:
    blob = json.dumps(d, ensure_ascii=False).replace("</", "<\\/")
    sub = lambda xs: ", &nbsp; ".join(e.replace("k_B", "k<sub>B</sub>") for e in xs)
    g = cube.gram(cube.AXES, "bit")
    assert all(g[i][j] == 0 for i in range(3) for j in range(3) if i != j)
    rep = {"%%DATA%%": blob, "%%EQ_BITS%%": sub(d["views"]["bits"]["equations"]),
           "%%PLANCK_BITS%%": sub(d["views"]["bits"]["planck"]), "%%EQ_SI%%": sub(d["views"]["SI"]["equations"]),
           "%%PLANCK_SI%%": sub(d["views"]["SI"]["planck"]), "%%MOVES%%": _moves_table(d),
           "%%GRAM_BITS%%": "diag(" + ", ".join(str(g[i][i]) for i in range(3)) + ")",
           "%%VIEW_BITS%%": sw_html("hc.view_bits"), "%%VIEW_SI%%": sw_html("hc.view_si")}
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
  --alpha: #c0392b; --switch: #b08a1e; --mid: #b9b9b4; --cap: #d8d4c8; --bit: #0f8b8d;
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #17181a; --fg: #e4e4e0; --muted: #9a9a96; --faint: #444; --panel: #222326; --edge: #8c8c88;
    --even: #6fa8e0; --odd: #e8935a; --axis: #5cc488; --root: #b29be0; --law: #d6d6d2; --between: #8a8a8a;
    --alpha: #ff7b6b; --switch: #e0bd4f; --mid: #555; --cap: #3d3b35; --bit: #4fd1d3;
  }
}
* { box-sizing: border-box; }
body { margin: 0; background: var(--bg); color: var(--fg); font: 14px/1.45 system-ui, sans-serif; }
main { display: grid; grid-template-columns: minmax(0, 1fr) 300px; gap: 12px; padding: 12px; }
@media (max-width: 900px) { main { grid-template-columns: 1fr; } }
h1 { font-size: 18px; font-weight: 600; margin: 4px 0 8px; }
#stage { position: relative; background: var(--panel); border-radius: 6px; min-height: 520px; }
canvas { width: 100%; height: 72vh; min-height: 520px; display: block; cursor: grab; }
#tip { position: absolute; pointer-events: none; background: var(--bg); color: var(--fg); border: 1px solid var(--faint);
  border-radius: 4px; padding: 6px 8px; font-size: 12px; max-width: 340px; display: none; box-shadow: 0 2px 6px rgba(0,0,0,.15); }
#tip b { font-weight: 600; }
aside { font-size: 13px; }
fieldset { border: 1px solid var(--faint); border-radius: 6px; margin: 0 0 10px; padding: 6px 10px 8px; }
legend { color: var(--muted); padding: 0 4px; }
label { display: flex; align-items: center; gap: 6px; margin: 2px 0; }
.sl { display: grid; grid-template-columns: 46px 1fr 44px; align-items: center; gap: 6px; }
.sl span:last-child { color: var(--muted); font-variant-numeric: tabular-nums; text-align: right; }
input[type=range] { width: 100%; }
button { font: inherit; background: var(--bg); color: var(--fg); border: 1px solid var(--edge); border-radius: 4px;
  padding: 3px 10px; cursor: pointer; margin: 2px 4px 2px 0; }
.sw { display: inline-block; width: 11px; height: 11px; border-radius: 50%; }
.cap { grid-column: 1 / -1; max-width: 980px; color: var(--fg); }
.cap p { margin: 6px 0; }
.eq { font-family: "STIX Two Math", "Cambria Math", serif; font-size: 15px; }
.muted { color: var(--muted); }
[hidden] { display: none !important; }
#moves { border-collapse: collapse; margin: 6px 0; font-size: 13px; }
#moves th, #moves td { text-align: left; padding: 2px 10px 2px 0; border-bottom: 1px solid var(--faint); }
#moves th { color: var(--muted); font-weight: 500; }
</style>
</head>
<body>
<main>
<section>
<h1 data-view="bits">The cube of physics over the base units: time, length, mass and the bit</h1>
<h1 data-view="SI" hidden>The cube of physics as the SI draws it, over time, length, mass and temperature</h1>
<div id="stage"><canvas id="c"></canvas><div id="tip"></div></div>
</section>
<aside>
<fieldset><legend>base units</legend>
<label><input type="radio" name="frame" value="bits" checked> %%VIEW_BITS%%</label>
<label><input type="radio" name="frame" value="SI"> %%VIEW_SI%%</label>
</fieldset>
<fieldset><legend>motion</legend>
<button id="play">pause</button><button id="std">standard view</button><button id="reset">reset</button>
<div class="sl"><span>4D</span><input id="p4" aria-label="4D perspective" type="range" min="0" max="0.4" step="0.01" value="0.22"><span id="p4v"></span></div>
</fieldset>
<fieldset><legend>rotation planes (radians)</legend><div id="angles"></div></fieldset>
<fieldset><legend>layers</legend><div id="layers"></div></fieldset>
<fieldset><legend>key</legend><div id="key"></div>
<p class="muted" style="margin:6px 0 0">Drag to turn the 3D view, wheel to zoom, hover a point for its place, names and laws.</p>
</fieldset>
</aside>
<div class="cap" id="hc-explain" data-view="bits">
<p>Our base units are time T, length L, mass M and the bit. Entropy is counted in bits, and a
temperature is an energy per bit, ε = k<sub>B</sub>T ln 2, Landauer's energy of one bit; the kelvin is then
M L² T⁻² bit⁻¹. The constants, each with the power of c that makes it so, are over the base units</p>
<p class="eq">%%EQ_BITS%%</p>
<p>c, ħ/c and G/c² are roots ±e<sub>i</sub> ± e<sub>j</sub> over (T, L, M), and k<sub>B</sub> is the bit's own axis, of
length one, not a root. The four have determinant −2, all of the 2 in c, ħ and G, and span D<sub>3</sub> ⊕ ℤ: twelve
roots, the midpoints of the twelve edges of the cube [−1, 1]³ over (T, L, M). Its eight corners (±1, ±1, ±1) are twice
the shortest vectors (±½)³ of D<sub>3</sub>'s dual, one class of eight, two tetrahedra with an even and an odd number of
minus signs. The axes T, L and M are in the dual only; doubled, at ±2e<sub>i</sub>, they are the apexes of caps over the
cube's six faces, and with the eight corners the fourteen vertices of a rhombic dodecahedron whose twelve faces are
centred on the roots. The bit sits at ±e<sub>bit</sub>, not doubled: it is in the lattice itself.</p>
<p>Written in bits, every law loses k<sub>B</sub>, its power going into a power of ln 2
(k<sub>B</sub><sup>n</sup> → (ln 2)<sup>−n</sup>), and the cube folds onto its ħ–G face. Every law then lies in the
plane T = 0, bit = 0: on ħ's or G's root, on a doubled axis (the squared Planck groups, and Hawking's temperature and
the Bekenstein–Hawking entropy on the mass axis), or at the origin, where the ideal gas, Boltzmann's factor and
equipartition are pure counting. Only Hawking's luminosity and lifetime stay in between. Coulomb, Ampère and von Klitzing
sit on ħ's root with α in between: e²/(4π ε<sub>0</sub>) = α ħ c. The laws that move, from the SI's frame to bits:</p>
%%MOVES%%
<p>The standard view looks along T, with all six angles at zero: the plane T = 0 is then the cube of the switches
ħ, G, k<sub>B</sub> with c = 1, drawn as the image of {0, 1}<sup>3</sup>, here a right box: ħ and G are the two
diagonals of the length–mass face and k<sub>B</sub> the bit's axis at right angles to both, Gram matrix %%GRAM_BITS%%.
The axes rotated into the standard view, written over the constants, are the Planck units and the bit:</p>
<p class="eq">%%PLANCK_BITS%%</p>
<p class="muted">Generated from the package (units, cube, cheatsheet); every coordinate is exact.</p>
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
<p class="muted">Generated from the package (units, cube, cheatsheet); every coordinate is exact.</p>
</div>
</main>
<script type="application/json" id="data">%%DATA%%</script>
<script>
"use strict";
const D = JSON.parse(document.getElementById("data").textContent);
let view = "bits", V = D.views[view], P = V.points;
const PLANES = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
const ang = [0, 0, 0, 0, 0, 0];
const SPIN = 0.15;   // play: the view turns about the vertical axis; the 4D angles stay
const LAYERS = [
  ["corner-even", "corners, even class", false, "--even"], ["corner-odd", "corners, odd class", false, "--odd"],
  ["axis", "axes (doubled)", false, "--axis"], ["root", "constants", true, "--root"],
  ["laws", "laws", false, "--law"], ["between", "in-between laws", false, "--between"],
  ["mid", "edge midpoints", false, "--mid"], ["caps", "caps", false, "--cap"],
  ["switch", "cube of switches", true, "--switch"], ["edges", "edges", true, "--edge"]];
const on = {};
let playing = true, yaw = 0.5, pitch = 0.28, zoom = 1, persp4 = 0.22, tween = null, drag = null, hover = -1;
// a reader who asks for less motion gets the standard view standing still; play starts it
if (window.matchMedia && matchMedia("(prefers-reduced-motion: reduce)").matches) playing = false;
const cv = document.getElementById("c"), ctx = cv.getContext("2d"), tip = document.getElementById("tip");
const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
const lawName = n => D.law_display[n] || n;
const html = s => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/k_B/g, "k<sub>B</sub>");

function buildControls() {
  const a = document.getElementById("angles");
  PLANES.forEach((pl, i) => {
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
}
function setView(v) {                                          // the one switch: the base units or the SI's frame
  view = v; V = D.views[v]; P = V.points; hover = -1; tip.style.display = "none";
  document.querySelectorAll("[data-view]").forEach(e => { e.hidden = e.dataset.view !== v; });
  document.querySelectorAll('input[name=frame]').forEach(r => { r.checked = r.value === v; });
  document.querySelectorAll("#angles .sl").forEach((row, i) => {
    row.querySelector("span").textContent = V.axes[PLANES[i][0]] + V.axes[PLANES[i][1]];
    row.querySelector("input").setAttribute("aria-label", "rotation in the " + V.axes[PLANES[i][0]] + V.axes[PLANES[i][1]] + " plane");
  });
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
function rot4() {
  let m = [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]];
  PLANES.forEach(([i, j], k) => {
    const c = Math.cos(ang[k]), s = Math.sin(ang[k]);
    const ri = m[i].slice(), rj = m[j].slice();
    for (let q = 0; q < 4; q++) { m[i][q] = c * ri[q] - s * rj[q]; m[j][q] = s * ri[q] + c * rj[q]; }
  });
  return m;
}
function project(m, v, W, H) {
  const q = [0, 1, 2, 3].map(i => m[i][0]*v[0] + m[i][1]*v[1] + m[i][2]*v[2] + m[i][3]*v[3]);
  const f4 = 1 / Math.max(0.25, 1 - persp4 * q[0]);          // perspective from 4D along the T slot
  let x = q[1] * f4, y = q[2] * f4, z = q[3] * f4;             // (L, M, Θ) slots
  const cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch);
  let x1 = cy * x + sy * z, z1 = -sy * x + cy * z;
  let y1 = cp * y - sp * z1, z2 = sp * y + cp * z1;
  const f3 = 16 / (16 - z2);
  const s = zoom * Math.min(W, H) / 7.5;
  return { x: W / 2 + s * f3 * x1, y: H / 2 - s * f3 * y1, z: z2, f: f3 * f4 };
}
function text(t, x, y) {                                       // "k_B" drawn with a lowered B
  const parts = t.split(/_(\w)/);
  for (let i = 0; i < parts.length; i++) {
    if (!parts[i]) continue;
    const sub = i % 2 === 1, font = ctx.font;
    if (sub) ctx.font = font.replace(/(\d+)px/, (m, n) => Math.round(n * 0.75) + "px");
    ctx.fillText(parts[i], x, y + (sub ? 3 : 0));
    x += ctx.measureText(parts[i]).width;
    ctx.font = font;
  }
}
function visible(p) {
  if (p.kind === "bit") return on.root;
  if (p.kind === "origin") return on.laws;
  if (p.kind === "root") return on.root || (on.laws && p.laws.length > 0);
  if (p.kind === "axis") return on.axis || (on.laws && p.laws.length > 0);
  return !!on[p.kind];
}
let scr = [];
function draw() {
  const dpr = window.devicePixelRatio || 1, W = cv.clientWidth, H = cv.clientHeight;
  if (cv.width !== W * dpr || cv.height !== H * dpr) { cv.width = W * dpr; cv.height = H * dpr; }
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.clearRect(0, 0, W, H);
  const m = rot4();
  scr = P.map(p => project(m, p.v, W, H));
  const line = (a, b, col, w, alpha) => {
    ctx.strokeStyle = col; ctx.globalAlpha = alpha; ctx.lineWidth = w;
    ctx.beginPath(); ctx.moveTo(scr[a].x, scr[a].y); ctx.lineTo(scr[b].x, scr[b].y); ctx.stroke(); ctx.globalAlpha = 1;
  };
  if (on.caps) V.caps.forEach(([a, b]) => line(a, b, css("--cap"), 1, 0.9));
  if (on.edges) V.edges.forEach(([a, b]) => line(a, b, css("--edge"), 1.2, 0.75));
  if (on.switch) V.switch_edges.forEach(([a, b]) => line(a, b, css("--switch"), 1.6, 0.9));
  const order = P.map((p, i) => i).filter(i => visible(P[i])).sort((a, b) => scr[a].z - scr[b].z);
  const colour = { "corner-even": "--even", "corner-odd": "--odd", axis: "--axis", root: "--root", mid: "--mid",
                   between: "--between", switch: "--switch", bit: "--bit", origin: "--law" };
  ctx.textBaseline = "middle";
  for (const i of order) {
    const p = P[i], s = scr[i];
    const r = { "corner-even": 4.5, "corner-odd": 4.5, axis: 5, bit: 5, root: 3.6, mid: 2, origin: 3, between: 2.6, switch: 3.2 }[p.kind] * Math.sqrt(s.f);
    const showDot = p.kind === "root" ? on.root : p.kind === "axis" ? on.axis : true;
    if (showDot) {
      ctx.fillStyle = css(colour[p.kind]);
      ctx.globalAlpha = p.kind === "mid" ? 0.8 : 1;
      ctx.beginPath(); ctx.arc(s.x, s.y, r, 0, 2 * Math.PI); ctx.fill(); ctx.globalAlpha = 1;
    }
    if (on.laws && p.laws.length && p.kind !== "between") {
      ctx.strokeStyle = css("--law"); ctx.lineWidth = 1;
      ctx.beginPath(); ctx.arc(s.x, s.y, r + 3, 0, 2 * Math.PI); ctx.stroke();
    }
    ctx.font = "12px system-ui, sans-serif";
    let dy = 0;
    if (p.label && ((p.kind === "root" && on.root) || (p.kind === "axis" && on.axis) || p.kind === "bit" || p.kind === "switch")) {
      ctx.fillStyle = css(colour[p.kind]);
      ctx.font = p.kind === "switch" ? "bold 12px system-ui, sans-serif" : "12px system-ui, sans-serif";
      text(p.label, s.x + r + 4, s.y + (p.kind === "switch" ? 12 : 0)); dy = 13;
    }
    if (p.alpha && (on.root || on.laws)) {
      ctx.fillStyle = css("--alpha"); ctx.font = "bold 13px serif";
      ctx.fillText("α", s.x - r - 12, s.y);
    }
    if (on.laws && p.laws.length && (p.kind !== "between" || on.between)) {
      const names = p.laws.map(lawName);
      const t = names.length > 3 ? names.slice(0, 3).join(", ") + ` +${names.length - 3}` : names.join(", ");
      ctx.fillStyle = css(p.kind === "between" ? "--between" : "--law"); ctx.font = "11px system-ui, sans-serif";
      text(t, s.x + r + 4, s.y + dy);
    }
  }
  if (hover >= 0 && visible(P[hover])) {
    const s = scr[hover];
    ctx.strokeStyle = css("--fg"); ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.arc(s.x, s.y, 9, 0, 2 * Math.PI); ctx.stroke();
  }
}
function frac(x) { return x < 0 ? "−" + (-x) : String(x); }
function showTip(i, mx, my) {
  if (i < 0) { tip.style.display = "none"; return; }
  const p = P[i];
  const rows = [`<b>(${p.v.map(frac).join(", ")})</b> over (${V.axes.join(", ")})`];
  if (p.label) rows.push(`<b>${html(p.label)}</b>`);
  rows.push(`unit ${html(p.units)} &nbsp;=&nbsp; ${html(p.product)}`);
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
    if (!visible(p) || !scr[i]) return;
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
  syncSliders();
  draw();
  requestAnimationFrame(tick);
}
buildControls();
setView(location.hash === "#si" ? "SI" : view);
syncPlay();
if (location.hash === "#standard") { standardView(); tween = null; ang.fill(0); yaw = 0.5; pitch = 0.28; }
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
        print(f"wrote {rel} ({name}): " + ", ".join(f"{k} {n}" for k, n in v["counts"].items() if n)
              + f", edges {len(v['edges'])}, caps {len(v['caps'])}")
    print(f"laws that move into bits: {len(d['moves'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
