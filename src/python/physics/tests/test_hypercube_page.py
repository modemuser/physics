"""The hypercube page (tools/hypercube.py): the cube of physics drawn over the base units. The page opens on the
bit frame, (T, L, M, bit), the base units since run 2769, drawn as a cube: Okun's cube of c, hbar, G over (T, L, M),
with the bit a short line beside it on which no law leaves zero (Tom, 17 Dec: "the time, length, mass and bit
hypercube is just a normal cube"). One switch of three shows it as the SI draws it, the tesseract over (T, L, M, Theta)
with its triality, or folded onto the tick, c and hbar counts too (run 2777), every law at tick^a with the tree's
generation (run 2778). The page is written into a temporary folder and its embedded data checked against the package
(units, cube, tree, cheatsheet, views_sheet)."""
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
from physics.math import cube, tree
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


# ---- the bit frame: the base units (T, L, M, bit), the page's first view ----

def test_the_page_opens_on_the_bit_frame_with_one_switch_of_three_views() -> None:
    """Target (Tom, 16 Dec: "rewriting our base units into bits ... so I can see the new hypercube"; 17 Dec: the tree
    "shows it's up to 4-dimensional"): the page opens on the base units (T, L, M, bit); one radio group of three shows
    it as the SI draws it, over (T, L, M, Theta), or folded onto the tick."""
    html, d = _page()
    assert d["open"] == "bits" and set(d["views"]) == {"bits", "SI", "tick"}
    assert d["views"]["bits"]["axes"] == ["T", "L", "M", "bit"] and d["views"]["SI"]["axes"] == ["T", "L", "M", "Θ"]
    assert d["views"]["tick"]["axes"] == ["tick"]
    assert 'let view = "bits"' in html
    assert html.count('name="frame"') == 3                       # one switch: three choices, nothing more
    for key in ("hc.view_bits", "hc.view_si", "hc.view_tick"):
        assert _sw(key) in html, key


def test_the_bit_view_is_a_cube_with_the_bit_a_line_beside_it() -> None:
    """Target (Tom, 17 Dec: "the time, length, mass and bit hypercube is just a normal cube. It's a flat hypercube in a
    way"): over the bit the lattice is D3 + Z (run 2769), so the bit view is drawn in three dimensions, (T, L, M), with
    the three rotation planes TL, TM, LM and no plane into the bit; the bit is a short axis beside the cube, and every
    law's bit coordinate is zero. The SI's view stays the tesseract, with all six planes."""
    _, d = _page()
    b, s = d["views"]["bits"], d["views"]["SI"]
    assert b["dims"] == 3 and len(b["planes"]) == 3
    assert ["".join(b["axes"][i] for i in pl) for pl in b["planes"]] == ["TL", "TM", "LM"]
    assert s["dims"] == 4 and len(s["planes"]) == 6
    assert all(p["v"][3] == 0 for p in b["points"] if p["laws"])
    assert {law for p in b["points"] for law in p["laws"]} == set(cube.LAWS)
    assert b["bit_axis"] == _sw("hc.bit_axis") == "the bit: no law off zero"
    assert {tuple(p["v"]) for p in b["points"] if p["v"][3]} == {(0, 0, 0, 1), (0, 0, 0, -1)}   # only k_B and 1/k_B


def test_the_bit_frames_points_are_the_packages() -> None:
    """Over the bit the lattice is D3 + Z (units.lattice_roots: 12 roots). Its dual's shortest vectors are the eight
    corners (+-1/2)^3 over (T, L, M) (units.dual_shortest), drawn doubled: the cube [-1, 1]^3 with T, L, M, whose twelve
    edges have the twelve roots at their midpoints. The axes T, L, M are in the dual only and are drawn doubled, as in
    the SI's frame; the bit's axis is in the lattice (units.in_lattice): k_B at +-e_bit, length one, not doubled."""
    _, d = _page()
    b = d["views"]["bits"]
    corners = {tuple(int(2 * x) for x in v) for v in si.dual_shortest(si.AXES)}
    even, odd = _at(b, "corner-even"), _at(b, "corner-odd")
    assert set(even) | set(odd) == corners and len(even) == len(odd) == 4
    assert all(sum(x < 0 for x in v) % 2 == 0 for v in even)
    unit = lambda i, s: tuple(s * int(i == j) for j in range(4))
    ax = _at(b, "axis")
    assert set(ax) == {tuple(2 * x for x in unit(i, s)) for i in range(4) for s in (1, -1)
                       if not si.in_lattice(unit(i, s))}
    assert {p["label"] for p in ax.values()} == {s + n for s in "+−" for n in "TLM"}
    bit = _at(b, "bit")
    assert set(bit) == {unit(3, 1), unit(3, -1)} and all(si.in_lattice(v) for v in bit)
    assert bit[unit(3, 1)]["label"] == "k_B" and bit[unit(3, -1)]["label"] == "1/k_B"
    roots = _at(b, "root")
    assert set(roots) == set(si.lattice_roots(si.AXES)) and len(roots) == 12
    pts = b["points"]
    assert len(b["edges"]) == 12 and all(sum(x != y for x, y in zip(pts[i]["v"], pts[j]["v"])) == 1 for i, j in b["edges"])
    mids = {tuple((x + y) // 2 for x, y in zip(pts[i]["v"], pts[j]["v"])) for i, j in b["edges"]}
    assert mids == set(roots)                                     # the roots are the cube's edge midpoints
    assert not _at(b, "mid") and "mid" not in b["layers"]
    # the doubled axes over the cube's six faces: with the eight corners the fourteen vertices of a rhombic
    # dodecahedron (D3's analogue of the 24-cell), 24 cap edges, its twelve faces centred on the roots
    assert len(b["caps"]) == 24 and all(sum(x * y for x, y in zip(pts[a]["v"], pts[c]["v"])) == 2 for a, c in b["caps"])
    assert set(b["layers"]) == {"corner-even", "corner-odd", "axis", "root", "laws", "between", "caps", "switch", "edges"}


def test_the_bit_frames_constants_sit_on_their_roots_and_the_bit_on_its_axis() -> None:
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


def test_in_bits_every_law_sits_where_the_cube_puts_it() -> None:
    """Target (run 2769, cube.in_bits): written in bits every law loses k_B and the cube folds onto its hbar-G face.
    Each law sits at (0, cube.over_axes(its group in bits)) with T = 0 and bit = 0, on the kind of place
    cube.place_on_axes(law, bits=True) names: the ideal gas, Boltzmann's factor and equipartition at the origin (pure
    counting); Stefan-Boltzmann, the thermal wavelength, Unruh, Wien, Planck's law and the Bekenstein bound on hbar's
    root; Hawking's temperature and the Bekenstein-Hawking entropy on the doubled mass axis; Jeans on G's root; only
    Hawking's luminosity and lifetime in between; alpha stays on hbar's root."""
    _, d = _page()
    b = d["views"]["bits"]
    kind = {"root": "root", "doubled axis": "axis", "origin": "origin", "neither": "between"}
    placed = {law for p in b["points"] for law in p["laws"]}
    assert placed == set(cube.LAWS)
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


def test_the_page_states_every_move_from_the_sis_frame_to_bits() -> None:
    """For every law whose corner changes when written in bits (cube.corner(law) against cube.corner(law, bits=True)),
    the page states where it was in the SI's frame and where it is in bits, with its power of ln 2 (k_B^n ->
    (ln 2)^-n); the laws with no k_B do not move."""
    html, d = _page()
    moved = {n for n in cube.LAWS if cube.corner(n) != cube.corner(n, bits=True)}
    assert {m["law"] for m in d["moves"]} == moved and len(moved) == 12
    sym = {"hbar": "ħ", "G": "G", "k_B": "k_B"}
    name = lambda s: " ".join(sym[a] for a, x in zip(cube.AXES, s) if x) or "1"
    for m in d["moves"]:
        n = m["law"]
        assert m["si"]["corner"] == name(cube.corner(n)) and m["bits"]["corner"] == name(cube.corner(n, bits=True))
        assert m["si"]["place"] == cube.place_on_axes(n, "SI") and m["bits"]["place"] == cube.place_on_axes(n, "bit", bits=True)
        assert m["ln2"] == [g for _, _, g in cube.in_bits(n)]
    by = {m["law"]: m for m in d["moves"]}
    assert by["Hawking temperature"]["si"]["corner"] == "ħ G k_B" and by["Hawking temperature"]["bits"]["corner"] == "ħ G"
    assert by["Stefan-Boltzmann"]["si"]["place"] == "neither" and by["Stefan-Boltzmann"]["bits"]["place"] == "root"
    assert by["ideal gas"]["bits"]["place"] == "origin" and by["Jeans"]["bits"]["corner"] == "G"
    table = html[html.index('<table id="moves"'):]
    table = table[:table.index("</table>")]
    assert table.count("<tr") == len(moved) + 1
    for n in moved:
        assert d["law_display"].get(n, n).replace("-", "–") in table, n


def test_the_bit_views_cube_of_switches_is_okuns() -> None:
    """Target (Okun 1991; the views sheet, views_sheet.OKUN): with k_B a count, the cube of switches is Okun's cube of
    c, hbar, G again. Its eight corners are the images of {0, 1}^3 under the three roots c, hbar/c, G/c^2 of D3 over
    (T, L, M) (si.root), bit zero, each named as Okun names it; twelve edges, each switching one constant on; the Gram
    matrix of the three roots is stated on the page."""
    html, d = _page()
    b = d["views"]["bits"]
    sw = [p for p in b["points"] if p["kind"] == "switch"]
    names = ("c", "hbar", "G")
    assert len(sw) == 8 and {tuple(p["s"]) for p in sw} == set(product((0, 1), repeat=3))
    for p in sw:
        v = tuple(sum(x * si.root(n)[i] for x, n in zip(p["s"], names)) for i in range(3))
        assert tuple(p["v"]) == v + (0,), p
        assert p["word"] == views_sheet.OKUN[tuple(x - 1 for x in p["s"]) + (-1,)]
        assert p["key"] == " ".join(n for x, n in zip(p["s"], names) if x)
    assert len(b["switch_edges"]) == 12
    pts = b["points"]
    assert all(sum(x != y for x, y in zip(pts[i]["s"], pts[j]["s"])) == 1 for i, j in b["switch_edges"])
    g = [[sum(x * y for x, y in zip(si.root(m)[:3], si.root(n)[:3])) for n in names] for m in names]
    assert b["gram"] == g == [[2, 1, 1], [1, 2, 0], [1, 0, 2]]
    assert "Okun" in _caption(html, "bits")


def test_the_bit_frame_speaks_of_the_bit_and_energy_per_bit() -> None:
    """Words: the base unit is the bit, and a temperature an energy per bit, eps = k_B T ln 2; the bit frame's title
    names time, length, mass and the bit, not temperature; the sheets' words for the page name the bit."""
    html, _ = _page()
    cap = _caption(html, "bits")
    assert "the bit" in cap and "energy per bit" in cap and "D3" in cap.replace("<sub>", "").replace("₃", "3")
    title = re.search(r'<h1 data-view="bits"[^>]*>(.*?)</h1>', html, re.S).group(1)
    assert "the bit" in title and "temperature" not in title
    si_title = re.search(r'<h1 data-view="SI"[^>]*>(.*?)</h1>', html, re.S).group(1)
    assert "as the SI draws it" in si_title and "temperature" in si_title
    for key in ("sh.ts_cube", "sh.cube_desc"):
        assert "bit" in _sw(key), key
    assert _sw("hc.cap_bits") == ("the cube of physics again: with the bit for temperature, k_B is a count and the "
                                  "fourth dimension goes")
    assert _sw("hc.cap_bits").replace("k_B", "kB") in cap


# ---- folded onto the tick: c and hbar counts too (run 2777) ----

def test_folded_onto_the_tick_every_law_sits_at_its_power_of_the_tick() -> None:
    """Target (run 2777, cube.law_over_tick_and_bit; run 2778, tree.tick_and_bit_tree): with c and hbar counts as well
    as k_B, the cube folds onto the tick's line. Each law sits at tick^a for every group of it, read in bits; every a is
    even, a in {-4, -2, 0, 2, 4}, the tree's generations up to tick^(+-4); each place is marked with the generation
    of the tree's node tick^a bit^0."""
    _, d = _page()
    t = d["views"]["tick"]
    assert t["dims"] == 1 and t["planes"] == []
    at = {p["v"][0]: p for p in t["points"]}
    assert all(len(p["v"]) == 1 and p["kind"] == "tick" for p in t["points"])
    for law in cube.LAWS:
        want = {c[0] for c in cube.law_over_tick_and_bit(law, bits=True)}
        assert {a for a, p in at.items() if law in p["laws"]} == want, law
    occupied = {a for a, p in at.items() if p["laws"]}
    assert occupied == {-4, -2, 0, 2, 4}
    assert set(at) == set(range(min(occupied), max(occupied) + 1))
    gen = {n.cell: n.generation for n in tree.tick_and_bit_tree(t["depth"])}
    assert all(c in gen for c in ((a, 0) for a in at))
    assert all(at[a]["generation"] == gen[(a, 0)] for a in at)
    assert {"Hawking luminosity"} == set(at[-4]["laws"]) and {"Hawking lifetime"} == set(at[4]["laws"])


def test_folded_onto_the_tick_gs_power_is_half_the_ticks() -> None:
    """Target (run 2777, cube.over_the_constants): tick^a is the Planck unit with G to the power a/2, a half-integer
    for an odd a (the one square root); every law's groups carry G to half their tick's power. The page states G's
    power at every place and the caption says so."""
    html, d = _page()
    for p in d["views"]["tick"]["points"]:
        a = p["v"][0]
        assert Fraction(p["G"]) == cube.over_the_constants((0, 0, a, 0)).get("G", 0) == Fraction(a, 2)
        for law in p["laws"]:
            for e in cube.in_bits(law):
                g = cube.primitive(e[0])
                if cube.over_the_tick(g) == a:
                    assert Fraction(g[1]) == Fraction(a, 2), law
    assert _sw("hc.cap_tick") == ("c and ħ as counts: everything is a whole power of the tick, and G's power is half "
                                  "the tick's")
    assert _sw("hc.cap_tick") in _caption(html, "tick")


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


def test_the_page_is_self_contained_and_its_script_parses() -> None:
    html, _ = _page()
    assert "http://" not in html and "https://" not in html and "<link" not in html
    assert "prefers-color-scheme" in html and "standard view" in html
    low = html.lower()
    assert not [p for p in PHRASES if p.lower() in low]
    node = shutil.which("node")
    if node:
        script = re.findall(r"<script>(.*?)</script>", html, re.S)[0]
        with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False) as f:
            f.write(script)
        try:
            subprocess.run([node, "--check", f.name], check=True, capture_output=True)
        finally:
            pathlib.Path(f.name).unlink()


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
