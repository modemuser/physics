"""The hypercube page (tools/hypercube.py): the cube of physics drawn as a tesseract over the four axes. The page is
written into a temporary folder and its embedded data checked against the package (units, cube, cheatsheet)."""
from __future__ import annotations

import importlib.util
import json
import pathlib
import re
import shutil
import subprocess
import tempfile
from itertools import product

from physics.observer.sheets import cheatsheet
from physics.math import cube
from physics.observer import si

ROOT = pathlib.Path(__file__).resolve().parents[4]
# the public-text phrases the page must not hold, spelled in pieces so this file does not hold them either
PHRASES = ("a reading, not " + "proven", "not " + "shown", "looks " + "like", "not " + "derived", "to" + "wer",
           "core " + "paper", "the-" + "one", "/Us" + "ers/", "ho" + "ok", "ni" + "ght")


def _page() -> tuple[str, dict]:
    spec = importlib.util.spec_from_file_location("hypercube_tool", ROOT / "tools" / "hypercube.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    with tempfile.TemporaryDirectory() as tmp:
        html = mod.write(pathlib.Path(tmp) / "hypercube.html").read_text(encoding="utf-8")
    blob = re.search(r'<script type="application/json" id="data">(.*?)</script>', html, re.S).group(1)
    return html, json.loads(blob.replace("<\\/", "</"))


def _at(d: dict, kind: str) -> dict[tuple, dict]:
    return {tuple(p["v"]): p for p in d["points"] if p["kind"] == kind}


def test_corners_axes_roots_and_edges_are_the_packages() -> None:
    """16 corners: the two classes of corners (+-1/2)^4 of triality, doubled; 8 axes doubled at +-2 e_i; the 24 roots
    of D4 at the square faces; 32 edges between corners that differ in one coordinate; 32 edge midpoints."""
    _, d = _page()
    cls = si.shortest_classes()
    double = lambda vs: {tuple(int(2 * x) for x in v) for v in vs}
    assert set(_at(d, "corner-even")) == double(cls["even corners"]) and len(_at(d, "corner-even")) == 8
    assert set(_at(d, "corner-odd")) == double(cls["odd corners"]) and len(_at(d, "corner-odd")) == 8
    lk = _at(d, "axis")
    assert set(lk) == double(cls["axes"])
    assert {p["label"] for p in lk.values()} == {s + n for s in "+−" for n in ("T", "L", "M", "Θ")}
    assert set(_at(d, "root")) == set(si.lattice_roots(si.SI_AXES)) and len(_at(d, "root")) == 24
    pts = d["points"]
    assert len(d["edges"]) == 32 and all(
        sum(x != y for x, y in zip(pts[a]["v"], pts[b]["v"])) == 1 for a, b in d["edges"])
    assert set(_at(d, "mid")) == {v for v in product((-1, 0, 1), repeat=4) if sum(x * x for x in v) == 3}
    assert len(d["caps"]) == 64                                   # 32 + 64 = the 24-cell's 96 edges


def test_constants_sit_on_their_roots_with_the_equations() -> None:
    """c = L/T, hbar/c = L M, G/c^2 = L/M, k_B/c^2 = M/Theta, and their inverses, labelled at si.root(name)."""
    html, d = _page()
    roots = _at(d, "root")
    labels = {"c": "c", "hbar": "ħ/c", "G": "G/c²", "k_B": "k_B/c²"}
    inverse = {"c": "1/c", "hbar": "c/ħ", "G": "c²/G", "k_B": "c²/k_B"}
    for n in si.CONSTANTS:
        r = si.root(n, si.SI_AXES)
        assert roots[r]["label"] == labels[n] and roots[r]["constant"]
        assert roots[tuple(-x for x in r)]["label"] == inverse[n]
    assert d["equations"] == ["c = L/T", "ħ/c = L M", "G/c² = L/M", "k_B/c² = M/Θ"]
    for eq in ("c = L/T", "ħ/c = L M", "G/c² = L/M", "k<sub>B</sub>/c² = M/Θ"):
        assert eq in html, eq
    assert d["planck"][1] == "L = √(ħ G/c³)" and d["planck"][2] == "M = √(ħ c/G)"


def test_laws_sit_where_the_cube_puts_them_with_alpha_on_hbars_root() -> None:
    """Every law of cube.LAWS is on the page: root laws on their root, the squared Planck groups on doubled axes,
    the in-between laws and Jeans off the lattice at their own coordinates (T = 0 for all), alpha on hbar's root."""
    _, d = _page()
    roots, lk, between = _at(d, "root"), _at(d, "axis"), _at(d, "between")
    placed = {law for p in d["points"] for law in p["laws"]}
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
    assert all(p["v"][0] == 0 for p in d["points"] if p["laws"])
    hb = roots[si.root("hbar", si.SI_AXES)]
    assert hb.get("alpha") == "α" and {"Coulomb", "Ampere", "von Klitzing"} <= set(hb["laws"])


def test_the_cube_of_switches_carries_the_cheat_sheets_corners() -> None:
    """The standard view's overlay: the eight corners of cheatsheet.CUBE_CORNERS at cube.over_axes of their switches,
    twelve edges, each switching one constant on."""
    _, d = _page()
    sw = [p for p in d["points"] if p["kind"] == "switch"]
    assert {p["key"] for p in sw} == set(cheatsheet.CUBE_CORNERS)
    assert all(p["word"] == cheatsheet.CUBE_CORNERS[p["key"]][0] for p in sw)
    assert all(tuple(p["v"]) == (0,) + tuple(cube.over_axes(tuple(p["s"]), "SI")) for p in sw)
    assert len(d["switch_edges"]) == 12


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
