#!/usr/bin/env python3
"""Tests for the sandbox page of the layered screen in three dimensions and time (sandbox/layered-screen.html, built by
tools/layers_3d.py from physics.modem.screen.layers; record CRY-NEW-525, run 2729). Tests first: run red first.

Every number the page draws is the package's, recomputed here:
  (a) vertices: the exported set is layers.shown(radius, toward=(0, 1)) point for point (the whole n_j, the screen
      coordinates, the depth k = sum n_j mod 5); the depths 1..4 all occur; depth 0 does not occur in the limit set
      (its window is a point: only the origin, and only in the closed set), and the page says so;
  (b) edges: layers.edges, each of length a = sqrt(2/5), a chronon's shadow, from depth k to k + 1; every interior
      vertex has 3 to 7 edges; the tiles are layers.rhombi;
  (c) hidden plane: each vertex's hidden coordinates lie in the window of its depth (exact in the package, and the
      exported numbers in the exported pentagons); the windows are a point and the pentagons P, -phi P, phi P, -P,
      circumradii sqrt(2/5) and phi sqrt(2/5);
  (d) the tick: w n keeps the depth and turns the screen by the exported angle, a fifth of a turn; the exported index
      is the vertex it lands on, or -1 where w n is not in this limit set;
  (e) Sigma: layers.inflate sends depth k to 3k mod 5, the screen position x to phi x and the hidden one to -h/phi;
      its images lie in the limit toward the opposite chronon shadow, which is this set turned by a half turn with
      the depth k -> -k: the exported index j says Sigma(vertex i) = the half turn of vertex j;
  (f) the page: the generator's output (regenerate and compare), the data embedded, no external URL, none of the
      retired words, the script parses (node --check, when node is there).

    python3 tools/test_layers_3d.py
"""
from __future__ import annotations

import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter

import numpy as np

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics.modem.screen import layers as L  # noqa: E402

FIVE = 5
TOL = 2e-6                      # the page's numbers are written to six places
PAGE = os.path.join(ROOT, "sandbox", "layered-screen.html")


def _tool():
    import layers_3d
    return layers_3d


def _data() -> dict:
    with open(PAGE, encoding="utf-8") as f:
        page = f.read()
    m = re.search(r'<script type="application/json" id="data">(.*?)</script>', page, re.S)
    assert m, "the page embeds no data"
    return json.loads(m.group(1))


def _pts(d: dict) -> list[tuple[int, ...]]:
    return [tuple(n) for n in d["n"]]


def check_vertices(d: dict) -> None:
    pts = L.shown(d["radius"], (0, 1))
    assert _pts(d) == [tuple(n) for n in pts], "not the package's layered screen on this patch"
    assert 1500 <= len(pts) <= 4000, len(pts)
    assert np.allclose(d["xy"], [L.screen_xy(n) for n in pts], atol=TOL)
    assert d["k"] == [L.depth_n(n) for n in pts]
    count = Counter(d["k"])
    assert set(count) == {1, 2, 3, 4}, count
    assert d["counts"] == [count.get(k, 0) for k in range(FIVE)]
    closed = [n for n in L.shown(d["radius"], None) if L.depth_n(n) == 0]
    assert closed == [(0,) * FIVE] and len(L.window(0)) == 1     # depth 0: one point, the origin, closed set only
    assert d["origin"] == {"xy": [0.0, 0.0], "h": [0.0, 0.0], "k": 0}


def check_edges(d: dict) -> None:
    pts = _pts(d)
    assert [tuple(e) for e in d["edges"]] == L.edges(pts)
    assert [tuple(q) for q in d["rhombi"]] == L.rhombi(pts)
    xy = np.array(d["xy"])
    a = math.sqrt(2 / 5)
    assert abs(d["a"] - a) < TOL and L.screen_norm((1, 0, 0, 0, 0)) == L.Golden(2) / 5
    s = [L.screen_xy(tuple(int(t == j) for t in range(FIVE))) for j in range(FIVE)]
    assert np.allclose(d["shadows"], s, atol=TOL)
    deg: Counter = Counter()
    for i, j, k in d["edges"]:
        assert np.allclose(xy[k] - xy[i], s[j], atol=3 * TOL)               # a chronon's shadow
        assert abs(np.linalg.norm(xy[k] - xy[i]) - a) < 3 * TOL
        assert d["k"][k] == (d["k"][i] + 1) % FIVE
        deg[i] += 1
        deg[k] += 1
    inner = [i for i in range(len(pts)) if np.linalg.norm(xy[i]) < d["radius"] - 2]
    assert {deg[i] for i in inner} == set(range(3, 8))
    assert len(pts) - len(d["edges"]) + len(d["rhombi"]) == 1


def _inside(p, poly, tol: float) -> bool:
    sg = []
    for i in range(len(poly)):
        ax, ay = poly[i - 1]
        bx, by = poly[i]
        sg.append((bx - ax) * (p[1] - ay) - (by - ay) * (p[0] - ax))
    return all(v >= -tol for v in sg) or all(v <= tol for v in sg)


def check_hidden(d: dict) -> None:
    pts = _pts(d)
    phi = (1 + math.sqrt(5)) / 2
    assert abs(d["phi"] - phi) < TOL and abs(float(L.Golden(0, 1)) - phi) < 1e-12
    W = d["windows"]
    assert [len(w) for w in W] == [1, 5, 5, 5, 5] and W[0] == [[0.0, 0.0]]
    for k in range(FIVE):
        assert np.allclose(W[k], [L.hidden_xy(p) for p in L.window(k)], atol=TOL)
    r = math.sqrt(2 / 5)
    for k, want in ((1, r), (2, phi * r), (3, phi * r), (4, r)):
        assert np.allclose(np.linalg.norm(W[k], axis=1), want, atol=TOL)
    assert _same(W[4], -np.array(W[1])) and _same(W[3], phi * np.array(W[1])) and _same(W[2], -phi * np.array(W[1]))
    assert np.allclose(d["h"], [L.hidden_xy(L.hidden_n(n)) for n in pts], atol=TOL)
    for n, h, k in zip(pts, d["h"], d["k"]):
        assert L.is_shown(n, (0, 1)) and L.is_shown(n, None)                 # exact, in the package
        assert _inside(h, W[k], 5 * TOL)                                     # and as the page draws it


def _same(A, B) -> bool:
    A, B = np.asarray(A), np.asarray(B)
    return len(A) == len(B) and all(np.min(np.linalg.norm(B - a, axis=1)) < 3 * TOL for a in A)


def check_tick(d: dict) -> None:
    pts = _pts(d)
    at = {n: i for i, n in enumerate(pts)}
    T = L.tick_on_n()
    t = d["tick"]
    assert abs(abs(t["angle"]) - 2 * math.pi / FIVE) < TOL
    c, s = math.cos(t["angle"]), math.sin(t["angle"])
    ch, sh = math.cos(t["hidden_angle"]), math.sin(t["hidden_angle"])
    hits = 0
    for i, n in enumerate(pts):
        m = L.normal(tuple(int(v) for v in T @ np.array(n)))
        assert L.depth_n(m) == d["k"][i]                                     # the tick keeps the depth
        x, y = d["xy"][i]
        assert np.allclose(L.screen_xy(m), (c * x - s * y, s * x + c * y), atol=3 * TOL)
        hx, hy = d["h"][i]
        assert np.allclose(L.hidden_xy(L.hidden_n(m)), (ch * hx - sh * hy, sh * hx + ch * hy), atol=3 * TOL)
        assert t["to"][i] == at.get(m, -1)
        hits += m in at
    assert t["kept"] == hits and 0 < hits <= len(pts)


def check_sigma(d: dict) -> None:
    pts = _pts(d)
    at = {n: i for i, n in enumerate(pts)}
    g = d["sigma"]
    phi = float(L.Golden(0, 1))
    assert abs(g["scale"] - phi) < TOL and g["depth_times"] == 3 and abs(g["hidden_scale"] + 1 / phi) < TOL
    opposite = set(L.shown(d["radius"], (0, -1)))
    assert opposite == {L.normal(tuple(-v for v in n)) for n in pts}          # the half turn of this set
    inside = 0
    image = [False] * len(pts)
    for i, n in enumerate(pts):
        m = L.inflate(n)
        assert L.depth_n(m) == 3 * d["k"][i] % FIVE                          # k -> 3k
        assert np.allclose(L.screen_xy(m), phi * np.array(d["xy"][i]), atol=1e-4)
        assert np.allclose(L.hidden_xy(L.hidden_n(m)), -np.array(d["h"][i]) / phi, atol=3 * TOL)
        j = at.get(L.normal(tuple(-v for v in m)), -1)
        assert g["to"][i] == j
        if L.screen_norm(m) < d["radius"] ** 2:                              # the image lies in the patch
            inside += 1
            assert m in opposite and j >= 0
            assert np.allclose(phi * np.array(d["xy"][i]), -np.array(d["xy"][j]), atol=1e-4)
            assert d["k"][j] == -3 * d["k"][i] % FIVE
            image[j] = True
    assert g["image"] == image and g["images"] == sum(image) == inside
    # tolerance: finite-patch boundary remainder O(1/R) at R = 16 (~0.0041 actual)
    assert abs(sum(image) / len(pts) - 1 / phi ** 2) < 0.012                 # 1/phi^2 of the points
    assert [1, 3, 4, 2] == [pow(3, e, FIVE) for e in range(4)]               # 1 -> 3 -> 4 -> 2 -> 1


def check_page() -> None:
    with open(PAGE, encoding="utf-8") as f:
        page = f.read()
    assert "tools/layers_3d.py" in page[:400], "the page does not say at its top which tool made it"
    tool = _tool()
    assert tool.page(tool.data()) == page, "the page is not the generator's output"
    urls = re.findall(r"https?://[^\s\"'<>)]+", page)
    assert all(u.startswith("https://physics.misera.org/claims/") for u in urls) and len(urls) <= 1, urls
    assert not re.search(r"<(script|link|img|iframe)[^>]*\s(src|href)=", page), "an external request"
    assert "@import" not in page and "url(" not in page and "fetch(" not in page and "XMLHttpRequest" not in page
    low = re.sub(r"\s+", " ", page.lower())
    for word in ("plate", "holon net", "world", "tower", "rendering"):
        assert word not in low, word
    for word in ("the layered screen", "depth", "chronon", "tick", "holon", "cry-new-525"):
        assert word in low, word
    for control in ('id="gap"', 'id="mode"', 'id="top"', 'id="edges"', 'id="tick"', 'id="inflate"', 'id="hidden"'):
        assert control in page, control
    assert all(f'id="d{k}"' in page for k in range(FIVE))
    node = shutil.which("node")
    scripts = re.findall(r"<script>(.*?)</script>", page, re.S)
    assert len(scripts) == 1
    if node:
        with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False) as f:
            f.write(scripts[0])
        try:
            r = subprocess.run([node, "--check", f.name], capture_output=True, text=True)
            assert r.returncode == 0, r.stderr
        finally:
            os.unlink(f.name)


def main() -> int:
    fails = 0
    for name, fn in (("vertices", lambda: check_vertices(_data())), ("edges", lambda: check_edges(_data())),
                     ("hidden", lambda: check_hidden(_data())), ("tick", lambda: check_tick(_data())),
                     ("sigma", lambda: check_sigma(_data())), ("page", check_page)):
        try:
            fn()
            print(f"PASS {name}")
        except Exception as e:  # noqa: BLE001
            fails += 1
            print(f"FAIL {name}: {type(e).__name__}: {e}")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
