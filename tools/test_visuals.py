"""Visuals: one coherent page (the owner, 18 Dec: "remove the iframe thingies and have one visuals page that is coherent,
that shows you everything. And then this visuals page could even come first in the tools section, in the sub menu").

The targets, each a test:
  * /visuals/ IS the one page: the layers machine, modem, spacetime, stages; no iframe anywhere under site/visuals; no
    old scene, frame, library or modem.html is built beside it;
  * the Tools submenu lists Visuals first (docs/SITE-NAV.md's table and every page's second bar);
  * part a (modulation) carries no projection or coil animation; part b (projection) draws the chosen chronon's day as
    a wave: across, the tick's place in the day (longitude 2 pi t/30); up, the carriers about the class's latitude at a
    named scale s (the package has no per-tick latitude); on the sphere the same wave coils about the latitude; it
    closes after 30 ticks, is not constant, and its mean latitude is the class's (sin = u);
  * the new panels (the Coxeter plane right after the console, the coil, the walk, the stages) are rebuilt in the
    page's own form: no button, input, select or link inside them, drawn on the page's one clock and chosen chronon;
  * the Coxeter plane is honest: the tick is not E8's own Coxeter element, though both have order 30;
  * every number of the new panels is the package's: the tick's ring of each root, the Coxeter element's turn, the
    Weyl walk on the body-centred cube (physics.observer.quantum.walk), the seventy stages at E16
    (physics.observer.spacetime.higher);
  * the stages draw our three-space in 3D again (the old scene's view: our four links a tetrahedron, the shared links
    the sheet, line or point where planes and lines meet, B's body and the shared slice each moving at the package's
    speed), the view turning a little each tick; no time view beside it;
  * the stages flip through the five kinds, one stage of each in turn (4 shared, 3, 2, 1, 0), one kind a tick of the
    page's one clock, so the page's Speed sets the pace; the table of the seventy by kind is back, each stage a chip
    of little dots, the current kind and stage highlighted;
  * the depth of the screen (the owner, 18 Dec: "put it on the visualization underneath the screen as ... the depth
    of the holographic quasi-crystal"): one panel right after the screen's, the layered screen in three dimensions,
    every point on the sheet of its depth; its numbers are physics.modem.screen.layers' (through tools/layers_3d.py,
    record ONE-458); no frame, no control or link inside it; the ONE named exception to "no control of its own"
    is the drag on its canvas, which turns the view (mouse and touch); the data it adds stays under 200 KB;
  * the content of the papers' common text (24 Dec): the tick as three rings in one loop beside a still direction; energy,
    momentum and mass counted from the squared bits, for the chosen root and for the electron's two halves together; the
    three generations on one wheel, their masses beside the measured ones with the miss; the three numbers of electron and
    quarks, and the proton as the electron turned over; all of it in the papers' words (rings, frames, aleph);
  * the play bar stays in sight below the site's sub-menu when the page is scrolled, at 1280 and 390 wide;
  * the dropped scenes are listed in visuals/DROPPED.md with their reason; their sources are gone;
  * the holodeck stays parked; no retired word, no old-map id, every claim link resolves.

    python tools/test_visuals.py      (or pytest tools/test_visuals.py)
"""
from __future__ import annotations

import html
import itertools
import json
import math
import pathlib
import re
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "src" / "python"))

import numpy as np  # noqa: E402

LAYERS = ["layer-machine", "layer-modem", "layer-spacetime", "layer-stages"]
NEW_PANELS = {"coxeter": "layer-machine", "coil": "layer-machine", "counted": "layer-machine", "wheel": "layer-machine",
              "threes": "layer-machine", "walk": "layer-spacetime", "stages": "layer-stages"}
OLD_SCENES = ("tick", "space-time", "stages", "sixteen", "nuclear-chart", "elements", "modem")
RETIRED = re.compile(r"\bplates?\b|holon[ _-]?nets?|\bworld\b|\btower\b|\bspine\b|\bropes?\b|\bgates?\b|\bNOR\b"
                     r"|\bNAND\b|\bto[m]\b|the[-]one|(?<!\.)\bfloors?\b|\bslabs?\b|\bwall\b|(?<![-#])\bhinge\b|\bmembrane\b"
                     r"|one cell a tick|one link a tick|old labels?", re.I)
OLD_MAP_ID = re.compile(r"\b(?:BOD|WAL|QUA|BOT|STA|MAT|COS|EIN|PRJ)-\d+")

_SITE: pathlib.Path | None = None


def _site() -> pathlib.Path:
    global _SITE
    if _SITE is None:
        import build_visuals
        _SITE = pathlib.Path(tempfile.mkdtemp(prefix="visuals-site-"))
        (_SITE / "visuals" / "tick").mkdir(parents=True)          # a stale scene from an older build must go
        (_SITE / "visuals" / "modem.html").write_text("old", encoding="utf-8")
        build_visuals.build(str(_SITE))
        from site_common import SITE_CSS            # the site's style sheet, for the page in a browser
        (_SITE / "site.css").write_text(SITE_CSS, encoding="utf-8")
    return _SITE


def _page() -> str:
    return (_site() / "visuals" / "index.html").read_text(encoding="utf-8")


def _data() -> dict:
    m = re.search(r"<script id='modem-data' type='application/json'>(.*?)</script>", _page(), re.S)
    assert m, "the page carries its data"
    return json.loads(m.group(1))


def _js() -> str:
    return _page().split("<script id='modem-js'>", 1)[1]


def _fn(name: str) -> str:
    js = _js()
    assert f"function {name}()" in js, f"no {name}"
    return js.split(f"function {name}()", 1)[1].split("\n  function ", 1)[0].split("\n  const PANEL_DRAW", 1)[0]


def _layer(lid: str) -> str:
    m = re.search(rf"<section[^>]*id='{lid}'.*?</section>", _page(), re.S)
    assert m, f"no layer {lid}"
    return m.group(0)


def _figure(name: str) -> str:
    m = re.search(rf"<figure[^>]*id='mp-p-{name}'.*?</figure>", _page(), re.S)
    assert m, f"no panel {name}"
    return m.group(0)


def test_visuals_is_the_one_page() -> None:
    built = sorted(p.relative_to(_site() / "visuals").as_posix() for p in (_site() / "visuals").rglob("*") if p.is_file())
    assert built == ["index.html"], f"site/visuals holds {built}"
    for f in (_site() / "visuals").rglob("*"):
        if f.is_file():
            assert "<iframe" not in f.read_text(encoding="utf-8"), f"an iframe in {f.name}"
    got = re.findall(r"<section class='mp-layer' id='([a-z-]+)'", _page())
    assert got == LAYERS, got
    assert "id='mp-play'" in _page() and "id='mp-speed'" in _page() and "id='mp-multiplet'" in _page()


def test_visuals_first_in_the_tools_menu() -> None:
    """Visuals sits first in the built visuals/index.html subnav (full Tools submenu order and docs/SITE-NAV.md row are
    checked in tools/test_site_data.py::check_tools_section)."""
    sub = re.search(r"<p class='subnav'>(.*?)</p>", _page(), re.S)
    assert sub and re.sub(r"<[^>]+>", "", re.findall(r"<a\b[^>]*>(.*?)</a>", sub.group(1))[0]).strip() == "Visuals"


def test_modulation_has_no_coil() -> None:
    fig = _figure("modulation")
    assert len(re.findall(r"<canvas\b", fig)) == 1, "part a has one canvas, its own"
    assert "mp-modem" not in _page() and "mp-coil" not in fig, "the coil animation is still in part a"
    assert "function drawModem()" not in _js() and "axisPoint" not in _js()


def test_projection_draws_the_day_as_a_wave() -> None:
    from physics.modem import projection as P
    d = _data()
    s, PT, DAY = d["modem"]["wave_scale"], d["machine"]["per_tick"], d["machine"]["day"]
    N = DAY * PT
    assert 0 < s < 1, s
    poles = 0
    for i, r in enumerate(d["machine"]["roots"]):
        h = P.from_counts(r["E"], r["Q"])
        lat = [h.theta + s * v for v in r["coil"]["re"]]
        assert abs(lat[0] - lat[N]) < 1e-9, (i, "the wave does not close after a day")
        if any(abs(v) > 1e-9 for v in r["coil"]["re"]):
            assert max(lat) - min(lat) > 1e-3, (i, "the wave is a straight parallel")
        assert abs(math.sin(sum(lat[:N]) / N) - float(h.u)) < 1e-5, (i, "its mean is not the class's latitude")
        if abs(h.u) == 1:
            assert r["wave_phi"] is None
            poles += 1
            continue
        ph = r["wave_phi"]
        assert len(ph) == N + 1 and abs(ph[0] - ph[N]) < 1e-6, i
        for k in range(N + 1):                # the chart's height of the drawn latitude, from the package's projection
            assert abs(ph[k] - P.phi_of_u(math.sin(lat[k]))) < 1e-5, (i, k)
    assert poles < len(d["machine"]["roots"])
    body = _fn("drawProjection")
    for token in ("coil.re", "coil.im", "wave_scale", "wave_phi", "lonOf(", "2 * Math.PI * tau / DAY"):
        assert token in body, f"drawProjection does not use {token}"
    cap = html.unescape(re.sub(r"<[^>]+>", " ", _figure("projection")))
    assert "about the class's latitude at scale s = " + d["modem"]["wave_scale_str"] in cap, "the caption names s"
    assert re.search(r"longitude 2πt/30", cap) and "coils" in cap


def test_new_panels_are_the_pages_own() -> None:
    for name, lid in NEW_PANELS.items():
        fig = _figure(name)
        assert fig in _layer(lid), f"{name} is not in {lid}"
        assert not re.search(r"<(?:button|input|select|a)\b", fig), f"{name} has a control or link of its own"
        cv = re.search(rf"<canvas id='mp-c-{name}'([^>]*)>", fig)
        assert cv and "role='img'" in cv.group(1) and "aria-label='" in cv.group(1), name
        body = _fn("draw" + name.capitalize())
        assert "st.T" in body or "tickNow()" in body, f"{name} does not read the one clock"
        assert "speed" not in body and "addEventListener" not in body and "requestAnimationFrame" not in body, name
        assert f"{name}: draw{name.capitalize()}" in _js(), f"{name} is not on the page's one loop"
    for name in ("coxeter", "coil"):
        body = _fn("draw" + name.capitalize())
        assert "st.root" in body and ("st.mult" in body or "M.roots[st.root]" in body), f"{name} ignores the chosen chronon"
    # one clock loop count is checked in tools/test_modem_page.py::check_route
    # the Coxeter plane right after the console of 240 roots; the coil after it
    canvases = re.findall(r"<canvas id='([^']+)'", _layer("layer-machine"))
    k = canvases.index("mp-machine")
    assert canvases[k + 1:k + 3] == ["mp-c-coxeter", "mp-c-coil"], canvases


def test_the_coxeter_plane_is_honest() -> None:
    from physics.machine import tick as T
    from physics.math.e8 import ROOTS, lattice, orbits
    cap = html.unescape(re.sub(r"<[^>]+>", " ", _figure("coxeter")))
    assert "Coxeter element" in cap and re.search(r"another element of order 30", cap), cap
    assert not re.search(r"\btick\b[^.]*\bis (?:the|E8's own) Coxeter element", cap, re.I)
    assert f"{len(orbits(T.tick_matrix()))} orbits" in cap and "8 circles of 30" in cap   # rings are the tick's 2, 3, 5
    d = _data()
    c = lattice.coxeter_element()
    assert not np.array_equal(c, T.tick_matrix())
    cox, turn = d["stack"]["cox"], d["stack"]["cox_turn"]
    assert turn in (1, -1), turn
    idx = {tuple(r): i for i, r in enumerate(ROOTS)}
    a = 2 * math.pi / 30 * turn
    for i, rt in enumerate(ROOTS):           # c turns the plane by a thirtieth of a turn, in the drawn direction
        j = idx[tuple(int(x) for x in c @ np.array(rt, dtype=np.int64))]
        x, y = cox[i]
        assert math.dist((x * math.cos(a) - y * math.sin(a), x * math.sin(a) + y * math.cos(a)), cox[j]) < 1e-9, i
    ring = {i: len(o) for o in orbits(T.tick_matrix()) for i in [idx[tuple(r)] for r in o]}
    assert all(r["ring_len"] == ring[i] for i, r in enumerate(d["machine"]["roots"])), "the coil's ring is the tick's"


def test_the_walk_is_the_packages() -> None:
    from physics.observer.quantum import walk as WK
    wk = _data()["walk"]
    assert wk["steps"] == 12 and [f["step"] for f in wk["frames"]] == list(range(13))
    for f in wk["frames"]:
        assert abs(f["norm"] - 1) < 1e-9 and abs(sum(p[3] for p in f["pts"]) - 1) < 1e-3, f["step"]
        assert all(abs(c) <= f["step"] and (c - f["step"]) % 2 == 0 for p in f["pts"] for c in p[:3]), "a step is (+-1/2)^3"
    one = wk["frames"][1]["pts"]
    assert sorted(tuple(p[:3]) for p in one) == sorted(itertools.product((-1, 1), repeat=3)) and all(abs(p[3] - 1 / 8) < 1e-6 for p in one)
    # the same walk recomputed from the package's step at every momentum (a coarser grid, two steps, exact)
    n = 8
    psi = {}
    for k in itertools.product(range(n), repeat=3):
        q = [4 * math.pi * v / n for v in k]
        psi[k] = WK.weyl_step(q) @ (WK.weyl_step(q) @ np.array([1, 0], dtype=complex))
    amp = np.fft.ifftn(np.array([[[psi[(a, b, c)] for c in range(n)] for b in range(n)] for a in range(n)]), axes=(0, 1, 2))
    prob = (np.abs(amp) ** 2).sum(-1)
    two = {tuple(p[:3]): p[3] for p in wk["frames"][2]["pts"]}
    for idx in zip(*np.nonzero(prob > 1e-9)):
        x = tuple(int(i) if i < n // 2 else int(i) - n for i in idx)
        assert abs(two.get(x, 0) - prob[idx]) < 1e-6, x


def test_the_stages_are_the_packages() -> None:
    from physics.observer import spacetime
    from physics.observer.spacetime import higher as HI
    sg = _data()["stages"]
    assert sg["count"] == len(sg["stages"]) == spacetime.stages_of_our_kind() == 70
    A = HI._ours()
    counts = {}
    for st, B in zip(sg["stages"], itertools.combinations(range(8), 4)):
        assert st["links"] == list(B) and st["shared"] == len(set(A) & set(B))
        assert st["overlap"] == str(HI.set_overlap(B))
        c = HI.project_on_links(HI._sum_of(B), A)
        assert st["on_ours"] == [str(c[i]) for i in A]
        assert (st["reading"], st["vv"]) == tuple(map(str, spacetime.link_reading([c[i] for i in A], 12)))
        counts[st["shared"]] = counts.get(st["shared"], 0) + 1
    assert counts == {4: 1, 3: 16, 2: 36, 1: 16, 0: 1}


def test_the_stages_have_no_time_view() -> None:
    """The owner, 18 Dec, on the stages layer: "this time view on the right is just shit. Like, what is it even? What does
    it mean? So just remove it." No time view: no light line, no worldline or trail of B's body in ours, no words for
    it in the layer."""
    fn = _fn("drawStages")
    for token in ('"light"', "trail", "grow", 'WD["mp.time"]', "tmx", "PX0"):
        assert token not in fn, f"drawStages still draws the time view ({token})"
    words = html.unescape(re.sub(r"<[^>]+>", " ", _layer("layer-stages"))).lower()
    for w in ("light cone", "time view", "worldline", "time up"):
        assert w not in words, f"the stages layer still speaks of the time view: {w!r}"


# The owner, 18 Dec, on the old scene of the seventy stages: "Looking at the 70 stages visual, the old one was clearly
# better. ... We should bring it back somehow." And on the layer it brought back: "there are basically ... 5 categories
# that it should flip through. And then we can have the table back of what sits in each category with the little dots
# ... and then just flip through the 5 categories. But actually now it's a bit too slow. So maybe it should be the same
# speed as everything on the page, so you can use the speed slider."
KIND_ORDER = [4, 3, 2, 1, 0]   # links shared with ours: all (ours itself), a sheet, a line, a point, none
TURN_DEG_PER_S = (3, 30)       # the 3D view's turn at the page's default speed: slow enough to read, fast enough to see


def _v2(kin: dict) -> "Fraction":
    return kin["p_sq"] / kin["T_sq"]


def test_the_stages_draw_the_3d_view() -> None:
    """The old scene's 3D view, back in the stages layer: our three-space with our four links as a tetrahedron, the links
    B shares with ours where planes and lines meet (all of it, a sheet, a line, a point), that shared slice moving at
    its own speed and B's body at rest, projected onto ours, moving at its speed; drawn through a projection function.
    Every number is the package's: the speeds from physics.observer.spacetime.higher.link_kinematics, the directions
    from our links (physics.modem.modem.SCREEN_LINKS), the old scene's numbers recovered (v = 3/13, sqrt 3/7, 1/5; the
    slice's 1/3, 1/sqrt 3, 1)."""
    from fractions import Fraction
    from physics.modem import modem as MM
    from physics.observer.spacetime import higher as HI
    js, fn = _js(), _fn("drawStages")
    assert "function proj3(" in js and "proj3(" in fn, "the 3D view is drawn through its projection"
    for key in ("SG.space", "B.dir", "B.v", "B.slice_dir", "B.slice_v"):
        assert key in fn, f"drawStages does not draw {key}"
    for k in (4, 3, 2, 1):
        assert f"B.shared === {k}" in fn, f"the shared slice with {k} links is not drawn"
    sg = _data()["stages"]
    A = HI._ours()
    L = np.asarray(MM.SCREEN_LINKS, dtype=float)
    space = [L[1:, j] / np.linalg.norm(L[1:, j]) for j in A]
    assert np.allclose(np.array(sg["space"]), np.array(space), atol=1e-9), "our space: our four links' directions"
    body_v2, slice_v2 = {}, {}
    for st in sg["stages"]:
        c = [Fraction(x) for x in st["on_ours"]]
        v2 = _v2(HI.link_kinematics(c, 12))
        assert st["v2"] == str(v2) and abs(st["v"] - math.sqrt(v2)) < 1e-12, st["links"]
        s = sum(float(cj) * L[1:, j] for cj, j in zip(c, A))
        t = sum(float(cj) * L[0, j] for cj, j in zip(c, A))
        assert abs(np.linalg.norm(s) / t - st["v"]) < 1e-9, "the speed is the projected body's own"
        assert np.allclose(st["dir"], s / np.linalg.norm(s) if np.linalg.norm(s) > 1e-12 else 0, atol=1e-9)
        shared = [j for j in A if j in st["links"]]
        if shared:
            sv2 = _v2(HI.link_kinematics([int(j in shared) for j in A], 12))
            assert st["slice_v2"] == str(sv2) and abs(st["slice_v"] - math.sqrt(sv2)) < 1e-12
            ss = sum(L[1:, j] for j in shared)
            assert np.allclose(st["slice_dir"], ss / np.linalg.norm(ss) if np.linalg.norm(ss) > 1e-12 else 0, atol=1e-9)
            slice_v2.setdefault(st["shared"], set()).add(sv2)
        else:
            assert st["slice_v2"] is None and st["slice_dir"] is None
        body_v2.setdefault(st["shared"], set()).add(v2)
    assert body_v2 == {4: {0}, 3: {Fraction(9, 169)}, 2: {Fraction(3, 49)}, 1: {Fraction(1, 25)}, 0: {0}}, body_v2
    assert slice_v2 == {4: {0}, 3: {Fraction(1, 9)}, 2: {Fraction(1, 3)}, 1: {Fraction(1)}}, slice_v2
    assert [st["v_str"] for st in sg["stages"] if st["shared"] in (3, 2, 1)][:1] == ["3/13"]
    assert {st["shared"]: st["slice_v_str"] for st in sg["stages"] if st["shared"]} == {4: "0", 3: "1/3", 2: "1/√3", 1: "1"}


def _stages_probe(width: int, height: int, js: str):
    """the page in headless Chrome on a file:// path (no server, no port), through tools/test_hypercube's probe"""
    import test_hypercube as TH
    import os
    if not os.path.exists(TH.CHROME):
        print("skip: no Chrome")
        return None
    return TH._probe(_site() / "visuals" / "index.html", width, height, js, wait_ms=1200)


def _by_kind() -> dict[int, list[int]]:
    """the seventy stages grouped by links shared with ours, from the package"""
    from physics.math import counts
    from physics.observer.spacetime import higher as HI
    A = set(HI._ours())
    out: dict[int, list[int]] = {}
    for i, B in enumerate(itertools.combinations(range(HI.E16 - counts.RANK), counts.LINKS)):
        out.setdefault(len(A & set(B)), []).append(i)
    return out


def _skip_no_chrome() -> str:
    if "pytest" in sys.modules:
        import pytest
        pytest.skip("Chrome not installed")
    return "skip: no Chrome"


def test_the_stages_flip_through_the_five_kinds() -> str | None:
    """One stage of each kind in turn, in the order 4 shared (ours itself), 3 (a sheet), 2 (a line), 1 (a point), 0
    (none), and again; each time round the next stage of each kind, so every stage shows in time."""
    sg = _data()["stages"]
    assert sg["kind_order"] == KIND_ORDER, sg.get("kind_order")
    assert {int(k): v for k, v in sg["by_kind"].items()} == _by_kind()
    fn = _fn("drawStages")
    assert "stageAt(" in fn and "function stageAt(" in _js()
    seq = _stages_probe(1280, 900, "return [...Array(5 * 40).keys()].map(function(t){return window.__mpStages.at(t);});")
    if seq is None:
        return _skip_no_chrome()
    kinds = [sg["stages"][i]["shared"] for i in seq]
    assert kinds == KIND_ORDER * 40, kinds[:12]
    for k, members in _by_kind().items():
        shown = [seq[5 * c + KIND_ORDER.index(k)] for c in range(40)]
        assert all(sg["stages"][i]["shared"] == k for i in shown)
        assert set(shown[:len(members)]) == set(members), (k, "each stage of the kind shows in turn")
    return None


def test_the_stages_keep_the_pages_pace() -> None:
    """One kind a tick of the page's one clock, so the page's Speed control sets the pace: no hold of several ticks and
    no timer of the layer's own. The 3D view turns a little each tick, readable at the page's default speed."""
    js, fn = _js(), _fn("drawStages")
    sg = _data()["stages"]
    assert "hold_ticks" not in sg and "STAGE_HOLD_TICKS" not in (ROOT / "visuals" / "modem" / "build.py").read_text()
    assert "hold_ticks" not in fn and not re.search(r"setTimeout|setInterval|Date\.|performance\.", fn)
    assert "const per = 1 / +speed.value;" in js, "the one clock: a tick lasts 1/speed seconds"
    assert re.search(r"tick = st\.T \+ st\.Y \* D\.spacetime\.ticks\b", fn) and "stageAt(tick)" in fn, \
        "the stage is the one clock's tick"
    m = re.search(r"<input type='range' id='mp-speed'([^>]*)>", _page())
    speed = float(re.search(r"value='([^']+)'", m.group(1)).group(1))
    assert "SG.turn_per_tick" in fn and "st.within" in fn, "the 3D view turns smoothly through each tick"
    deg = math.degrees(sg["turn_per_tick"]) * speed
    assert TURN_DEG_PER_S[0] <= deg <= TURN_DEG_PER_S[1], f"the 3D view turns {deg:.1f} degrees a second"


def test_the_table_of_stages_is_back() -> str | None:
    """The old scene's table: the seventy grouped by kind with their counts (1, 16, 36, 16, 1, from the package), each
    stage a chip of little dots (its links: shared with ours, B's own, ours not in B), the current kind's group and the
    current stage highlighted."""
    sg = _data()["stages"]
    fn = _fn("drawStages")
    assert "SG.by_kind" in fn and "SG.n_links" in fn, "the chips' dots are the eight links"
    build_src = (ROOT / "visuals" / "modem" / "build.py").read_text(encoding="utf-8")
    assert not re.search(r"\b36\b", build_src), "the counts are computed, not typed"
    drawn = _stages_probe(1280, 900, "return window.__mpStages.drawn;")
    if drawn is None:
        return _skip_no_chrome()
    assert [g["kind"] for g in drawn["groups"]] == KIND_ORDER
    assert [g["count"] for g in drawn["groups"]] == [len(_by_kind()[k]) for k in KIND_ORDER] == [1, 16, 36, 16, 1]
    assert sum(g["chips"] for g in drawn["groups"]) == sg["count"] == 70
    cur = sg["stages"][drawn["stage"]]["shared"]
    assert [g["kind"] for g in drawn["groups"] if g["current"]] == [cur], drawn["groups"]
    assert drawn["chip_dots"] == 8, "a chip has a dot for each of the eight links"
    return None


# The owner, 18 Dec, on sandbox/layered-screen.html: "put it on the visualization underneath the screen as ... the depth
# of the holographic quasi-crystal, something like that".
DEPTH_DATA_MAX = 200_000      # bytes of JSON the panel may add to the page (the sandbox page is 313 KB)
DEPTH_DRAG = "drag on the canvas mp-c-depth turns the view"     # the one named exception to "no control of its own"
# The second named exception (the owner, 20 Dec: the sandbox page had "one particular view where the tick actually spun
# the layers ... you would need a switch it on or off button"): one toggle, off at first (the links stepping), on:
# every sheet turns in itself by the tick's angle, on the page's one clock.
DEPTH_TOGGLE = "<button type='button' id='mp-b-depth' aria-pressed='false'>"


def _depth_fig_without_toggle(fig: str) -> str:
    assert fig.count("<button") == 1 and DEPTH_TOGGLE in fig, "the depth panel's one control is its toggle"
    return fig.replace(DEPTH_TOGGLE, "")


def test_the_depth_panel_can_turn_its_sheets() -> None:
    """The toggle switches the tick's view: off, the lit edges pass on; on, each sheet turns by the package's angle of
    the tick (DP.tick.angle, never typed), read on the page's one clock; the toggle is wired in the page's controls."""
    fig, body, js = _figure("depth"), _fn("drawDepth"), _js()
    assert DEPTH_TOGGLE in fig
    assert "st.depthSpin" in body and "DP.tick.angle" in body and "st.within" in body
    ctl = js.split("// ---------- controls ----------", 1)[1]
    assert 'getElementById("mp-b-depth")' in ctl and "st.depthSpin = !st.depthSpin" in ctl and "aria-pressed" in ctl


def test_the_depth_panel_follows_the_screen() -> None:
    """The panel exists, in the layer of the modem, right after the screen's panel; it is the page's own: no frame, no
    button, input, select or link inside it, a labelled canvas drawn on the page's one clock and one loop; its caption
    states the depth's formula, the four windows and the step of an edge, and cites its claim."""
    page, layer = _page(), _layer("layer-modem")
    assert "<iframe" not in page
    fig = _figure("depth")
    assert fig in layer, "the depth panel is not in the modem's layer"
    figs = re.findall(r"<figure[^>]*id='mp-p-([a-z]+)'", layer)
    assert figs[figs.index("screen") + 1] == "depth", figs
    canvases = re.findall(r"<canvas id='([^']+)'", layer)
    assert canvases[canvases.index("mp-c-screen") + 1] == "mp-c-depth", canvases
    assert not re.search(r"<(?:button|input|select|a|iframe)\b", _depth_fig_without_toggle(fig)), "the depth panel has a control or link of its own beside its toggle"
    cv = re.search(r"<canvas id='mp-c-depth'([^>]*)>", fig)
    assert cv and "role='img'" in cv.group(1) and "aria-label='" in cv.group(1)
    body = _fn("drawDepth")
    assert "st.T" in body or "tickNow()" in body, "the depth panel does not read the one clock"
    assert "speed" not in body and "addEventListener" not in body and "requestAnimationFrame" not in body
    assert not re.search(r"setTimeout|setInterval|Date\.|performance\.", body)
    assert "depth: drawDepth" in _js(), "the depth panel is not on the page's one loop"
    cap = html.unescape(re.sub(r"<[^>]+>", " ", fig))
    cap = re.sub(r"\s+", " ", cap)
    for token in ("quasicrystal", "depth", "sheet", "k = Σ j n j mod 5", "P, −φP, φP, −P", "k → k + 1"):
        assert token in cap, f"the depth panel's caption lacks {token!r}: {cap[:300]}"
    after = page.split(fig, 1)[1][:400]
    assert "claims/ONE-458.html" in after.split("<figure", 1)[0], "the claim stands just under the panel"
    ids = set()
    for f in (ROOT / "registry" / "results").glob("*.jsonl"):
        ids |= set(re.findall(r'"id":\s*"([A-Z]+(?:-NEW)?-\d+)"', f.read_text(encoding="utf-8")))
    assert "ONE-458" in ids, "the claim's record"


def test_the_depth_panel_is_the_packages() -> None:
    """Every number of the panel is physics.modem.screen.layers': the points shown within the radius, each with its
    place on the screen, its depth k = sum of n_j mod 5 and its hidden part inside the window of its depth; the four
    windows P, -phi P, phi P, -P; the edges, each the shadow of one chronon, each changing the depth by one; the tick,
    a fifth of a turn that takes each chronon's shadow to the next. The build imports them through tools/layers_3d.py
    and types none of them."""
    from physics.modem.screen import layers as LY
    import layers_3d
    d = _data()["depth"]
    R, FIVE = d["radius"], LY.FIVE
    pts = [tuple(n) for n in LY.shown(R, (0, 1))]
    assert d["count"] == len(pts) == len(d["xy"]) == len(d["k"]) == len(d["h"]) and len(pts) > 500, len(pts)
    for i in range(0, len(pts), 7):
        n = pts[i]
        assert d["k"][i] == LY.depth_n(n) == sum(n) % FIVE, (i, n)
        assert math.dist(d["xy"][i], LY.screen_xy(n)) < 1e-5 and math.hypot(*d["xy"][i]) < R + 1e-6, i
        assert math.dist(d["h"][i], LY.hidden_xy(LY.hidden_n(n))) < 1e-5, i
        assert LY.is_shown(n, (0, 1)), i
    assert d["k"] == [LY.depth_n(n) for n in pts]
    assert d["counts"] == [d["k"].count(k) for k in range(FIVE)] and d["counts"][0] == 0, "depth 0 is empty in this limit"
    assert all(c > 0 for c in d["counts"][1:]), "four sheets are occupied"
    # the windows: one per depth, P, -phi P, phi P, -P
    win = [[LY.hidden_xy(p) for p in LY.window(k)] for k in range(FIVE)]
    assert len(d["windows"]) == FIVE and len(d["windows"][0]) == 1
    for k in range(FIVE):
        assert np.allclose(np.array(d["windows"][k]), np.array(win[k]), atol=1e-5), k
    phi = (1 + math.sqrt(5)) / 2
    P = sorted(map(tuple, d["windows"][1]))
    for k, f in ((2, -phi), (3, phi), (4, -1.0)):
        assert len(d["windows"][k]) == 5
        assert np.allclose(sorted((f * x, f * y) for x, y in P), sorted(map(tuple, d["windows"][k])), atol=1e-4), (k, f)
    # the edges: the package's, each one chronon's shadow, each from depth k to depth k + 1
    assert [tuple(e) for e in d["edges"]] == [tuple(e) for e in LY.edges(pts)]
    unit = [tuple(int(t == j) for t in range(FIVE)) for j in range(FIVE)]
    for i, j, m in d["edges"][::11]:
        assert d["k"][m] == (d["k"][i] + 1) % FIVE, (i, j, m)
        f = LY.screen_xy(unit[j])
        assert math.dist((d["xy"][m][0] - d["xy"][i][0], d["xy"][m][1] - d["xy"][i][1]), f) < 1e-4, (i, j, m)
    assert np.allclose(np.array(d["shadows"]), np.array([LY.screen_xy(u) for u in unit]), atol=1e-5)
    assert np.allclose(np.array(d["hidden_shadows"]), np.array([LY.hidden_xy(LY.hidden_n(u)) for u in unit]), atol=1e-5)
    # the tick: a fifth of a turn on the screen, two fifths in the hidden plane, each chronon's shadow to the next
    T = LY.tick_on_n()
    nxt = [[LY.normal(v) for v in unit].index(LY.normal(tuple(int(v) for v in T @ np.array(u)))) for u in unit]
    assert d["tick"]["next"] == nxt and sorted(nxt) == list(range(FIVE))
    lit = [0]
    for _ in range(FIVE - 1):
        lit.append(nxt[lit[-1]])
    assert d["tick"]["lit"] == lit and sorted(lit) == list(range(FIVE)), "the lit chronon's shadow, tick by tick"
    assert abs(abs(d["tick"]["angle"]) - 2 * math.pi / FIVE) < 1e-5 and abs(abs(d["tick"]["hidden_angle"]) - 4 * math.pi / FIVE) < 1e-5
    a = d["tick"]["angle"]
    f0, f1 = d["shadows"][0], d["shadows"][nxt[0]]
    assert math.dist((f0[0] * math.cos(a) - f0[1] * math.sin(a), f0[0] * math.sin(a) + f0[1] * math.cos(a)), f1) < 1e-4
    # the same numbers as the sandbox page's tool; nothing typed in the build
    src = layers_3d.data(R)
    assert d["xy"] == src["xy"] and d["k"] == src["k"] and d["h"] == src["h"] and d["edges"] == src["edges"]
    assert d["record"] == layers_3d.RECORD == "ONE-458"
    build_src = (ROOT / "visuals" / "modem" / "build.py").read_text(encoding="utf-8")
    assert "import layers_3d" in build_src and "ONE-458" not in build_src.replace('"depth": "ONE-458"', "")
    body = _fn("drawDepth")
    for key in ("DP.xy", "DP.k", "DP.h", "DP.edges", "DP.windows", "DP.tick.lit", "DP.counts"):
        assert key in body, f"drawDepth does not draw {key}"
    assert not re.search(r"Math\.(?:sqrt\(5\)|PI \* 2 / 5|PI / 5)|0\.618|1\.618", body), "a number of the screen typed in the script"


def test_the_depth_panel_turns_by_drag() -> str | None:
    """The one named exception to "no control of its own" (DEPTH_DRAG): the canvas of the depth panel listens to the
    pointer, mouse and touch alike, and a drag turns the view (across) and tips it (up and down). Nothing else in the
    panel is a control."""
    js, fig = _js(), _figure("depth")
    assert DEPTH_DRAG and not re.search(r"<(?:button|input|select|a)\b", _depth_fig_without_toggle(fig))
    m = re.search(r'const (\w+) = document\.getElementById\("mp-c-depth"\);', js.split("// ---------- controls ----------", 1)[1])
    assert m, "the depth canvas is not wired in the page's controls"
    cv = m.group(1)
    for ev in ("pointerdown", "pointermove", "pointerup", "pointercancel"):
        assert f'{cv}.addEventListener("{ev}"' in js, f"the depth canvas does not listen to {ev}"
    assert f"{cv}.setPointerCapture(" in js
    css = (ROOT / "visuals" / "modem" / "modem.css").read_text(encoding="utf-8")
    assert re.search(r"\.mp-canvas\{[^}]*touch-action:none", css), "a touch on the canvas would scroll the page, not turn the view"
    assert re.search(r"\.mp-c-depth\{[^}]*cursor:grab", css), "the canvas does not show that it can be dragged"
    probe = ("var c=document.getElementById('mp-c-depth');c.scrollIntoView({block:'center',behavior:'instant'});"
             "await new Promise(function(r){setTimeout(r,200);});"
             "var b=c.getBoundingClientRect(),X=b.left+b.width*0.3,Y=b.top+b.height*0.5,out=[];"
             "function ev(t,x,y,pt){c.dispatchEvent(new PointerEvent(t,{pointerId:7,pointerType:pt,clientX:x,clientY:y,bubbles:true,isPrimary:true}));}"
             "['mouse','touch'].forEach(function(pt){var v0=window.__mpDepth.view();"
             "ev('pointerdown',X,Y,pt);ev('pointermove',X+60,Y,pt);var v1=window.__mpDepth.view();"
             "ev('pointermove',X+60,Y-40,pt);var v2=window.__mpDepth.view();ev('pointerup',X+60,Y-40,pt);"
             "ev('pointermove',X+200,Y+90,pt);var v3=window.__mpDepth.view();out.push([v0,v1,v2,v3]);});"
             "return {out:out,drawn:window.__mpDepth.drawn};")
    r = _stages_probe(1280, 900, probe)
    if r is None:
        return _skip_no_chrome()
    assert "error" not in r, r
    for v0, v1, v2, v3 in r["out"]:
        assert abs(v1["yaw"] - v0["yaw"]) > 0.1 and abs(v1["pitch"] - v0["pitch"]) < 1e-9, ("a drag across turns the view", v0, v1)
        assert abs(v2["pitch"] - v1["pitch"]) > 0.05 and abs(v2["yaw"] - v1["yaw"]) < 1e-9, ("a drag up tips the view", v1, v2)
        assert v3 == v2, "after the pointer is lifted the view stays"
    d = _data()["depth"]
    assert r["drawn"]["points"] == d["count"] and r["drawn"]["edges"] == len(d["edges"]) and r["drawn"]["sheets"] == 4, r["drawn"]
    return None


DEPTH_LAYOUT_PROBE = (
    "var c=document.getElementById('mp-c-depth');c.scrollIntoView({block:'center',behavior:'instant'});"
    "await new Promise(function(r){setTimeout(r,200);});"
    "var b=c.getBoundingClientRect(),X=b.left+b.width*0.5,Y=b.top+b.height*0.3,out=[];"
    "function ev(t,x,y){c.dispatchEvent(new PointerEvent(t,{pointerId:7,pointerType:'touch',clientX:x,clientY:y,bubbles:true,isPrimary:true}));}"
    "function snap(){var d=window.__mpDepth.drawn;return {v:window.__mpDepth.view(),legend:d.legend,under:d.under,view:d.view,plane:d.plane,size:d.size};}"
    "out.push(snap());"                                          # the view the page opens with
    "ev('pointerdown',X,Y);ev('pointermove',X,Y-400);ev('pointerup',X,Y-400);out.push(snap());"   # tipped to straight above
    "ev('pointerdown',X,Y);ev('pointermove',X+150,Y);ev('pointerup',X+150,Y);out.push(snap());"   # and turned
    "document.getElementById('mp-b-depth').click();out.push(snap());"                             # the sheets turning
    "return out;")


def _apart(a: list[float], b: list[float]) -> bool:
    """two boxes (x0, y0, x1, y1) that share no point"""
    return a[2] <= b[0] or b[2] <= a[0] or a[3] <= b[1] or b[3] <= a[1]


def test_the_depth_legend_covers_nothing_on_a_phone() -> str | None:
    """Before release, 20 Dec: at phone width (375) the depth panel's legend lay on the net. There the legend has its
    own band: its box lies inside the canvas, shares no point with the box the net is drawn (and clipped) in nor with
    the hidden plane's box, and no point of the net lies under it; in the view the page opens with, from straight
    above, turned, and with the sheets turning."""
    r = _stages_probe(375, 900, DEPTH_LAYOUT_PROBE)
    if r is None:
        return _skip_no_chrome()
    assert isinstance(r, list) and len(r) == 4, r
    assert r[1]["v"]["pitch"] == 0 and r[2]["v"]["yaw"] != r[1]["v"]["yaw"], r
    for s in r:
        leg, w, h = s["legend"], *s["size"]
        assert w < 400, ("the probe is not at phone width", s["size"])
        assert 0 <= leg[0] < leg[2] <= w and 0 <= leg[1] < leg[3] <= h, ("the legend leaves the canvas", s)
        assert s["under"] == 0, (f"{s['under']} points of the net lie under the legend", s)
        assert _apart(leg, s["view"]), ("the legend lies on the net's box", s)
        assert _apart(leg, s["plane"]) and _apart(s["view"], s["plane"]), ("the boxes of the panel overlap", s)
    return None


DEPTH_LIT_PROBE = (
    "var c=document.getElementById('mp-c-depth');c.scrollIntoView({block:'center',behavior:'instant'});"
    "var out={};for(const t of ['dark','light']){document.documentElement.setAttribute('data-theme',t);"
    "await new Promise(function(r){setTimeout(r,250);});var d=window.__mpDepth.drawn;"
    "out[t]={lit:d.litStroke,bg:getComputedStyle(document.body).backgroundColor};}return out;")


def test_the_depth_panels_lit_edges_are_lighter_on_the_light_theme() -> str | None:
    """Before release, 20 Dec: on the light theme the lit edges, drawn in the text's own near-black, were too heavy.
    There they are thinner and fainter than on the dark theme; the dark theme's stroke is as it was (the width
    max(1, min(1.5, 0.06 sc)), the opacity the glow, 0.3 to 0.8)."""
    body = _fn("drawDepth")
    assert "Math.max(1, Math.min(1.5, sc * 0.06))" in body and "0.3 + 0.5 * Math.min(1, st.within * 2.5)" in body, "the dark theme's stroke changed"
    r = _stages_probe(1280, 900, DEPTH_LIT_PROBE)
    if r is None:
        return _skip_no_chrome()
    assert "error" not in r, r
    dk, lt = r["dark"]["lit"], r["light"]["lit"]
    assert dk["dark"] is True and lt["dark"] is False, ("the probe did not switch the theme", r)
    assert 1 <= dk["width"] <= 1.5 and 0.3 <= dk["glow"] <= 0.8 and dk["alpha"] == dk["glow"], ("the dark theme's stroke changed", dk)
    assert lt["width"] < dk["width"] and lt["alpha"] < lt["glow"], ("the light theme's lit edges are as heavy as the dark one's", r)
    assert lt["alpha"] >= 0.5 * lt["glow"] and lt["width"] >= 0.7, ("the light theme's lit edges are too faint to be seen as lit", r)
    return None


def test_the_depth_panel_keeps_the_page_light() -> None:
    """The panel's data stays under DEPTH_DATA_MAX bytes; and its four sheets are told apart by the four colours of the
    modulation's parts (the steady part and the carriers), never by the colours that mean a sign on this page."""
    d = _data()
    size = len(json.dumps(d["depth"], separators=(",", ":")).encode())
    assert size < DEPTH_DATA_MAX, f"the depth panel adds {size} bytes of data"
    body = _fn("drawDepth")
    assert "K.steady, K.c2, K.c3, K.c5" in body, "the four sheets' colours are the four parts'"
    for sign in ("K.pos", "K.neg", "K.two", "bitCol(", "K.links"):
        assert sign not in body, f"a sheet is drawn in a sign's colour ({sign})"
    assert "K.zero" in body, "the empty sheet of depth 0 is the neutral grey"


BAR_PROBE = ("var c=document.getElementById('mp-machine');window.scrollTo({top:c.getBoundingClientRect().bottom+scrollY+300,behavior:'instant'});"
             "await new Promise(function(r){setTimeout(r,400);});"
             "var bar=document.getElementById('mp-bar'),b=bar.getBoundingClientRect(),"
             "s=document.querySelector('div.subbar').getBoundingClientRect(),"
             "h=document.querySelector('header.sitebar').getBoundingClientRect(),"
             "e=document.elementFromPoint(b.left+b.width/2,b.top+b.height/2);"
             "return {top:b.top,bottom:b.bottom,sub:s.bottom,head:h.bottom,inside:!!e&&bar.contains(e),"
             "hit:e?(e.tagName+'.'+e.className):null,vh:innerHeight,y:scrollY};")


def test_the_play_bar_shows_below_the_sub_menu() -> str | None:
    """The owner, 18 Dec: "the sticky play bar is not sticky anymore. Oh, I see it is, but behind the sub menu, so you
    don't see it." Scrolled past the console, at 1280 and 390 wide, the play bar lies wholly below the sub-menu and
    nothing covers it."""
    for w in (1280, 390):
        r = _stages_probe(w, 900, BAR_PROBE)
        if r is None:
            return _skip_no_chrome()
        assert r["y"] > 0, r
        assert r["top"] >= r["sub"] - 0.5 and r["top"] >= r["head"] - 0.5, (w, "the bar is under the menus", r)
        assert r["top"] <= r["sub"] + 16 and r["bottom"] <= r["vh"], (w, "the bar does not stick in sight", r)
        assert r["inside"], (w, "something covers the bar", r)
    return None


# The panels of 24 Dec (the owner: "We can now also update the visualizations. We have lots of new content for it."), after
# the papers' common text (paper/common): the tick as three rings in one loop beside a still direction; energy, momentum and
# mass counted from the squared bits; the three generations as places of one wheel; the three numbers of electron and quarks.
CONTENT_PANELS = ("counted", "wheel", "threes")
SHOW_WHOLE = "document.documentElement.setAttribute('data-theme',%r);await new Promise(function(r){setTimeout(r,150);});"


def _mu(name: str) -> int:
    return next(k for k, m in enumerate(_data()["multiplets"]) if m["name"] == name)


def _squares(bits) -> tuple[int, int]:
    return sum(g * g for g in bits[0::2]), sum(g * g for g in bits[1::2])


def _words_of(name: str) -> str:
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", _figure(name))))


def _script_strings() -> list[str]:
    js = re.sub(r"(?m)(^|\s)//.*$", " ", _js().split("</script>", 1)[0])
    return [x for x in re.findall(r'"((?:[^"\\\n]|\\.)*)"', js) if not re.fullmatch(r"mp[.-][\w.-]*", x)]   # keys and ids are not words


def test_the_page_speaks_the_papers_words() -> None:
    """The settled words (physics.tests.test_one_vocabulary), on everything the page shows, its captions, labels and the
    strings its script writes: thirty ticks are a frame; the machine has rings and orbits, the modem carriers; the only
    Hebrew letter is aleph; no chi or rho as a sign; a root is a, the highest root vartheta, the chart's height eta; E is the
    energy, so the counts of empty and carrying ticks are n_alpha and n_omega."""
    page = _page()
    shown = [html.unescape(re.sub(r"<[^>]+>", " ", _layer(lid))) for lid in LAYERS]
    shown += [html.unescape(x) for x in re.findall(r"aria-label='([^']*)'", page)]
    shown += [html.unescape(re.sub(r"<[^>]+>", " ", re.search(r"<header class='hero'>.*?</header>", page, re.S).group(0)))]
    shown += [str(v) for v in json.loads(re.search(r"window\.MP_WORDS = (\{.*?\});</script>", page, re.S).group(1)).values()]
    shown += _data()["pair"]["rows"] + _script_strings()
    bad = {"a day, an hour or a year of ticks": r"\b(?:days?|hours?|years?)\b", "a Hebrew letter but aleph": r"[ℶℷℸב-ת]",
           "a sign for chronon or holon": r"[χρ]", "a clock of the machine": r"clocks? of|(?:three|tick's|its) clocks",
           "the tick written w": r"w³⁰|w\^t|\bw\s*t\s*α|⟨w|= w\b", "the root written alpha": r"⟨α|α \+ nδ|\|P.α\||α, c¹⁵",
           "the chart's height written phi": r"tanh φ|φ → ∞|φ ↦ u", "E and Q as counts of ticks": r"\(E, Q\)|Q = "}
    hits = [f"{why}: ...{s[max(0, m.start() - 30):m.end() + 30].strip()}..." for why, rx in bad.items() for s in shown
            for m in re.finditer(rx, s)]
    assert not hits, f"{len(hits)} hits:\n" + "\n".join(hits[:40])
    assert "ℵ" in " ".join(shown), "the tick is aleph"


def test_the_three_rings_go_round_in_one_loop() -> None:
    """The panel of the rings carries them all: the rings of 2, 3 and 5 turning (tools/test_modem_page.py::check_rings), the
    loop of thirty they close, with the chosen root's bit at each tick, and the direction that stands still, with its share
    f/30 of every bit. The eight directions, 8 = 1 + 1 + 2 + 4, are the tick's own (the ranks of its four parts)."""
    from physics.modem import modulation as Mo
    m = _data()["machine"]
    want = {str(q): Mo.rank(q) for q in (1, 2, 3, 5)}
    assert m["directions"] == want and list(want.values()) == [1, 1, 2, 4] and sum(want.values()) == 8
    fn = _fn("drawRings")
    assert "drawLoop(" in fn, "the loop of thirty is drawn beside the rings"
    loop = _js().split("function drawLoop(", 1)[1].split("\n  function ", 1)[0]
    assert "r.bits[" in loop and "DAY" in loop and 'WD["mp.still"]' in loop and "r.f" in loop, "the bits and the still direction"
    text = re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", _layer("layer-machine"))))
    assert "8 = 1 + 1 + 2 + 4" in text and "one loop" in text and "stands still" in text
    assert "claims/CRY-1633.html" in _layer("layer-machine")


def test_the_content_panels_stand_after_the_tick() -> None:
    """Counted, wheel, threes: in the layer of the machine, in the papers' order, after the coil."""
    figs = re.findall(r"<figure[^>]*id='mp-p-([a-z]+)'", _layer("layer-machine"))
    assert figs == ["coxeter", "coil", *CONTENT_PANELS], figs
    for name in CONTENT_PANELS:
        assert "st.root" in _fn("draw" + name.capitalize()), f"{name} ignores the chosen particle"


def test_energy_momentum_and_mass_are_counted() -> None:
    """For every root the squared bits so far on even ticks, p_+, and on odd ones, p_-, tick by tick; from the two E, p, m^2
    and v, and Einstein's relation; after the frame they are the package's energy and momentum (one_formula)."""
    from fractions import Fraction
    from physics.modem import readout
    from physics.math.e8 import ROOTS
    from physics.observer.particles import one_formula as F
    cd = _data()["counted"]
    for i, rt in enumerate(ROOTS):
        g, (even, odd) = readout.bits(tuple(rt)), cd["roots"][i]
        assert len(even) == len(odd) == 30
        for t in range(30):
            assert (even[t], odd[t]) == _squares([x if k <= t else 0 for k, x in enumerate(g)]), (i, t)
            assert f"{even[t]},{odd[t]}" in cd["pairs"], (i, t)
        row = cd["pairs"][f"{even[-1]},{odd[-1]}"]
        assert (row["E"], row["p"]) == (F.energy(tuple(rt)), F.momentum(tuple(rt))), i
    for key, row in cd["pairs"].items():
        a, b = map(int, key.split(","))
        assert (row["E"], row["p"], row["m2"]) == (a + b, a - b, 4 * a * b) and row["E"] ** 2 == row["p"] ** 2 + row["m2"], key
        assert (row["v"] is None and a + b == 0) or Fraction(row["v"]) == Fraction(a - b, a + b), key
    words = _words_of("counted")
    for token in ("E = p₊ + p₋", "p = p₊ − p₋", "m² = 4 p₊p₋", "E² = p² + m²", "v = p/E"):
        assert token in words, f"the caption lacks {token!r}"


def test_the_electrons_two_halves_are_counted_as_one() -> None:
    """The electron, both halves together: the body is the package's (own_halves.fused), its thirty numbers the ones the
    papers draw (paper/common/electron.tex), 9 on even ticks and 18 on odd ones, E = 27, |p| = 9, m^2 = 648, the angle 2/9."""
    from fractions import Fraction
    from physics.modem import readout
    from physics.observer.particles import one_formula as F, own_halves as OH
    el = _data()["counted"]["electron"]
    assert tuple(el["bits"]) in {tuple(readout.bits(v)) for v in OH.fused("leptons")}
    fig = (ROOT / "paper" / "common" / "electron.tex").read_text(encoding="utf-8")
    drawn = {int(t): int(g) for t, g in re.findall(r"at \((\d+),-?[\d.]+\) \{\$(-?\d)\$\}", fig)}
    assert el["bits"] == [drawn[t] for t in range(30)], "the papers' thirty numbers"
    row = _data()["counted"]["pairs"][f"{el['even'][-1]},{el['odd'][-1]}"]
    assert (el["even"][-1], el["odd"][-1]) == _squares(el["bits"]) == (9, 18)
    assert (row["E"], abs(row["p"])) == tuple(F.counted("leptons")) == (27, 9) and row["m2"] == 648
    assert Fraction(el["delta"]) == F.phase("leptons") == Fraction(2, 9)


def test_the_three_generations_stand_on_one_wheel() -> None:
    """Three places a third of a turn apart at the angle delta, the heights 1 + sqrt2 cos(delta + 2 pi k/3): the square roots of
    the package's three masses; the muon and the tau from the electron's measured mass, beside the measured ones with the
    miss: the tau inside its error, the muon about 450 standard errors out, both said."""
    from physics.data import pdg
    from physics.observer.particles import one_formula as F
    wh = _data()["wheel"]
    d = float(F.phase("leptons"))
    assert wh["phase"] == "2/9" and abs(wh["angle"] - d) < 1e-12
    ys = [1 + math.sqrt(2) * math.cos(d + 2 * math.pi * k / 3) for k in range(3)]
    assert [p["k"] for p in wh["places"]] == [0, 1, 2]
    assert all(abs(p["height"] - y) < 1e-9 for p, y in zip(wh["places"], ys))
    by = {p["name"]: p for p in wh["places"]}
    m = F.masses("leptons")
    order = ["electron", "muon", "tau"]
    for a, name in enumerate(order):
        assert abs((by[name]["height"] / by["electron"]["height"]) ** 2 / (m[a] / m[0]) - 1) < 1e-9, name
    e, mu, tau = (pdg.mass(x) for x in ("S003", "S004", "S035"))
    ours = [e.value * x / m[0] for x in m]
    assert by["muon"]["formula"] == f"{ours[1]:.4f}" and by["tau"]["formula"] == f"{ours[2]:.3f}"
    assert by["muon"]["measured"].startswith(f"{mu.value:.7f} ±") and by["tau"]["measured"].startswith(f"{tau.value:.2f} ±")
    text = (ROOT / "paper" / "common" / "charged-leptons.tex").read_text(encoding="utf-8")
    for name in ("muon", "tau"):                       # the page says what the papers' table says
        row = next(x for x in text.splitlines() if x.startswith(name + " &"))
        assert by[name]["formula"] in row and by[name]["measured"].split(" ")[0] in row and rf"{by[name]['off']}\times10^{{-5}}" in row, row
    errors = round((ours[1] - mu.value) / mu.error_positive, -1)
    assert by["muon"]["errors_off"] == errors == 450 and by["muon"]["inside"] is False
    assert abs(ours[2] - tau.value) <= tau.error_positive and by["tau"]["inside"] is True
    words = _words_of("wheel")
    assert "within its measured error" in words and "about 450 standard errors" in words and "2/9" in words
    assert wh["ratio"] == "2/3" and abs(sum(y * y for y in ys) / sum(ys) ** 2 - 2 / 3) < 1e-12
    # the chosen particle's own angle, from the package, and none for what the papers give none
    names = {mu_["name"]: mu_["roots"] for mu_ in _data()["multiplets"]}
    ph = [wh["own"][wh["of_root"][i]] if wh["of_root"][i] is not None else None for i in range(240)]
    assert {ph[i]["phase"] for i in names["e"]} == {"2/9"} and {ph[i]["phase"] for i in names["u"]} == {str(F.phase("up"))} == {"12/49"}
    assert {ph[i]["phase"] for i in names["d"]} == {str(F.phase("down"))} == {"2/9"}
    assert all(ph[i] is None for n in ("W", "X", "gluon", "ring") for i in names[n])


def test_one_one_one() -> None:
    """The three numbers of electron, up and down quark over the second loop, one a colour, the package's; two up quarks and a
    down quark, one of each colour, are the electron turned over, the proton; with an electron they add up to nought."""
    from fractions import Fraction
    from physics.math.e8 import ROOTS
    from physics.observer.particles import one_formula as F, own_halves as OH, steady_and_turning as ST, three_arms as TA
    th = _data()["threes"]
    assert th["loop"] == len(ST._loop(tuple(ROOTS[0]))) == 24
    kinds = [x["kind"] for x in th["terms"]]
    rows = [tuple(x["three"]) for x in th["terms"]]
    assert kinds == ["up", "up", "down", "electron"]
    assert set(rows[:2]) < ST.beats("up") and rows[2] in ST.beats("down") and {rows[3]} == ST.beats("leptons") == {(1, 1, 1)}
    assert [r.index(-2) for r in rows[:2]] + [rows[2].index(-1)] == [0, 1, 2], "one of each colour"
    proton = tuple(map(sum, zip(*rows[:3])))
    assert tuple(th["proton"]["three"]) == proton and {proton} == TA.whole_on_three_ticks("proton") and proton == tuple(-x for x in rows[3])
    assert th["whole"]["three"] == [a + b for a, b in zip(proton, rows[3])] == [0, 0, 0]
    for x in [*th["terms"], th["proton"], th["whole"]]:
        assert Fraction(x["charge"]) == -Fraction(sum(x["three"]), 3), x
    assert [x["charge"] for x in th["terms"]] == ["2/3", "2/3", "-1/3", "-1"] and th["proton"]["charge"] == "1"
    # the chosen particle's own three: its two halves together, turned over for the antiparticle; none for a carrier or X
    idx = {tuple(r): i for i, r in enumerate(ROOTS)}
    seen = set()
    for sector, kind in (("leptons", "electron"), ("down", "down"), ("up", "up")):
        for a, b in OH.halves(sector):
            three = TA._three(tuple(x + y for x, y in zip(a, b)))
            for r in (a, b):
                for sign in (1, -1):
                    i = idx[tuple(sign * x for x in r)]
                    got = th["own"][th["of_root"][i]]
                    assert (got["kind"], tuple(got["three"]), got["turned"]) == (kind, tuple(sign * x for x in three), sign < 0), (sector, r)
                    Y, T3, _, _ = F.charges(tuple(ROOTS[i]))
                    assert Fraction(got["charge"]) == Y + T3
                    seen.add(i)
    # the other two places of the ring carry the same kinds: twice the half's own three, its charge minus their mean
    from physics.observer import dictionary
    matter = {"L", "Lbar", "Q", "Qbar", "u", "u^c", "d", "d^c", "e", "e^c"}
    for i in set(range(240)) - seen:
        rt, j = tuple(ROOTS[i]), th["of_root"][i]
        assert (j is not None) == (dictionary.name(rt) in matter), (i, dictionary.name(rt))
        if j is not None:
            steady, colour, _ = ST._parts(ST._loop(rt))
            assert th["own"][j]["three"] == [2 * (steady[k] + colour[k]) for k in range(3)], i
            assert Fraction(th["own"][j]["charge"]) == sum(F.charges(rt)[:2]), i
    words = _words_of("threes")
    assert "electron turned over" in words and "nought" in words and "minus the mean" in words


CONTENT_PROBE = (
    "var P=CanvasRenderingContext2D.prototype,ft=P.fillText,log=null;"
    "P.fillText=function(s,x,y){if(log){var w=this.measureText(s).width,a=this.textAlign,x0=a==='center'?x-w/2:(a==='right'||a==='end'?x-w:x),"
    "f=parseFloat(this.font.match(/([\\d.]+)px/)[1]);log.push([this.canvas.id,String(s),x0,y-f*0.72,x0+w,y+f*0.12]);}return ft.apply(this,arguments);};"
    "var sel=document.getElementById('mp-multiplet'),out={over:[],lap:[],drawn:{},ink:{}},names=['counted','wheel','threes'];"
    "for(const th of ['dark','light']){document.documentElement.setAttribute('data-theme',th);await new Promise(function(r){setTimeout(r,80);});"
    "for(var k=0;k<sel.options.length;k++){sel.value=String(k);sel.dispatchEvent(new Event('change'));"
    "for(const T0 of [0,7,29]){log=[];window.__mpContent.at(T0);var L=log;log=null;"
    "names.concat(['rings']).forEach(function(n){var id=n==='rings'?'mp-rings':'mp-c-'+n,c=document.getElementById(id),T=L.filter(function(t){return t[0]===id;});"
    "var W=c.clientWidth,H=c.clientHeight;T=T.filter(function(t,i){return T.findIndex(function(u){return u.join()===t.join();})===i;});"
    "T.forEach(function(t,i){if(t[2]<-0.5||t[4]>W+0.5||t[3]<-0.5||t[5]>H+0.5)out.over.push([n,sel.options[k].text,t[1],W,H].concat(t.slice(2).map(Math.round)));"
    "T.slice(i+1).forEach(function(u){var a=Math.min(t[4],u[4])-Math.max(t[2],u[2]),b=Math.min(t[5],u[5])-Math.max(t[3],u[3]);"
    "if(a>1&&b>1)out.lap.push([n,sel.options[k].text,T0,t[1],u[1]]);});});});}"
    "out.drawn[sel.options[k].text.split(' ')[0]]=JSON.parse(JSON.stringify(window.__mpContent));}"
    "names.forEach(function(n){var c=document.getElementById('mp-c-'+n),d=c.getContext('2d').getImageData(0,0,c.width,c.height).data,m=0,q=0;"
    "for(var i=3;i<d.length;i+=52){q++;if(d[i]>0)m++;}out.ink[th+' '+n]=m/q;});}return out;")


def test_the_content_panels_draw_at_every_width_and_theme() -> str | None:
    """In a browser, wide and at phone width, dark and light, with every particle of the menu chosen: the new panels carry
    ink, no word leaves its canvas and no two words lie on each other; what is drawn is the chosen particle's."""
    d = _data()
    for w in (1280, 375):
        r = _stages_probe(w, 900, CONTENT_PROBE)
        if r is None:
            return _skip_no_chrome()
        assert "error" not in r, r
        assert not r["over"], (w, f"{len(r['over'])} words leave their canvas", r["over"][:6])
        rings_or_new = [x for x in r["lap"] if x[0] != "rings"]
        assert not rings_or_new, (w, f"{len(rings_or_new)} words lie on each other", rings_or_new[:8])
        assert all(v > 0.004 for v in r["ink"].values()), (w, r["ink"])
        assert len(r["drawn"]) == len(d["multiplets"])
        for mu in d["multiplets"]:
            i, got = mu["default_root"], r["drawn"][mu["label"]]
            j = d["threes"]["of_root"][i]
            assert got["threes"]["own"] == (None if j is None else d["threes"]["own"][j]["three"]), mu["name"]
            assert got["counted"]["root"] == i and got["counted"]["electron"] == [d["counted"]["electron"][k][got["counted"]["upto"]] for k in ("even", "odd")]
    return None


def test_a_hidden_panel_does_not_stop_the_others() -> str | None:
    """With one panel after the other hidden (a canvas of no width), the rest are still drawn at the tick asked for."""
    r = _stages_probe(702, 900, "var out=[];for(const f of document.querySelectorAll('.mp-panel')){f.style.display='none';"
                      "try{window.__mpContent.at(7);}catch(e){out.push([f.id,String(e)]);}f.style.display='';window.__mpContent.at(0);}return out;")
    if r is None:
        return _skip_no_chrome()
    assert r == [], r
    return None


def test_the_charts_classes_are_named_in_their_order() -> str | None:
    """The labels u = ... beside Mercator's chart stand from the greatest u at the top to the least, for every particle."""
    from fractions import Fraction
    r = _stages_probe(702, 900, "var P=CanvasRenderingContext2D.prototype,ft=P.fillText,log=[];"
                      "P.fillText=function(s,x,y){if(this.canvas.id==='mp-c-projection'&&/^u = /.test(s))log.push([s,y]);return ft.apply(this,arguments);};"
                      "var sel=document.getElementById('mp-multiplet'),out=[];for(var k=0;k<sel.options.length;k++){log=[];sel.value=String(k);"
                      "sel.dispatchEvent(new Event('change'));out.push(log);}return out;")
    if r is None:
        return _skip_no_chrome()
    for labels in r:
        us = [Fraction(s.split(",")[0][4:].replace("−", "-")) for s, _ in sorted(labels, key=lambda v: v[1])]
        assert len(us) == len(_data()["classes"]) and us == sorted(us, reverse=True), labels
    return None


def test_the_menu_writes_the_particles_as_they_are_read() -> None:
    """Q with a bar over it and d with a raised c, never Qbar or d^c, in the menu and in every word a canvas draws"""
    want = {"Qbar": "Q\u0304", "Lbar": "L\u0304", "u^c": "u\u1d9c", "d^c": "d\u1d9c", "e^c": "e\u1d9c"}
    menu = re.findall(r"<option value='\d+'>(.*?) · \d+</option>", _page())
    assert menu == [want.get(m["name"], m["name"]) for m in _data()["multiplets"]], menu
    js = (ROOT / "visuals" / "modem" / "modem.js").read_text(encoding="utf-8")
    assert "multiplets[st.mult].name" not in js, "the script writes the particle's internal name"


WIDTHS = (375, 480, 600, 702, 820, 1024, 1280, 1600)      # the windows the drawings are read at, a phone to a wide screen
LAYOUT_PROBE = (
    "var P=CanvasRenderingContext2D.prototype,ft=P.fillText,log=null;"
    "P.fillText=function(s,x,y){if(log&&String(s).trim()){var w=this.measureText(s).width,a=this.textAlign,"
    "x0=a==='center'?x-w/2:(a==='right'||a==='end'?x-w:x),f=parseFloat(this.font.match(/([\\d.]+)px/)[1]);"
    "log.push([this.canvas.id,String(s),x0,y-f*0.72,x0+w,y+f*0.12]);}return ft.apply(this,arguments);};"
    "var play=document.getElementById('mp-play');if(play.textContent===window.MP_WORDS['mp.pause'])play.click();"
    "var sel=document.getElementById('mp-multiplet'),seen={},out={bad:[],n:0,texts:{},lost:[]};"
    "for(const th of ['dark','light']){document.documentElement.setAttribute('data-theme',th);await new Promise(function(r){setTimeout(r,80);});"
    "for(var k=0;k<sel.options.length;k++){sel.value=String(k);sel.dispatchEvent(new Event('change'));"
    "for(const T0 of [0,7,18,29]){log=[];window.__mpContent.at(T0);var L=log,by={};log=null;"
    "(window.__mpContent.lost||[]).forEach(function(l){out.lost.push([sel.options[k].text,T0].concat(l));});"
    "L.forEach(function(t){(by[t[0]]=by[t[0]]||[]).push(t);});"
    "Object.keys(by).forEach(function(id){var c=document.getElementById(id),W=c.clientWidth,H=c.clientHeight;"
    "var T=by[id].filter(function(t,i,A){return A.findIndex(function(u){return u.join()===t.join();})===i;});out.texts[id]=T.length;"
    "var bad=function(kind,a,b,more){var key=[id,kind,a,b].join('|');out.n++;if(!seen[key]){seen[key]=1;out.bad.push([id,kind,a,b,sel.options[k].text,T0].concat(more));}};"
    "T.forEach(function(t,i){if(t[2]<-0.5||t[4]>W+0.5||t[3]<-0.5||t[5]>H+0.5)bad('outside',t[1],'',[W,H].concat(t.slice(2).map(Math.round)));"
    "T.slice(i+1).forEach(function(u){var a=Math.min(t[4],u[4])-Math.max(t[2],u[2]),b=Math.min(t[5],u[5])-Math.max(t[3],u[3]);"
    "if(a>1&&b>1)bad('over',t[1],u[1],[Math.round(a),Math.round(b),W]);});});});}}}return out;")


def test_every_canvas_keeps_its_words_apart_at_every_width() -> str | None:
    """At eight widths, dark and light, for every particle of the menu and at four ticks: on every canvas of the page no word
    lies outside its canvas, no two words lie on each other, and no label was left out for want of room."""
    faults: list[str] = []
    for w in WIDTHS:
        r = _stages_probe(w, 900, LAYOUT_PROBE)
        if r is None:
            return _skip_no_chrome()
        assert "error" not in r, (w, r)
        assert len(r["texts"]) >= 15, (w, sorted(r["texts"]))
        per: dict[str, list] = {}
        for b in r["bad"]:
            per.setdefault(f"{b[0]} {b[1]}", []).append(b[2:])
        faults += [f"{w} px, {k}: {len(v)}, as {v[:2]}" for k, v in per.items()]
        faults += [f"{w} px, no room for: {r['lost'][:3]}"] if r["lost"] else []
    assert not faults, f"{len(faults)} faults:\n" + "\n".join(faults)
    return None


def test_the_dropped_scenes_are_listed_and_gone() -> None:
    assert not (ROOT / "visuals" / "scenes").exists() and not (ROOT / "visuals" / "lib").exists()
    listed = (ROOT / "visuals" / "DROPPED.md").read_text(encoding="utf-8").lower()
    for name in ("row of seven", "three views", "a root on its coil", "nesting", "places", "engine",
                 "the sixteen", "the nuclear chart", "the elements", "frames"):
        assert name in listed, f"DROPPED.md does not list {name}"
    assert "not super useful" in listed
    for key in OLD_SCENES:
        assert not (_site() / "visuals" / key).exists()


def test_the_holodeck_is_parked() -> None:
    """build_site.sh and visuals/index.html do not build or link holodeck/ (Tools menu / site/holodeck absence checked in
    tools/test_site_data.py::check_tools_section; Outcome 4 UNDECIDED contradiction logged against tools/test_holodeck.py)."""
    sh = (ROOT / "tools" / "build_site.sh").read_text(encoding="utf-8")
    assert "holodeck/build.py" not in sh, "build_site.sh still builds the holodeck"
    assert not re.search(r"""(?:href|src)\s*=\s*["'][^"']*holodeck/""", _page())


def test_the_site_guards_pass_and_claim_links_resolve() -> None:
    import check_forbidden as CF
    sys.path.insert(0, str(ROOT / "src" / "python" / "physics" / "tests"))
    import test_layout_names as TL
    ids = set()
    for f in (ROOT / "registry" / "results").glob("*.jsonl"):
        ids |= set(re.findall(r'"id":\s*"([A-Z]+-\d+)"', f.read_text(encoding="utf-8")))
    raw = _page()
    bad: list[str] = []
    visible = CF._site_visible_text("visuals/index.html", raw)      # the site's words on what a reader sees
    for rx in (CF.SITE_FORB_CI_RE, CF.SITE_FORB_CS_RE, CF.SITE_ROPE_RE, CF.SITE_PUBLIC_STATE_RE):
        bad += [repr(m.group(0)) for m in rx.finditer(visible)]
    for rx in (CF.FORB_CI_RE, CF.FORB_CS_RE):                          # the repository's words everywhere
        bad += [repr(m.group(0)) for m in rx.finditer(CF.ALLOW_PHRASES_RE.sub(" ", raw))]
    assert TL._retired_hits(raw) == 0
    bad += [f"old-map id {m.group(0)}" for m in OLD_MAP_ID.finditer(raw)]
    bad += [f"claim {c}" for c in re.findall(r"claims/([A-Z]+-\d+)\.html", raw) if c not in ids]
    assert not bad, f"{len(bad)} hits:\n" + "\n".join(bad[:30])


def test_no_retired_word() -> None:
    hits: list[str] = []
    files = [_site() / "visuals" / "index.html"] + [f for f in (ROOT / "visuals").rglob("*") if f.is_file()]
    for f in files:
        if f.suffix not in (".html", ".js", ".css", ".py") :
            continue
        for i, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            for m in [*RETIRED.finditer(line), *OLD_MAP_ID.finditer(line)]:
                hits.append(f"{f.name}:{i}: {line[max(0, m.start() - 30):m.end() + 30].strip()}")
    assert not hits, f"retired words ({len(hits)}):\n" + "\n".join(hits[:30])


if __name__ == "__main__":
    fails = 0
    skipped = 0
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                res = fn()
                if isinstance(res, str) and res.startswith(("skip:", "expected failure:")):
                    skipped += 1
                    print(f"SKIP {name}: {res}")
                else:
                    print(f"PASS {name}")
            except Exception as exc:  # noqa: BLE001
                fails += 1
                print(f"FAIL {name}: {type(exc).__name__}: {str(exc)[:400]}")
    if skipped:
        print(f"test_visuals: {skipped} browser checks skipped.")
    sys.exit(1 if fails else 0)
