#!/usr/bin/env python3
"""Tests for the modem's layers of Visuals (site/visuals/index.html, built by visuals/modem/build.py; one page since 18 Dec,
its new panels tested in tools/test_visuals.py). Tests first: run red first.

Every number the page shows is the package's, recomputed here:
  (a) the machine: 240 roots, w^30 = 1, the tick's rings (their lengths), E8's own Coxeter element's eight rings of
      thirty, every root's thirty bits g_t = <w^t a, theta>, the seven (E, Q) classes with their counts;
  (b) the modem: the carriers lit (periods 1, 2, 3, 5) and the divisors of the day with zero energy (6, 10, 15, 30),
      the steady part f/30, the carriers' waves add back to the bits, the reading point omega = 3/8 (u = -1/4);
  (c) the projection identity sin theta = tanh phi = u (cos theta cosh phi = 1) at every class and three sample points;
  (d) space-time: the four null links of E12 (Gram 1 - J, signature (3, 1)) and each chronon's place over a year;
  (f) the console: the grid is 240 = 8 x 30 (E8's Coxeter element's rings, each in its order), and every particle one
      can click is a multiplet of the dictionary (physics.math.kind), its roots exactly the dictionary's;
  (h) the three rings: for every root, the carriers 2, 3, 5 of its day's word (tick_sides.word_carrier) as rings of
      2, 3 and 5 places; each ring's values repeat with its period; f/30 + c2(t mod 2) + c3(t mod 3) + c5(t mod 5) = g_t
      exactly at every tick; the three pointers stand at their start together only at t = 0 mod 30;
  (g) today's words: the page passes check_forbidden's tokens and the retired names of test_layout_names, carries no
      old-map record id, and every claims/ link names a record of registry/results/;
  (e) the page: four layers in the order machine, modem, spacetime, stages; at most 4 buttons or inputs a layer;
      no external URL in a script or stylesheet (the site's own analytics snippet excepted, as everywhere);
  (m) the modem whole (the owner, 17 Dec: "The modem is complex ... the crown jewel"): five linked panels in the layer of
      the modem, modulation, projection, the stack, the screen and demodulation, each a canvas with its caption, joined
      by one chain set above them (a group, not a nav: the site bar is the one nav); every number they draw is the package's:
        modulation   each root's three carriers as waves that pass through the ring values at every whole tick, its
                     spectrum (lines only at the periods 1, 2, 3, 5; Parseval), its brightness on each part (adds to 2);
        projection   the classes' latitudes and heights, the reading point u = -1/4 with 1/alpha = 128;
        the stack    E9's marks (squares add to the year, 120; the null vector of E9's form), each root's level on
                     the stack over a year (stack.levels), its frame of four day sums (stack.frame), E8 drawn in the
                     plane of its Coxeter element (eight rings of thirty, turned by a thirtieth of a turn);
        the screen   the shown holons in the disc, their edges and the window with its 30 corners, all equal to
                     physics.modem.screen.quasicrystal, and each chronon's part on the screen and in the window;
        demodulation the counts read back: (E, Q) = 30 (alpha, omega), u = tanh phi;
  (s) the screen's figure lives on the modem page, not on the named laws (the owner, 17 Dec: "it should go on the modem page");
  (p) the pair (21 Dec): beside the one root's day, a root and its opposite shown together, each ticking its own day, and
      a third row for their sum: the second half's root is the first's negated (a root of E8 again), its bits are the
      package's readout.bits of that root and are the first half's negated at every tick, and the sum is zero at all
      thirty ticks; the three rows are drawn by the strip's own drawing, on the page's one clock, with no control;
  (i) with a browser: every canvas carries ink for a reader who asks for less motion (a still, full picture).

    python3 tools/test_modem_page.py            builds into a temporary site and checks it
"""
from __future__ import annotations

import json
import math
import os
import re
import sys
import tempfile
from collections import Counter
from fractions import Fraction

import numpy as np

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics.machine import tick  # noqa: E402
from physics.math.e8 import orbits
from physics.math import counts
from physics.modem import day_sums
from physics.modem import readout
from physics.math.e8 import ROOTS, lattice, orbits  # noqa: E402
from physics.modem import modulation as Mo, projection as P  # noqa: E402
from physics.modem.projection import reading_point as RP  # noqa: E402
from physics.modem.stack import links as L  # noqa: E402
from physics.modem.modulation import tick_sides as TS  # noqa: E402
from physics.modem import modem as MM  # noqa: E402
from physics.observer import spacetime  # noqa: E402
from site_common import ANALYTICS_HEAD  # noqa: E402

TOL = 1e-9


def _build(site_dir: str) -> tuple[str, dict]:
    from visuals.modem import build as mb
    mb.main(["--site", site_dir])
    page = open(os.path.join(site_dir, "visuals", "index.html"), encoding="utf-8").read()
    m = re.search(r"<script id='modem-data' type='application/json'>(.*?)</script>", page, re.S)
    assert m, "the page carries its data as <script id='modem-data' type='application/json'>"
    return page, json.loads(m.group(1))


def _frac(s: str) -> Fraction:
    return Fraction(s)


def check_machine(d: dict) -> None:
    mach = d["machine"]
    assert len(mach["roots"]) == len(ROOTS) == 240
    w = tick.tick_matrix()
    assert np.array_equal(np.linalg.matrix_power(w, 30), np.eye(8, dtype=np.int64)) and tick.tick_order() == 30
    assert mach["tick_order"] == 30 and mach["day"] == tick.DAY == 30
    assert sorted(len(r) for r in mach["rings"]) == sorted(len(r) for r in orbits(tick.tick_matrix()))
    assert sum(len(r) for r in mach["rings"]) == 240
    assert mach["coxeter_rings"] == sorted(len(o) for o in orbits(lattice.coxeter_element())) == [30] * 8
    for i, r in enumerate(mach["roots"]):
        rt = tuple(r["root"])
        assert rt == tuple(ROOTS[i])
        assert tuple(r["bits"]) == readout.bits(rt)
        assert (r["E"], r["Q"]) == readout.counts(rt)
        assert r["f"] == day_sums.day_sum(rt)
    # each ring is the tick's orbit, in the tick's order
    for ring in mach["rings"]:
        for a, b in zip(ring, ring[1:] + ring[:1]):
            nxt = tuple(int(x) for x in w @ np.array(ROOTS[a], dtype=np.int64))
            assert nxt == tuple(ROOTS[b])
    classes = Counter(readout.counts(r) for r in ROOTS)
    assert len(classes) == 7
    assert {(c["E"], c["Q"]): c["count"] for c in d["classes"]} == dict(classes)


def check_console(d: dict) -> None:
    from physics.math import kind as particles
    from physics.observer import dictionary
    grid = d["grid"]
    assert len(grid) == 8 and all(len(row) == 30 for row in grid)
    assert sorted(i for row in grid for i in row) == list(range(240))
    c = lattice.coxeter_element()
    for row in grid:
        for a, b in zip(row, row[1:] + row[:1]):
            assert tuple(int(x) for x in c @ np.array(ROOTS[a], dtype=np.int64)) == tuple(ROOTS[b])
    names = {mu["name"] for mu in d["multiplets"]}
    assert names == {dictionary.name(r) for r in ROOTS}
    for mu in d["multiplets"]:
        want = sorted(i for i, r in enumerate(ROOTS) if dictionary.name(r) == mu["name"])
        assert sorted(mu["roots"]) == want, mu["name"]
        assert {tuple(ROOTS[i]) for i in mu["roots"]} == {tuple(p.root) for p in dictionary.of(mu["name"])}, mu["name"]


def check_rings(d: dict, page: str) -> None:
    from math import lcm
    for i, rt in enumerate(ROOTS):
        r = d["machine"]["roots"][i]
        g = readout.bits(tuple(rt))
        rings = {q: [Fraction(v) for v in r["rings"][str(q)]] for q in (2, 3, 5)}
        for q in (2, 3, 5):
            full = TS.word_carrier(g, q)
            assert len(rings[q]) == q
            assert all(full[t] == rings[q][t % q] for t in range(30)), (i, q)      # the ring repeats with its period
        for q in (6, 10, 15, 30):
            assert not any(TS.word_carrier(g, q))
        assert Fraction(r["f"], 30) == TS.word_carrier(g, 1)[0]
        for t in range(30):
            assert Fraction(r["f"], 30) + rings[2][t % 2] + rings[3][t % 3] + rings[5][t % 5] == g[t], (i, t)
    together = [t for t in range(1, 121) if (t % 2, t % 3, t % 5) == (0, 0, 0)]
    assert together == [30, 60, 90, 120] and d["machine"]["rings_meet"] == lcm(2, 3, 5) == tick.tick_order()
    shapes = d["machine"]["shapes"]          # the rings drawn as a digon, a triangle and a pentagon: one corner a place
    assert [(sh["carrier"], sh["corners"]) for sh in shapes] == [(2, 2), (3, 3), (5, 5)]
    assert all(sh["corners"] == len(d["machine"]["roots"][0]["rings"][str(sh["carrier"])]) for sh in shapes)
    assert "D.machine.shapes" in page, "the drawing takes its corners from the data"
    for sh in shapes:                         # each shape turns by a full turn over its corners a tick
        q = sh["corners"]
        assert Fraction(sh["step_degrees"]) == Fraction(360, q)
        assert sh["meeting"] == [t % q for t in range(30)]     # the corner at the meeting point at tick t
    assert "step_degrees" in page and ".meeting[" in page, "the drawing turns by the data's step and reads its meeting corner"
    for i in range(240):                      # the meeting corners and the steady part add to the bit
        r = d["machine"]["roots"][i]
        for t in range(30):
            got = Fraction(r["f"], 30) + sum(Fraction(r["rings"][str(sh["carrier"])][sh["meeting"][t]]) for sh in shapes)
            assert got == r["bits"][t], (i, t)
    body = re.search(r"<section[^>]*id='layer-machine'.*?</section>", page, re.S).group(0)
    assert re.findall(r"<canvas id='([^']+)'", body)[0] == "mp-rings", "the three rings come first"


def check_beta(d: dict, page: str) -> None:
    """At tick t all 240 bits are the roots' products with one root beta_t = w^(-t) theta (w is orthogonal)."""
    from physics.math.e8 import THETA, inner
    m = d["machine"]
    w = tick.tick_matrix()
    winv = np.linalg.matrix_power(w, 29)
    assert np.array_equal(winv @ w, np.eye(8, dtype=np.int64))
    roots = [tuple(r) for r in ROOTS]
    b = np.array(THETA, dtype=np.int64)
    for t in range(30):
        beta = roots[m["beta"][t]]
        assert beta == tuple(int(x) for x in b), t                       # beta_t = w^(-t) theta, a root
        for i, a in enumerate(roots):
            assert inner(a, beta) == m["roots"][i]["bits"][t], (t, i)
        b = winv @ b
    ring = next(r for r in orbits(tick.tick_matrix()) if tuple(THETA) in {tuple(x) for x in r})
    assert m["beta_ring"] == len(ring) == len(set(m["beta"]))
    assert "m.beta[" in page.replace("D.machine.beta[", "m.beta["), "the console marks beta_t"


def check_first_bit(d: dict, page: str) -> None:
    """The strip's cell k shows g_k (the day starts at t = 0), and the picture does not open on the extreme root."""
    from physics.math.e8 import THETA
    m = d["machine"]
    assert m["strip_cell_tick"] == list(range(30))
    assert "r.bits[m.strip_cell_tick[tt]]" in page, "the strip reads its cells through the exported indexing"
    for mu in d["multiplets"]:
        r0 = tuple(ROOTS[mu["default_root"]])
        assert mu["default_root"] in mu["roots"]
        if any(abs(readout.bits(tuple(ROOTS[i]))[0]) < 2 for i in mu["roots"]):
            assert r0 not in (tuple(THETA), tuple(-x for x in THETA)) and abs(readout.bits(r0)[0]) < 2, mu["name"]
    assert "default_root" in page
    # the one root whose first bit is -2 is -theta: g_0 = <a, theta> = -2 only there
    assert [tuple(r) for r in ROOTS if readout.bits(tuple(r))[0] == -2] == [tuple(-x for x in THETA)]


def check_route(d: dict, page: str) -> None:
    """One route: one clock and one root that every layer reads; at tick t the strip cell, the coil's last segment and
    the spacetime step all carry g_t of that root."""
    js = page.split("<script id='modem-js'>", 1)[1]
    wrap = page.split("<div class='site-wrap mp-wrap'>", 1)[1].split("<script", 1)[0]
    # two buttons: the page's play/pause and the depth panel's toggle of its view (20 Dec)
    assert len(re.findall(r"<button\b", wrap)) == 2 and "id='mp-play'" in wrap and "id='mp-b-depth'" in wrap, "one play/pause for the page"
    assert len(re.findall(r"<input\b", wrap)) == 1 and len(re.findall(r"<select\b", wrap)) == 1
    assert "mp-stage" not in page and "st.yt" not in js and "st.pick" not in js and ".mp-play" not in js
    for fn in ("drawRings", "drawProjection", "drawSt"):
        body = js.split(f"function {fn}()", 1)[1].split("\n  function ", 1)[0]
        assert "st.root" in body or "rootView()" in body, fn
        assert "st.t" in body or "st.T" in body or "tickNow()" in body, fn
    assert js.count("requestAnimationFrame(frame)") == 2, "one clock loop"
    # the three readings of one tick
    pt = d["machine"]["per_tick"]
    for i, r in enumerate(d["machine"]["roots"]):
        for T in range(d["spacetime"]["ticks"]):
            t = T % 30
            g = r["bits"][d["machine"]["strip_cell_tick"][t]]
            assert abs(Fraction(r["f"], 30) + r["coil"]["re"][t * pt] - g) < 1e-5
            assert sum(b - a for a, b in zip(r["places"][T], r["places"][T + 1])) == g


PAIR_ROWS = ("a frame", "its opposite", "their sum")


def check_pair(d: dict, page: str) -> None:
    """The pair view: a root and its opposite, each ticking its own day, and their sum, thirty zeros.
    The second half's bits are the package's (readout.bits of the negated root), the first half's negated at every
    tick; the page draws the three rows with the strip's own drawing, on the one clock, and adds no control."""
    assert "pair" in d, "the page's data carries the pair"
    pr, roots = d["pair"], d["machine"]["roots"]
    idx = {tuple(r): i for i, r in enumerate(ROOTS)}
    assert len(pr["opposite"]) == len(pr["sum"]) == len(ROOTS) == 240
    for i, rt in enumerate(ROOTS):
        j = pr["opposite"][i]
        neg = tuple(-int(x) for x in rt)
        assert j == idx[neg] and j != i and pr["opposite"][j] == i, i          # the opposite is a root, and its opposite is the root
        a, b = readout.bits(tuple(rt)), readout.bits(neg)
        assert tuple(roots[i]["bits"]) == a and tuple(roots[j]["bits"]) == b, i  # each half's day is the package's
        assert len(a) == len(b) == tick.DAY == 30
        assert all(b[t] == -a[t] for t in range(30)), i                          # negated at every tick
        assert pr["sum"][i] == [a[t] + b[t] for t in range(30)] == [0] * 30, i   # thirty zeros
        assert roots[i]["f"] + roots[j]["f"] == 0 and (roots[j]["E"], roots[j]["Q"]) == (roots[i]["E"], roots[i]["Q"]), i   # day sums opposite, the same ticks empty
    assert any(any(roots[i]["bits"]) for i in range(240)), "the halves turn while the sum stands at zero"
    assert pr["rows"] == list(PAIR_ROWS)
    # the page: one canvas for the pair, right under the one root's strip, labelled, with no control of its own
    body = re.search(r"<section[^>]*id='layer-machine'.*?</section>", page, re.S).group(0)
    canvases = re.findall(r"<canvas id='([^']+)'", body)
    assert "mp-pair" in canvases, "the page offers a pair view"
    assert canvases[canvases.index("mp-strip") + 1] == "mp-pair", canvases
    cv = re.search(r"<canvas id='mp-pair'([^>]*)>", body).group(1)
    assert "role='img'" in cv and all(w in cv for w in PAIR_ROWS), "the pair's canvas is labelled with its three rows"
    # the script: the three rows by the strip's own drawing, from the data, inside the rings' drawing (the one clock)
    js = page.split("<script id='modem-js'>", 1)[1]
    assert "function drawDay(" in js, "one drawing for one day"
    rings = js.split("function drawRings()", 1)[1].split("\n  function ", 1)[0]
    assert rings.count("drawDay(") == 2 and "days.forEach(" in rings, "the strip and the pair's rows are drawn by the same code"
    assert js.count("function drawDay(") == 1 and js.count(".strip_cell_tick[") == 1, "one drawing of a day, not a copy"
    assert '"mp-pair"' in rings and "D.pair.opposite[st.root]" in rings and "D.pair.sum[st.root]" in rings
    assert "D.pair.rows" in rings, "the rows' names come with the data"
    assert not re.search(r"\.map\(\s*\(?\w+\)?\s*=>\s*-", rings), "the script negates nothing: the opposite's bits come in"
    # the one root's view is as it was: the strip reads its cells through the exported indexing, one clock loop
    assert "r.bits[m.strip_cell_tick[tt]]" in js and js.count("requestAnimationFrame(frame)") == 2
    css = open(os.path.join(ROOT, "visuals", "modem", "modem.css"), encoding="utf-8").read()
    assert re.search(r"\.mp-pair\{[^}]*height:", css), "the pair's canvas has its height"


def check_marks(page: str) -> None:
    """Claim ids only inside their mark [L ...] or [C ...], the kind from the record's status."""
    recs = {}
    for line in open(os.path.join(ROOT, "registry", "results", "crystal.jsonl"), encoding="utf-8"):
        if line.strip():
            r = json.loads(line)
            recs[r["id"]] = r["status"]
    kind = {"proven": "L", "computed": "C"}
    body = page.split("<script id='modem-data'", 1)[0]
    marks = re.findall(r"<span class='wbmk wbmk-([A-Z])'>\[([A-Z]) (.*?)\]</span>", body)
    assert marks
    for k1, k2, inner in marks:
        assert k1 == k2
        for cid in re.findall(r">(CRY-\d+)<", inner):
            assert kind[recs[cid]] == k1, cid
    loose = re.sub(r"<span class='wbmk[^']*'>.*?</span>", "", body)
    loose = re.sub(r"<[^>]+>", " ", loose)
    assert "CRY-" not in loose, "a claim id outside its mark"


def check_two(d: dict) -> None:
    """|g_t(a)| = 2 exactly when w^t a = +-theta; each particle opens on a root off theta's and -theta's rings."""
    from physics.math.e8 import THETA
    w = tick.tick_matrix()
    th, mth = tuple(THETA), tuple(-x for x in THETA)
    on_ring = set()
    for i, rt in enumerate(ROOTS):
        cur = np.array(rt, dtype=np.int64)
        for t in range(30):
            c = tuple(int(x) for x in cur)
            g = readout.bits(tuple(rt))[t]
            assert (abs(g) == 2) == (c in (th, mth)), (i, t)
            if c in (th, mth):
                on_ring.add(i)
            cur = w @ cur
    assert len(on_ring) == 2 * tick.tick_order() == 60
    for mu in d["multiplets"]:
        if any(i not in on_ring for i in mu["roots"]):
            assert mu["default_root"] not in on_ring, mu["name"]


def check_words(page: str) -> None:
    import check_forbidden as CF
    sys.path.insert(0, os.path.join(ROOT, "src", "python", "physics", "tests"))
    import test_layout_names as LN
    text = CF.ALLOW_PHRASES_RE.sub(" ", page)
    assert not CF.FORB_CI_RE.search(text) and not CF.FORB_CS_RE.search(text), \
        (CF.FORB_CI_RE.search(text) or CF.FORB_CS_RE.search(text)).group(0)
    assert LN._retired_hits(page) == 0
    for w in (r"\btower\b", r"\bslabs?\b", r"\brope\b", r"\bspine\b", r"\bgates?\b", r"\bhinge\b", r"\bmembrane\b",
              r"\bwall\b", r"\brender", r"one link a tick"):
        assert not re.search(w, page, re.I), w
    assert not re.search(r"\b(?:BOD|WAL|QUA|BOT|STA|COS|MAT|SPI|REB|NUC|ATM|GRV)-\d+", page)
    ids = set()
    for line in open(os.path.join(ROOT, "registry", "results", "crystal.jsonl"), encoding="utf-8"):
        m = re.search(r'"id"\s*:\s*"(CRY-\d+)"', line)
        if m:
            ids.add(m.group(1))
    linked = re.findall(r"href='\.\./claims/(CRY-\d+)\.html'", page)
    assert linked and all(c in ids for c in linked), [c for c in linked if c not in ids]


def check_modem(d: dict) -> None:
    mod = d["modem"]
    words = [readout.bits(r) for r in ROOTS]
    lit = [q for q in Mo.DIVISORS_30 if any(any(TS.word_carrier(g, q)) for g in words)]
    dark = [q for q in Mo.DIVISORS_30 if q not in lit]
    assert mod["lit"] == lit == [1, 2, 3, 5]
    assert mod["dark"] == dark == [6, 10, 15, 30]
    assert _frac(mod["reading_omega"]) == RP.reading_shares()[1] == Fraction(3, 8)
    assert _frac(mod["reading_u"]) == RP.reading_point() == Fraction(-1, 4)
    assert abs(mod["inverse_alpha_reading"] - float(1 / P.fine_structure(RP.reading_point()))) < TOL
    pt = d["machine"]["per_tick"]
    for i, r in enumerate(d["machine"]["roots"]):
        g = r["bits"]
        # the coil: steady + the three carriers at whole ticks give back the bits (the coil grows by g_t)
        for t in range(30):
            assert abs(Fraction(r["f"], 30) + r["coil"]["re"][t * pt] - g[t]) < 1e-5, (i, t)


def check_projection(d: dict) -> None:
    for c in d["classes"]:
        h = P.from_counts(c["E"], c["Q"])
        assert _frac(c["u"]) == h.u == Fraction(c["Q"] - c["E"], 30)
        assert abs(c["theta"] - h.theta) < TOL
        assert (c["phi"] is None) == (abs(h.u) == 1)
        if abs(h.u) < 1:
            assert abs(c["phi"] - h.phi) < TOL
            assert abs(math.sin(c["theta"]) - float(h.u)) < TOL and abs(math.tanh(c["phi"]) - float(h.u)) < TOL
    pts = d["modem"]["identity_points"]
    assert len(pts) == 3
    for p in pts:
        u = float(_frac(p["u"]))
        assert abs(p["theta"] - P.theta_of_u(u)) < TOL and abs(p["phi"] - P.phi_of_u(u)) < TOL
        assert abs(math.sin(p["theta"]) - u) < TOL and abs(math.tanh(p["phi"]) - u) < TOL
        assert abs(math.cos(p["theta"]) * math.cosh(p["phi"]) - 1) < TOL


def check_spacetime(d: dict) -> None:
    st = d["spacetime"]
    assert st["gram"] == [[int(x) for x in row] for row in spacetime.link_gram(12)]
    assert st["signature"] == list(spacetime.signature(12))
    assert np.allclose(np.array(st["links"]).T, MM.SCREEN_LINKS)
    assert st["ticks"] == counts.YEAR == 120
    for i, r in enumerate(d["machine"]["roots"]):
        g = readout.bits(tuple(ROOTS[i]))
        assert len(r["places"]) == st["ticks"] + 1 and r["places"][0] == [0, 0, 0, 0]
        for t in range(st["ticks"]):      # each tick the place moves by g_t along link L(t), E12's tick
            step = [b - a for a, b in zip(r["places"][t], r["places"][t + 1])]
            want = [0, 0, 0, 0]
            want[L.link(t)] = g[t % 30]
            assert step == want, (i, t)


def check_page(page: str) -> None:
    ids = [m.group(1) for m in re.finditer(r"<section[^>]*id='(layer-[a-z]+)'", page)]
    assert ids == ["layer-machine", "layer-modem", "layer-spacetime", "layer-stages"], ids
    for lid in ids:
        body = re.search(rf"<section[^>]*id='{lid}'.*?</section>", page, re.S).group(0)
        n = len(re.findall(r"<(?:button|input|select)\b", body))
        assert n <= 4, (lid, n)
    stripped = page.replace(ANALYTICS_HEAD, "")
    assert not re.search(r"<script[^>]*\bsrc=['\"]?(?:https?:)?//", stripped), "external script"
    assert not re.search(r"<link[^>]*\bhref=['\"]?(?:https?:)?//", stripped), "external stylesheet"
    assert not re.search(r"@import\s+url\(['\"]?(?:https?:)?//", stripped), "external CSS import"
    assert "https://" not in re.sub(r"<a\b[^>]*>", "", stripped.split("<script id='modem-js'>", 1)[-1]), \
        "no external URL in the page's script"


def check_bar(page: str) -> None:
    """The owner, 16 Dec: the control bar stays on screen while scrolling ("it helps to slow down and pause and analyze"),
    and the speed has only a few steps, the slow ones ("only the first 3, 4 make sense"). Sticky needs every ancestor
    of the bar free of a scroll box: overflow hidden/auto/scroll on one of them pins the bar inside it, clip does not."""
    m = re.search(r"<input type='range' id='mp-speed'([^>]*)>", page)
    assert m, "the speed dial"
    a = dict(re.findall(r"(\w+)='([^']*)'", m.group(1)))
    steps = round((float(a["max"]) - float(a["min"])) / float(a["step"])) + 1
    assert 3 <= steps <= 4 and float(a["min"]) <= 1 <= float(a["max"]), f"speed: {steps} steps from {a['min']} to {a['max']}"
    css = open(os.path.join(ROOT, "visuals", "modem", "modem.css"), encoding="utf-8").read()
    assert re.search(r"\.mp-bar\{[^}]*position:sticky", css), "the bar is sticky"
    for rule in re.findall(r"\.mp-wrap\{([^}]*)\}", css):
        assert not re.search(r"overflow(-[xy])?:(hidden|auto|scroll)", rule), f".mp-wrap makes a scroll box, the bar cannot stick: {rule}"


PANELS = ("modulation", "projection", "stack", "screen", "demodulation")


def check_panels(page: str) -> None:
    """Five panels, in order, in the layer of the modem, each a canvas with a label and a caption; one chain above."""
    body = re.search(r"<section[^>]*id='layer-modem'.*?</section>", page, re.S).group(0)
    ids = re.findall(r"<figure[^>]*id='mp-p-([a-z]+)'", body)
    assert tuple(i for i in ids if i != "depth") == PANELS, ids      # the screen's depth, a panel under the screen's
    assert ids[ids.index("screen") + 1] == "depth", ids              # (18 Dec), is tested in tools/test_visuals.py
    for name in PANELS:
        fig = re.search(rf"<figure[^>]*id='mp-p-{name}'.*?</figure>", body, re.S).group(0)
        cv = re.search(rf"<canvas id='mp-c-{name}'([^>]*)>", fig)
        assert cv, f"panel {name} has no canvas mp-c-{name}"
        assert "role='img'" in cv.group(1) and "aria-label='" in cv.group(1), f"panel {name}: canvas unlabelled"
        assert "<figcaption" in fig, name
    chain = re.search(r"<div[^>]*id='mp-chain'.*?</div><!-- mp-chain -->", body, re.S)
    assert chain, "the chain that joins the panels"
    for name in PANELS:
        assert f"href='#mp-p-{name}'" in chain.group(0), f"the chain links {name}"
    js = page.split("<script id='modem-js'>", 1)[1]
    for name in PANELS:
        assert f"mp-c-{name}" in js, f"the script draws {name}"


def _cos_wave(params, t: float) -> float:
    return sum(A * math.cos(2 * math.pi * k * t / q + ph) for q, k, A, ph in params)


def check_modulation_panel(d: dict) -> None:
    lit = {1, 2, 3, 5}
    for i, rt in enumerate(ROOTS):
        r = d["machine"]["roots"][i]
        g = readout.bits(tuple(rt))
        for q in (2, 3, 5):
            params = [(q, k, A, ph) for k, A, ph in r["waves"][str(q)]]
            for t in range(30):
                assert abs(_cos_wave(params, t) - float(TS.word_carrier(g, q)[t])) < 1e-9, (i, q, t)
        sp = r["spectrum"]
        assert len(sp) == 16
        G = np.fft.fft(np.array(g, dtype=float)) / 30
        for k in range(16):
            period = 30 // math.gcd(k, 30)
            want = abs(G[k]) ** 2 * (1 if k in (0, 15) else 2)
            assert abs(sp[k] - want) < 1e-9, (i, k)
            if period not in lit:
                assert sp[k] < 1e-12, (i, k, period)
        assert abs(sum(sp) - sum(x * x for x in g) / 30) < 1e-9
        assert abs(sp[0] - (r["f"] / 30) ** 2) < 1e-12
        br = {int(k): Fraction(v) for k, v in r["brightness"].items()}
        assert br == {q: Mo.brightness_of(tuple(rt), q) for q in (1, 2, 3, 5)}, i
        assert sum(br.values()) == 2


def check_projection_panel(d: dict, page: str) -> None:
    mo = d["modem"]
    assert Fraction(mo["reading_u"]) == Fraction(-1, 4) and round(mo["inverse_alpha_reading"]) == 128
    fig = re.search(r"<figure[^>]*id='mp-p-projection'.*?</figure>", page, re.S).group(0)
    assert "−1/4" in fig or "-1/4" in fig, "the reading point is named in the projection's caption"
    assert ">128<" in fig or " 128" in fig, "one over alpha at the reading point, 128"
    for c in d["classes"]:
        h = P.from_counts(c["E"], c["Q"])
        assert abs(c["theta"] - h.theta) < TOL


def check_stack_panel(d: dict, page: str) -> None:
    from physics.math.e8 import en
    from physics.modem.stack import levels as LV, frame as F
    S = d["stack"]
    marks = S["marks"]
    assert sum(m * m for m in marks) == S["year"] == counts.YEAR == 120 == 4 * tick.DAY
    assert sorted(marks) == sorted(counts.MARKS)
    C9 = np.array(en.cartan(9), dtype=np.int64)
    assert not np.any(C9 @ np.array(marks, dtype=np.int64)), "the marks are the null vector of E9's form"
    edges = {tuple(sorted(e)) for e in S["edges"]}
    assert edges == {(i, j) for i in range(9) for j in range(i + 1, 9) if C9[i, j] != 0}
    cox = np.array(S["cox"], dtype=float)
    assert cox.shape == (240, 2)
    radii = sorted({round(float(np.hypot(*p)), 6) for p in cox})
    assert len(radii) == 8, radii                               # eight rings of thirty (signed cox_turn rotation is checked in test_visuals.py::test_the_coxeter_plane_is_honest)
    for i, rt in enumerate(ROOTS):
        r = d["machine"]["roots"][i]
        assert r["levels"] == [LV.level_after(tuple(rt), T) for T in range(counts.YEAR + 1)], i
        fr = F.frame(tuple(rt))
        assert r["frame"] == list(fr) and r["own_time"] == F.own_time(fr) and r["interval"] == F.interval(fr)
        assert r["kind"] == F.kind_of_vector(F.on_links(fr))
    fig = re.search(r"<figure[^>]*id='mp-p-stack'.*?</figure>", page, re.S).group(0)
    assert "120" in fig


def _inside(p, poly) -> bool:
    n = len(poly)
    cr = [(poly[(i + 1) % n][0] - poly[i][0]) * (p[1] - poly[i][1]) - (poly[(i + 1) % n][1] - poly[i][1]) * (p[0] - poly[i][0])
          for i in range(n)]
    return all(x >= -1e-12 for x in cr) or all(x <= 1e-12 for x in cr)


def check_screen_panel(d: dict, page: str) -> None:
    import itertools
    from physics.modem import screen as SC
    from physics.modem.screen import quasicrystal as QC
    sys.path.insert(0, os.path.join(ROOT, "src", "python", "physics", "tests"))
    import test_screen_figure as TSF
    S = d["screen"]
    win = QC.window()
    assert len(S["window"]) == len(win) == 10
    assert np.allclose(np.array(S["window"]), np.array(win), atol=1e-9)
    five = SC.five_chi()
    want = sorted(tuple(round(v, 9) for v in QC.hidden([sum(c) for c in zip(*comb)]))
                  for k in range(1, 5) for comb in itertools.combinations(five, k))
    got = sorted(tuple(round(v, 9) for v in p) for p in S["corners"])
    assert len(S["corners"]) == len(want) == 30 and np.allclose(np.array(got), np.array(want), atol=1e-8)
    exp = TSF._expected_shown_in_disc(S["radius"])
    pts = np.array(S["points"], dtype=float)
    assert pts.shape == exp.shape and S["count"] == len(exp)
    a = np.array(sorted((round(float(x), 8), round(float(y), 8)) for x, y in pts))
    b = np.array(sorted((round(float(x), 8), round(float(y), 8)) for x, y in exp))
    assert np.allclose(a, b, atol=1e-7)
    lens = S["edge_lengths"]
    assert abs(lens[1] / lens[0] - SC.PHI) < 1e-9 and abs(lens[2] / lens[1] - SC.PHI) < 1e-9
    for i, j, kind in S["edges"]:
        assert abs(math.dist(pts[i], pts[j]) - lens[kind]) < 1e-6
    assert [tuple(ROOTS[i]) for i in S["five"]] == [tuple(c) for c in five]
    w = tick.tick_matrix()
    idx = {tuple(r): i for i, r in enumerate(ROOTS)}
    for i, rt in enumerate(ROOTS):
        r = d["machine"]["roots"][i]
        assert np.allclose(r["screen"], SC.project_screen(rt), atol=1e-9)
        assert np.allclose(r["hidden"], QC.hidden(rt), atol=1e-9)
        assert r["shown"] == _inside(QC.hidden(rt), win), i
        assert d["machine"]["next"][i] == idx[tuple(int(x) for x in w @ np.array(rt, dtype=np.int64))]
    fig = re.search(r"<figure[^>]*id='mp-p-screen'.*?</figure>", page, re.S).group(0)
    txt = re.sub(r"<[^>]+>", " ", fig)
    assert re.search(r"\b30\b", txt) and re.search(rf"\b{S['count']}\b", txt), "the caption names the corners and the count"


def check_demodulation_panel(d: dict) -> None:
    for c in d["classes"]:
        a, o = Fraction(c["alpha"]), Fraction(c["omega"])
        assert (c["E"], c["Q"]) == (30 * a, 30 * o) and a + o == 1 and o - a == Fraction(c["u"])
        if c["phi"] is not None:
            assert abs(math.tanh(c["phi"]) - float(Fraction(c["u"]))) < TOL


def check_screen_moved() -> None:
    """The screen's figure left the named laws for the modem page."""
    src = open(os.path.join(ROOT, "tools", "build_status.py"), encoding="utf-8").read()
    assert "screen.svg" not in src and "screen-figure" not in src, "the named laws still carry the screen"
    shots = open(os.path.join(ROOT, "tools", "site_shots.py"), encoding="utf-8").read()
    assert "laws-screen" not in shots and "visuals/index.html#mp-p-screen" in shots


def check_ink(tmp: str) -> str:
    """Every named canvas of visuals/index.html carries ink at 1280 and 390 under prefers-reduced-motion (complements
    tools/test_site_meta.py::test_every_canvas_shows_its_drawing_for_a_reader_who_asks_for_less_motion, which checks all
    CANVAS_PAGES on built site/ at 1280)."""
    import time
    from check_site_nav import CHROME_BIN, _cdp_session, _eval, _wait_ready
    if not os.path.isfile(CHROME_BIN) or os.environ.get("MODEM_BROWSER") == "0":
        return "expected failure: no browser (Chrome missing or MODEM_BROWSER=0)"
    ink_js = ("(function(){return Array.from(document.querySelectorAll('canvas')).map(function(c){"
              "var d;try{d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;}catch(e){return [c.id,-1];}"
              "var n=0,k=0;for(var i=3;i<d.length;i+=4*13){k++;if(d[i]>0)n++;}return [c.id,n/Math.max(k,1),c.width,c.height];});})()")
    out = []
    with _cdp_session(tmp) as (cdp, base):
        assert cdp is not None, base
        cdp.call("Emulation.setEmulatedMedia", {"features": [{"name": "prefers-reduced-motion", "value": "reduce"}]})
        for w, h, mob in ((1280, 900, False), (390, 844, True)):
            cdp.call("Emulation.setDeviceMetricsOverride", {"width": w, "height": h, "deviceScaleFactor": 1, "mobile": mob})
            cdp.call("Page.navigate", {"url": f"{base}/visuals/index.html"})
            _wait_ready(cdp, settle=0.3)
            time.sleep(1.0)
            got = {c[0]: c for c in (_eval(cdp, ink_js) or [])}
            for name in PANELS + ("coxeter", "coil", "counted", "wheel", "threes", "walk", "stages"):
                assert f"mp-c-{name}" in got, (w, name, sorted(got))
            for cid, ink, cw, ch in got.values():
                assert cw > 0 and ch > 0 and ink >= 0.005, f"{w}px: canvas {cid} blank under reduced motion ({ink:.4f})"
            out.append(f"{w}px: {len(got)} canvases inked")
    return "; ".join(out)


def main() -> int:
    tmp = tempfile.mkdtemp(prefix="modem_page_")
    page, d = _build(tmp)
    fails = 0
    skipped = 0
    for name, fn in (("machine", lambda: check_machine(d)), ("modem", lambda: check_modem(d)),
                     ("projection", lambda: check_projection(d)), ("spacetime", lambda: check_spacetime(d)),
                     ("page", lambda: check_page(page)),
                     ("console", lambda: check_console(d)), ("words", lambda: check_words(page)),
                     ("rings", lambda: check_rings(d, page)),
                     ("beta", lambda: check_beta(d, page)),
                     ("first bit", lambda: check_first_bit(d, page)),
                     ("route", lambda: check_route(d, page)), ("pair", lambda: check_pair(d, page)),
                     ("marks", lambda: check_marks(page)),
                     ("two", lambda: check_two(d)), ("bar", lambda: check_bar(page)),
                     ("panels", lambda: check_panels(page)),
                     ("modulation panel", lambda: check_modulation_panel(d)),
                     ("projection panel", lambda: check_projection_panel(d, page)),
                     ("stack panel", lambda: check_stack_panel(d, page)),
                     ("screen panel", lambda: check_screen_panel(d, page)),
                     ("demodulation panel", lambda: check_demodulation_panel(d)),
                     ("screen moved", check_screen_moved),
                     ("ink", lambda: check_ink(tmp))):
        try:
            res = fn()
            if isinstance(res, str) and res.startswith(("expected failure:", "skip:")):
                skipped += 1
                print(f"XFAIL {name}: {res}")
            else:
                if isinstance(res, str) and res:
                    print("  ", res)
                print(f"PASS {name}")
        except Exception as e:  # noqa: BLE001
            fails += 1
            print(f"FAIL {name}: {type(e).__name__}: {e}")
    if skipped:
        print(f"test_modem_page: {skipped} browser checks xfail/skipped.")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
