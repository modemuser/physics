#!/usr/bin/env python3
"""Tests for the modem page (site/visuals/modem.html, built by visuals/modem/build.py). Tests first: run red first.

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
  (e) the page: three layers in the order machine, modem, spacetime; at most 4 buttons or inputs a layer;
      no external URL in a script or stylesheet (the site's own analytics snippet excepted, as everywhere).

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
    page = open(os.path.join(site_dir, "visuals", "modem.html"), encoding="utf-8").read()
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
    assert sorted(len(r) for r in mach["rings"]) == sorted(len(r) for r in tick.rings())
    assert sum(len(r) for r in mach["rings"]) == 240
    assert mach["coxeter_rings"] == sorted(len(o) for o in orbits(lattice.coxeter_element())) == [30] * 8
    for i, r in enumerate(mach["roots"]):
        rt = tuple(r["root"])
        assert rt == tuple(ROOTS[i])
        assert tuple(r["bits"]) == tick.bits(rt)
        assert (r["E"], r["Q"]) == tick.counts(rt)
        assert r["f"] == tick.day_sum(rt)
    # each ring is the tick's orbit, in the tick's order
    for ring in mach["rings"]:
        for a, b in zip(ring, ring[1:] + ring[:1]):
            nxt = tuple(int(x) for x in w @ np.array(ROOTS[a], dtype=np.int64))
            assert nxt == tuple(ROOTS[b])
    classes = Counter(tick.counts(r) for r in ROOTS)
    assert len(classes) == 7
    assert {(c["E"], c["Q"]): c["count"] for c in d["classes"]} == dict(classes)


def check_console(d: dict) -> None:
    from physics.math import kind as particles
    grid = d["grid"]
    assert len(grid) == 8 and all(len(row) == 30 for row in grid)
    assert sorted(i for row in grid for i in row) == list(range(240))
    c = lattice.coxeter_element()
    for row in grid:
        for a, b in zip(row, row[1:] + row[:1]):
            assert tuple(int(x) for x in c @ np.array(ROOTS[a], dtype=np.int64)) == tuple(ROOTS[b])
    names = {mu["name"] for mu in d["multiplets"]}
    assert names == {particles.particle(r).name for r in ROOTS}
    for mu in d["multiplets"]:
        want = sorted(i for i, r in enumerate(ROOTS) if particles.particle(r).name == mu["name"])
        assert sorted(mu["roots"]) == want, mu["name"]
        assert {tuple(ROOTS[i]) for i in mu["roots"]} == {tuple(p.root) for p in particles.of(mu["name"])}, mu["name"]


def check_rings(d: dict, page: str) -> None:
    from math import lcm
    for i, rt in enumerate(ROOTS):
        r = d["machine"]["roots"][i]
        g = tick.bits(tuple(rt))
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
    ring = next(r for r in tick.rings() if tuple(THETA) in {tuple(x) for x in r})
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
        if any(abs(tick.bits(tuple(ROOTS[i]))[0]) < 2 for i in mu["roots"]):
            assert r0 not in (tuple(THETA), tuple(-x for x in THETA)) and abs(tick.bits(r0)[0]) < 2, mu["name"]
    assert "default_root" in page
    # the one root whose first bit is -2 is -theta: g_0 = <a, theta> = -2 only there
    assert [tuple(r) for r in ROOTS if tick.bits(tuple(r))[0] == -2] == [tuple(-x for x in THETA)]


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
    words = [tick.bits(r) for r in ROOTS]
    lit = [q for q in Mo.DIVISORS_30 if any(any(TS.word_carrier(g, q)) for g in words)]
    dark = [q for q in Mo.DIVISORS_30 if q not in lit]
    assert mod["lit"] == lit == [1, 2, 3, 5]
    assert mod["dark"] == dark == [6, 10, 15, 30]
    assert _frac(mod["reading_omega"]) == RP.reading_shares()[1] == Fraction(3, 8)
    assert _frac(mod["reading_u"]) == RP.reading_point() == Fraction(-1, 4)
    assert abs(mod["inverse_alpha_reading"] - float(1 / P.fine_structure(RP.reading_point()))) < TOL
    for f in d["featured"]:
        rt = tuple(f["root"])
        assert _frac(f["steady"]) == Fraction(tick.day_sum(rt), 30)
        g = tick.bits(rt)
        # steady + the three carriers at whole ticks give back the bits
        for t in range(30):
            s = float(_frac(f["steady"])) + sum(f["carriers"][str(q)]["re"][t * f["per_tick"]] for q in (2, 3, 5))
            assert abs(s - g[t]) < 1e-9, (f["name"], t, s, g[t])
        br = Mo.brightness(rt)
        for q in (2, 3, 5):
            assert _frac(f["carriers"][str(q)]["brightness"]) == br[q]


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
    assert st["ticks"] == tick.YEAR == 120
    for f in d["featured"]:
        rt = tuple(f["root"])
        g = tick.bits(rt)
        c = np.zeros(4)
        for t in range(st["ticks"]):
            c[L.link(t)] += g[t % 30]
        assert np.allclose(f["path"][-1], MM.SCREEN_LINKS @ c), f["name"]
        assert len(f["path"]) == st["ticks"] + 1


def check_page(page: str) -> None:
    ids = [m.group(1) for m in re.finditer(r"<section[^>]*id='(layer-[a-z]+)'", page)]
    assert ids == ["layer-machine", "layer-modem", "layer-spacetime"], ids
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


def main() -> int:
    tmp = tempfile.mkdtemp(prefix="modem_page_")
    page, d = _build(tmp)
    fails = 0
    for name, fn in (("machine", lambda: check_machine(d)), ("modem", lambda: check_modem(d)),
                     ("projection", lambda: check_projection(d)), ("spacetime", lambda: check_spacetime(d)),
                     ("page", lambda: check_page(page)),
                     ("console", lambda: check_console(d)), ("words", lambda: check_words(page)),
                     ("rings", lambda: check_rings(d, page)),
                     ("beta", lambda: check_beta(d, page)),
                     ("first bit", lambda: check_first_bit(d, page))):
        try:
            fn()
            print(f"PASS {name}")
        except Exception as e:  # noqa: BLE001
            fails += 1
            print(f"FAIL {name}: {type(e).__name__}: {e}")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
