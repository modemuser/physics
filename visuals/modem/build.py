#!/usr/bin/env python3
"""Build site/visuals/modem.html: the modem page, the first piece of Visuals, three layers stacked (machine, modem, spacetime).

Every number comes from the package (physics.machine, physics.modem, physics.observer); the page's script only draws.
The data is written into the page as JSON (<script id='modem-data'>); tools/test_modem_page.py recomputes it.
Words come from paper/site-words.tex (keys mp.*). Nothing is imported from outside this repository.
"""
from __future__ import annotations

import argparse
import html
import json
import math
import os
import sys
from fractions import Fraction

import numpy as np

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics.machine import tick  # noqa: E402
from physics.math.e8 import orbits
from physics.math import counts
from physics.modem import day_sums
from physics.modem import readout
from physics.math import kind as particles  # noqa: E402
from physics.math.e8 import CARTAN, ROOTS, THETA, lattice, orbits  # noqa: E402
from physics.modem import modem as MM, modulation as Mo, projection as P  # noqa: E402
from physics.modem.projection import reading_point as RP  # noqa: E402
from physics.modem.stack import links as L  # noqa: E402
from physics.modem.modulation import tick_sides as TS  # noqa: E402
from physics.observer import spacetime  # noqa: E402
from site_common import (  # noqa: E402
    SITE_TITLE, breadcrumb, nav_section_for, section_by_key, site_head_scripts, site_nav, theme_toggle_script,
)
from site_words import sw, sw_html  # noqa: E402

PER_TICK = 4                      # samples a tick for drawing the carriers' waves between whole ticks
NAME_PREFERENCE = ("e^c", "L", "Q", "u^c", "d^c", "W", "gluon", "ring")
CLAIMS = {"bits": "CRY-1508", "parts": "CRY-1893", "classes": "CRY-1588", "projection": "CRY-1583",
          "links": "CRY-1620", "e12": "CRY-1656", "tick12": "CRY-1057"}


def _r(x: float) -> float:
    return float(round(float(x), 12))


def _tick_rings() -> list[list[int]]:
    """The tick's orbits on the 240 roots, each in the tick's order, longest first."""
    w = tick.tick_matrix()
    idx = {tuple(r): i for i, r in enumerate(ROOTS)}
    seen: set[int] = set()
    out = []
    for i, r in enumerate(ROOTS):
        if i in seen:
            continue
        ring, cur = [], tuple(r)
        while idx[cur] not in seen:
            seen.add(idx[cur])
            ring.append(idx[cur])
            cur = tuple(int(x) for x in w @ np.array(cur, dtype=np.int64))
        out.append(ring)
    out.sort(key=lambda rg: (-len(rg), rg[0]))
    return out


def _carrier_wave(root, q: int) -> dict:
    """Carrier q's part of the bits over a day, with its quarter-shifted partner, sampled PER_TICK times a tick."""
    w = tick.tick_matrix().astype(float)
    row = np.array(THETA, dtype=float) @ CARTAN.astype(float)
    cur = np.array([float(x) for x in Mo.piece(root, q)])
    x = []
    for _ in range(tick.DAY):
        x.append(float(row @ cur))
        cur = w @ cur
    n = tick.DAY
    c = np.fft.fft(np.array(x)) / n
    s = np.arange(n * PER_TICK + 1) / PER_TICK
    z = np.full(s.shape, c[0], dtype=complex)
    for k in range(1, n // 2):
        z += 2 * c[k] * np.exp(2j * math.pi * k * s / n)
    z += c[n // 2] * np.exp(1j * math.pi * s)
    return {"re": [_r(v) for v in z.real], "im": [_r(v) for v in z.imag],
            "brightness": str(Mo.brightness_of(root, q))}


def _hinge(E: int, Q: int) -> dict:
    h = P.from_counts(E, Q)
    finite = abs(h.u) < 1
    return {"u": str(h.u), "theta": _r(h.theta), "phi": _r(h.phi) if finite else None,
            "alpha": str(h.alpha), "omega": str(h.omega)}


def _default_root(members: list[int], mach_roots: list[dict]) -> int:
    """The root a particle opens on: the first that never reaches +-2 in a day (|g_t| = 2 only when w^t a = +-theta, so
    the 60 roots of theta's and -theta's rings reach it once a day; the other 180 never), else the first whose first bit
    is not +-2."""
    calm = [i for i in members if all(abs(x) < 2 for x in mach_roots[i]["bits"])]
    return calm[0] if calm else next((i for i in members if abs(mach_roots[i]["bits"][0]) < 2), members[0])


def compute() -> dict:
    roots = [tuple(r) for r in ROOTS]
    rings = _tick_rings()
    mach_roots = []
    for rt in roots:
        E, Q = readout.counts(rt)
        g = readout.bits(rt)
        rings_of = {str(q): [str(v) for v in TS.word_carrier(g, q)[:q]] for q in (2, 3, 5)}
        mach_roots.append({"root": list(rt), "bits": list(g), "E": E, "Q": Q, "f": day_sums.day_sum(rt),
                           "rings": rings_of})

    by_class: dict[tuple[int, int], list[int]] = {}
    for i, r in enumerate(mach_roots):
        by_class.setdefault((r["E"], r["Q"]), []).append(i)
    classes = []
    for (E, Q), members in sorted(by_class.items(), key=lambda kv: kv[0][1] - kv[0][0]):
        classes.append({"E": E, "Q": Q, "count": len(members), **_hinge(E, Q)})

    for i, rt in enumerate(roots):
        g = mach_roots[i]["bits"]
        waves = [_carrier_wave(rt, q) for q in (2, 3, 5)]
        mach_roots[i]["coil"] = {"re": [round(sum(wv["re"][k] for wv in waves), 6) for k in range(tick.DAY * PER_TICK + 1)],
                                 "im": [round(sum(wv["im"][k] for wv in waves), 6) for k in range(tick.DAY * PER_TICK + 1)]}
        place, places = [0, 0, 0, 0], [[0, 0, 0, 0]]
        for t in range(counts.YEAR):        # E12's tick: the bit g_t is laid on link L(t)
            place = list(place)
            place[L.link(t)] += g[t % tick.DAY]
            places.append(place)
        mach_roots[i]["places"] = places

    words = [readout.bits(r) for r in roots]
    c = lattice.coxeter_element()
    idx = {r: i for i, r in enumerate(roots)}
    # the dot of each tick: beta_t = w^(-t) theta, so that g_t(a) = <a, beta_t> for every root a at once
    winv = np.linalg.matrix_power(tick.tick_matrix(), tick.DAY - 1)
    beta, cur = [], np.array(THETA, dtype=np.int64)
    for _ in range(tick.DAY):
        beta.append(idx[tuple(int(x) for x in cur)])
        cur = winv @ cur
    beta_ring = next(len(r) for r in orbits(tick.tick_matrix()) if tuple(THETA) in {tuple(x) for x in r})
    grid, seen = [], set()
    for rt in roots:
        if idx[rt] in seen:
            continue
        row, cur = [], rt
        while idx[cur] not in seen:
            seen.add(idx[cur])
            row.append(idx[cur])
            cur = tuple(int(x) for x in c @ np.array(cur, dtype=np.int64))
        grid.append(row)
    multiplets: dict[str, list[int]] = {}
    for i, rt in enumerate(roots):
        multiplets.setdefault(particles.particle(rt).name, []).append(i)
    lit = [q for q in Mo.DIVISORS_30 if any(any(TS.word_carrier(g, q)) for g in words)]
    dark = [q for q in Mo.DIVISORS_30 if q not in lit]
    u_read = RP.reading_point()
    ident = []
    for u in (u_read, Fraction(1, 3), Fraction(-3, 5)):
        ident.append({"u": str(u), "theta": _r(P.theta_of_u(float(u))), "phi": _r(P.phi_of_u(float(u)))})
    return {
        "machine": {"day": tick.DAY, "tick_order": int(tick.tick_order()), "rings_meet": math.lcm(2, 3, 5), "per_tick": PER_TICK, "beta": beta, "strip_cell_tick": list(range(tick.DAY)), "beta_ring": beta_ring,
                    "shapes": [{"carrier": q, "corners": len(mach_roots[0]["rings"][str(q)]),
                                "step_degrees": str(Fraction(360, len(mach_roots[0]["rings"][str(q)]))),
                                "meeting": [t % len(mach_roots[0]["rings"][str(q)]) for t in range(tick.DAY)]}
                               for q in (2, 3, 5)], "rings": rings, "roots": mach_roots,
                    "coxeter_rings": sorted(len(o) for o in orbits(lattice.coxeter_element()))},
        "grid": grid,
        "multiplets": [{"name": k, "roots": v, "default_root": _default_root(v, mach_roots)}
                       for k, v in sorted(multiplets.items(), key=lambda kv: (-len(kv[1]), kv[0]))],
        "classes": classes,
        "modem": {"lit": lit, "dark": dark, "reading_omega": str(RP.reading_shares()[1]), "reading_u": str(u_read),
                  "reading_theta": _r(P.theta_of_u(float(u_read))), "reading_phi": _r(P.phi_of_u(float(u_read))),
                  "inverse_alpha_reading": float(1 / P.fine_structure(u_read)), "identity_points": ident},
        "spacetime": {"links": [[_r(v) for v in MM.SCREEN_LINKS[:, j]] for j in range(4)],
                      "gram": [[int(x) for x in row] for row in spacetime.link_gram(12)],
                      "signature": list(spacetime.signature(12)), "ticks": counts.YEAR,
                      "link_of_tick": [L.link(t) for t in range(counts.YEAR)]},
    }


_KIND = {"proven": "L", "computed": "C", "by-hand": "H", "put-in": "P", "adopted": "A"}


def _records() -> dict[str, dict]:
    out = {}
    with open(os.path.join(ROOT, "registry", "results", "crystal.jsonl"), encoding="utf-8") as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                out[r["id"]] = r
    return out


_RECORDS: dict[str, dict] = {}


def _claim(*keys: str) -> str:
    """The claims as the papers mark them: [L CRY-..., ...] per kind, the kind from the record's status."""
    if not _RECORDS:
        _RECORDS.update(_records())
    groups: dict[str, list[str]] = {}
    for key in keys:
        cid = CLAIMS[key]
        groups.setdefault(_KIND[_RECORDS[cid]["status"]], []).append(cid)
    marks = []
    for kind, ids in groups.items():
        links = ", ".join(f"<a href='../claims/{c}.html'>{c}</a>" for c in ids)
        marks.append(f"<span class='wbmk wbmk-{kind}'>[{kind} {links}]</span>")
    return " ".join(marks)


def _crumb() -> str:
    """Tools › Visuals › The modem: an item page of the Tools section, under the Visuals page (docs/SITE-NAV.md rule 4)."""
    sec = section_by_key("tools")
    trail = [(sec[1], "../" + sec[2])]
    for key, label, href in sec[3]:
        if key == "visuals":
            trail.append((label, "../" + href))
    return breadcrumb(trail, sw("mp.title"))


def _fmt_list(xs) -> str:
    return ", ".join(str(x) for x in xs)


def render(d: dict) -> str:
    m, mo, st = d["machine"], d["modem"], d["spacetime"]
    ring_lengths = sorted({len(r) for r in m["rings"]})
    words = {k: sw(k) for k in ("mp.play", "mp.pause", "mp.bits", "mp.empty", "mp.carrying", "mp.steady",
                                "mp.time", "mp.place", "mp.day_closes", "mp.day", "mp.dot_is_root", "mp.dot_is_opposite")}
    mults = "".join(f"<option value='{k}'>{html.escape(mu['name'])} · {len(mu['roots'])}</option>"
                    for k, mu in enumerate(d["multiplets"]))

    sig = f"({st['signature'][0]}, {st['signature'][1]})" if len(st["signature"]) == 2 else str(tuple(st["signature"]))
    inv = f"{mo['inverse_alpha_reading']:.0f}"
    data_json = json.dumps(d, separators=(",", ":"))
    js = open(os.path.join(HERE, "modem.js"), encoding="utf-8").read()
    css = open(os.path.join(HERE, "modem.css"), encoding="utf-8").read()
    return f"""<!DOCTYPE html>
<html lang='en'>
<head>
<meta charset='utf-8'>
<meta name='viewport' content='width=device-width, initial-scale=1'>
<title>{html.escape(sw('mp.title'))} — {html.escape(SITE_TITLE)}</title>
{site_head_scripts()}
<link rel='stylesheet' href='../site.css'>
<style>
{css}
</style>
</head>
<body>
{site_nav(active=nav_section_for('visuals/modem.html'), prefix='../')}
<div class='site-wrap mp-wrap'>
  {_crumb()}
  <header class='hero'>
    <h1>{sw_html('mp.title')}</h1>
    <p class='lead'>{sw_html('mp.lead')}</p>
  </header>

  <div class='mp-bar' id='mp-bar'>
    <button type='button' id='mp-play'>{sw_html('mp.pause')}</button>
    <label class='mp-ctl'>{sw_html('mp.speed')} <input type='range' id='mp-speed' min='0.5' max='2' step='0.5' value='1'></label>
    <label class='mp-ctl'>{sw_html('mp.particle')} <select id='mp-multiplet'>{mults}</select></label>
    <span class='mp-read' id='mp-read-bar'></span>
  </div>

  <section class='mp-layer' id='layer-machine'>
    <h2>1 · {sw_html('mp.machine_h')} <span class='mp-where'>E<sub>8</sub></span></h2>
    <p>{sw_html('mp.machine_p1', n_roots=len(m['roots']), day=m['day'], e8='E8', nine=9)}
       {sw_html('mp.machine_p2', n_cox=len(m['coxeter_rings']), day=m['day'], n_rings=len(m['rings']), ring_lengths=_fmt_list(ring_lengths))}</p>
    <p>{sw_html('mp.rings_p', a=2, b=3, c=5, day=m['rings_meet'])}</p>
    <p class='mp-formula'>g<sub>t</sub>(α) = ⟨w<sup>t</sup>α, θ⟩ = f/{m['day']} + c<sub>2</sub>(t mod 2) + c<sub>3</sub>(t mod 3)
       + c<sub>5</sub>(t mod 5), &nbsp; w<sup>{m['tick_order']}</sup> = 1 &nbsp; {_claim('bits', 'parts')}</p>
    <p class='mp-read' id='mp-read-machine'></p>
    <canvas id='mp-rings' class='mp-canvas mp-rings'></canvas>
    <canvas id='mp-strip' class='mp-strip'></canvas>
    <p>{sw_html('mp.beta_p', n_roots=len(m['roots']))} <span class='mp-formula'>g<sub>t</sub>(α) = ⟨α, β<sub>t</sub>⟩,
       β<sub>t</sub> = w<sup>−t</sup>θ.</span> {sw_html('mp.beta_ring', n=m['beta_ring'])}</p>
    <p>{sw_html('mp.console_p', n_roots=len(m['roots']))}</p>
    <canvas id='mp-machine' class='mp-canvas mp-console'></canvas>
    <p>{sw_html('mp.machine_p3')}
       {sw_html('mp.machine_p4', n_classes=len(d['classes']))}
       {_claim('classes')}</p>
  </section>

  <section class='mp-layer' id='layer-modem'>
    <h2>2 · {sw_html('mp.modem_h')} <span class='mp-where'>E9</span></h2>
    <p>{sw_html('mp.modem_p1', n=3, carriers=_fmt_list([q for q in mo['lit'] if q > 1]), dark=_fmt_list(mo['dark']))}
       {sw_html('mp.modem_p2')} {_claim('parts')}</p>
    <p class='mp-formula'>g<sub>t</sub> = f/30 + c<sub>2</sub>(t) + c<sub>3</sub>(t) + c<sub>5</sub>(t)
       &nbsp;→&nbsp; u = ω − α = sin θ = tanh φ &nbsp; {_claim('projection')}</p>
    <p class='mp-read' id='mp-read-modem'></p>
    <canvas id='mp-modem' class='mp-canvas mp-tall'></canvas>
    <p>{sw_html('mp.modem_p3')}
       {sw_html('mp.modem_p4', omega=mo['reading_omega'], inv=inv)}</p>
  </section>

  <section class='mp-layer' id='layer-spacetime'>
    <h2>3 · {sw_html('mp.st_h')} <span class='mp-where'>E12</span></h2>
    <p>{sw_html('mp.st_p1', sig=sig, e12='E12', four=4)} {sw_html('mp.st_p2', year=st['ticks'])} {_claim('tick12')}</p>
    <p class='mp-formula'>⟨n<sub>i</sub>, n<sub>j</sub>⟩ = −1 (i ≠ j), 0 (i = j); &nbsp;
       T<sub>j</sub>(α, c) = (wα, c + g n<sub>j</sub>) &nbsp; {_claim('links')}</p>
    <p class='mp-read' id='mp-read-st'></p>
    <canvas id='mp-st' class='mp-canvas mp-tall'></canvas>
    <p>{sw_html('mp.st_p3')}</p>
  </section>
</div>
<script id='modem-data' type='application/json'>{data_json}</script>
<script>window.MP_WORDS = {json.dumps(words)};</script>
<script id='modem-js'>
{js}
</script>
{theme_toggle_script()}
</body>
</html>
"""


def build(site_dir: str) -> str:
    out_dir = os.path.join(site_dir, "visuals")
    os.makedirs(out_dir, exist_ok=True)
    path = os.path.join(out_dir, "modem.html")
    with open(path, "w", encoding="utf-8") as f:
        f.write(render(compute()))
    return path


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    a = ap.parse_args(argv)
    print(f"visuals/modem/build.py: wrote {build(os.path.abspath(a.site))}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
