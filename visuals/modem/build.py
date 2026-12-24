#!/usr/bin/env python3
"""Build site/visuals/index.html: Visuals, one page in four layers (the machine, the modem, spacetime, the stages).

One clock (Pause, Speed) and one chosen particle drive every panel; no panel has controls, links or a speed of its own
(18 Dec: "one visuals page that is coherent, that shows you everything"; the scenes once shown in frames are rebuilt
here as panels: the Coxeter plane and the coil of the tick, the walk of spacetime, the stages). The one exception: a drag
on the canvas of the depth of the screen turns its view.

Every number comes from the package (physics.machine, physics.modem, physics.observer); the page's script only draws.
The data is written into the page as JSON (<script id='modem-data'>); tools/test_modem_page.py recomputes it.
Words come from paper/site-words.tex (keys mp.*). Nothing is imported from outside this repository.
"""
from __future__ import annotations

import argparse
import html
import json
import math
import re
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
from physics.observer import dictionary  # noqa: E402
from physics.math.e8 import CARTAN, ROOTS, THETA, lattice, orbits  # noqa: E402
from physics.modem import modem as MM, modulation as Mo, projection as P  # noqa: E402
from physics.modem.projection import reading_point as RP  # noqa: E402
from physics.modem.stack import links as L  # noqa: E402
from physics.modem.modulation import tick_sides as TS  # noqa: E402
from physics.modem import screen as SC  # noqa: E402
from physics.modem.screen import quasicrystal as QC  # noqa: E402
from physics.modem.stack import frame as FR, levels as LV  # noqa: E402
from physics.math.e8 import en  # noqa: E402
from physics.observer import spacetime  # noqa: E402
from physics.observer.quantum import walk as WK  # noqa: E402
from physics.observer.spacetime import higher as HI  # noqa: E402
from physics.data import pdg  # noqa: E402
from physics.observer.particles import extended_koide as EK, one_formula as OF, own_halves as OH  # noqa: E402
from physics.observer.particles import steady_and_turning as SAT, three_arms as TA  # noqa: E402
from site_common import (  # noqa: E402
    SITE_TITLE, nav_section_for, section_line, site_head_scripts, site_nav, theme_toggle_script,
)
from site_words import sw, sw_html  # noqa: E402
import layers_3d  # noqa: E402  (tools/layers_3d.py: the layered screen's numbers, from physics.modem.screen.layers)
from physics.modem.screen import layers as LY  # noqa: E402

SCREEN_RADIUS = 9.0              # the disc of the screen drawn about one holon (the paper's figure's radius)
DEPTH_RADIUS = 12.0             # the disc of the layered screen drawn in the depth panel (the sandbox page draws 16)
PER_TICK = 4                      # samples a tick for drawing the carriers' waves between whole ticks
WAVE_SCALE = Fraction(1, 12)      # the drawing's scale s in projection (b): radians of latitude per unit of the carriers'
                                  # wave; the package has no per-tick latitude, so the carriers are drawn about the class's
WALK_STEPS = 12                   # the walk of spacetime drawn for twelve steps (the old scene's twelve), then again
WALK_GRID = 32                    # momenta a direction for the walk (twelve steps reach 12 half-units: no wrap at 32)
# The stages on the page's one clock. The owner, 18 Dec: "there are basically ... 5 categories that it should flip
# through ... But actually now it's a bit too slow. So maybe it should be the same speed as everything on the page, so
# you can use the speed slider." One kind a tick; the page's Speed sets the pace.
STAGE_TURN_PER_TICK = 0.2         # the 3D view turns 0.2 rad (about 11 degrees) a tick about time's axis
STAGE_KIND_ORDER = (4, 3, 2, 1, 0)   # the kinds in turn by links shared with ours: all (ours itself), a sheet, a line,
                                     # a point, none; each time round the next stage of each kind
PAIR_ROWS = ("a frame", "its opposite", "their sum")   # the pair's three rows (21 Dec); labels only, kept here beside
                                                      # the data they name (paper/site-words.tex has no key for them yet)
ELECTRON_SHOWN = 1                # which of the electron's three bodies (own_halves.fused) is drawn: the one the papers print
SECTOR_NAMES = {"leptons": "electron", "up": "up", "down": "down"}   # the package's sectors by the page's words (keys mp.*)
PDG_LEPTONS = {"electron": ("S003", 6), "muon": ("S004", 7), "tau": ("S035", 2)}   # PDG id, digits of the measured value
FORMULA_DIGITS = {"muon": 4, "tau": 3}                               # digits of the computed value, as the papers' table prints it
NAME_PREFERENCE = ("e^c", "L", "Q", "u^c", "d^c", "W", "gluon", "ring")
CLAIMS = {"bits": "CRY-1508", "parts": "CRY-1893", "classes": "CRY-1588", "projection": "CRY-1583",
          "links": "CRY-1620", "e12": "CRY-1656", "tick12": "CRY-1057", "coxeter": "CRY-053", "coil": "CRY-830",
          "walk": "CRY-636", "directions": "CRY-1633", "counted": "ONE-685", "angle": "ONE-637", "wheel": "ONE-654", "steps": "ONE-681",
          "masses": "ONE-637", "threes": "ONE-709", "hydrogen": "ONE-713",
           "stages": "CRY-1609", "stage_proj": "CRY-1518", "depth": layers_3d.RECORD}
IN_DIGITS = ("masses",)           # computed in digits, against a measured value: the papers' mark D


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


def _waves(ring: list) -> list[list[float]]:
    """A carrier's ring of q values (one a place, t mod q) as cosines: c(t) = sum A cos(2 pi k t / q + ph), [k, A, ph]."""
    q = len(ring)
    v = np.array([float(Fraction(x)) for x in ring])
    V = np.fft.fft(v)
    out = []
    for k in range(1, q // 2 + 1):
        if 2 * k == q:
            out.append([k, _r(V[k].real / q), 0.0])
        elif abs(V[k]) > 1e-12:
            out.append([k, _r(2 * abs(V[k]) / q), _r(float(np.angle(V[k])))])
    return out


def _spectrum(g) -> list[float]:
    """One-sided power of the day's thirty bits at k = 0..15 (Parseval: the sum is the mean of g squared)."""
    G = np.fft.fft(np.array(g, dtype=float)) / len(g)
    n2 = len(g) // 2
    return [_r(abs(G[k]) ** 2 * (1 if k in (0, n2) else 2)) for k in range(n2 + 1)]


def _coxeter_plane(roots) -> list[list[float]]:
    """E8 drawn in the plane of its Coxeter element c: <a, z> for z the eigenvector of c at e^(2 pi i/30); c turns the
    picture by a thirtieth of a turn, and the 240 roots fall on eight rings of thirty."""
    c = lattice.coxeter_element().astype(float)
    vals, vecs = np.linalg.eig(c)
    k = int(np.argmin(np.abs(vals - np.exp(2j * math.pi / tick.DAY))))
    z = vecs[:, k]
    G = CARTAN.astype(float)
    p = [complex(np.array(r, dtype=float) @ G @ z) for r in roots]
    s = max(abs(x) for x in p)
    return [[_r(x.real / s), _r(x.imag / s)] for x in p]


def _diagram() -> dict:
    """E9's diagram (E_n's chain at n = 9): nodes, edges, marks (the null vector of its form), a layout: the longest
    path on a line and the short arm above its node."""
    C = np.array(en.cartan(9), dtype=np.int64)
    n = len(C)
    marks = list(counts.MARKS[1:]) + [counts.MARKS[0]]          # node 0 of affine E8 is E9's last node
    edges = [[i, j] for i in range(n) for j in range(i + 1, n) if C[i, j]]
    nb = {i: [j for j in range(n) if j != i and C[i, j]] for i in range(n)}

    def far(a: int) -> list[int]:
        best, stack = [a], [[a]]
        while stack:
            path = stack.pop()
            if len(path) > len(best):
                best = path
            stack.extend(path + [j] for j in nb[path[-1]] if j not in path)
        return best
    line = far(far(0)[-1])
    pos = {v: [i, 0] for i, v in enumerate(line)}
    for v in range(n):
        if v not in pos:
            u = next(j for j in nb[v] if j in pos)
            pos[v] = [pos[u][0], 1]
    return {"marks": marks, "edges": edges, "pos": [pos[i] for i in range(n)]}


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


def _walk() -> dict:
    """The Weyl walk on the body-centred cube (physics.observer.quantum.walk.weyl_step, the published BCC walk), started
    at one place with its spin up: the chance at each place after s = 0..WALK_STEPS steps. Places in half units: a step
    moves by (+-1/2, +-1/2, +-1/2). W(q) = Ez(qz) Ey(qy) Ex(qx), each factor the package's step at one momentum."""
    n = WALK_GRID
    q = [4 * math.pi * k / n for k in range(n)]           # exp(i q s/2) has period 4 pi: places are half-integers
    ex = np.array([WK.weyl_step((v, 0.0, 0.0)) for v in q])
    ey = np.array([WK.weyl_step((0.0, v, 0.0)) for v in q])
    ez = np.array([WK.weyl_step((0.0, 0.0, v)) for v in q])
    W = np.einsum("zab,ybc,xcd->xyzad", ez, ey, ex)
    psi = np.zeros((n, n, n, 2), dtype=complex)
    psi[..., 0] = 1.0
    frames = []
    for s in range(WALK_STEPS + 1):
        amp = np.fft.ifftn(psi, axes=(0, 1, 2))
        prob = (np.abs(amp) ** 2).sum(axis=-1)
        pts = []
        for idx in zip(*np.nonzero(prob > 1e-5)):
            x = [int(i) if i < n // 2 else int(i) - n for i in idx]
            pts.append(x + [round(float(prob[idx]), 6)])
        r2 = sum(p[3] * (p[0] ** 2 + p[1] ** 2 + p[2] ** 2) / 4 for p in pts)
        frames.append({"step": s, "sites": len(pts), "norm": round(float(prob.sum()), 9), "rms": _r(math.sqrt(r2)), "pts": pts})
        psi = np.einsum("xyzab,xyzb->xyza", W, psi)
    return {"steps": WALK_STEPS, "frames": frames}


def _root_str(q: Fraction) -> str:
    """sqrt(q) for q >= 0 a fraction, written exactly: 3/13, √3/7, 1/√3, √(23/18)"""
    a, b = q.numerator, q.denominator
    ra, rb = math.isqrt(a), math.isqrt(b)
    if ra * ra == a and rb * rb == b:
        return str(Fraction(ra, rb))
    if rb * rb == b:
        return f"√{a}/{rb}" if rb != 1 else f"√{a}"
    if ra * ra == a:
        return f"{ra}/√{b}"
    return f"√({q})"


def _moving(counts_on_ours: list) -> tuple[Fraction, list[float]]:
    """speed squared (link_kinematics: |p|^2 / T^2) and the direction in our space of a vector given by its counts on
    our four links; the direction from our links' spatial parts (MM.SCREEN_LINKS), zero at rest"""
    kin = HI.link_kinematics(counts_on_ours, 12)
    s = sum(float(c) * MM.SCREEN_LINKS[1:, j] for j, c in enumerate(counts_on_ours))
    n = float(np.linalg.norm(s))
    return kin["p_sq"] / kin["T_sq"], [_r(x / n) if n > 1e-12 else 0.0 for x in s]


def _stages() -> dict:
    """The stages at E16 (physics.observer.spacetime.higher): eight null links, a stage of our kind any four of them,
    C(8, 4) = 70; for each, the links it shares with ours, the overlap of the two sets, and its body at rest (the sum of
    its four links) projected onto ours, read with the package's law <v, v>.
    For the 3D view of our space (the old scene's, 18 Dec): the body's speed and direction in ours, and the shared
    slice's (the sum of the shared links, the span where B's planes and lines meet ours: a (k-1)+1 spacetime, a ray of
    light for k = 1), both by the package's link_kinematics; the old scene's numbers are not pasted, they come out."""
    A = HI._ours()
    out = []
    for B in __import__("itertools").combinations(range(HI.E16 - counts.RANK), counts.LINKS):
        c = HI.project_on_links(HI._sum_of(B), A)
        on = [c[i] for i in A]
        kind, q = spacetime.link_reading(on, 12)
        v2, d = _moving(on)
        shared = [i for i in A if i in B]
        row = {"links": list(B), "shared": len(shared), "overlap": str(HI.set_overlap(B)),
               "on_ours": [str(x) for x in on], "reading": kind, "vv": str(q),
               "v2": str(v2), "v": _r(math.sqrt(v2)), "v_str": _root_str(v2), "dir": d,
               "slice_v2": None, "slice_v": None, "slice_v_str": None, "slice_dir": None}
        if shared:
            sv2, sd = _moving([int(i in shared) for i in A])
            row.update({"slice_v2": str(sv2), "slice_v": _r(math.sqrt(sv2)), "slice_v_str": _root_str(sv2), "slice_dir": sd})
        out.append(row)
    by_kind: dict[str, list[int]] = {str(k): [] for k in STAGE_KIND_ORDER}     # the table: the seventy by kind
    for i, row in enumerate(out):
        by_kind[str(row["shared"])].append(i)
    space = [[_r(x) for x in MM.SCREEN_LINKS[1:, j] / np.linalg.norm(MM.SCREEN_LINKS[1:, j])] for j in A]
    return {"n_links": HI.E16 - counts.RANK, "ours": list(A), "count": spacetime.stages_of_our_kind(), "stages": out,
            "signature": {str(k): list(HI.shared_signature(k)) for k in range(2, counts.LINKS + 1)},
            "space": space, "kind_order": list(STAGE_KIND_ORDER), "by_kind": by_kind,
            "turn_per_tick": STAGE_TURN_PER_TICK}


def _depth() -> dict:
    """The depth of the screen: the layered screen's points within DEPTH_RADIUS, each with its place on the screen, its
    depth k = sum of n_j mod 5 and its hidden part; the window of each depth; the edges (i, j, m), point m = point i
    plus the shadow f_j of one chronon; the tick, which takes each chronon's shadow to the next. The numbers are
    tools/layers_3d.py's (the sandbox page's), from physics.modem.screen.layers; nothing is typed here."""
    src = layers_3d.data(DEPTH_RADIUS)
    unit = [tuple(int(t == j) for t in range(LY.FIVE)) for j in range(LY.FIVE)]
    w = LY.tick_on_n()
    nxt = [[LY.normal(v) for v in unit].index(LY.normal(tuple(int(v) for v in w @ np.array(u)))) for u in unit]
    lit = [0]
    while len(lit) < LY.FIVE:
        lit.append(nxt[lit[-1]])
    return {"record": src["record"], "radius": src["radius"], "count": len(src["xy"]), "a": src["a"],
            "xy": src["xy"], "k": src["k"], "h": src["h"], "counts": src["counts"], "edges": src["edges"],
            "windows": src["windows"], "shadows": src["shadows"],
            "hidden_shadows": [[round(float(v), 6) for v in LY.hidden_xy(LY.hidden_n(u))] for u in unit],
            "tick": {"angle": src["tick"]["angle"], "hidden_angle": src["tick"]["hidden_angle"], "next": nxt, "lit": lit}}


def _pair(roots: list[tuple]) -> dict:
    """A root and its opposite: for each root the index of its negative (a root again), and the sum of the two days,
    tick by tick, from the package's readout.bits of each half: thirty zeros while both halves turn."""
    idx = {r: i for i, r in enumerate(roots)}
    opposite = [idx[tuple(-x for x in r)] for r in roots]
    total = [[a + b for a, b in zip(readout.bits(r), readout.bits(roots[opposite[i]]))] for i, r in enumerate(roots)]
    return {"opposite": opposite, "sum": total, "rows": list(PAIR_ROWS)}


def _piles(bits) -> tuple[list[int], list[int]]:
    """The squared bits up to each tick, on the even ticks and on the odd ones: p_+ and p_- as they add up."""
    even, odd = [0], [0]
    for t, g in enumerate(bits):
        even.append(even[-1] + (g * g if t % 2 == 0 else 0))
        odd.append(odd[-1] + (g * g if t % 2 else 0))
    return even[1:], odd[1:]


def _counted(roots: list[tuple]) -> dict:
    """Energy, momentum and mass counted from the squared bits: p_+ and p_- tick by tick for every root and for the electron,
    both halves together (own_halves.fused), and for every pair of piles met on the way what is counted from it, E = p_+ + p_-,
    p = p_+ - p_-, m^2 = 4 p_+ p_-, v = p/E. The package counts whole frames only (one_formula.energy, momentum); the running
    piles are added up here, and after the frame they are its numbers."""
    piles = [_piles(readout.bits(rt)) for rt in roots]
    for rt, (even, odd) in zip(roots, piles):
        assert (OF.energy(rt), OF.momentum(rt)) == (even[-1] + odd[-1], even[-1] - odd[-1])
    bits = readout.bits(OH.fused("leptons")[ELECTRON_SHOWN])
    el = _piles(bits)
    assert (el[0][-1] + el[1][-1], abs(el[0][-1] - el[1][-1])) == tuple(OF.counted("leptons"))
    met = {pair for even, odd in [*piles, el] for pair in zip(even, odd)}
    return {"roots": piles, "electron": {"bits": list(bits), "even": el[0], "odd": el[1], "delta": str(OF.phase("leptons"))},
            "pairs": {f"{a},{b}": {"E": a + b, "p": a - b, "m2": 4 * a * b, "v": str(Fraction(a - b, a + b)) if a + b else None}
                      for a, b in sorted(met)}}


def _matter(roots: list[tuple]) -> dict[int, tuple[str, bool, tuple]]:
    """root -> (kind, turned over, its particle's three numbers) for every root of a quark or a lepton, on all five places of
    the ring. The kind is read from the name's own halves (own_halves.halves) and the electric charge; the two halves of a
    particle carry the same three (steady_and_turning), so the particle has twice the half's, which on the places the three
    generations use is three_arms' number of the two together."""
    from_halves = {(dictionary.name(half), sum(OF.charges(half)[:2])): sector
                   for sector in SECTOR_NAMES for pair in OH.halves(sector) for half in pair}
    left_lepton = {name for (name, _), sector in from_halves.items() if sector == "leptons"}
    out = {}
    for i, rt in enumerate(roots):
        for sign in (1, -1):
            r = tuple(sign * x for x in rt)
            name, q = dictionary.name(r), sum(OF.charges(r)[:2])
            kind = SECTOR_NAMES.get(from_halves.get((name, q)), "neutrino" if name in left_lepton and q == 0 else None)
            if kind:
                steady, colour, _ = SAT._parts(SAT._loop(rt))
                three = tuple(2 * (steady[k] + colour[k]) for k in range(TA.ARMS))
                assert all(v.denominator == 1 for v in three) and -sum(three) / TA.ARMS == sign * q
                out[i] = (kind, sign < 0 and kind != "neutrino", tuple(int(v) for v in three))
                break
    idx = {rt: i for i, rt in enumerate(roots)}
    for sector, kind in SECTOR_NAMES.items():
        for a, b in OH.halves(sector):
            assert out[idx[a]] == out[idx[b]] == (kind, False, TA._three(tuple(x + y for x, y in zip(a, b))))
    return out


def _wheel(matter: dict) -> dict:
    """The three generations: the places k = 0, 1, 2 of one wheel at the electron's angle (one_formula.phase), their heights
    1 + sqrt2 cos(delta + 2 pi k/3) (extended_koide.lam), and the muon and the tau from the electron's measured mass by the
    package's masses, beside the Particle Data Group's, with the miss as the papers' table states it."""
    phase = OF.phase("leptons")
    heights = EK.lam(float(phase))
    names = {k: n for n, k in zip(PDG_LEPTONS, sorted(range(len(heights)), key=heights.__getitem__))}   # lightest first
    m = dict(zip(PDG_LEPTONS, OF.masses("leptons")))
    places = []
    for k, y in enumerate(heights):
        name, (pid, digits) = names[k], PDG_LEPTONS[names[k]]
        got = pdg.mass(pid)
        row = {"k": k, "name": name, "height": _r(y), "measured": f"{got.value:.{digits}f}", "formula": None}
        if name in FORMULA_DIGITS:
            ours = pdg.mass(PDG_LEPTONS["electron"][0]).value * m[name] / m["electron"]
            row.update({"formula": f"{ours:.{FORMULA_DIGITS[name]}f}", "inside": abs(ours - got.value) <= got.error_positive,
                        "measured": got.text.replace("+-", " ± "),
                        "off": f"{abs(ours / round(got.value, digits) - 1) * 1e5:.1f}",
                        "errors_off": int(round((ours - got.value) / got.error_positive, -1))})
        places.append(row)
    ratio = Fraction(sum(y * y for y in heights) / sum(heights) ** 2).limit_denominator(100)
    own = [{"kind": n, "phase": str(OF.phase(s)), "angle": _r(float(OF.phase(s)))} for s, n in SECTOR_NAMES.items()]
    at = {n: j for j, n in enumerate(SECTOR_NAMES.values())}      # none for a neutrino: the papers give it no angle
    return {"phase": str(phase), "angle": float(phase), "places": places, "ratio": str(ratio), "own": own,
            "of_root": [at.get(matter[i][0]) if i in matter else None for i in range(len(ROOTS))]}


def _threes(roots: list[tuple], matter: dict) -> dict:
    """The three numbers a particle repeats over the second loop, one a colour (three_arms, steady_and_turning): for the chosen
    particle, both halves together, and for two up quarks, a down quark and an electron, which add up to nought. The charge
    of each is minus the mean of its three (_matter checks it against hypercharge and weak isospin)."""
    def term(kind: str, three, **more) -> dict:
        return {"kind": kind, "three": list(three), "charge": str(-Fraction(sum(three), len(three))), **more}
    own, of_root = [], []
    for i in range(len(roots)):
        if i not in matter:
            of_root.append(None)
            continue
        kind, turned, three = matter[i]
        row = term(kind, three, turned=turned)
        if row not in own:
            own.append(row)
        of_root.append(own.index(row))
    ups, downs = sorted(TA.on_three_ticks("up")), {t.index(min(t)): t for t in TA.on_three_ticks("down")}
    (electron,) = TA.on_three_ticks("leptons")
    quarks = [ups[0], ups[1], downs[len(electron) - 1]]          # one of each colour, a colour being the place of the mark
    proton = tuple(map(sum, zip(*quarks)))
    assert {proton} == TA.whole_on_three_ticks("proton")
    return {"loop": len(SAT._loop(roots[0])), "own": own, "of_root": of_root,
            "terms": [term("up", quarks[0]), term("up", quarks[1]), term("down", quarks[2]), term("electron", electron)],
            "proton": term("proton", proton), "whole": term("nought", [a + b for a, b in zip(proton, electron)])}


def _label(name: str) -> str:
    """a particle's name as it is read: Qbar as Q with a bar over it, d^c as d with a raised c"""
    return re.sub(r"\^c$", "\u1d9c", re.sub(r"bar$", "\u0304", name))


def compute() -> dict:
    roots = [tuple(r) for r in ROOTS]
    rings = _tick_rings()
    ring_len = {i: len(rg) for rg in rings for i in rg}
    win = QC.window()
    mach_roots = []
    for rt in roots:
        E, Q = readout.counts(rt)
        g = readout.bits(rt)
        rings_of = {str(q): [str(v) for v in TS.word_carrier(g, q)[:q]] for q in (2, 3, 5)}
        fr = FR.frame(rt)
        mach_roots.append({"root": list(rt), "bits": list(g), "E": E, "Q": Q, "f": day_sums.day_sum(rt),
                           "rings": rings_of, "waves": {q: _waves(v) for q, v in rings_of.items()},
                           "spectrum": _spectrum(g), "brightness": {str(q): str(Mo.brightness_of(rt, q)) for q in (1, 2, 3, 5)},
                           "screen": [_r(v) for v in SC.project_screen(rt)], "hidden": [_r(v) for v in QC.hidden(rt)],
                           "shown": QC.is_shown(rt, win),
                           "levels": [LV.level_after(rt, T) for T in range(counts.YEAR + 1)],
                           "frame": list(fr), "own_time": FR.own_time(fr), "interval": FR.interval(fr),
                           "kind": FR.kind_of_vector(FR.on_links(fr))})

    by_class: dict[tuple[int, int], list[int]] = {}
    for i, r in enumerate(mach_roots):
        by_class.setdefault((r["E"], r["Q"]), []).append(i)
    idx0 = {r: i for i, r in enumerate(roots)}
    wm = tick.tick_matrix()
    nxt = [idx0[tuple(int(x) for x in wm @ np.array(r, dtype=np.int64))] for r in roots]
    patch = QC.patch(SCREEN_RADIUS)
    r9 = lambda pts: [[round(float(x), 9), round(float(y), 9)] for x, y in pts]  # noqa: E731
    screen_d = {"radius": patch["radius"], "count": patch["count"], "density": _r(patch["density"]),
                "expected_count": _r(patch["expected_count"]), "edge_lengths": [_r(v) for v in patch["edge_lengths"]],
                "points": r9(patch["points"]), "edges": patch["edges"], "window": r9(patch["window_vertices"]),
                "corners": r9(patch["window_corners"]), "five": [idx0[tuple(c)] for c in SC.five_chi()]}
    dia = _diagram()
    cox = _coxeter_plane(roots)
    cx_el = lattice.coxeter_element()
    a0 = math.atan2(cox[0][1], cox[0][0])
    j0 = roots.index(tuple(int(x) for x in cx_el @ np.array(roots[0], dtype=np.int64)))
    turn = round((math.atan2(cox[j0][1], cox[j0][0]) - a0) / (2 * math.pi / tick.DAY)) % tick.DAY
    stack_d = {"cox": cox, "cox_turn": 1 if turn == 1 else -1, "marks": dia["marks"], "edges": dia["edges"], "pos": dia["pos"],
               "year": counts.YEAR, "day": tick.DAY, "links": counts.LINKS}
    classes = []
    for (E, Q), members in sorted(by_class.items(), key=lambda kv: kv[0][1] - kv[0][0]):
        classes.append({"E": E, "Q": Q, "count": len(members), **_hinge(E, Q)})

    for i, rt in enumerate(roots):
        g = mach_roots[i]["bits"]
        waves = [_carrier_wave(rt, q) for q in (2, 3, 5)]
        mach_roots[i]["coil"] = {"re": [round(sum(wv["re"][k] for wv in waves), 6) for k in range(tick.DAY * PER_TICK + 1)],
                                 "im": [round(sum(wv["im"][k] for wv in waves), 6) for k in range(tick.DAY * PER_TICK + 1)]}
        # projection (b): the carriers drawn about the class's latitude at scale s; the chart's height is the package's
        # projection of that latitude, phi = phi_of_u(sin lat); at the poles (|u| = 1) the chart has no height
        cls_u = P.from_counts(mach_roots[i]["E"], mach_roots[i]["Q"])
        if abs(cls_u.u) < 1:
            mach_roots[i]["wave_phi"] = [round(P.phi_of_u(math.sin(cls_u.theta + float(WAVE_SCALE) * v)), 6)
                                         for v in mach_roots[i]["coil"]["re"]]
        else:
            mach_roots[i]["wave_phi"] = None
        mach_roots[i]["ring_len"] = ring_len[i]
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
        multiplets.setdefault(dictionary.name(rt), []).append(i)
    lit = [q for q in Mo.DIVISORS_30 if any(any(TS.word_carrier(g, q)) for g in words)]
    dark = [q for q in Mo.DIVISORS_30 if q not in lit]
    u_read = RP.reading_point()
    matter = _matter(roots)
    ident = []
    for u in (u_read, Fraction(1, 3), Fraction(-3, 5)):
        ident.append({"u": str(u), "theta": _r(P.theta_of_u(float(u))), "phi": _r(P.phi_of_u(float(u)))})
    return {
        "pair": _pair(roots), "counted": _counted(roots), "wheel": _wheel(matter), "threes": _threes(roots, matter),
        "screen": screen_d, "depth": _depth(), "stack": stack_d, "walk": _walk(), "stages": _stages(),
        "machine": {"next": nxt, "directions": {str(q): Mo.rank(q) for q in lit}, "day": tick.DAY, "tick_order": int(tick.tick_order()), "rings_meet": math.lcm(2, 3, 5), "per_tick": PER_TICK, "beta": beta, "strip_cell_tick": list(range(tick.DAY)), "beta_ring": beta_ring,
                    "shapes": [{"carrier": q, "corners": len(mach_roots[0]["rings"][str(q)]),
                                "step_degrees": str(Fraction(360, len(mach_roots[0]["rings"][str(q)]))),
                                "meeting": [t % len(mach_roots[0]["rings"][str(q)]) for t in range(tick.DAY)]}
                               for q in (2, 3, 5)], "rings": rings, "roots": mach_roots,
                    "coxeter_rings": sorted(len(o) for o in orbits(lattice.coxeter_element()))},
        "grid": grid,
        "multiplets": [{"name": k, "label": _label(k), "roots": v, "default_root": _default_root(v, mach_roots)}
                       for k, v in sorted(multiplets.items(), key=lambda kv: (-len(kv[1]), kv[0]))],
        "classes": classes,
        "modem": {"lit": lit, "dark": dark, "reading_omega": str(RP.reading_shares()[1]), "reading_u": str(u_read),
                  "reading_theta": _r(P.theta_of_u(float(u_read))), "reading_phi": _r(P.phi_of_u(float(u_read))),
                  "inverse_alpha_reading": float(1 / P.fine_structure(u_read)), "identity_points": ident,
                  "wave_scale": float(WAVE_SCALE), "wave_scale_str": str(WAVE_SCALE)},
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
        groups.setdefault("D" if key in IN_DIGITS else _KIND[_RECORDS[cid]["status"]], []).append(cid)
    marks = []
    for kind, ids in groups.items():
        links = ", ".join(f"<a href='../claims/{c}.html'>{c}</a>" for c in ids)
        marks.append(f"<span class='wbmk wbmk-{kind}'>[{kind} {links}]</span>")
    return " ".join(marks)


def _fig(name: str, title: str, sub: str, alt: str, formula: str, cap: str, claim: str = "", control: str = "") -> str:
    """A panel of the page: one canvas on the page's one clock and chosen particle, a formula and a caption; no button,
    input, select or link of its own: its claim mark (a link to the claim) stands just under the panel."""
    return f"""    <figure class='mp-panel' id='mp-p-{name}'>
      <h3>{title} <span class='mp-sub'>{sub}</span></h3>
      <canvas id='mp-c-{name}' class='mp-canvas mp-c-{name}' role='img' aria-label='{alt}'></canvas>{control}
      <figcaption><p class='mp-formula'>{formula}</p><p>{cap}</p><p class='mp-read' id='mp-read-{name}'></p></figcaption>
    </figure>
    <p class='mp-small mp-marks'>{claim}</p>"""


PANEL_KEYS = (("modulation", "mod"), ("projection", "proj"), ("stack", "stack"), ("screen", "screen"),
              ("demodulation", "demod"))


def _chain() -> str:
    """The modem's five parts as one chain: up from the machine through modulation, projection, the stack and the
    screen to spacetime; back down by demodulation. Each block links its panel; its last line is read live."""
    blocks = []
    for k, (name, key) in enumerate(PANEL_KEYS[:4]):
        blocks.append(f"<a class='mp-blk mp-blk-{name}' href='#mp-p-{name}'><span class='mp-blk-n'>{'abcd'[k]}</span>"
                      f"<b>{sw_html(f'mp.{key}_name')}</b><span class='mp-blk-s'>{sw_html(f'mp.{key}_short', e9='E9')}</span>"
                      f"<span class='mp-live' id='mp-live-{name}'></span></a>")
    arrows = "<span class='mp-arr' aria-hidden='true'>→</span>"
    up = arrows.join(blocks)
    return f"""    <div class='mp-chain' id='mp-chain' role='group' aria-label='{sw_html("mp.chain_label")}'>
      <div class='mp-lane mp-lane-up'><span class='mp-end'><span>E<sub>8</sub></span><small>{sw_html('mp.from_machine')}</small></span>{arrows}{up}{arrows}<span class='mp-end'><span>E<sub>12</sub></span><small>{sw_html('mp.to_spacetime')}</small></span></div>
      <div class='mp-lane-tag'><span>↑ {sw_html('mp.up')}</span><span>↓ {sw_html('mp.down')}</span></div>
      <div class='mp-lane mp-lane-down'><span class='mp-arr' aria-hidden='true'>←</span><a class='mp-blk mp-blk-demodulation' href='#mp-p-demodulation'><span class='mp-blk-n'>e</span><b>{sw_html('mp.demod_name')}</b><span class='mp-blk-s'>{sw_html('mp.demod_short')}</span><span class='mp-live' id='mp-live-demodulation'></span></a><span class='mp-arr' aria-hidden='true'>←</span></div>
    </div><!-- mp-chain -->"""


def _panels(d: dict) -> str:
    mo, sc, stk, m, dp = d["modem"], d["screen"], d["stack"], d["machine"], d["depth"]
    inv = f"{mo['inverse_alpha_reading']:.0f}"
    caps = {
        "modulation": f"{sw_html('mp.mod_cap', day=m['day'], carriers=_fmt_list([q for q in mo['lit'] if q > 1]))} "
                      f"{sw_html('mp.mod_cap2', lit=_fmt_list(mo['lit']), dark=_fmt_list(mo['dark']), two=2)} {_claim('parts')}",
        "projection": f"{sw_html('mp.proj_cap')} {sw_html('mp.proj_wave', lon='2πt/' + str(m['day']), carriers='c₂ + c₃ + c₅', s=mo['wave_scale_str'])} {sw_html('mp.proj_wave2', day=m['day'])} {sw_html('mp.proj_wave3')} {sw_html('mp.proj_cap2', u=mo['reading_u'].replace('-', '−'), omega=mo['reading_omega'], inv=inv)} {_claim('projection')}",
        "stack": f"{sw_html('mp.stack_cap', e8='E8', rings=len(m['coxeter_rings']), day=m['day'])} "
                 f"{sw_html('mp.stack_cap2', e9='E9', year=stk['year'], links=stk['links'])} {_claim('tick12')}",
        "screen": f"{sw_html('mp.screen_cap', radius=int(sc['radius']), count=sc['count'])} "
                  f"{sw_html('mp.screen_cap2', corners=len(sc['corners']))} {sw_html('mp.screen_cap3')}",
        "demodulation": f"{sw_html('mp.demod_cap')} {_claim('bits')}",
    }
    formulas = {
        "modulation": "g<sub>t</sub> = f/30 + Σ<sub>q=2,3,5</sub> Σ<sub>k</sub> A<sub>q,k</sub> cos(2πkt/q + φ<sub>q,k</sub>), "
                      "&nbsp; |P<sub>1</sub>a|² + |P<sub>2</sub>a|² + |P<sub>3</sub>a|² + |P<sub>5</sub>a|² = 2",
        "projection": f"u = ω − α = sin θ = tanh η, &nbsp; cos θ cosh η = 1, &nbsp; 1/α<sub>em</sub> = {stk['year']}/(1 − u²); &nbsp; "
                      "drawn: θ(t) = θ + s (c<sub>2</sub> + c<sub>3</sub> + c<sub>5</sub>)(t), longitude 2πt/30",
        "stack": "s<sub>0</sub>(a, n) = (s<sub>ϑ</sub>a, n + ⟨a, ϑ⟩), &nbsp; a + nδ ↦ a, &nbsp; "
                 f"Σ m<sub>i</sub>² = {stk['year']} = {stk['links']} · {stk['day']}",
        "screen": "x ∈ A<sub>4</sub> = E<sub>8</sub> ∩ V<sub>5</sub> ↦ (x<sub>∥</sub> ∈ V<sub>5,1</sub>, x<sub>⊥</sub> ∈ V<sub>5,2</sub>), "
                  "&nbsp; shown ⇔ x<sub>⊥</sub> ∈ W",
        "demodulation": "η ↦ u = tanh η ↦ (α, ω) = ((1 − u)/2, (1 + u)/2) ↦ (n<sub>α</sub>, n<sub>ω</sub>) = 30 (α, ω)",
    }
    out = []
    for k, (name, key) in enumerate(PANEL_KEYS):
        out.append(f"""    <figure class='mp-panel' id='mp-p-{name}'>
      <h3><span class='mp-blk-n'>{'abcde'[k]}</span> {sw_html(f'mp.{key}_name')} <span class='mp-sub'>{sw_html(f'mp.{key}_short', e9='E9')}</span></h3>
      <canvas id='mp-c-{name}' class='mp-canvas mp-c-{name}' role='img' aria-label='{sw_html(f"mp.{key}_alt")}'></canvas>
      <figcaption><p class='mp-formula'>{formulas[name]}</p><p>{caps[name]}</p><p class='mp-read' id='mp-read-{name}'></p></figcaption>
    </figure>""")
        if name == "screen":       # right under the screen: its depth, the layered screen in three dimensions
            sheets = sum(1 for c in dp["counts"] if c)
            out.append(_fig(
                "depth", sw_html("mp.depth_name"), sw_html("mp.depth_short"), sw_html("mp.depth_alt"),
                "k = Σ<sub>j</sub> n<sub>j</sub> mod 5; &nbsp; W<sub>1</sub>, W<sub>2</sub>, W<sub>3</sub>, W<sub>4</sub> = "
                "P, −φP, φP, −P; &nbsp; x ↦ x + f<sub>j</sub>: k → k + 1",
                " ".join((sw_html("mp.depth_cap"), sw_html("mp.depth_cap2", windows="P, −φP, φP, −P"),
                          sw_html("mp.depth_cap3", zero=dp["counts"].index(0), sheets=sheets, count=dp["count"],
                                  radius=f"{dp['radius']:g}"),
                          sw_html("mp.depth_cap4"), sw_html("mp.depth_cap5"), sw_html("mp.depth_cap6"))),
                _claim("depth"),
                control=f"\n      <p class='mp-toggle'><button type='button' id='mp-b-depth' aria-pressed='false'>{sw_html('mp.depth_spin')}</button></p>"))
    return "\n".join(out)


def _fmt_list(xs) -> str:
    return ", ".join(str(x) for x in xs)


def render(d: dict) -> str:
    m, mo, st = d["machine"], d["modem"], d["spacetime"]
    ring_lengths = sorted({len(r) for r in m["rings"]})
    words = {k: sw(k) for k in ("mp.play", "mp.pause", "mp.bits", "mp.empty", "mp.carrying", "mp.steady",
                                "mp.time", "mp.place", "mp.day_closes", "mp.day", "mp.dot_is_root", "mp.dot_is_opposite",
                                "mp.shown", "mp.not_shown", "mp.level", "mp.window", "mp.screen_word", "mp.spectrum",
                                "mp.brightness", "mp.sphere", "mp.chart", "mp.year", "mp.frame", "mp.reading", "mp.dark",
                                "mp.period", "mp.same", "mp.counts_back", "mp.shares", "mp.bits_back", "mp.our_space",
                                "mp.slice_0", "mp.slice_1", "mp.slice_2", "mp.slice_3", "mp.slice_4", "mp.moving_at",
                                "mp.kind_0", "mp.kind_1", "mp.kind_2", "mp.kind_3", "mp.kind_4", "mp.shared",
                                "mp.depth_word", "mp.hidden_plane", "mp.drag_turn", "mp.lit",
                                "mp.still", "mp.ring_of", "mp.a_tick", "mp.loop_of", "mp.one_root", "mp.both_halves", "mp.even_ticks",
                                "mp.odd_ticks", "mp.share", "mp.electron", "mp.muon", "mp.tau", "mp.q_up", "mp.q_down", "mp.neutrino",
                                "mp.proton", "mp.turned_over", "mp.formula", "mp.measured", "mp.off_by", "mp.put_in", "mp.within",
                                "mp.errors", "mp.own_angle", "mp.no_angle", "mp.chosen", "mp.no_three", "mp.charge", "mp.nought",
                                "mp.colour")}
    dirs, wh, th = m["directions"], d["wheel"], d["threes"]
    three = lambda x: "(" + ", ".join(str(v).replace("-", "−") for v in x["three"]) + ")"  # noqa: E731
    mults = "".join(f"<option value='{k}'>{html.escape(mu['label'])} · {len(mu['roots'])}</option>"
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
<title>{html.escape(sw('vis.title'))} — {html.escape(SITE_TITLE)}</title>
{site_head_scripts()}
<link rel='stylesheet' href='../site.css'>
<style>
{css}
</style>
</head>
<body>
{site_nav(active=nav_section_for('visuals/index.html'), prefix='../')}
{section_line('tools', 'visuals', prefix='../')}
<div class='site-wrap mp-wrap'>
  <header class='hero'>
    <h1>{sw_html('vis.title')}</h1>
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
    <p>{sw_html('mp.rings_p', a=2, b=3, c=5, day=m['rings_meet'])}
       {sw_html('mp.rings_p2', e8='E8', n=sum(dirs.values()), a=dirs['1'], b=dirs['2'], c=dirs['3'], d=dirs['5'], p=2, q=3, r=5)}
       <span class='mp-formula'>{sum(dirs.values())} = {' + '.join(str(v) for v in dirs.values())}</span> {_claim('directions')}</p>
    <p>{sw_html('mp.rings_p3', day=m['day'])}</p>
    <p class='mp-formula'>g<sub>t</sub>(a) = ⟨ℵ<sup>t</sup>a, ϑ⟩ = f/{m['day']} + c<sub>2</sub>(t mod 2) + c<sub>3</sub>(t mod 3)
       + c<sub>5</sub>(t mod 5), &nbsp; ℵ<sup>{m['tick_order']}</sup> = 1 &nbsp; {_claim('bits', 'parts')}</p>
    <p class='mp-read' id='mp-read-machine'></p>
    <canvas id='mp-rings' class='mp-canvas mp-rings'></canvas>
    <canvas id='mp-strip' class='mp-strip'></canvas>
    <canvas id='mp-pair' class='mp-pair' role='img' aria-label='{html.escape(", ".join(PAIR_ROWS), quote=True)}'></canvas>
    <p>{sw_html('mp.beta_p', n_roots=len(m['roots']))} <span class='mp-formula'>g<sub>t</sub>(a) = ⟨a, β<sub>t</sub>⟩,
       β<sub>t</sub> = ℵ<sup>−t</sup>ϑ.</span> {sw_html('mp.beta_ring', n=m['beta_ring'])}</p>
    <p>{sw_html('mp.console_p', n_roots=len(m['roots']))}</p>
    <canvas id='mp-machine' class='mp-canvas mp-console'></canvas>
{_fig('coxeter', sw_html('mp.cox_name'), sw_html('mp.cox_short'), sw_html('mp.cox_alt'),
      "c<sup>30</sup> = ℵ<sup>30</sup> = 1, &nbsp; c ≠ ℵ, &nbsp; lcm(2, 3, 5) = 30",
      sw_html('mp.cox_cap', e8='E8', n_roots=len(m['roots']), n_cox=len(m['coxeter_rings']), day=m['day']) + ' ' + sw_html('mp.cox_cap2', day=m['day'], n_rings=len(m['rings'])) + ' ' + sw_html('mp.cox_cap3', day=m['day']), _claim('coxeter'))}
{_fig('coil', sw_html('mp.coil_name'), sw_html('mp.coil_short'), sw_html('mp.coil_alt'),
      "ℵ<sup>t</sup>a: &nbsp; e<sup>2πi t/L</sup>, &nbsp; L | 30; &nbsp; n<sub>t+1</sub> = n<sub>t</sub> − g<sub>t</sub>, &nbsp; n<sub>t+30</sub> = n<sub>t</sub> − f",
      sw_html('mp.coil_cap', day=m['day']) + ' ' + sw_html('mp.coil_cap2') + ' ' + sw_html('mp.coil_cap3'), _claim('coil'))}
    <p>{sw_html('mp.machine_p3')}
       {sw_html('mp.machine_p4', n_classes=len(d['classes']))}
       {_claim('classes')}</p>
{_fig('counted', sw_html('mp.counted_name'), sw_html('mp.counted_short'), sw_html('mp.counted_alt'),
      "p₊ = Σ<sub>t even</sub> g<sub>t</sub>², &nbsp; p₋ = Σ<sub>t odd</sub> g<sub>t</sub>²; &nbsp; E = p₊ + p₋, &nbsp; p = p₊ − p₋, &nbsp; "
      "m² = 4 p₊p₋; &nbsp; E² = p² + m², &nbsp; v = p/E, &nbsp; δ = m²/4E²",
      sw_html('mp.counted_cap') + ' ' + sw_html('mp.counted_cap2') + ' ' + sw_html('mp.counted_cap3', delta=wh['phase']) + ' ' + sw_html('mp.counted_cap4'), _claim('counted', 'angle'))}
{_fig('wheel', sw_html('mp.wheel_name'), sw_html('mp.wheel_short'), sw_html('mp.wheel_alt'),
      f"√m<sub>k</sub> ∝ 1 + √2 cos(δ + 2πk/3), &nbsp; δ = {wh['phase']}; &nbsp; "
      f"(m<sub>0</sub> + m<sub>1</sub> + m<sub>2</sub>)/(√m<sub>0</sub> + √m<sub>1</sub> + √m<sub>2</sub>)² = {wh['ratio']}",
      sw_html('mp.wheel_cap', delta=wh['phase']) + ' ' + sw_html('mp.wheel_cap2') + ' ' + sw_html('mp.wheel_cap3', errors=next(x['errors_off'] for x in wh['places'] if x['name'] == 'muon')) + ' ' + sw_html('mp.wheel_cap4'), _claim('wheel', 'steps', 'masses'))}
{_fig('threes', sw_html('mp.threes_name'), sw_html('mp.threes_short'), sw_html('mp.threes_alt'),
      " + ".join(three(x) for x in th['terms'][:-1]) + f" = {three(th['proton'])}, &nbsp; {three(th['proton'])} + {three(th['terms'][-1])} = {three(th['whole'])}",
      sw_html('mp.threes_cap', loop=th['loop']) + ' ' + sw_html('mp.threes_cap2') + ' ' + sw_html('mp.threes_cap3'), _claim('threes', 'hydrogen'))}
  </section>

  <section class='mp-layer' id='layer-modem'>
    <h2>2 · {sw_html('mp.modem_h')} <span class='mp-where'>E<sub>9</sub></span></h2>
    <p>{sw_html('mp.modem_p1', n=3, carriers=_fmt_list([q for q in mo['lit'] if q > 1]), dark=_fmt_list(mo['dark']))}
       {sw_html('mp.modem_p3')} {_claim('parts')}</p>
    <p class='mp-formula'>g<sub>t</sub> = f/30 + c<sub>2</sub>(t) + c<sub>3</sub>(t) + c<sub>5</sub>(t)
       &nbsp;→&nbsp; u = ω − α = sin θ = tanh η &nbsp; {_claim('projection')}</p>
{_chain()}
{_panels(d)}
  </section>

  <section class='mp-layer' id='layer-spacetime'>
    <h2>3 · {sw_html('mp.st_h')} <span class='mp-where'>E12</span></h2>
    <p>{sw_html('mp.st_p1', sig=sig, e12='E12', four=4)} {sw_html('mp.st_p2', frames=st['ticks'] // m['day'], year=st['ticks'])} {_claim('tick12')}</p>
    <p class='mp-formula'>⟨n<sub>i</sub>, n<sub>j</sub>⟩ = −1 (i ≠ j), 0 (i = j); &nbsp;
       T<sub>j</sub>(a, c) = (ℵa, c + g n<sub>j</sub>) &nbsp; {_claim('links')}</p>
    <p class='mp-read' id='mp-read-st'></p>
    <canvas id='mp-st' class='mp-canvas mp-tall'></canvas>
    <p>{sw_html('mp.st_p3')}</p>
{_fig('walk', sw_html('mp.walk_name'), sw_html('mp.walk_short'), sw_html('mp.walk_alt'),
      "W(q) = e<sup>i q<sub>z</sub>σ<sub>z</sub>/2</sup> e<sup>i q<sub>y</sub>σ<sub>y</sub>/2</sup> e<sup>i q<sub>x</sub>σ<sub>x</sub>/2</sup>, &nbsp; "
      "cos E = c<sub>x</sub>c<sub>y</sub>c<sub>z</sub> − s<sub>x</sub>s<sub>y</sub>s<sub>z</sub>",
      sw_html('mp.walk_cap') + ' ' + sw_html('mp.walk_cap2', steps=d['walk']['steps']), _claim('walk'))}
  </section>

  <section class='mp-layer' id='layer-stages'>
    <h2>4 · {sw_html('mp.stages_h')} <span class='mp-where'>E16</span></h2>
    <p>{sw_html('mp.stages_p1', e16='E16', k=d['stages']['n_links'], n=d['stages']['count'], four=4)} {_claim('stages')}</p>
{_fig('stages', sw_html('mp.stages_name'), sw_html('mp.stages_short', n=d['stages']['count']), sw_html('mp.stages_alt'),
      "⟨n<sub>i</sub>, n<sub>j</sub>⟩ = −1 (i ≠ j); &nbsp; T<sub>B</sub> = Σ<sub>j∈B</sub> n<sub>j</sub> ↦ P<sub>A</sub>T<sub>B</sub>, &nbsp; "
      "m² = −⟨v, v⟩",
      sw_html('mp.stages_cap', five=len(d['stages']['kind_order'])) + ' ' + sw_html('mp.stages_capk') + ' ' + sw_html('mp.stages_capt', n=d['stages']['count']) + ' ' + sw_html('mp.stages_cap2') + ' ' + sw_html('mp.stages_cap3') + ' ' + sw_html('mp.stages_cap4'), _claim('stage_proj'))}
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
    path = os.path.join(out_dir, "index.html")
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
