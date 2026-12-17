"""Many holons on the modem's screen: one E8 at every point of E8's lattice, shown through the screen's own window.

A holon is a lattice point x, its 240 chronons the edges to x + r. The tick splits x into a part in V_4 (where it sits
in space-time, through Pi_5), a part on the screen V_(5,1) and a hidden part in V_(5,2). The screen at each place
of space-time is the cut and project of A4 = E8 cap V_5 onto V_(5,1): x is shown when its hidden part lies in the
window. The window used here is the one the lattice forces, no radius put in: the projection onto V_(5,2) of A4's
Voronoi cell, whose 30 corners are the sums of 1 to 4 of the day's five chronons. A loop of chronons that starts at x
counts on the screen when every holon it passes is shown. Because the hidden parts of shown holons fill the window
evenly, the share of holons at which a loop counts is an area: the window cut with its copies shifted by the loop.
"""
from __future__ import annotations

import itertools
import math
from typing import Any, Sequence

import numpy as np

from physics.modem.screen import chain
from physics.modem import screen
from physics.math.e8 import neg
from physics.math.counts import RANK

Poly = list[tuple[float, float]]


def hidden(v: Sequence[int]) -> tuple[float, float]:
    """The part of a lattice vector in V_(5,2), orthonormal coordinates."""
    return screen.project_window(np.asarray(v, dtype=np.float64))[0]


def _hull(pts: list[tuple[float, float]]) -> Poly:
    p = sorted(set((round(x, 12), round(y, 12)) for x, y in pts))

    def cross(o: tuple[float, float], a: tuple[float, float], b: tuple[float, float]) -> float:
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lo: Poly = []
    for q in p:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], q) <= 1e-12:
            lo.pop()
        lo.append(q)
    up: Poly = []
    for q in reversed(p):
        while len(up) >= 2 and cross(up[-2], up[-1], q) <= 1e-12:
            up.pop()
        up.append(q)
    return lo[:-1] + up[:-1]


def window() -> Poly:
    """A4's Voronoi cell projected onto V_(5,2): the hull of the hidden parts of sums of 1..4 of the five chronons."""
    five = screen.five_chi()
    corners = []
    for k in range(1, 5):
        for S in itertools.combinations(five, k):
            corners.append(hidden([sum(c) for c in zip(*S)]))
    return _hull(corners)


def area(P: Poly) -> float:
    return 0.5 * abs(sum(P[i][0] * P[i - 1][1] - P[i - 1][0] * P[i][1] for i in range(len(P))))


def _clip(P: Poly, Q: Poly) -> Poly:
    """P cut by the convex polygon Q (both counter-clockwise)."""
    out = P
    for i in range(len(Q)):
        a, b = Q[i - 1], Q[i]
        inp, out = out, []
        if not inp:
            break

        def inside(p: tuple[float, float]) -> bool:
            return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0]) >= -1e-13

        def crossing(p: tuple[float, float], q: tuple[float, float]) -> tuple[float, float]:
            x1, y1, x2, y2 = p[0], p[1], q[0], q[1]
            dx, dy = b[0] - a[0], b[1] - a[1]
            den = (x2 - x1) * dy - (y2 - y1) * dx
            t = ((a[0] - x1) * dy - (a[1] - y1) * dx) / den
            return (x1 + t * (x2 - x1), y1 + t * (y2 - y1))
        for j in range(len(inp)):
            cur, prev = inp[j], inp[j - 1]
            if inside(cur):
                if not inside(prev):
                    out.append(crossing(prev, cur))
                out.append(cur)
            elif inside(prev):
                out.append(crossing(prev, cur))
    return out


def shown_share(offsets: Sequence[Sequence[int]], W: Poly | None = None) -> float:
    """Share of shown holons x at which x + o is shown for every offset o: |W cap (W - h(o_1)) cap ...| / |W|."""
    W = window() if W is None else W
    P = W
    for o in offsets:
        hx, hy = hidden(o)
        P = _clip(P, [(x - hx, y - hy) for x, y in W])
        if len(P) < 3:
            return 0.0
    return area(P) / area(W)


def _inside_poly(p: Sequence[float], poly: Sequence[Sequence[float]]) -> bool:
    n = len(poly)
    cross = [(poly[(i + 1) % n][0] - poly[i][0]) * (p[1] - poly[i][1])
             - (poly[(i + 1) % n][1] - poly[i][1]) * (p[0] - poly[i][0]) for i in range(n)]
    return all(c >= -1e-12 for c in cross) or all(c <= 1e-12 for c in cross)


def is_shown(v: Sequence[int], W: Poly | None = None) -> bool:
    """A lattice vector's holon is shown on the screen when its hidden part lies in the window."""
    return _inside_poly(hidden(v), window() if W is None else W)


def patch(radius: float) -> dict[str, Any]:
    """The screen within a disc of the given radius about one holon: the shown A4 holons (x on V_(5,1), shown when
    their hidden part lies in the window), the edges between them of the three lengths d/phi, d, phi d (d the most
    common nearest distance near the centre), the window's ten vertices and its 30 corners (the sums of 1 to 4 of the
    day's five chronons, in V_(5,2)). The same patch the paper's figure draws (paper/figures/make_screen.py)."""
    from physics.math import alphabet, e8
    from physics.math.e8 import bracket
    basis = np.array(screen.a4_basis(), dtype=np.int64)
    gram = basis @ e8.CARTAN @ basis.T
    coeffs = np.array(bracket.lattice_vectors_up_to(radius ** 2 + 2.5, gram), dtype=np.int64)  # number: a search margin above R squared, so no lattice vector the window shows is missed; the patch is cut by its projection below
    pts = coeffs @ basis
    xy_all = np.array([screen.project_screen(p) for p in pts], dtype=float)
    hid_all = np.array([hidden(p) for p in pts], dtype=float)
    win = window()
    keep = np.array([_inside_poly(h, win) for h in hid_all]) & (np.linalg.norm(xy_all, axis=1) <= radius + 1e-9)
    xy = xy_all[keep]
    xy = xy[sorted(range(len(xy)), key=lambda i: (round(float(xy[i, 0]), 8), round(float(xy[i, 1]), 8)))]
    dmat = np.linalg.norm(xy[:, None, :] - xy[None, :, :], axis=2)
    np.fill_diagonal(dmat, np.inf)
    inner_nearest = np.round(dmat[np.linalg.norm(xy, axis=1) < radius * 0.5].min(axis=1), 6)
    vals, counts_ = np.unique(inner_nearest, return_counts=True)
    d_edge = float(vals[np.argmax(counts_)])
    phi = alphabet.phi()
    lengths = (d_edge / phi, d_edge, d_edge * phi)
    edges = [[i, j, kind] for i in range(len(xy)) for j in range(i + 1, len(xy))
             for kind, target in enumerate(lengths) if abs(float(dmat[i, j]) - target) < 1e-5]
    corners = [list(hidden([sum(c) for c in zip(*comb)]))
               for k in range(1, 5) for comb in itertools.combinations(screen.five_chi(), k)]
    rho = area(win) / (2 * phi - 1)   # sqrt 5 = 2 phi - 1
    return {"radius": float(radius), "density": float(rho), "expected_count": float(rho * alphabet.half_turn() * radius ** 2),
            "count": int(len(xy)), "edge_length": d_edge, "edge_lengths": [float(v) for v in lengths],
            "points": [[float(x), float(y)] for x, y in xy], "edges": edges,
            "window_vertices": [[float(x), float(y)] for x, y in win], "window_corners": corners}


def loops() -> list[dict[str, Any]]:
    """The electron's shortest mass loops (run 2271): the holons each passes, as offsets from its start."""
    out: list[dict[str, Any]] = []
    for gen, eL, ec in chain.electrons():
        for path in chain.chains(eL, neg(ec), 3):
            offs = [eL]
            for c in path[:-1]:
                offs.append(tuple(a + b for a, b in zip(offs[-1], c)))
            out.append({"gen": gen, "L": len(path), "offsets": offs, "weight": chain.chain_weight(eL, path)})
    return out


def ring_shares(n: int = 200_000, seed: int = 0) -> dict[tuple[int, int], float]:  # number: the sample size of a numerical average, numerics not physics
    """How often a shown holon shows k of its five chronons' ends and j of their opposites' (uniform in the window)."""
    W = window()
    rng = np.random.default_rng(seed)
    xs, ys = zip(*W)
    pts = rng.uniform([min(xs), min(ys)], [max(xs), max(ys)], size=(4 * n, 2))

    def inside(P: Poly, q: NDArrayF) -> NDArrayB:
        ok = np.ones(len(q), dtype=bool)
        for i in range(len(P)):
            a, b = P[i - 1], P[i]
            ok &= (b[0] - a[0]) * (q[:, 1] - a[1]) - (b[1] - a[1]) * (q[:, 0] - a[0]) >= 0
        return ok
    pts = pts[inside(W, pts)][:n]
    five = [hidden(h) for h in screen.five_chi()]
    plus = sum(inside(W, pts + np.array(h)).astype(int) for h in five)
    minus = sum(inside(W, pts - np.array(h)).astype(int) for h in five)
    out: dict[tuple[int, int], float] = {}
    for a, b in zip(plus, minus):
        out[(int(a), int(b))] = out.get((int(a), int(b)), 0) + 1 / len(pts)
    return out


NDArrayF = Any
NDArrayB = Any
_ = math


class Holons:
    """Chronons moving on the screen, an engine for modem.modulation.loop (run 2409). A chronon sits at a lattice point x
    (a holon) and is an edge to x + alpha; on a tick it crosses its edge and turns, alpha -> w alpha. Three rules for
    when it crosses, all kept ('the obvious one or all'):
        'bit'     on the ticks it carries a bit, <w alpha, theta> != 0 (the default: a tick moves only with a bit)
        'signed'  by the bit's sign, x -> x + <w alpha, theta> alpha
        'every'   on every tick; a day's move is then 30 P_1 alpha, its steady part (hypercharge)
    The net only ticks (run 2743): two chronons on one holon are found, and act, in the modem (modem.screen.quasicrystal_meetings).
    """

    RULES = ("bit", "signed", "every")

    def __init__(self, roots: Sequence[Sequence[int]], places: Sequence[Sequence[int]] | None = None,
                 rule: str = "bit") -> None:
        from physics.math import e8
        from physics.machine import tick
        assert rule in self.RULES, rule
        self.w = tick.tick_matrix()
        self.theta = e8.THETA
        self.rule = rule
        self.roots = [tuple(int(v) for v in r) for r in roots]
        self.x = [tuple(int(v) for v in p) for p in (places or [(0,) * RANK] * len(self.roots))]
        self.t = 0

    def advance(self) -> None:
        """One tick: every chronon crosses its edge by the rule and turns."""
        from physics.math import e8
        new_x, new_r = [], []
        for x, a in zip(self.x, self.roots):
            wa = e8.act(self.w, a)
            g = e8.inner(wa, self.theta)
            k = {"bit": int(g != 0), "signed": g, "every": 1}[self.rule]
            new_x.append(tuple(xi + k * ai for xi, ai in zip(x, a)))
            new_r.append(wa)
        self.x, self.roots = new_x, new_r

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            self.advance()
            self.t += 1

    def spread(self) -> int:
        """The largest squared distance (E8's form) between two of the chronons' holons."""
        from physics.math import e8
        d = 0
        for i in range(len(self.x)):
            for j in range(i + 1, len(self.x)):
                v = tuple(a - b for a, b in zip(self.x[i], self.x[j]))
                d = max(d, e8.inner(v, v))
        return d


# ---- C, P and the reversal of the screen's state (run 2720) --------------------------------------------------------
# A state is (the holons x, the roots alpha), one entry a chronon. The reversal derived by hand (run 2720): a step is
# the hop (x, alpha) -> (x + k(w alpha) alpha, w alpha) then the meetings M (the modem's); with Theta0 = (x -> s c w x, alpha -> c
# alpha), c an inverter (c w c = w^-1), Theta0 hop Theta0 = hop^-1 when k(c alpha) c w alpha = -k(w alpha) s c w alpha,
# and the reversal of the step is Theta0 M (the meeting on the tick's boundary).

HolonState = tuple[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]]


def conjugate_state(s: HolonState) -> HolonState:
    """C: every root to its opposite; holons kept."""
    return s[0], tuple(tuple(-v for v in a) for a in s[1])


def invert_state(s: HolonState) -> HolonState:
    """P: every holon through the centre, x -> -x; roots kept."""
    return tuple(tuple(-v for v in x) for x in s[0]), s[1]


def reverse_state(s: HolonState, c: Any, sign: int, rule: str = "bit") -> HolonState:
    """The reversal of the free net: x -> sign c w x and alpha -> c alpha (with meetings the modem's
    holon_meetings.reverse_state applies the boundary meeting first)."""
    from physics.machine import tick
    x, roots = s
    M = sign * (np.asarray(c, dtype=np.int64) @ tick.tick_matrix())
    cc = np.asarray(c, dtype=np.int64)
    return (tuple(tuple(int(v) for v in M @ np.array(p, dtype=np.int64)) for p in x),
            tuple(tuple(int(v) for v in cc @ np.array(a, dtype=np.int64)) for a in roots))
