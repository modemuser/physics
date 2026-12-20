#!/usr/bin/env python3
"""The layered screen in three dimensions and time: its numbers, for the depth panel of the visuals page
(visuals/modem/build.py).

Every number is the package's (physics.modem.screen.layers; record ONE-458, run 2729): the patch is
layers.shown(RADIUS, toward=(0, 1)), the depth layers.depth_n, the screen and hidden coordinates layers.screen_xy and
layers.hidden_xy(layers.hidden_n), the windows layers.window, the edges and tiles layers.edges and layers.rhombi,
the tick layers.tick_on_n and the inflation layers.inflate (tools/test_layers_3d.py). The standalone page this tool
once wrote (sandbox/layered-screen.html) is gone since v0.2.1: the panel on the visuals page took its place.
"""
from __future__ import annotations

import json
import math
import os
import sys
from collections import Counter
from functools import lru_cache

import numpy as np

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics.modem.screen import layers as L  # noqa: E402

RADIUS = 16.0                 # the patch on the screen, in E8 units
RECORD = "ONE-458"
FIVE = L.FIVE


def _r(v: float) -> float:
    return round(float(v), 6) + 0.0


def _pair(p) -> list[float]:
    return [_r(p[0]), _r(p[1])]


def _angle(a, b) -> float:
    """the turn from a to b"""
    return math.atan2(a[0] * b[1] - a[1] * b[0], a[0] * b[0] + a[1] * b[1])


@lru_cache(maxsize=None)
def data(radius: float = RADIUS) -> dict:
    pts = [tuple(n) for n in L.shown(radius, (0, 1))]
    at = {n: i for i, n in enumerate(pts)}
    depth = [L.depth_n(n) for n in pts]
    count = Counter(depth)
    unit = [tuple(int(t == j) for t in range(FIVE)) for j in range(FIVE)]
    T = L.tick_on_n()
    ticked = [L.normal(tuple(int(v) for v in T @ np.array(n))) for n in pts]
    probe = unit[0]
    w_probe = L.normal(tuple(int(v) for v in T @ np.array(probe)))
    tick_to = [at.get(m, -1) for m in ticked]
    inflated = [L.inflate(n) for n in pts]
    sigma_to = [at.get(L.normal(tuple(-v for v in m)), -1) for m in inflated]      # Sigma(i) = the half turn of j
    image = [False] * len(pts)
    for m, j in zip(inflated, sigma_to):
        if j >= 0 and L.screen_norm(m) < radius ** 2:
            image[j] = True
    phi = float(L.Golden(0, 1))
    probe_h = L.hidden_xy(L.hidden_n(probe))
    return {
        "record": RECORD, "radius": radius, "a": _r(math.sqrt(float(L.screen_norm(probe)))), "phi": _r(phi),
        "n": [list(n) for n in pts],
        "xy": [_pair(L.screen_xy(n)) for n in pts],
        "k": depth,
        "h": [_pair(L.hidden_xy(L.hidden_n(n))) for n in pts],
        "counts": [count.get(k, 0) for k in range(FIVE)],
        "origin": {"xy": [0.0, 0.0], "h": [0.0, 0.0], "k": 0},
        "shadows": [_pair(L.screen_xy(u)) for u in unit],
        "edges": [list(e) for e in L.edges(pts)],
        "rhombi": [list(q) for q in L.rhombi(pts)],
        "windows": [[_pair(L.hidden_xy(p)) for p in L.window(k)] for k in range(FIVE)],
        "tick": {"angle": _r(_angle(L.screen_xy(probe), L.screen_xy(w_probe))),
                 "hidden_angle": _r(_angle(probe_h, L.hidden_xy(L.hidden_n(w_probe)))),
                 "to": tick_to, "kept": sum(1 for j in tick_to if j >= 0)},
        "sigma": {"scale": _r(math.hypot(*L.screen_xy(L.inflate(probe))) / math.hypot(*L.screen_xy(probe))),
                  "hidden_scale": _r(-math.hypot(*L.hidden_xy(L.hidden_n(L.inflate(probe)))) / math.hypot(*probe_h)),
                  "depth_times": next(t for t in range(FIVE)
                                      if all(L.depth_n(m) == t * k % FIVE for m, k in zip(inflated, depth))),
                  "to": sigma_to, "image": image, "images": sum(image)},
    }
