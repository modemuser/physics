"""226b: custom geometries for the exact mean (ball or cube box, several sinks with their own k).
Reuses lattice.mean_steady: k may be a per-world-cell array (k * m with m = matter mask)."""
from __future__ import annotations

import numpy as np

from lattice import Geometry


def make_geo(R: int, box: str = 'ball', bodies=()):
    """bodies: list of (center (cx,cy,cz), shape, size) with shape 'ball' (radius) or 'cube' (half-width).
    Returns (geo, body_masks) where body_masks[i] is a world-ordered boolean array."""
    geo = Geometry(R, -1.0)  # no matter yet
    if box == 'cube':
        inside = (np.abs(geo.X) <= R) & (np.abs(geo.Y) <= R) & (np.abs(geo.Z) <= R)
    else:
        inside = geo.r <= R
    geo.inside = inside
    geo.idx = np.flatnonzero(inside)
    geo.N = geo.idx.size
    geo.pos_of = -np.ones(geo.n ** 3, np.int64)
    geo.pos_of[geo.idx] = np.arange(geo.N)
    matter = np.zeros(geo.n ** 3, bool)
    masks = []
    for (cx, cy, cz), shape, size in bodies:
        dx, dy, dz = geo.X - cx, geo.Y - cy, geo.Z - cz
        if shape == 'ball':
            m = dx ** 2 + dy ** 2 + dz ** 2 <= size ** 2
        else:
            m = (np.abs(dx) <= size) & (np.abs(dy) <= size) & (np.abs(dz) <= size)
        m &= inside
        matter |= m
        masks.append(m[geo.idx])
    geo.matter = matter
    geo.vx = np.zeros(geo.n ** 3); geo.vy = np.zeros(geo.n ** 3)
    return geo, masks


def kfield(geo, masks, ks):
    k = np.zeros(geo.N)
    for m, kk in zip(masks, ks):
        k[m] = kk
    return k
