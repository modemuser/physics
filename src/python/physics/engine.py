"""The plate engine: a plate of E8 pixels, stepped exactly, at three resolutions.

Purely physical: the roots, the tick W and theta come from this package (e8, tick); the rule is the hop of
run 2139 (CRY-1812; CRY-1657, CRY-1057):

    chronon (x, alpha)  ->  (x + g(alpha) n_j,  W alpha),     g(alpha) = <W alpha, theta>,   j = t mod 4

x lives on the four null links (Z^4, three of space and one of time); the plate is its image under a layout pi that
lays the four links on the four plate directions (a put-in; three layouts, as in run 2139).  This is the dots-only
hop: chronons do not act on each other.

Three resolutions, each exact for what it keeps:
  tick    one tick at a time (step, unstep): every chronon, its root and its place on the links.
  period  sixty ticks at once (jump): the same state as sixty ticks, from a table; the roots come back to themselves.
  field   five counts a pixel, rho_sigma(x), sigma = <alpha, u2> in {-2..2}; sixty ticks move rho_sigma by its drift:
              rho_sigma(x, t + 60) = rho_sigma(x - d_sigma, t),        continuum:  d rho/dt + v_sigma . grad rho = 0
          exact at whole periods; it forgets which of a class's roots sits at a pixel.
"""
from __future__ import annotations

import os
import sys

import numpy as np

from physics import e8, tick

R = np.array(e8.ROOTS, dtype=np.int64)
C = np.array(e8.CARTAN, dtype=np.int64)
_W = tick.tick_matrix()
WPERM = np.array([e8.INDEX[tuple(int(v) for v in _W @ R[i])] for i in range(240)], dtype=np.int16)
WINV = np.argsort(WPERM).astype(np.int16)
_G0 = R @ (np.array(e8.THETA, dtype=np.int64) @ C)             # <alpha, theta>
HOP = _G0[WPERM].astype(np.int32)                             # g(alpha) = <W alpha, theta>
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)       # W u2 = -u2 (CRY-1635)
SIGMA = (R @ C @ U2).astype(np.int32)                         # <alpha, u2>: -2..2 on 1, 56, 126, 56, 1 roots
SPACE2 = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=np.int64)   # twice the links' space parts
LAYOUTS = {'i': np.array([[1, 0], [0, 1], [-1, 0], [0, -1]]),
           'ii': np.array([[1, 0], [-1, 0], [0, 1], [0, -1]]),
           'iii': np.array([[1, 0], [0, 1], [0, -1], [-1, 0]])}
RINGS = tick.rings()
RING_OF = np.zeros(240, dtype=np.int16)
for _k, _ring in enumerate(RINGS):
    for _r in _ring:
        RING_OF[e8.INDEX[tuple(_r)]] = _k


def _period_tables():
    """D60[p][a]: the move on the links of a chronon with root a over sixty ticks starting at a tick t = p mod 4."""
    out = np.zeros((4, 240, 4), dtype=np.int32)
    for p in range(4):
        root = np.arange(240)
        for s in range(60):
            out[p, np.arange(240), (p + s) % 4] += HOP[root]
            root = WPERM[root]
        assert (root == np.arange(240)).all()
    return out


D60 = _period_tables()


class Plate:
    """Chronons on an L x L periodic plate.  c: place on the four links (N, 4); root: index of the root (N,)."""

    def __init__(self, L: int = 256, layout: str = 'ii'):
        self.L, self.layout, self.t = L, layout, 0
        self.c = np.zeros((0, 4), dtype=np.int32)
        self.root = np.zeros(0, dtype=np.int16)
        self.origin = np.zeros((0, 2), dtype=np.int32)       # the pixel a chronon started on
        self.meet, self.met = False, (0, 0, 0)               # meetings on an empty plate (a put-in); last tick's counts
        self.track = False                                   # keep the meeting log and every tick's places
        self.log, self.hist = [], []
        self.nmeet, self._sgn = None, 1                      # how many turning meetings each chronon has had
        self.on = None                                       # for meet = 'fuse': False once a chronon is back in the vacuum
        self.hid = None                                      # hidden roots, only for meet = 'light'

    # -- starts -----------------------------------------------------------------------------------------------
    def add(self, pixels, roots):
        pixels = np.asarray(pixels, dtype=np.int32).reshape(-1, 2)
        roots = np.asarray(roots, dtype=np.int16).reshape(-1)
        self.origin = np.vstack([self.origin, pixels])
        self.root = np.concatenate([self.root, roots])
        self.c = np.vstack([self.c, np.zeros((len(roots), 4), dtype=np.int32)])

    def add_source(self, pixel):
        """All 240 roots at one pixel."""
        self.add(np.tile(np.asarray(pixel), (240, 1)), np.arange(240))

    def add_gas(self, n: int, seed: int = 1):
        rng = np.random.default_rng(seed)
        self.add(rng.integers(0, self.L, (n, 2)), rng.integers(0, 240, n))

    def add_disc(self, centre, radius: int, seed: int = 1, per_pixel: int = 4):
        rng = np.random.default_rng(seed)
        y, x = np.mgrid[-radius:radius + 1, -radius:radius + 1]
        keep = x * x + y * y <= radius * radius
        pix = np.stack([x[keep] + centre[0], y[keep] + centre[1]], 1)
        pix = np.repeat(pix, per_pixel, 0)
        self.add(pix, rng.integers(0, 240, len(pix)))

    # -- the three resolutions ----------------------------------------------------------------------------------
    def step(self, n: int = 1):
        for _ in range(n):
            self._sgn = 1
            if self.meet == 'light':                     # this meeting comes before the hop, so the lights part at once
                self._meeting(self.track)
            self.c[:, self.t % 4] += HOP[self.root] if self.on is None else HOP[self.root] * self.on
            self.root = WPERM[self.root]
            self.t += 1
            if self.meet and self.meet != 'light':
                self._meeting(self.track)
            if self.track:
                self.hist.append((self.t, self.places().copy(), self.sigma().astype(np.int8)))

    def unstep(self, n: int = 1):
        for _ in range(n):
            self._sgn = -1
            if self.track:
                while self.hist and self.hist[-1][0] >= self.t:
                    self.hist.pop()
                while self.log and self.log[-1][0] >= self.t:
                    self.log.pop()
            if self.meet == 'fuse':
                self._unfuse()
            elif self.meet and self.meet != 'light':
                self._meeting(False)                     # a meeting done twice gives back what went in
            self.t -= 1
            self.root = WINV[self.root]
            self.c[:, self.t % 4] -= HOP[self.root] if self.on is None else HOP[self.root] * self.on
            if self.meet == 'light':
                self._meeting(False)
                while self.log and self.log[-1][0] >= self.t:
                    self.log.pop()

    def _meeting(self, log: bool = False):
        """Two chronons on one pixel at one tick meet (exactly two: our ruling for run 2133).  Both act at once:
        their meeting makes a root c (the sum for product -1, the difference for +1; CRY-1579) and both are reflected
        in it:      <a,b> = -1:  (a, b) -> (-b, -a)        <a,b> = +1:  (a, b) -> (b, a)        else: they pass.
        Symmetric, simultaneous, and an involution (the new pair has the same product and the same c up to sign)."""
        p = self.pixels()
        pid = p[:, 1].astype(np.int64) * self.L + p[:, 0]
        if self.meet == 'fuse':
            if self.on is None or len(self.on) != len(self.root):
                n = len(self.root)
                self.on, self.hid = np.ones(n, dtype=bool), self.root.copy()
                self.off_t, self.mate = np.full(n, -1, dtype=np.int64), np.full(n, -1, dtype=np.int64)
            pid = np.where(self.on, pid, -1 - np.arange(len(pid)))           # one back in the vacuum meets nothing
        order = np.argsort(pid, kind='stable')
        sp = pid[order]
        same = sp[1:] == sp[:-1]                                             # same[i]: i and i + 1 share a pixel
        first = same.copy()
        first[1:] &= ~same[:-1]                                              # no third before
        first[:-1] &= ~same[1:]                                              # no third after
        i = np.nonzero(first)[0]
        ia, ib = order[i], order[i + 1]
        ra, rb = self.root[ia], self.root[ib]
        pr = PROD[ra, rb]
        if self.meet == 'fuse':
            # Two become one (a put-in): when the two add to a root that carries one wave only (the A1, A2, A4 of
            # CRY-973), one takes the sum and the other goes back to the vacuum, the empty pixel.  Both keep, hidden,
            # what they were, with the tick of the meeting, so a step back splits the sum again.
            c = REFL[rb, ra]                                                 # a + b where <a,b> = -1
            minus = (pr == -1) & (PURE[c] > 0)
            plus = np.zeros_like(minus)
            pr = np.where(minus, -1, 0)
            i1, i2 = ia[minus], ib[minus]
            self.hid[i1], self.hid[i2] = at_tick_zero(ra[minus], self.t), at_tick_zero(rb[minus], self.t)
            self.root[i1], self.on[i2], self.off_t[i2], self.mate[i2] = c[minus], False, self.t, i1
            self.met = (int(minus.sum()), 0, int(len(i)))
            self._count(i1, i2)
            if log and minus.any():
                self.log.append((self.t, self.places()[i1].copy(), ra[minus].copy(), rb[minus].copy(), pr[minus].copy(),
                                 c[minus].copy(), np.full(int(minus.sum()), -1)))
            return
        if self.meet == 'light':
            # Annihilation in one event (a put-in).  Each chronon has a second, hidden root (kept in the tick-0 frame):
            # what it turns into.  Matter starts with light hidden: -u2 or +u2 by the sign of its charge.  When the two
            # on a pixel are opposite in both, a = -b and hidden a = -hidden b, each shows its hidden root and hides the
            # shown one:  (e ; u2), (-e ; -u2)  ->  (u2 ; e), (-u2 ; -e).  The sum stays 0; done twice it is undone, so
            # two lights that meet head on give the pair back.
            if self.hid is None or len(self.hid) != len(self.root):
                r0 = at_tick_zero(self.root, self.t)
                self.hid = np.where(np.abs(SIGMA[r0]) == 2, r0, np.where(_SIGN[r0] > 0, U2NEG, U2POS)).astype(self.root.dtype)
            ha, hb = self.hid[ia], self.hid[ib]
            a0 = at_tick_zero(ra, self.t)
            lit = np.where(np.abs(SIGMA[a0]) == 2, a0, ha)                       # the light of the two, shown or hidden
            minus = ((rb == NEG[ra]) & (hb == NEG[ha]) & (np.abs(SIGMA[ha]) + np.abs(SIGMA[a0]) == 2)
                     & (HOP[WPOW[self.t % 30][lit]] != 0))                       # only on a tick on which light hops
            plus = np.zeros_like(minus)
            pr = np.where(minus, -1, 0)
            w = WPOW[self.t % 30]
            self.root[ia[minus]], self.hid[ia[minus]] = w[ha[minus]], at_tick_zero(ra[minus], self.t)
            self.root[ib[minus]], self.hid[ib[minus]] = w[hb[minus]], at_tick_zero(rb[minus], self.t)
        elif self.meet == 'pass':
            # Passing the bit (a put-in): the two arrived on opposite bits, <a,theta> = -<b,theta> = g != 0, and the
            # bit's root goes from one to the other:  (a, b) -> (a - g theta, b + g theta) = (s_theta a, s_theta b).
            # a + b is kept, so every additive count is (charge, day sum, drift); an involution with the same condition.
            ga, gb = BIT[ra], BIT[rb]
            minus = (ga + gb == 0) & (ga != 0) & (np.abs(ga) == 1)
            plus = np.zeros_like(minus)
            pr = np.where(minus, -1, 0)
            self.root[ia[minus]], self.root[ib[minus]] = REFL[THETA, ra[minus]], REFL[THETA, rb[minus]]
        else:
            minus, plus = pr == -1, pr == 1
            self.root[ia[minus]], self.root[ib[minus]] = NEG[rb[minus]], NEG[ra[minus]]
            self.root[ia[plus]], self.root[ib[plus]] = rb[plus], ra[plus]
        self.met = (int(minus.sum()), int(plus.sum()), int(len(i)))          # turned, exchanged, pairs on a pixel
        self._count(ia[minus], ib[minus])
        if log and (minus.any() or plus.any()):
            k = minus | plus
            self.log.append((self.t, self.places()[ia[k]].copy(), ra[k].copy(), rb[k].copy(), pr[k].copy(),
                             self.root[ia[k]].copy(), self.root[ib[k]].copy()))

    def _count(self, i, j):
        if self.nmeet is None or len(self.nmeet) != len(self.root):
            self.nmeet = np.zeros(len(self.root), dtype=np.int64)
        np.add.at(self.nmeet, i, self._sgn)
        np.add.at(self.nmeet, j, self._sgn)

    def _unfuse(self):
        j = np.nonzero(self.off_t == self.t)[0] if self.on is not None else []
        self.met = (len(j), 0, 0)
        if len(j):
            i, w = self.mate[j], WPOW[self.t % 30]
            self.root[i], self.root[j] = w[self.hid[i]], w[self.hid[j]]
            self.on[j], self.off_t[j] = True, -1
            self._count(i, j)

    def places(self):
        """Every chronon's place on the plate, not wrapped round (for histories)."""
        return self.origin + self.c @ LAYOUTS[self.layout].astype(np.int32)

    def jump(self, periods: int = 1):
        """Sixty ticks at once, forward or back; the same state as sixty steps (free hop only)."""
        assert not self.meet, 'with meetings every tick must be stepped'
        self.c += periods * D60[self.t % 4][self.root]
        self.t += 60 * periods

    # -- what is seen -------------------------------------------------------------------------------------------
    def pixels(self):
        return self.places() % self.L

    def lifted(self):
        """(T; x, y, z) of every chronon: lattice time and the three space coordinates, from the start's pixel.
        The start is flat: the plate's own two directions carry the origin, the dropped ones start at 0."""
        xyz = (self.c @ SPACE2) / 2.0
        T = self.c.sum(1)
        return T, xyz

    def sigma(self):
        """The label a view keeps: (-1)^t <root, u2> (run 2141)."""
        s = SIGMA[self.root]
        return -s if self.t % 2 else s

    def class_counts(self):
        """rho[s + 2, y, x]: chronons of each of the five classes at each pixel."""
        p = self.pixels()
        cls = self.sigma() + 2
        if self.meet == 'fuse':
            cls = np.where(PURE[self.root] > 0, 4, cls)                      # one wave only: drawn in the last colour
        idx = cls * self.L * self.L + p[:, 1] * self.L + p[:, 0]
        if self.on is not None:
            idx = idx[self.on]
        return np.bincount(idx, minlength=5 * self.L * self.L).reshape(5, self.L, self.L)

    def ring_counts(self):
        return np.bincount(RING_OF[self.root], minlength=len(RINGS))


class Field:
    """The field resolution: five counts a pixel and their drift, a whole period at a time."""

    def __init__(self, plate: Plate):
        assert plate.t % 60 == 0, 'the field is exact at whole periods'
        self.L, self.layout, self.t = plate.L, plate.layout, plate.t
        self.rho = plate.class_counts()
        lay = LAYOUTS[self.layout].astype(np.int64)
        self.drift = np.zeros((5, 2), dtype=np.int64)        # pixels a period, for sigma = -2..2
        for s in range(-2, 3):
            a = int(np.nonzero(SIGMA == s)[0][0])
            self.drift[s + 2] = D60[0][a] @ lay
            assert all((D60[0][b] @ lay == self.drift[s + 2]).all() for b in np.nonzero(SIGMA == s)[0])   # t = 0 mod 4 here

    def jump(self, periods: int = 1):
        for k in range(5):
            dx, dy = (int(v) for v in periods * self.drift[k])
            if dx or dy:
                self.rho[k] = np.roll(self.rho[k], shift=(dy, dx), axis=(0, 1))
        self.t += 60 * periods

    def class_counts(self):
        return self.rho


# -- pictures -----------------------------------------------------------------------------------------------------
_COL = np.array([[95, 105, 190], [70, 200, 235], [150, 150, 150], [255, 170, 60], [190, 100, 95]], dtype=np.float64)


def brightness_scale(rho):
    """The count shown at full brightness; taken once at a scene's start so the picture does not flicker."""
    w = np.log1p(rho.astype(np.float64))
    lit = w[w > 0]
    return max(float(np.percentile(lit, 99.5)) if lit.size else 1.0, 1e-9)       # a few pile-ups must not dim the rest


def picture(rho, gain: float = 1.0, top: float | None = None):
    """Five class counts a pixel to an RGBA image (H, W, 4), uint8: cool for sigma < 0, grey for 0, warm for > 0."""
    w = np.log1p(rho.astype(np.float64))
    if top is None:
        top = brightness_scale(rho)
    w = np.where(w > 0, np.clip(gain * (0.25 + 0.75 * w / top), 0, 1), 0.0)     # every occupied pixel is visible
    rgb = np.clip(np.tensordot(w, _COL, axes=([0], [0])), 0, 255)
    out = np.empty(rgb.shape[:2] + (4,), dtype=np.uint8)
    out[..., :3] = rgb
    out[..., 3] = 255
    return out


def lifted_picture(plate: Plate, size: int, az: float, el: float, colour: str = 'sigma', gain: float = 1.0):
    """The chronons at their lifted places, seen from an angle: the plate's two directions and the dropped space axis
    (lattice time as colour when colour = 'time').  An orthographic view; no modem in it."""
    T, xyz = plate.lifted()
    lay = LAYOUTS[plate.layout]
    # the plate's own position (with the start's pixel) for the two kept directions, the lifted place for the third
    p = plate.origin + plate.c @ lay.astype(np.int32)
    drop = {'i': 1, 'ii': 0, 'iii': 2}[plate.layout]
    pts = np.stack([p[:, 0] - plate.L / 2, p[:, 1] - plate.L / 2, xyz[:, drop]], 1)
    ca, sa, ce, se = np.cos(az), np.sin(az), np.cos(el), np.sin(el)
    x1 = ca * pts[:, 0] + sa * pts[:, 1]
    y1 = -sa * pts[:, 0] + ca * pts[:, 1]
    u = x1
    v = ce * y1 - se * pts[:, 2]
    scale = size / (1.6 * plate.L)
    iu = np.round(u * scale + size / 2).astype(np.int64)
    iv = np.round(v * scale + size / 2).astype(np.int64)
    ok = (iu >= 0) & (iu < size) & (iv >= 0) & (iv < size)
    if colour == 'time':
        span = max(int(np.abs(T).max()), 1)
        k = np.clip(np.round(2 + 2 * T / span), 0, 4).astype(np.int64)
    else:
        k = plate.sigma() + 2
    idx = k[ok] * size * size + iv[ok] * size + iu[ok]
    rho = np.bincount(idx, minlength=5 * size * size).reshape(5, size, size)
    return picture(rho, gain)


WPOW = np.zeros((30, 240), dtype=np.int16)
WPOW[0] = np.arange(240)
for _t in range(1, 30):
    WPOW[_t] = WPERM[WPOW[_t - 1]]


def roots_of(kind: str, generation=None):
    """Root indices of a kind in core's old labels (the default labelling), e.g. roots_of('e', 1)."""
    from physics import labels
    out = []
    for i, r in enumerate(e8.ROOTS):
        lab = labels.old_label(r)
        if lab.kind == kind and (generation is None or lab.generation == generation):
            out.append(i)
    return out


# -- pixels that act on each other: the one-way reflection (run 2142, arm B; a put-in, not from the records) -------
PROD = (R @ C @ R.T).astype(np.int32)                         # <a, b>
REFL = np.array([[e8.INDEX[tuple(int(v) for v in R[a] - PROD[a, b] * R[b])] for a in range(240)] for b in range(240)],
                dtype=np.int16)                               # REFL[b, a] = index of s_b(a)
NEG = np.array([e8.INDEX[tuple(int(-v) for v in r)] for r in R], dtype=np.int16)


def _palette():
    """A colour for each root; a root and its opposite share a hue (one chronon), the opposite is darker."""
    import colorsys
    line = np.minimum(np.arange(240), NEG)
    ids = {v: k for k, v in enumerate(sorted(set(line.tolist())))}
    pal = np.zeros((240, 3), dtype=np.uint8)
    for a in range(240):
        k = ids[int(line[a])]
        h = (k * 0.6180339887) % 1.0
        r, g, b = colorsys.hsv_to_rgb(h, 0.75, 1.0 if a == line[a] else 0.55)
        pal[a] = (int(255 * r), int(255 * g), int(255 * b))
    return pal


PALETTE = _palette()


class Mirror:
    """One root a pixel.  Each tick the plate is cut into pairs along one direction (k = t mod 4: axis 0 even, axis 1
    even, axis 0 odd, axis 1 odd); in each pair the neighbour on the + side acts and stays, the other is reflected in it:

        (a, b)  ->  (s_b(a), b),      s_b(a) = a - <a, b> b

    Done twice it gives back what went in, so unstep is the same event at the tick before.  A twin plate that differs
    in one pixel can be carried along, to show how a change spreads."""

    def __init__(self, L: int = 256, bits: bool = False):
        self.L, self.t, self.bits = L, 0, bits
        self.S = np.zeros((L, L), dtype=np.int16)
        self.twin = None
        self.base, self.marks = 0, []                    # the plate's own root and marked roots, as they were at tick 0

    def uniform(self, a: int = 0):
        self.S[:] = a
        self.base = int(a)

    def put(self, pixel, root: int, mark: bool = True):
        self.S[pixel[1], pixel[0]] = root
        if mark and root not in self.marks:
            self.marks.append(int(root))

    def random(self, seed: int = 1):
        self.S = np.random.default_rng(seed).integers(0, 240, (self.L, self.L)).astype(np.int16)

    def seed(self, pixel, kind: int = -1):
        """Put at one pixel a root whose product with the pixel's own root is `kind` (+-1 spreads, 0 does not)."""
        a = int(self.S[pixel[1], pixel[0]])
        self.S[pixel[1], pixel[0]] = int(np.nonzero(PROD[a] == kind)[0][0])

    def make_twin(self, pixel):
        self.twin = self.S.copy()
        a = int(self.twin[pixel[1], pixel[0]])
        self.twin[pixel[1], pixel[0]] = int(np.nonzero(PROD[a] == -1)[0][0])

    def _pairs(self, t):
        k = t % 4
        c = np.arange(0 if k < 2 else 1, self.L, 2)
        o = np.arange(self.L)
        if k % 2 == 0:
            return np.ix_(c, o), np.ix_((c + 1) % self.L, o)
        return np.ix_(o, c), np.ix_(o, (c + 1) % self.L)

    def _event(self, t):
        tail, head = self._pairs(t)
        for S in (self.S, self.twin):
            if S is not None:
                h, a = S[head], S[tail]
                r = REFL[h, a]
                S[tail] = np.where(HOP[h] != 0, r, a) if self.bits else r      # bits: the neighbour acts when it carries a bit

    def _tick(self, perm):
        self.S = perm[self.S]
        if self.twin is not None:
            self.twin = perm[self.twin]

    def step(self, n: int = 1):
        for _ in range(n):
            self._event(self.t)
            if self.bits:
                self._tick(WPERM)                         # every pixel ticks: a -> W a
            self.t += 1

    def unstep(self, n: int = 1):
        for _ in range(n):
            self.t -= 1
            if self.bits:
                self._tick(WINV)
            self._event(self.t)

    def now(self, root: int) -> int:
        """Where the tick has carried a root of tick 0 by now (itself when the pixels do not tick)."""
        return int(WPOW[self.t % 30, root]) if self.bits else int(root)

    def picture(self, mode: str = 'roots', base: int | None = None):
        if mode == 'change' and self.twin is not None:
            rgb = (PALETTE[self.S] // 5).astype(np.uint8)
            rgb[self.S != self.twin] = (255, 255, 255)
        elif mode == 'seed':
            rgb = PALETTE[self.S].copy()
            b = self.now(self.base)
            rgb[(self.S == b) | (self.S == NEG[b])] = (10, 12, 16)              # the plate's own chronon: dark
            for m in self.marks:
                k = self.now(m)
                rgb[(self.S == k) | (self.S == NEG[k])] = (255, 255, 255)       # a marked chronon: white
        else:
            rgb = PALETTE[self.S]
        out = np.empty((self.L, self.L, 4), dtype=np.uint8)
        out[..., :3] = rgb
        out[..., 3] = 255
        return out


THETA = int(e8.INDEX[tuple(e8.THETA)])
BIT = (R @ C @ R[THETA]).astype(np.int32)                 # <a, theta>: the bit a chronon has just hopped on


_u = np.nonzero(np.abs(SIGMA) == 2)[0]
U2POS, U2NEG = int(_u[SIGMA[_u] == 2][0]), int(_u[SIGMA[_u] == -2][0])       # the two light-like roots, +-u2


def _sign_table():
    from physics import labels
    q = np.array([float(labels.old_label(r).charge) for r in e8.ROOTS])
    return np.where(q != 0, np.sign(q), np.where(np.arange(240) < NEG, 1, -1)).astype(np.int8)


_SIGN = _sign_table()                                    # the charge's sign; for neutral roots one of each opposite pair



def _pure_table():
    """PURE[a] = 2, 3 or 5 for a root whose thirty bits have that period and add to nought over the day: the roots of
    the A1, A2 and A4 the tick turns (CRY-973; 2, 6 and 20 roots), else 0."""
    g = np.array([BIT[WPOW[t]] for t in range(30)]).T
    out = np.zeros(240, dtype=np.int8)
    for a in range(240):
        if g[a].sum() == 0:
            for p in (2, 3, 5):
                if (np.roll(g[a], -p) == g[a]).all():
                    out[a] = p
                    break
    return out


PURE = _pure_table()


# -- histories: every meeting is a vertex, every chronon between meetings a line ---------------------------------------
def _label_tables():
    from physics import labels
    labs = [labels.old_label(r) for r in e8.ROOTS]
    kind = [lab.kind + (f' {abs(lab.generation)}' if lab.generation else '') for lab in labs]
    charge = np.array([float(lab.charge) for lab in labs])
    return kind, charge


KIND, CHARGE = _label_tables()
for _i in (U2POS, U2NEG):
    KIND[_i] = 'light'                                   # T = 0, half a pixel a tick; core's old label: Higgs_10_6
DAYSUM = np.array([tick.day_sum(r) for r in e8.ROOTS], dtype=np.int32)


def at_tick_zero(root, t):
    """The root a chronon's root was at tick 0, had it only ticked: W^(-t) root.  Kinds are read at this fixed phase
    (core's old labels), so a line keeps its name while the tick carries the root round its ring."""
    return WPOW[(-t) % 30][root]


def vertices(plate: Plate, top: int = 6):
    """The meetings so far, by what went in and what came out, with what each kind of vertex keeps."""
    from collections import Counter
    turn, swap = Counter(), 0
    for t, _, ra, rb, pr, rc, rd in plate.log:
        a0, b0 = at_tick_zero(ra, t), at_tick_zero(rb, t)
        c0, d0 = at_tick_zero(rc, t), at_tick_zero(rd, t)
        swap += int((pr == 1).sum())
        k = pr == -1
        for a, b, c, d in zip(a0[k].tolist(), b0[k].tolist(), c0[k].tolist(), np.where(rd[k] < 0, -1, d0[k]).tolist()):
            if d >= 0 and KIND[a] > KIND[b]:
                a, b, c, d = b, a, d, c
            turn[(a, b, c, d)] += 1
    rows, kept = [], 0
    for (a, b, c, d), n in turn.most_common():
        qin, qout = CHARGE[a] + CHARGE[b], CHARGE[c] + (CHARGE[d] if d >= 0 else 0)
        fin, fout = int(DAYSUM[a] + DAYSUM[b]), int(DAYSUM[c] + (DAYSUM[d] if d >= 0 else 0))
        if abs(qin - qout) < 1e-9:
            kept += n
        rows.append(dict(n=n, a=KIND[a], b=KIND[b], c=KIND[c] + (f' (period {PURE[c]})' if PURE[c] else ''),
                         d=KIND[d] if d >= 0 else 'the empty pixel', q_in=qin, q_out=qout,
                         f_in=fin, f_out=fout))
    total = sum(turn.values())
    return dict(turned=total, exchanged=swap, charge_kept=kept, rows=rows[:top])


def history_picture(plate: Plate, size: int = 480, gain: float = 1.0, ghost: Plate = None):
    """Place against tick: across, the place along the plate's drift diagonal; up, the tick.  Colours as the plate's;
    a white dot at every meeting that turned a pair."""
    if not plate.hist:
        return picture(np.zeros((5, size, size), dtype=np.int64), gain)
    d = np.array({'ii': (1, 1), 'iii': (1, -1), 'i': (1, 0)}[plate.layout])
    t0, t1 = plate.hist[0][0], plate.hist[-1][0]
    us = [h[1] @ d for h in plate.hist]
    gus = [h[1] @ d for h in ghost.hist] if ghost is not None else []      # the same start run without meetings
    lo, hi = min(int(u.min()) for u in us + gus), max(int(u.max()) for u in us + gus)
    nu, nt = min(size, max(hi - lo + 1, 8)), min(size, max(t1 - t0 + 1, 8))   # native where it fits, binned where not
    span_u, span_t = max(hi - lo, 1), max(t1 - t0, 1)
    plate.axes = dict(lo=lo, span_u=span_u, nu=nu, t0=t0, span_t=span_t, nt=nt)
    rho = np.zeros((5, nt, nu), dtype=np.int64)
    for (t, _, sg), u in zip(plate.hist, us):
        np.add.at(rho, (sg.astype(np.int64) + 2, ((t - t0) * (nt - 1)) // span_t, ((u - lo) * (nu - 1)) // span_u), 1)
    img = picture(rho, gain)
    for t, pl, ra, rb, pr, _c, _d in plate.log:
        k = pr == -1
        if k.any() and t0 <= t <= t1:
            img[((t - t0) * (nt - 1)) // span_t, ((pl[k] @ d - lo) * (nu - 1)) // span_u, :3] = 255
    for (t, _, _), u in zip(ghost.hist if ghost is not None else [], gus):
        if t0 <= t <= t1:
            r, c = ((t - t0) * (nt - 1)) // span_t, ((u - lo) * (nu - 1)) // span_u
            dark = img[r, c, :3].sum(-1) == 0
            img[r, c[dark], :3] = 70                                         # grey where the plate's own trail is not
    rows = (np.arange(size) * nt) // size
    cols = (np.arange(size) * nu) // size
    return np.ascontiguousarray(img[rows[::-1]][:, cols])                    # the first tick at the bottom


# -- the full hop (CRY-1657; run 2142 arm A, CRY-1815): from the records -----------------------------------------------
LOOP = np.array(e8.word((4, 2, 3, 5, 1, 6, 7, 8)), dtype=object)             # the eight reflections
THROW = (np.array(e8.THETA, dtype=np.int64) @ C).astype(object)              # <., theta>
TH8 = np.array(e8.THETA, dtype=object)


class FullHop:
    """A few chronons under the full hop, exact integers:  a1 = L a;  p = sum_(k != j) x_k - <a1, theta>;
    a <- a1 + p theta;  x_j <- x_j + p;  j = t mod 4.  The state a is a vector of E8's lattice, not always a root.
    With x = 0 the first tick is the dots-only hop.  Back is by the kept past (few chronons)."""

    def __init__(self):
        self.a, self.x, self.t, self.past = np.zeros((0, 8), dtype=object), np.zeros((0, 4), dtype=object), 0, []

    def add(self, root, x=(0, 0, 0, 0)):
        self.a = np.vstack([self.a, np.array([int(v) for v in R[root]], dtype=object)[None]])
        self.x = np.vstack([self.x, np.array([int(v) for v in x], dtype=object)[None]])

    def step(self, n=1):
        for _ in range(n):
            self.past.append((self.a.copy(), self.x.copy()))
            j = self.t % 4
            a1 = self.a @ LOOP.T
            p = self.x.sum(1) - self.x[:, j] - a1 @ THROW
            self.a = a1 + np.outer(p, TH8)
            self.x[:, j] = self.x[:, j] + p
            self.t += 1

    def unstep(self, n=1):
        for _ in range(min(n, len(self.past))):
            self.a, self.x = self.past.pop()
            self.t -= 1

    def track(self):
        """Every tick's link coordinates, the present one last: a list of (N, 4) arrays."""
        return [x for _, x in self.past] + [self.x]


def space_distance(x, origin=None):
    """|space part| of link coordinates x (N, 4), as floats; from origin (4,) if given."""
    d = x if origin is None else x - origin
    xyz = d @ SPACE2.astype(object)
    return np.array([float(sum(int(v) ** 2 for v in row)) ** 0.5 / 2 for row in xyz])


def plot_picture(series, size: int = 480, log: bool = False):
    """Lines against tick.  series: (rgb, values); log: log10(1 + |value|).  Returns the picture and the top value."""
    img = np.zeros((size, size, 4), dtype=np.uint8)
    img[..., 3] = 255
    f = (lambda y: np.log10(1 + np.abs(np.array(y, dtype=float)))) if log else (lambda y: np.array(y, dtype=float))
    ys = [f(y) for _, y in series if len(y) > 1]
    if not ys:
        return img, 0.0
    n = max(len(y) for y in ys)
    lo, hi = min(0.0, min(y.min() for y in ys)), max(y.max() for y in ys)
    hi = hi if hi > lo else lo + 1
    cols = np.arange(size) * (n - 1) / (size - 1)
    for (rgb, _), y in zip([sr for sr in series if len(sr[1]) > 1], ys):
        v = np.interp(cols, np.arange(len(y)), y, right=np.nan)
        r = np.clip(np.round((hi - np.nan_to_num(v, nan=lo)) / (hi - lo) * (size - 1)).astype(int), 0, size - 1)
        for c in range(size):
            if np.isnan(v[c]):
                break
            a, b = sorted((r[c - 1] if c else r[c], r[c]))
            img[a:b + 1, c, :3] = rgb
    return img, float(hi)


def radar(u0, v, U, T):
    """Radar time and distance of the event (U, T) for an observer on the straight line u = u0 + v t, with light at one
    unit of u a tick both ways: light leaves at t1, meets the event, is back at t2; time (t1 + t2) / 2, distance
    (t2 - t1) / 2.  The wobble of the paths within a period is left out."""
    sgn = 1.0 if U >= u0 + v * T else -1.0
    t1 = (U - u0 - sgn * T) / (v - sgn)
    t2 = (U - u0 + sgn * T) / (v + sgn)
    return (t1 + t2) / 2, (t2 - t1) / 2
