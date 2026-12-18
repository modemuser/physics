"""The raster engine: a raster of E8 pixels, stepped exactly, at three resolutions.

Purely physical: the roots, the tick w and theta come from this package (e8, tick); the rule is the hop of
run 2139 (CRY-1812; CRY-1657, CRY-1057):

    chronon (x, alpha)  ->  (x + g(alpha) n_j,  w alpha),     g(alpha) = <w alpha, theta>,   j = t mod 4

x lives on the four null links (Z^4, three of space and one of time); the raster is its image under a layout pi that
lays the four links on the four raster directions (a put-in; three layouts, as in run 2139).  This is the dots-only
hop: chronons do not act on each other.

Three resolutions, each exact for what it keeps:
  tick    one tick at a time (step, unstep): every chronon, its root and its place on the links.
  period  sixty ticks at once (jump): the same state as sixty ticks, from a table; the roots come back to themselves.
  field   five counts a pixel, rho_sigma(x), sigma = <alpha, u2> in {-2..2}; sixty ticks move rho_sigma by its drift:
              rho_sigma(x, t + 60) = rho_sigma(x - d_sigma, t),        continuum:  d rho/dt + v_sigma . grad rho = 0
          exact at whole periods; it forgets which of a class's roots sits at a pixel.
"""
from __future__ import annotations

from typing import Any, Sequence, overload

import numpy as np
from numpy.typing import NDArray

from physics.math import e8
from physics.math.counts import ROOT_COUNT
from physics.machine import tick
from physics.math.e8 import orbits
from physics.modem import day_sums
from physics.math.counts import RANK
from physics.observer.dictionary import names as dictionary  # the names only (sides.DEBTS)

R: NDArray[np.int64] = np.array(e8.ROOTS, dtype=np.int64)
C: NDArray[np.int64] = np.array(e8.CARTAN, dtype=np.int64)
_w: NDArray[np.int64] = np.array(tick.tick_matrix(), dtype=np.int64)
TICK_PERM: NDArray[np.int16] = np.array([e8.INDEX[tuple(int(v) for v in _w @ R[i])] for i in range(ROOT_COUNT)], dtype=np.int16)
TICK_INV: NDArray[np.int16] = np.empty(ROOT_COUNT, dtype=np.int16)
TICK_INV[TICK_PERM] = np.arange(ROOT_COUNT, dtype=np.int16)
_G0: NDArray[np.int64] = R @ (np.array(e8.THETA, dtype=np.int64) @ C)  # <alpha, theta>
HOP: NDArray[np.int32] = _G0[TICK_PERM].astype(np.int32)                    # g(alpha) = <w alpha, theta>
U2: NDArray[np.int64] = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)       # w u2 = -u2 (CRY-1635)
SIGMA: NDArray[np.int32] = (R @ C @ U2).astype(np.int32)                         # <alpha, u2>: -2..2 on 1, 56, 126, 56, 1 roots
SPACE2: NDArray[np.int64] = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=np.int64)   # twice the links' space parts
LAYOUTS: dict[str, NDArray[np.int64]] = {
    'i': np.array([[1, 0], [0, 1], [-1, 0], [0, -1]], dtype=np.int64),
    'ii': np.array([[1, 0], [-1, 0], [0, 1], [0, -1]], dtype=np.int64),
    'iii': np.array([[1, 0], [0, 1], [0, -1], [-1, 0]], dtype=np.int64),
}
RINGS = orbits(tick.tick_matrix())
RING_OF: NDArray[np.int16] = np.zeros(ROOT_COUNT, dtype=np.int16)
for _k, _ring in enumerate(RINGS):
    for _r in _ring:
        RING_OF[e8.INDEX[tuple(_r)]] = _k


def _vstack2_i32(a: NDArray[np.int32], b: NDArray[np.int32]) -> NDArray[np.int32]:
    ra, ca = int(a.shape[0]), int(a.shape[1])
    rb = int(b.shape[0])
    out = np.zeros((ra + rb, ca), dtype=np.int32)
    if ra:
        out[:ra, :] = a
    if rb:
        out[ra:, :] = b
    return out


def _concat1_i16(a: NDArray[np.int16], b: NDArray[np.int16]) -> NDArray[np.int16]:
    ra, rb = int(a.shape[0]), int(b.shape[0])
    out = np.zeros(ra + rb, dtype=np.int16)
    if ra:
        out[:ra] = a
    if rb:
        out[ra:] = b
    return out


def _where_mask_i32(cond: NDArray[np.bool_], yes: int | NDArray[np.int32], no: int | NDArray[np.int32]) -> NDArray[np.int32]:
    out = np.empty(cond.shape, dtype=np.int32)
    if isinstance(no, int):
        out[:] = no
    else:
        out[:] = no
    if isinstance(yes, int):
        out[cond] = yes
    else:
        out[cond] = yes[cond]
    return out


def _where_mask_i64(cond: NDArray[np.bool_], yes: NDArray[np.int64], no: NDArray[np.int64]) -> NDArray[np.int64]:
    out = no.copy()
    out[cond] = yes[cond]
    return out


def _where_mask_i16(cond: NDArray[np.bool_], yes: NDArray[np.int16], no: NDArray[np.int16]) -> NDArray[np.int16]:
    out = no.copy()
    out[cond] = yes[cond]
    return out


def _clip_f64(arr: NDArray[np.float64], lo: float, hi: float) -> NDArray[np.float64]:
    out = arr.copy()
    out[out < lo] = lo
    out[out > hi] = hi
    return out


def _period_tables() -> NDArray[np.int32]:
    """D60[p][a]: the move on the links of a chronon with root a over sixty ticks starting at a tick t = p mod 4."""
    out = np.zeros((4, ROOT_COUNT, 4), dtype=np.int32)
    for p in range(4):
        root = np.arange(ROOT_COUNT)
        for s in range(60):
            out[p, np.arange(ROOT_COUNT), (p + s) % 4] += HOP[root]
            root = TICK_PERM[root]
        assert bool((root == np.arange(ROOT_COUNT)).all())
    return out


D60: NDArray[np.int32] = _period_tables()


class Raster:
    """Chronons on an L x L periodic raster.  c: place on the four links (N, 4); root: index of the root (N,).

    The machine's raster only ticks (run 2743): nothing of it finds two chronons on one pixel or acts on them. The
    meetings are the modem's (modem.screen.raster_meetings.Raster adds them on the tick's boundary)."""

    def __init__(self, L: int = 256, layout: str = 'ii') -> None:
        self.L: int = L
        self.layout: str = layout
        self.t: int = 0
        self.c: NDArray[np.int32] = np.zeros((0, 4), dtype=np.int32)
        self.root: NDArray[np.int16] = np.zeros(0, dtype=np.int16)
        self.origin: NDArray[np.int32] = np.zeros((0, 2), dtype=np.int32)       # the pixel a chronon started on
        self.track: bool = False                             # keep every tick's places
        self.hist: list[tuple[int, NDArray[np.int32], NDArray[np.int8]]] = []
        self.axes: dict[str, int] = {}

    # -- starts -----------------------------------------------------------------------------------------------
    def add(
        self,
        pixels: Sequence[Sequence[int]] | Sequence[int] | NDArray[Any],
        roots: Sequence[int] | int | NDArray[Any],
    ) -> None:
        pix_arr = np.asarray(pixels, dtype=np.int32).reshape(-1, 2)
        root_arr = np.asarray(roots, dtype=np.int16).reshape(-1)
        self.origin = _vstack2_i32(self.origin, pix_arr)
        self.root = _concat1_i16(self.root, root_arr)
        self.c = _vstack2_i32(self.c, np.zeros((len(root_arr), 4), dtype=np.int32))

    def add_source(self, pixel: Sequence[int] | NDArray[Any]) -> None:
        """All 240 roots at one pixel."""
        p0 = np.asarray(pixel, dtype=np.int32).reshape(2)
        pix_arr = np.empty((ROOT_COUNT, 2), dtype=np.int32)
        pix_arr[:, 0] = int(p0[0])
        pix_arr[:, 1] = int(p0[1])
        self.add(pix_arr, np.arange(ROOT_COUNT, dtype=np.int16))

    def add_gas(self, n: int, seed: int = 1) -> None:
        rng = np.random.default_rng(seed)
        self.add(rng.integers(0, self.L, (n, 2)), rng.integers(0, ROOT_COUNT, n))

    def add_disc(self, centre: Sequence[int] | NDArray[Any], radius: int, seed: int = 1, per_pixel: int = 4) -> None:
        rng = np.random.default_rng(seed)
        y, x = np.mgrid[-radius:radius + 1, -radius:radius + 1]
        keep = x * x + y * y <= radius * radius
        pts_x: NDArray[np.int64] = x[keep] + int(centre[0])
        pts_y: NDArray[np.int64] = y[keep] + int(centre[1])
        pix = np.empty((len(pts_x) * per_pixel, 2), dtype=np.int64)
        for off in range(per_pixel):
            pix[off::per_pixel, 0] = pts_x
            pix[off::per_pixel, 1] = pts_y
        self.add(pix, rng.integers(0, ROOT_COUNT, len(pix)))

    # -- the three resolutions ----------------------------------------------------------------------------------
    def advance(self, shown: NDArray[np.bool_] | None = None) -> None:
        """One tick: every chronon (every shown one, when a mask is given) hops by its bit on link t mod 4, then every
        root turns, alpha -> w alpha."""
        self.c[:, self.t % 4] += HOP[self.root] if shown is None else HOP[self.root] * shown
        self.root = TICK_PERM[self.root]
        self.t += 1

    def retreat(self, shown: NDArray[np.bool_] | None = None) -> None:
        """One tick back, exactly: the turn undone, then the hop."""
        self.t -= 1
        self.root = TICK_INV[self.root]
        self.c[:, self.t % 4] -= HOP[self.root] if shown is None else HOP[self.root] * shown

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            self.advance()
            if self.track:
                self.hist.append((self.t, self.places().copy(), self.sigma().astype(np.int8)))

    def unstep(self, n: int = 1) -> None:
        for _ in range(n):
            if self.track:
                while self.hist and self.hist[-1][0] >= self.t:
                    self.hist.pop()
            self.retreat()

    def places(self) -> NDArray[np.int32]:
        """Every chronon's place on the raster, not wrapped round (for histories)."""
        return self.origin + self.c @ LAYOUTS[self.layout].astype(np.int32)

    def jump(self, periods: int = 1) -> None:
        """Sixty ticks at once, forward or back; the same state as sixty steps (free hop only)."""
        self.c += periods * D60[self.t % 4][self.root]
        self.t += 60 * periods

    # -- what is seen -------------------------------------------------------------------------------------------
    def pixels(self) -> NDArray[np.int32]:
        return self.places() % self.L

    def lifted(self) -> tuple[NDArray[np.int64], NDArray[np.float64]]:
        """(T; x, y, z) of every chronon: lattice time and the three space coordinates, from the start's pixel.
        The start is flat: the raster's own two directions carry the origin, the dropped ones start at 0."""
        xyz = (self.c @ SPACE2) / 2.0
        T = self.c.sum(1)
        return T, xyz

    def sigma(self) -> NDArray[np.int32]:
        """The label a view keeps: (-1)^t <root, u2> (run 2141)."""
        s = SIGMA[self.root]
        return -s if self.t % 2 else s

    def class_counts(self) -> NDArray[np.int64]:
        """rho[s + 2, y, x]: chronons of each of the five classes at each pixel."""
        p = self.pixels()
        cls = self.sigma() + 2
        idx = cls * self.L * self.L + p[:, 1] * self.L + p[:, 0]
        return np.bincount(idx, minlength=5 * self.L * self.L).reshape(5, self.L, self.L)

    def ring_counts(self) -> NDArray[np.int64]:
        return np.bincount(RING_OF[self.root], minlength=len(RINGS))


class Field:
    """The field resolution: five counts a pixel and their drift, a whole period at a time."""

    def __init__(self, raster: Raster) -> None:
        assert raster.t % 60 == 0, 'the field is exact at whole periods'
        self.L: int = raster.L
        self.layout: str = raster.layout
        self.t: int = raster.t
        self.rho: NDArray[np.int64] = raster.class_counts()
        lay = LAYOUTS[self.layout].astype(np.int64)
        self.drift: NDArray[np.int64] = np.zeros((5, 2), dtype=np.int64)        # pixels a period, for sigma = -2..2
        for s in range(-2, 3):
            a = int(np.nonzero(SIGMA == s)[0][0])
            self.drift[s + 2] = D60[0][a] @ lay
            assert all(bool((D60[0][b] @ lay == self.drift[s + 2]).all()) for b in np.nonzero(SIGMA == s)[0])   # t = 0 mod 4 here

    def jump(self, periods: int = 1) -> None:
        for k in range(5):
            dx, dy = (int(v) for v in periods * self.drift[k])
            if dx or dy:
                sy = dy % self.L
                sx = dx % self.L
                ys = (np.arange(self.L) - sy) % self.L
                xs = (np.arange(self.L) - sx) % self.L
                self.rho[k] = self.rho[k][np.ix_(ys, xs)]
        self.t += 60 * periods

    def class_counts(self) -> NDArray[np.int64]:
        return self.rho


# -- pictures -----------------------------------------------------------------------------------------------------
_COL: NDArray[np.float64] = np.array([[95, 105, 190], [70, 200, 235], [150, 150, 150], [255, 170, 60], [190, 100, 95]], dtype=np.float64)


def brightness_scale(rho: NDArray[Any]) -> float:
    """The count shown at full brightness; taken once at a scene's start so the picture does not flicker."""
    w = np.log1p(rho.astype(np.float64))
    lit = w[w > 0]
    if not lit.size:
        return 1.0
    s_lit = sorted(float(v) for v in lit.tolist())
    pos = 0.995 * (len(s_lit) - 1)
    lo_idx = int(pos)
    hi_idx = min(lo_idx + 1, len(s_lit) - 1)
    frac = pos - lo_idx
    val = s_lit[lo_idx] * (1.0 - frac) + s_lit[hi_idx] * frac
    return max(val, 1e-9)       # a few pile-ups must not dim the rest


def picture(rho: NDArray[Any], gain: float = 1.0, top: float | None = None) -> NDArray[np.uint8]:
    """Five class counts a pixel to an RGBA image (H, W, 4), uint8: cool for sigma < 0, grey for 0, warm for > 0."""
    w = np.log1p(rho.astype(np.float64))
    if top is None:
        top = brightness_scale(rho)
    scaled = _clip_f64(gain * (0.25 + 0.75 * w / top), 0.0, 1.0)
    w_vis = np.zeros_like(w)
    pos_mask: NDArray[np.bool_] = w > 0
    w_vis[pos_mask] = scaled[pos_mask]
    rgb = _clip_f64(np.tensordot(w_vis, _COL, axes=([0], [0])), 0.0, 255.0)
    out = np.empty(rgb.shape[:2] + (4,), dtype=np.uint8)
    out[..., :3] = rgb
    out[..., 3] = 255
    return out


TICK_POW: NDArray[np.int16] = np.zeros((tick.DAY, ROOT_COUNT), dtype=np.int16)
TICK_POW[0] = np.arange(ROOT_COUNT, dtype=np.int16)
for _t in range(1, tick.DAY):
    TICK_POW[_t] = TICK_PERM[TICK_POW[_t - 1]]


def roots_of(name: str, places: tuple[int, ...] | None = None) -> list[int]:
    """Root indices of a particle name (physics.math.kind), optionally on given ring places, e.g. roots_of('e', (0,))."""
    from physics.modem import kind as particles
    return [e8.INDEX[p.root] for p in dictionary.of(name, places, order=tick.order_in_use())]


# -- pixels that act on each other: the one-way reflection (run 2142, arm B; a put-in, not from the records) -------
PROD: NDArray[np.int32] = (R @ C @ R.T).astype(np.int32)                         # <a, b>
REFL: NDArray[np.int16] = np.array(
    [[e8.INDEX[tuple(int(v) for v in R[a] - PROD[a, b] * R[b])] for a in range(ROOT_COUNT)] for b in range(ROOT_COUNT)],
    dtype=np.int16,
)                               # REFL[b, a] = index of s_b(a)
NEG: NDArray[np.int16] = np.array([e8.INDEX[tuple(int(-v) for v in r)] for r in R], dtype=np.int16)


class Mirror:
    """One root a pixel.  Each tick the raster is cut into pairs along one direction (k = t mod 4: axis 0 even, axis 1
    even, axis 0 odd, axis 1 odd); in each pair the neighbour on the + side acts and stays, the other is reflected in it:

        (a, b)  ->  (s_b(a), b),      s_b(a) = a - <a, b> b

    Done twice it gives back what went in, so unstep is the same event at the tick before.  A twin raster that differs
    in one pixel can be carried along, to show how a change spreads."""

    def __init__(self, L: int = 256, bits: bool = False) -> None:
        self.L: int = L
        self.t: int = 0
        self.bits: bool = bits
        self.S: NDArray[np.int16] = np.zeros((L, L), dtype=np.int16)
        self.twin: NDArray[np.int16] | None = None

    def uniform(self, a: int = 0) -> None:
        self.S[:] = a

    def random(self, seed: int = 1) -> None:
        self.S[:] = np.random.default_rng(seed).integers(0, ROOT_COUNT, (self.L, self.L)).astype(np.int16)

    def make_twin(self, pixel: Sequence[int] | NDArray[Any]) -> None:
        self.twin = self.S.copy()
        a = int(self.twin[int(pixel[1]), int(pixel[0])])
        self.twin[int(pixel[1]), int(pixel[0])] = int(np.nonzero(PROD[a] == -1)[0][0])

    def _pairs(self, t: int) -> tuple[tuple[NDArray[np.int64], ...], tuple[NDArray[np.int64], ...]]:
        k = t % 4
        c = np.arange(0 if k < 2 else 1, self.L, 2)
        o = np.arange(self.L)
        if k % 2 == 0:
            return np.ix_(c, o), np.ix_((c + 1) % self.L, o)
        return np.ix_(o, c), np.ix_(o, (c + 1) % self.L)

    def _event(self, t: int) -> None:
        tail, head = self._pairs(t)
        for grid in (self.S, self.twin):
            if grid is not None:
                h, a = grid[head], grid[tail]
                r = REFL[h, a]
                grid[tail] = _where_mask_i16(HOP[h] != 0, r, a) if self.bits else r      # bits: the neighbour acts when it carries a bit

    def _tick(self, perm: NDArray[np.int16]) -> None:
        self.S[:] = perm[self.S]
        if self.twin is not None:
            self.twin = perm[self.twin]

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            self._event(self.t)
            if self.bits:
                self._tick(TICK_PERM)                         # every pixel ticks: a -> w a
            self.t += 1

    def unstep(self, n: int = 1) -> None:
        for _ in range(n):
            self.t -= 1
            if self.bits:
                self._tick(TICK_INV)
            self._event(self.t)

    def now(self, root: int) -> int:
        """Where the tick has carried a root of tick 0 by now (itself when the pixels do not tick)."""
        return int(TICK_POW[self.t % tick.DAY, root]) if self.bits else int(root)

THETA: int = int(e8.INDEX[tuple(e8.THETA)])
BIT: NDArray[np.int32] = (R @ C @ R[THETA]).astype(np.int32)                 # <a, theta>: the bit a chronon has just hopped on


_u: NDArray[np.int64] = np.nonzero(np.abs(SIGMA) == 2)[0]
U2POS: int = int(_u[SIGMA[_u] == 2][0])
U2NEG: int = int(_u[SIGMA[_u] == -2][0])       # the two light-like roots, +-u2


def _sign_table() -> NDArray[np.int8]:
    """sgn Q(a), and -sgn ht(a) on the neutral roots: the positive system, fixed by the tick's reflections and the
    hop's theta (modem.stack.signs; run 2722). Until run 2722 the neutral roots took the listing order of e8.ROOTS, which is
    the same table."""
    from physics.modem.stack import signs
    return signs.sign_table()


_SIGN: NDArray[np.int8] = _sign_table()                                    # the charge's sign; on neutral roots the positive system's


def _pure_table() -> NDArray[np.int8]:
    """PURE[a] = 2, 3 or 5 for a root whose thirty bits have that period and add to nought over the day: the roots of
    the A1, A2 and A4 the tick turns (CRY-973; 2, 6 and 20 roots), else 0."""
    g = np.array([BIT[TICK_POW[t]] for t in range(tick.DAY)], dtype=np.int32).T
    out = np.zeros(ROOT_COUNT, dtype=np.int8)
    for a in range(ROOT_COUNT):
        row = g[a]
        if int(row.sum()) == 0:
            for p in (2, 3, 5):
                idx = (np.arange(tick.DAY) + p) % tick.DAY
                if bool((row[idx] == row).all()):
                    out[a] = p
                    break
    return out


PURE: NDArray[np.int8] = _pure_table()


# -- what the observer reads off a root: its charge, its day sum, its root at tick 0 -----------------------------
def _charge_table() -> NDArray[np.float64]:
    """The roots' charges. The raster carries no names (run 2731): names are the observer's (physics.observer.dictionary, root_label);
    until run 2731 the raster kept KIND, the names with places, and renamed +-u2 'light'."""
    from physics.modem import kind as particles
    return np.array([float(particles.particle(r).charge) for r in e8.ROOTS], dtype=np.float64)


CHARGE = _charge_table()
DAYSUM: NDArray[np.int32] = np.array([day_sums.day_sum(r) for r in e8.ROOTS], dtype=np.int32)


@overload
def at_tick_zero(root: int, t: int) -> int: ...


@overload
def at_tick_zero(root: NDArray[np.int16], t: int) -> NDArray[np.int16]: ...


def at_tick_zero(root: int | NDArray[np.int16], t: int) -> int | NDArray[np.int16]:
    """The root a chronon's root was at tick 0, had it only ticked: w^(-t) root.  Kinds are read at this fixed phase
    (physics.math.kind), so a line keeps its name while the tick carries the root round its ring."""
    res = TICK_POW[(-t) % tick.DAY][root]
    return int(res) if isinstance(root, int) else res


def at_tick_zero_arr(root: NDArray[np.int16], t: int) -> NDArray[np.int16]:
    """Array version of at_tick_zero."""
    return TICK_POW[(-t) % tick.DAY][root]


# -- the full hop (CRY-1657; run 2142 arm A, CRY-1815): from the records -----------------------------------------------
LOOP: NDArray[Any] = np.array(e8.word((4, 2, 3, 5, 1, 6, 7, 8)), dtype=object)             # the eight reflections
THROW: NDArray[Any] = (np.array(e8.THETA, dtype=np.int64) @ C).astype(object)              # <., theta>
TH8: NDArray[Any] = np.array(e8.THETA, dtype=object)
LOOP_INV: NDArray[Any] = np.round(np.linalg.inv(LOOP.astype(np.float64))).astype(np.int64).astype(object)   # exact
assert (LOOP @ LOOP_INV == np.eye(RANK, dtype=np.int64)).all()


def vstack2_obj(a: NDArray[Any], b: NDArray[Any]) -> NDArray[Any]:
    ra, ca = int(a.shape[0]), int(a.shape[1])
    rb = int(b.shape[0])
    out = np.zeros((ra + rb, ca), dtype=object)
    if ra:
        out[:ra, :] = a
    if rb:
        out[ra:, :] = b
    return out


_vstack2_obj = vstack2_obj


class FullHop:
    """A few chronons under the full hop, exact integers:  a1 = L a;  p = sum_(k != j) x_k - <a1, theta>;
    a <- a1 + p theta;  x_j <- x_j + p;  j = t mod 4.  The state a is a vector of E8's lattice, not always a root.
    With x = 0 the first tick is the dots-only hop.  Back is by the step's own inverse, read from the state alone (run
    2726): <theta, theta> = 2 gives <a', theta> = 2 S - <L a, theta> with S = sum_(k != j) x_k, so

        j = (t - 1) mod 4;   p = <a', theta> - S;   a = L^-1 (a' - p theta);   x_j <- x_j - p.

    `past` is the observer's track (step appends, unstep drops); unstep never reads it."""

    def __init__(self) -> None:
        self.a: NDArray[Any] = np.zeros((0, RANK), dtype=object)
        self.x: NDArray[Any] = np.zeros((0, 4), dtype=object)
        self.t: int = 0
        self.past: list[tuple[NDArray[Any], NDArray[Any]]] = []

    def add(self, root: int, x: Sequence[int] = (0, 0, 0, 0)) -> None:
        self.a = _vstack2_obj(self.a, np.array([[int(v) for v in R[root]]], dtype=object))
        self.x = _vstack2_obj(self.x, np.array([[int(v) for v in x]], dtype=object))

    def step(self, n: int = 1) -> None:
        for _ in range(n):
            self.past.append((self.a.copy(), self.x.copy()))
            j = self.t % 4
            a1 = self.a @ LOOP.T
            p = self.x.sum(1) - self.x[:, j] - a1 @ THROW
            self.a = a1 + np.outer(p, TH8)
            self.x[:, j] = self.x[:, j] + p
            self.t += 1

    def unstep(self, n: int = 1) -> None:
        for _ in range(n):
            self.t -= 1
            j = self.t % 4
            p = self.a @ THROW - (self.x.sum(1) - self.x[:, j])
            self.a = (self.a - np.outer(p, TH8)) @ LOOP_INV.T
            self.x[:, j] = self.x[:, j] - p
            if self.past:
                self.past.pop()                          # the observer's track, kept in step with the state

    def track(self) -> list[NDArray[Any]]:
        """Every tick's link coordinates, the present one last: a list of (N, 4) arrays."""
        return [x for _, x in self.past] + [self.x]


def space_distance(x: NDArray[Any], origin: NDArray[Any] | None = None) -> NDArray[np.float64]:
    """|space part| of link coordinates x (N, 4), as floats; from origin (4,) if given."""
    d = x if origin is None else x - origin
    xyz = d @ SPACE2.astype(object)
    return np.array([float(sum(int(v) ** 2 for v in row)) ** 0.5 / 2 for row in xyz], dtype=np.float64)


def radar(u0: float, v: float, U: float, T: float) -> tuple[float, float]:
    """Radar time and distance of the event (U, T) for an observer on the straight line u = u0 + v t, with light at one
    unit of u a tick both ways: light leaves at t1, meets the event, is back at t2; time (t1 + t2) / 2, distance
    (t2 - t1) / 2.  The wobble of the paths within a period is left out."""
    sgn = 1.0 if U >= u0 + v * T else -1.0
    t1 = (U - u0 - sgn * T) / (v - sgn)
    t2 = (U - u0 + sgn * T) / (v + sgn)
    return (t1 + t2) / 2, (t2 - t1) / 2


# -- C, P and the raster's own reversal (run 2718) -------------------------------------------------------------------
def copy_raster(p: Raster) -> Raster:
    """A copy of the raster, every array its own."""
    import copy
    return copy.deepcopy(p)


def conjugate(p: Raster) -> Raster:
    """C: every root to its opposite (the modem's meeting_raster.conjugate carries the hidden roots too)."""
    q = copy_raster(p)
    q.root = NEG[q.root]
    return q


def invert(p: Raster) -> Raster:
    """P: every place through the centre, x -> -x on the raster (mod L), the four links' coordinates with it, c -> -c
    (on the links this inverts the lattice time T = sum c as well as space)."""
    q = copy_raster(p)
    q.c = -q.c
    q.origin = ((-q.origin) % q.L).astype(np.int32)
    return q


def _first_inverter() -> NDArray[np.int64]:
    """An element c of W(E8) with c w c^-1 = w^-1, made from the tick's own word: w^-1 is the same reflections in the
    reverse order, and moving the first applied reflection s_k to the end is conjugation by s_k (s_k w s_k); a search
    over the orders of the word (each a direction on the edges of the diagram) reaches the reversed one."""
    from collections import deque
    order = tuple(tick.applied(tick.order_in_use()))
    S = e8.S
    adj = [(a, b) for a in order for b in order if a != b and not bool((S[a] @ S[b] == S[b] @ S[a]).all())]

    def key(o: tuple[int, ...]) -> frozenset[tuple[int, int]]:
        pos = {n: i for i, n in enumerate(o)}
        return frozenset((a, b) for a, b in adj if pos[a] < pos[b])

    target = key(tuple(reversed(order)))
    seen = {key(order)}
    queue: deque[tuple[tuple[int, ...], NDArray[np.int64]]] = deque([(order, e8.I8.copy())])
    while queue:
        o, c = queue.popleft()
        if key(o) == target:
            return c
        pos = {n: i for i, n in enumerate(o)}
        for k in o:
            if all(pos[b] > pos[k] for a, b in adj if a == k):          # a source: it may be applied first
                o2 = tuple(n for n in o if n != k) + (k,)
                if key(o2) not in seen:
                    seen.add(key(o2))
                    queue.append((o2, S[k] @ c))
    raise AssertionError('the reversed word was not reached')


def inverters() -> list[NDArray[np.int64]]:
    """The sixty elements c of W(E8) with c w c = w^-1 (section reversing-the-turn): +-c_1 w^k, k = 0..29, c_1 any one
    of them."""
    c1, w = _first_inverter(), tick.tick_matrix()
    out, wk = [], e8.I8.copy()
    for _ in range(tick.DAY):
        out += [c1 @ wk, -(c1 @ wk)]
        wk = w @ wk
    return out


def _the_inverter() -> NDArray[np.int64]:
    """c0: the inverter with w c0 theta = -theta.  The hop needs <w c alpha, theta> = +-<alpha, theta> for every alpha
    (a run forward of c alpha retraces the run back of alpha), i.e. w c theta = +-theta: of the sixty only +-c0."""
    w, th = tick.tick_matrix(), np.array(e8.THETA, dtype=np.int64)
    found = [c for c in inverters() if bool((w @ c @ th == -th).all())]
    assert len(found) == 1
    return found[0]


INVERTER: NDArray[np.int64] = _the_inverter()
REVERSE_ROOT: dict[int, NDArray[np.int16]] = {
    s: np.array([e8.INDEX[tuple(int(v) for v in (s * INVERTER) @ R[i])] for i in range(ROOT_COUNT)], dtype=np.int16)
    for s in (1, -1)
}


def _raster_map(layout: str, sign: int) -> NDArray[np.int64]:
    """A: the map of the raster with LAYOUTS[layout][j] A = sign LAYOUTS[layout][3 - j] (links reversed in order)."""
    lay = LAYOUTS[layout]
    rows = next((i, j) for i in range(4) for j in range(i + 1, 4) if int(np.linalg.det(lay[[i, j]].astype(float))) != 0)
    sub = lay[list(rows)].astype(float)
    img = sign * lay[[3 - rows[0], 3 - rows[1]]].astype(float)
    a = np.linalg.solve(sub, img).round().astype(np.int64)
    assert bool((lay @ a == sign * lay[::-1]).all()), 'the layout does not carry the reversed links'
    return a


def reverse(p: Raster, sign: int = 1) -> Raster:
    """Theta, the raster's own reversal: theta(unstep^n S) = step^n theta(S) (tests/machine/test_cpt.py).

        (x, alpha, t)  ->  (M x, c alpha, -t),    c = sign c0,    (M x)_(3 - j) = sign x_j

    c w c = w^-1 turns the tick round; the links' order t mod 4 runs backwards on j -> 3 - j; the hop carries
    over because w c0 theta = -theta.  On the raster's pixels M is the map A of the layout. With meetings on the tick's
    boundary the modem's meeting_raster.reverse applies the present tick's meeting first and carries the hidden roots."""
    q = copy_raster(p)
    m = REVERSE_ROOT[sign]
    q.root = m[q.root]
    q.c = (sign * q.c[:, ::-1]).astype(np.int32)
    q.origin = ((q.origin @ _raster_map(q.layout, sign)) % q.L).astype(np.int32)
    q.t = -q.t
    q.hist, q.track = [], False
    return q


# -- the tick's boundary (run 2719; tests/machine/test_arrow.py) ------------------------------------------------------
# The bit just hopped <a, theta> and the bit about to hop <a, w^-1 theta> = g(a) span (theta, w^-1 theta), on which c0
# swaps theta and -w^-1 theta: the root of the boundary is theta - <theta, w^-1 theta> w^-1 theta, kept or negated by
# c0, and the only one (test_arrow). The modem's meetings on the boundary read it (modem.screen.raster_meetings).
_WINV: NDArray[np.int64] = np.round(np.linalg.inv(_w.astype(np.float64))).astype(np.int64)
WINV_THETA: int = int(e8.INDEX[tuple(int(v) for v in _WINV @ R[THETA])])          # w^-1 theta: the bit about to hop
_E_BOUNDARY: int = -int(PROD[THETA, WINV_THETA])
BOUNDARY: int = int(e8.INDEX[tuple(int(v) for v in R[THETA] + _E_BOUNDARY * R[WINV_THETA])])
BIT_BOTH: NDArray[np.int32] = PROD[:, BOUNDARY].astype(np.int32)                 # <a, theta> + e g(a)
