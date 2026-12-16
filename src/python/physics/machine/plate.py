"""The plate engine: a plate of E8 pixels, stepped exactly, at three resolutions.

Purely physical: the roots, the tick w and theta come from this package (e8, tick); the rule is the hop of
run 2139 (CRY-1812; CRY-1657, CRY-1057):

    chronon (x, alpha)  ->  (x + g(alpha) n_j,  w alpha),     g(alpha) = <w alpha, theta>,   j = t mod 4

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

from collections import Counter
from typing import Any, Sequence, overload

import numpy as np
from numpy.typing import NDArray

from physics import config, e8
from physics.counts import ROOT_COUNT
from physics.machine import tick
from physics.counts import RANK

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
RINGS = tick.rings()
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


class Plate:
    """Chronons on an L x L periodic plate.  c: place on the four links (N, 4); root: index of the root (N,)."""

    def __init__(self, L: int = 256, layout: str = 'ii') -> None:
        self.L: int = L
        self.layout: str = layout
        self.t: int = 0
        self.c: NDArray[np.int32] = np.zeros((0, 4), dtype=np.int32)
        self.root: NDArray[np.int16] = np.zeros(0, dtype=np.int16)
        self.origin: NDArray[np.int32] = np.zeros((0, 2), dtype=np.int32)       # the pixel a chronon started on
        self.meet: bool | str = False
        self.met: tuple[int, int, int] = (0, 0, 0)           # meetings on an empty plate (a put-in); last tick's counts
        self.track: bool = False                             # keep the meeting log and every tick's places
        self.log: list[tuple[int, NDArray[np.int32], NDArray[np.int16], NDArray[np.int16], NDArray[np.int32], NDArray[np.int16], NDArray[np.int16]]] = []
        self.hist: list[tuple[int, NDArray[np.int32], NDArray[np.int8]]] = []
        self.nmeet: NDArray[np.int64] | None = None          # how many turning meetings each chronon has had
        self._sgn: int = 1
        self.on: NDArray[np.bool_] | None = None             # for meet = 'fuse': False once a chronon is back in the empty pixel
        self.hid: NDArray[np.int16] | None = None            # hidden roots ('light': what it turns into; 'fuse': what it was)
        # 'fuse': the ticks since a held chronon's fusion, a count the chronon carries (+1 a step, -1 a step back; it
        # wakes when the count is 0 at the start of a step back). Read only where on is False: no mark for 'not fused'
        # that could meet a tick (run 2726; it replaced off_t, the absolute tick of the fusion, run 2723)
        self.age: NDArray[np.int64] | None = None
        self.mate: NDArray[np.int64] | None = None
        # 'fuse': a chronon may hold several fusions not yet woken; each fusion's hidden partner j (hidden once until it
        # wakes) keeps what hid[mate[j]] and hid[j] were before it, so the wakes pop hid in reverse order (a stack a
        # chronon, threaded through its hidden partners; run 2715)
        self.under_mate: NDArray[np.int16] | None = None
        self.under_own: NDArray[np.int16] | None = None
        self.axes: dict[str, int] = {}

    @property
    def off_t(self) -> NDArray[np.int64] | None:
        """The observer's reading of the tick of each held fusion, t - age (-1 for a chronon shown); the step never
        reads it."""
        if self.age is None or self.on is None:
            return None
        return np.where(self.on, -1, self.t - self.age).astype(np.int64)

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
    def step(self, n: int = 1) -> None:
        for _ in range(n):
            self._sgn = 1
            mode = self._mode()
            if mode in ('light', 'found'):               # this meeting comes before the hop, so the lights part at once
                self._meeting(self.track)
            self.c[:, self.t % 4] += HOP[self.root] if self.on is None else HOP[self.root] * self.on
            self.root = TICK_PERM[self.root]
            self.t += 1
            if self.age is not None and self.on is not None:
                self.age[~self.on] += 1                  # a held fusion is a tick older
            if mode and mode not in ('light', 'found'):
                self._meeting(self.track)
            if self.track:
                self.hist.append((self.t, self.places().copy(), self.sigma().astype(np.int8)))

    def unstep(self, n: int = 1) -> None:
        for _ in range(n):
            self._sgn = -1
            if self.track:
                while self.hist and self.hist[-1][0] >= self.t:
                    self.hist.pop()
                while self.log and self.log[-1][0] >= self.t:
                    self.log.pop()
            mode = self._mode()
            if mode == 'fuse':
                self._unfuse()
            elif mode and mode not in ('light', 'found'):
                self._meeting(False)                     # a meeting done twice gives back what went in
            self.t -= 1
            if self.age is not None and self.on is not None:
                self.age[~self.on] -= 1                  # a held fusion is a tick younger
            self.root = TICK_INV[self.root]
            self.c[:, self.t % 4] -= HOP[self.root] if self.on is None else HOP[self.root] * self.on
            if mode in ('light', 'found'):
                self._meeting(False)
                while self.log and self.log[-1][0] >= self.t:
                    self.log.pop()

    def _meeting(self, log: bool = False) -> None:
        """Two chronons on one pixel at one tick meet (exactly two: our ruling for run 2133).  Both act at once:
        their meeting makes a root c (the sum for product -1, the difference for +1; CRY-1579) and both are reflected
        in it:      <a,b> = -1:  (a, b) -> (-b, -a)        <a,b> = +1:  (a, b) -> (b, a)        else: they pass.
        Symmetric, simultaneous, and an involution (the new pair has the same product and the same c up to sign)."""
        if self._mode() == 'found':
            self._found_meeting(log)
            return
        p = self.pixels()
        pid = p[:, 1].astype(np.int64) * self.L + p[:, 0]
        if self.meet == 'fuse':
            if self.on is None or len(self.on) != len(self.root):
                n = len(self.root)
                self.on, self.hid = np.ones(n, dtype=bool), self.root.copy()
                self.age, self.mate = np.zeros(n, dtype=np.int64), np.full(n, -1, dtype=np.int64)
                self.under_mate, self.under_own = self.hid.copy(), self.hid.copy()
            pid = _where_mask_i64(self.on, pid, -1 - np.arange(len(pid), dtype=np.int64))           # one back in the empty pixel meets nothing
        order = np.array(sorted(range(len(pid)), key=lambda idx: int(pid[idx])), dtype=np.int64)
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
            # CRY-973), one takes the sum and the other goes back to the empty pixel.  Both keep, hidden,
            # what they were, and the one hidden counts the ticks since, so a step back splits the sum again.  What hid held before
            # (an earlier fusion of either, not yet woken) goes under, kept by the one hidden (run 2715).
            c = REFL[rb, ra]                                                 # a + b where <a,b> = -1
            minus = (pr == -1) & (PURE[c] > 0)
            pr = _where_mask_i32(minus, -1, 0)
            i1, i2 = ia[minus], ib[minus]
            assert self.hid is not None and self.on is not None and self.age is not None and self.mate is not None
            assert self.under_mate is not None and self.under_own is not None
            self.under_mate[i2], self.under_own[i2] = self.hid[i1], self.hid[i2]
            self.hid[i1] = at_tick_zero_arr(ra[minus], self.t)
            self.hid[i2] = at_tick_zero_arr(rb[minus], self.t)
            self.root[i1], self.on[i2], self.age[i2], self.mate[i2] = c[minus], False, 0, i1
            self.met = (int(minus.sum()), 0, int(len(i)))
            self._count(i1, i2)
            if log and bool(minus.any()):
                self.log.append((self.t, self.places()[i1].copy(), ra[minus].copy(), rb[minus].copy(), pr[minus].copy(),
                                 c[minus].copy(), np.full(int(minus.sum()), -1, dtype=np.int16)))
            return
        if self.meet == 'light':
            # Annihilation in one event (a put-in).  Each chronon has a second, hidden root (kept in the tick-0 frame):
            # what it turns into.  Matter starts with light hidden: -u2 or +u2 by the sign of its charge.  When the two
            # on a pixel are opposite in both, a = -b and hidden a = -hidden b, each shows its hidden root and hides the
            # shown one:  (e ; u2), (-e ; -u2)  ->  (u2 ; e), (-u2 ; -e).  The sum stays 0; done twice it is undone, so
            # two lights that meet head on give the pair back.
            if self.hid is None or len(self.hid) != len(self.root):
                r0 = at_tick_zero_arr(self.root, self.t)
                fallback = _where_mask_i16(_SIGN[r0] > 0, np.full(len(r0), U2NEG, dtype=np.int16), np.full(len(r0), U2POS, dtype=np.int16))
                self.hid = _where_mask_i16(np.abs(SIGMA[r0]) == 2, r0, fallback)
            ha, hb = self.hid[ia], self.hid[ib]
            a0 = at_tick_zero_arr(ra, self.t)
            lit = _where_mask_i16(np.abs(SIGMA[a0]) == 2, a0, ha)               # the light of the two, shown or hidden
            minus = ((rb == NEG[ra]) & (hb == NEG[ha]) & (np.abs(SIGMA[ha]) + np.abs(SIGMA[a0]) == 2)
                     & (HOP[TICK_POW[self.t % tick.DAY][lit]] != 0))                       # only on a tick on which light hops
            plus = np.zeros_like(minus)
            pr = _where_mask_i32(minus, -1, 0)
            w = TICK_POW[self.t % tick.DAY]
            self.root[ia[minus]], self.hid[ia[minus]] = w[ha[minus]], at_tick_zero_arr(ra[minus], self.t)
            self.root[ib[minus]], self.hid[ib[minus]] = w[hb[minus]], at_tick_zero_arr(rb[minus], self.t)
        elif self.meet == 'pass':
            # Passing the bit (a put-in): the two arrived on opposite bits, <a,theta> = -<b,theta> = g != 0, and the
            # bit's root goes from one to the other:  (a, b) -> (a - g theta, b + g theta) = (s_theta a, s_theta b).
            # a + b is kept, so every additive count is (charge, day sum, drift); an involution with the same condition.
            ga, gb = BIT[ra], BIT[rb]
            minus = (ga + gb == 0) & (ga != 0) & (np.abs(ga) == 1)
            plus = np.zeros_like(minus)
            pr = _where_mask_i32(minus, -1, 0)
            self.root[ia[minus]], self.root[ib[minus]] = REFL[THETA, ra[minus]], REFL[THETA, rb[minus]]
        else:
            minus, plus = pr == -1, pr == 1
            self.root[ia[minus]], self.root[ib[minus]] = NEG[rb[minus]], NEG[ra[minus]]
            self.root[ia[plus]], self.root[ib[plus]] = rb[plus], ra[plus]
        self.met = (int(minus.sum()), int(plus.sum()), int(len(i)))          # turned, exchanged, pairs on a pixel
        self._count(ia[minus], ib[minus])
        if log and (bool(minus.any()) or bool(plus.any())):
            k = minus | plus
            self.log.append((self.t, self.places()[ia[k]].copy(), ra[k].copy(), rb[k].copy(), pr[k].copy(),
                             self.root[ia[k]].copy(), self.root[ib[k]].copy()))

    def _mode(self) -> bool | str:
        """The meeting the plate runs: its caller's mode, or 'found' when config's meeting_rules is 'found' and the plate
        meets at all (run 2731)."""
        if self.meet and config.get('meeting_rules') == 'found':
            return 'found'
        return self.meet

    def _found_meeting(self, log: bool = False) -> None:
        """The found meeting (runs 2725 to 2728, machine.photon.meet), two alone on a pixel:
            both bare and opposite, b = -a:   (a, -a) -> (w^t e u2 hiding a0, w^t (-e) u2 hiding -a0),  a0 = w^-t a,
                                              e = sgn(a0) (machine.signs);
            two lights shown opposite, hidden opposite, the first's move sgn of its hidden:   the pair (w^t a0, -w^t a0);
            anything else passes.
        A chronon carries in hid its polarisation (tick-0 frame) when it is a light, its own tick-0 root when bare (so a
        chronon carries all its state). An involution: done twice it gives back what went in."""
        n = len(self.root)
        if self.hid is None or len(self.hid) != n:
            self.hid = at_tick_zero_arr(self.root, self.t).copy()
        p = self.pixels()
        ia, ib = _pairs_alone(p[:, 1].astype(np.int64) * self.L + p[:, 0])
        ra, rb = self.root[ia], self.root[ib]
        a0, b0 = at_tick_zero_arr(ra, self.t), at_tick_zero_arr(rb, self.t)
        ha, hb = self.hid[ia], self.hid[ib]
        make = (ha == a0) & (hb == b0) & (b0 == NEG[a0])
        mover = np.where(a0 == U2POS, 1, np.where(a0 == U2NEG, -1, 0))
        back = ~make & (mover != 0) & (b0 == NEG[a0]) & (hb == NEG[ha]) & (mover == _SIGN[ha])
        w = TICK_POW[self.t % tick.DAY]
        e = _SIGN[a0[make]]
        up = np.where(e > 0, U2POS, U2NEG).astype(np.int16)
        self.root[ia[make]], self.root[ib[make]] = w[up], w[NEG[up]]
        self.root[ia[back]], self.root[ib[back]] = w[ha[back]], w[hb[back]]
        self.hid[ia[make]], self.hid[ib[make]] = a0[make], b0[make]
        self.hid[ia[back]], self.hid[ib[back]] = ha[back], hb[back]
        k = make | back
        self.met = (int(k.sum()), 0, int(len(ia)))
        self._count(ia[k], ib[k])
        if log and bool(k.any()):
            self.log.append((self.t, self.places()[ia[k]].copy(), ra[k].copy(), rb[k].copy(),
                             np.full(int(k.sum()), -1, dtype=np.int32), self.root[ia[k]].copy(), self.root[ib[k]].copy()))

    def _count(self, i: NDArray[np.int64], j: NDArray[np.int64]) -> None:
        if self.nmeet is None or len(self.nmeet) != len(self.root):
            self.nmeet = np.zeros(len(self.root), dtype=np.int64)
        cnt_i = np.bincount(i, minlength=len(self.root))
        cnt_j = np.bincount(j, minlength=len(self.root))
        self.nmeet += self._sgn * (cnt_i + cnt_j)

    def _unfuse(self) -> None:
        """A step back wakes every held chronon whose fusion is 0 ticks old: read from the chronons alone."""
        if self.on is None or self.age is None:
            j = np.zeros(0, dtype=np.int64)
        else:
            j = np.nonzero(~self.on & (self.age == 0))[0]
        self.met = (len(j), 0, 0)
        if len(j):
            assert self.hid is not None and self.on is not None and self.age is not None and self.mate is not None
            assert self.under_mate is not None and self.under_own is not None
            i, w = self.mate[j], TICK_POW[self.t % tick.DAY]
            self.root[i], self.root[j] = w[self.hid[i]], w[self.hid[j]]
            self.hid[i], self.hid[j] = self.under_mate[j], self.under_own[j]        # pop: the fusion before shows again
            self.on[j], self.mate[j] = True, -1
            self._count(i, j)

    def places(self) -> NDArray[np.int32]:
        """Every chronon's place on the plate, not wrapped round (for histories)."""
        return self.origin + self.c @ LAYOUTS[self.layout].astype(np.int32)

    def jump(self, periods: int = 1) -> None:
        """Sixty ticks at once, forward or back; the same state as sixty steps (free hop only)."""
        assert not self.meet, 'with meetings every tick must be stepped'
        self.c += periods * D60[self.t % 4][self.root]
        self.t += 60 * periods

    # -- what is seen -------------------------------------------------------------------------------------------
    def pixels(self) -> NDArray[np.int32]:
        return self.places() % self.L

    def lifted(self) -> tuple[NDArray[np.int64], NDArray[np.float64]]:
        """(T; x, y, z) of every chronon: lattice time and the three space coordinates, from the start's pixel.
        The start is flat: the plate's own two directions carry the origin, the dropped ones start at 0."""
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
        if self._mode() == 'fuse':
            cls = _where_mask_i32(PURE[self.root] > 0, 4, cls)                # one wave only: drawn in the last colour
        idx = cls * self.L * self.L + p[:, 1] * self.L + p[:, 0]
        if self.on is not None:
            idx = idx[self.on]
        return np.bincount(idx, minlength=5 * self.L * self.L).reshape(5, self.L, self.L)

    def ring_counts(self) -> NDArray[np.int64]:
        return np.bincount(RING_OF[self.root], minlength=len(RINGS))


class Field:
    """The field resolution: five counts a pixel and their drift, a whole period at a time."""

    def __init__(self, plate: Plate) -> None:
        assert plate.t % 60 == 0, 'the field is exact at whole periods'
        self.L: int = plate.L
        self.layout: str = plate.layout
        self.t: int = plate.t
        self.rho: NDArray[np.int64] = plate.class_counts()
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
    """Root indices of a particle name (physics.particles), optionally on given ring places, e.g. roots_of('e', (0,))."""
    from physics import particles
    return [e8.INDEX[p.root] for p in particles.of(name, places)]


# -- pixels that act on each other: the one-way reflection (run 2142, arm B; a put-in, not from the records) -------
PROD: NDArray[np.int32] = (R @ C @ R.T).astype(np.int32)                         # <a, b>
REFL: NDArray[np.int16] = np.array(
    [[e8.INDEX[tuple(int(v) for v in R[a] - PROD[a, b] * R[b])] for a in range(ROOT_COUNT)] for b in range(ROOT_COUNT)],
    dtype=np.int16,
)                               # REFL[b, a] = index of s_b(a)
NEG: NDArray[np.int16] = np.array([e8.INDEX[tuple(int(-v) for v in r)] for r in R], dtype=np.int16)


class Mirror:
    """One root a pixel.  Each tick the plate is cut into pairs along one direction (k = t mod 4: axis 0 even, axis 1
    even, axis 0 odd, axis 1 odd); in each pair the neighbour on the + side acts and stays, the other is reflected in it:

        (a, b)  ->  (s_b(a), b),      s_b(a) = a - <a, b> b

    Done twice it gives back what went in, so unstep is the same event at the tick before.  A twin plate that differs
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
    hop's theta (machine.signs; run 2722). Until run 2722 the neutral roots took the listing order of e8.ROOTS, which is
    the same table."""
    from physics.machine import signs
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


# -- histories: every meeting is a vertex, every chronon between meetings a line ---------------------------------------
def _charge_table() -> NDArray[np.float64]:
    """The roots' charges. The plate carries no names (run 2731): names are the observer's (physics.dictionary, root_label);
    until run 2731 the plate kept KIND, the names with places, and renamed +-u2 'light'."""
    from physics import particles
    return np.array([float(particles.particle(r).charge) for r in e8.ROOTS], dtype=np.float64)


CHARGE = _charge_table()
DAYSUM: NDArray[np.int32] = np.array([tick.day_sum(r) for r in e8.ROOTS], dtype=np.int32)


@overload
def at_tick_zero(root: int, t: int) -> int: ...


@overload
def at_tick_zero(root: NDArray[np.int16], t: int) -> NDArray[np.int16]: ...


def at_tick_zero(root: int | NDArray[np.int16], t: int) -> int | NDArray[np.int16]:
    """The root a chronon's root was at tick 0, had it only ticked: w^(-t) root.  Kinds are read at this fixed phase
    (physics.particles), so a line keeps its name while the tick carries the root round its ring."""
    res = TICK_POW[(-t) % tick.DAY][root]
    return int(res) if isinstance(root, int) else res


def at_tick_zero_arr(root: NDArray[np.int16], t: int) -> NDArray[np.int16]:
    """Array version of at_tick_zero."""
    return TICK_POW[(-t) % tick.DAY][root]


def vertices(plate: Plate, top: int = 6) -> dict[str, Any]:
    """The meetings so far, by what went in and what came out, with what each kind of vertex keeps. A row's a, b, c, d
    are root indices in the tick-0 frame (d = -1: the empty pixel), the pair in index order; the observer names them
    (labels.vertex_names)."""
    turn: Counter[tuple[int, int, int, int]] = Counter()
    swap = 0
    for t, _, ra, rb, pr, rc, rd in plate.log:
        a0, b0 = at_tick_zero_arr(ra, t), at_tick_zero_arr(rb, t)
        c0 = at_tick_zero_arr(rc, t)
        d_raw = rd.copy()
        d_pos = rd >= 0
        if bool(d_pos.any()):
            d_raw[d_pos] = TICK_POW[(-t) % tick.DAY][rd[d_pos]]
        swap += int((pr == 1).sum())
        k = pr == -1
        rd_k = rd[k]
        d0_k = d_raw[k]
        d_sel = np.empty(len(rd_k), dtype=np.int64)
        for idx_row in range(len(rd_k)):
            d_sel[idx_row] = -1 if int(rd_k[idx_row]) < 0 else int(d0_k[idx_row])
        for a, b, c, d in zip(a0[k].tolist(), b0[k].tolist(), c0[k].tolist(), d_sel.tolist()):
            ai, bi, ci, di = int(a), int(b), int(c), int(d)
            if di >= 0 and ai > bi:
                ai, bi, ci, di = bi, ai, di, ci
            turn[(ai, bi, ci, di)] += 1
    rows: list[dict[str, Any]] = []
    kept = 0
    for (a, b, c, d), n in turn.most_common():
        qin, qout = float(CHARGE[a] + CHARGE[b]), float(CHARGE[c] + (CHARGE[d] if d >= 0 else 0.0))
        fin, fout = int(DAYSUM[a] + DAYSUM[b]), int(DAYSUM[c] + (DAYSUM[d] if d >= 0 else 0))
        if abs(qin - qout) < 1e-9:
            kept += n
        rows.append(dict(n=n, a=a, b=b, c=c, d=d, period=int(PURE[c]), q_in=qin, q_out=qout, f_in=fin, f_out=fout))
    total = sum(turn.values())
    return dict(turned=total, exchanged=swap, charge_kept=kept, rows=rows[:top])


def history_picture(plate: Plate, size: int = 480, gain: float = 1.0, ghost: Plate | None = None) -> NDArray[np.uint8]:
    """Place against tick: across, the place along the plate's drift diagonal; up, the tick.  Colours as the plate's;
    a white dot at every meeting that turned a pair."""
    if not plate.hist:
        return picture(np.zeros((5, size, size), dtype=np.int64), gain)
    d = np.array({'ii': (1, 1), 'iii': (1, -1), 'i': (1, 0)}[plate.layout], dtype=np.int64)
    t0, t1 = plate.hist[0][0], plate.hist[-1][0]
    us = [h[1] @ d for h in plate.hist]
    gus = [h[1] @ d for h in ghost.hist] if ghost is not None else []      # the same start run without meetings
    lo, hi = min(int(u.min()) for u in us + gus), max(int(u.max()) for u in us + gus)
    nu, nt = min(size, max(hi - lo + 1, 8)), min(size, max(t1 - t0 + 1, 8))   # native where it fits, binned where not
    span_u, span_t = max(hi - lo, 1), max(t1 - t0, 1)
    plate.axes = dict(lo=lo, span_u=span_u, nu=nu, t0=t0, span_t=span_t, nt=nt)
    rho = np.zeros((5, nt, nu), dtype=np.int64)
    for (t, _, sg), u in zip(plate.hist, us):
        ch_arr = sg.astype(np.int64) + 2
        t_bin = ((t - t0) * (nt - 1)) // span_t
        u_bin = ((u - lo) * (nu - 1)) // span_u
        flat_idx = ch_arr * nu + u_bin
        rho[:, t_bin, :] += np.bincount(flat_idx, minlength=5 * nu).reshape(5, nu)
    img = picture(rho, gain)
    for t, pl, _ra, _rb, pr, _c, _d in plate.log:
        k = pr == -1
        if bool(k.any()) and t0 <= t <= t1:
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


# -- C, P and the plate's own reversal (run 2718) -------------------------------------------------------------------
def copy_plate(p: Plate) -> Plate:
    """A copy of the plate, every array its own."""
    import copy
    return copy.deepcopy(p)


def conjugate(p: Plate) -> Plate:
    """C: every root to its opposite, the hidden ones too (in the tick-0 frame, which -1 commutes with)."""
    q = copy_plate(p)
    q.root = NEG[q.root]
    for name in ('hid', 'under_mate', 'under_own'):
        v = getattr(q, name)
        if v is not None:
            setattr(q, name, NEG[v])
    return q


def invert(p: Plate) -> Plate:
    """P: every place through the centre, x -> -x on the plate (mod L), the four links' coordinates with it, c -> -c
    (on the links this inverts the lattice time T = sum c as well as space)."""
    q = copy_plate(p)
    q.c = -q.c
    q.origin = ((-q.origin) % q.L).astype(np.int32)
    return q


def _first_inverter() -> NDArray[np.int64]:
    """An element c of W(E8) with c w c^-1 = w^-1, made from the tick's own word: w^-1 is the same reflections in the
    reverse order, and moving the first applied reflection s_k to the end is conjugation by s_k (s_k w s_k); a search
    over the orders of the word (each a direction on the edges of the diagram) reaches the reversed one."""
    from collections import deque
    order = tuple(tick.applied(tick.STANDARD_ORDER))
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
    """The sixty elements c of W(E8) with c w c = w^-1 (HL-17): +-c_1 w^k, k = 0..29, c_1 any one of them."""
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


def _plate_map(layout: str, sign: int) -> NDArray[np.int64]:
    """A: the map of the plate with LAYOUTS[layout][j] A = sign LAYOUTS[layout][3 - j] (links reversed in order)."""
    lay = LAYOUTS[layout]
    rows = next((i, j) for i in range(4) for j in range(i + 1, 4) if int(np.linalg.det(lay[[i, j]].astype(float))) != 0)
    sub = lay[list(rows)].astype(float)
    img = sign * lay[[3 - rows[0], 3 - rows[1]]].astype(float)
    a = np.linalg.solve(sub, img).round().astype(np.int64)
    assert bool((lay @ a == sign * lay[::-1]).all()), 'the layout does not carry the reversed links'
    return a


def reverse(p: Plate, sign: int = 1) -> Plate:
    """Theta, the plate's own reversal: theta(unstep^n S) = step^n theta(S) (tests/machine/test_cpt.py).

        (x, alpha, t)  ->  (M x, c alpha, -t),    c = sign c0,    (M x)_(3 - j) = sign x_j

    c w c = w^-1 turns the tick round; the links' order t mod 4 runs backwards on j -> 3 - j; the hop carries
    over because w c0 theta = -theta.  On the plate's pixels M is the map A of the layout.  Hidden roots (tick-0
    frame) go by c, since w^t c = c w^-t.  For the meetings that are their own inverse (True, 'light', 'pass') the
    meeting of the present tick is applied first: it sits on the boundary of the tick, after the hop going forward,
    before it going back.  'fuse' is not its own inverse and gets none: a fused chronon keeps its fusion with its age
    carried to -age, as the tick of fusion f goes to -f (no reversal of a fusing plate exists; the target test says so)."""
    q = copy_plate(p)
    if q._mode() in (True, 'light', 'pass', 'found'):
        q._meeting(False)
    m = REVERSE_ROOT[sign]
    q.root = m[q.root]
    for name in ('hid', 'under_mate', 'under_own'):
        v = getattr(q, name)
        if v is not None:
            setattr(q, name, m[v])
    q.c = (sign * q.c[:, ::-1]).astype(np.int32)
    q.origin = ((q.origin @ _plate_map(q.layout, sign)) % q.L).astype(np.int32)
    if q.age is not None and q.on is not None:
        q.age = np.where(q.on, 0, -q.age).astype(np.int64)
    q.t = -q.t
    q.met, q.log, q.hist, q.track = (0, 0, 0), [], [], False
    return q


# -- one arrow: the meetings Theta keeps (run 2719; tests/machine/test_arrow.py) -----------------------------------
# With the meeting on the tick's boundary, Theta = Theta_0 M and Theta S^-1 Theta^-1 = (Theta_0 M Theta_0) H, so for an
# involution M the step is reversed exactly when the meeting is its own conjugate under c0. Passing reads the bit just
# hopped <a, theta> and passes theta; c0 theta = -w^-1 theta carries it to the bit about to hop <a, w^-1 theta> = g(a).
# The two bits that meet at the boundary span (theta, w^-1 theta), on which c0 swaps theta and -w^-1 theta: the root of
# the boundary is theta - <theta, w^-1 theta> w^-1 theta, kept or negated by c0, and the only one (test_arrow).
_WINV: NDArray[np.int64] = np.round(np.linalg.inv(_w.astype(np.float64))).astype(np.int64)
WINV_THETA: int = int(e8.INDEX[tuple(int(v) for v in _WINV @ R[THETA])])          # w^-1 theta: the bit about to hop
_E_BOUNDARY: int = -int(PROD[THETA, WINV_THETA])
BOUNDARY: int = int(e8.INDEX[tuple(int(v) for v in R[THETA] + _E_BOUNDARY * R[WINV_THETA])])
BIT_BOTH: NDArray[np.int32] = PROD[:, BOUNDARY].astype(np.int32)                 # <a, theta> + e g(a)


def _pass_in(v: int, a: int, b: int) -> tuple[int, int]:
    ga, gb = int(PROD[a, v]), int(PROD[b, v])
    if ga + gb == 0 and abs(ga) == 1:
        return int(REFL[v, a]), int(REFL[v, b])
    return a, b


def pair_rule(rule: bool | str) -> Any:
    """The meeting of two chronons on one pixel as a map of their roots (a, b) -> (a', b'): True (turning), 'pass'
    (pass theta on the bit just hopped) or 'pass_both' (pass the boundary's root on the two bits read together)."""
    if rule is True:
        def turn(a: int, b: int) -> tuple[int, int]:
            p = int(PROD[a, b])
            return (int(NEG[b]), int(NEG[a])) if p == -1 else (b, a) if p == 1 else (a, b)
        return turn
    v = {'pass': THETA, 'pass_both': BOUNDARY}[str(rule)]
    return lambda a, b: _pass_in(v, a, b)


def conjugate_pair_rule(rule: bool | str, by: str, sign: int = 1) -> Any:
    """X M X^-1 on the roots: by 'T' the reversal's root map c = sign c0 (an involution), by 'CP' C = -1 (P keeps
    the roots and the pixel a meeting is on)."""
    m = pair_rule(rule)
    x = REVERSE_ROOT[sign] if by == 'T' else NEG

    def conj(a: int, b: int) -> tuple[int, int]:
        u, v = m(int(x[a]), int(x[b]))
        return int(x[u]), int(x[v])
    return conj


def pair_rule_defect(rule: bool | str, by: str, sign: int = 1) -> Any:
    """The share of ordered root pairs on which the meeting and its conjugate by X differ, among those on which either
    acts: 0 exactly when X keeps the meeting (a Fraction)."""
    from fractions import Fraction
    m, mc = pair_rule(rule), conjugate_pair_rule(rule, by, sign)
    acts = differ = 0
    for a in range(ROOT_COUNT):
        for b in range(ROOT_COUNT):
            u, v = m(a, b), mc(a, b)
            if u != (a, b) or v != (a, b):
                acts += 1
                differ += u != v
    return Fraction(differ, acts) if acts else Fraction(0)


class BothWaysPlate(Plate):
    """The plate with the two meetings forced by its reversal (both are their own inverse and their own conjugate by
    c0), beside the plate's own rules, which it runs unchanged:

    'pass_both'  (a, b) -> (s_v a, s_v b) on <a, v> = -<b, v> = +-1, v = BOUNDARY: the bit just hopped and the bit about
                 to hop read together; keeps a + b.
    'fuse_both'  two shown alone on a pixel with <a, b> = -1 and a + b pure fuse as in 'fuse' (the lower index takes the
                 sum, the other is hidden there); a fused chronon shown alone on the pixel of the partner it last fused
                 with splits back into the two. The fusions of a chronon are a stack threaded by pointers (top: the
                 partner last fused; below: the one before it), not by the tick of fusion, which Theta negates."""

    def __init__(self, L: int = 256, layout: str = 'ii') -> None:
        super().__init__(L, layout)
        self.top: NDArray[np.int64] | None = None
        self.below: NDArray[np.int64] | None = None
        self.fused: int = 0
        self.split: int = 0

    def _meeting(self, log: bool = False) -> None:
        if self._mode() == 'found':
            self._found_meeting(log)
            return
        if self.meet == 'pass_both':
            p = self.pixels()
            pid = p[:, 1].astype(np.int64) * self.L + p[:, 0]
            ia, ib = _pairs_alone(pid)
            ra, rb = self.root[ia], self.root[ib]
            ga, gb = BIT_BOTH[ra], BIT_BOTH[rb]
            k = (ga + gb == 0) & (np.abs(ga) == 1)
            self.root[ia[k]], self.root[ib[k]] = REFL[BOUNDARY, ra[k]], REFL[BOUNDARY, rb[k]]
            self.met = (int(k.sum()), 0, int(len(ia)))
            self._count(ia[k], ib[k])
            return
        if self.meet == 'fuse_both':
            self._fuse_both()
            return
        super()._meeting(log)

    def _fuse_both(self) -> None:
        n = len(self.root)
        if self.on is None or len(self.on) != n:
            self.on, self.hid = np.ones(n, dtype=bool), at_tick_zero_arr(self.root, self.t).copy()
            self.mate = np.full(n, -1, dtype=np.int64)
            self.under_mate, self.under_own = self.hid.copy(), self.hid.copy()
            self.top, self.below = np.full(n, -1, dtype=np.int64), np.full(n, -1, dtype=np.int64)
        assert self.hid is not None and self.mate is not None and self.under_mate is not None
        assert self.under_own is not None and self.top is not None and self.below is not None
        p = self.pixels()
        pid = p[:, 1].astype(np.int64) * self.L + p[:, 0]
        pid_on = np.where(self.on, pid, -1 - np.arange(n, dtype=np.int64))
        ia, ib = _pairs_alone(pid_on)
        lone = _alone(pid_on)
        lone = lone[self.on[lone]]
        j = self.top[lone]
        has = j >= 0
        lone, j = lone[has], j[has]
        back = pid[j] == pid[lone]
        si, sj = lone[back], j[back]                          # split: a fused chronon alone on its last partner's pixel
        ra, rb = self.root[ia], self.root[ib]
        c = REFL[rb, ra]
        k = (PROD[ra, rb] == -1) & (PURE[c] > 0)
        i1, i2 = ia[k], ib[k]
        w = TICK_POW[self.t % tick.DAY]
        # split (pop)
        self.root[si], self.root[sj] = w[self.hid[si]], w[self.hid[sj]]
        self.hid[si], self.hid[sj] = self.under_mate[sj], self.under_own[sj]
        self.top[si], self.below[sj] = self.below[sj], -1
        self.on[sj], self.mate[sj] = True, -1
        # fuse (push)
        self.under_mate[i2], self.under_own[i2] = self.hid[i1], self.hid[i2]
        self.hid[i1], self.hid[i2] = at_tick_zero_arr(ra[k], self.t), at_tick_zero_arr(rb[k], self.t)
        self.below[i2], self.top[i1] = self.top[i1], i2
        self.root[i1], self.on[i2], self.mate[i2] = c[k], False, i1
        self.fused, self.split = int(k.sum()), int(len(si))
        self.met = (int(k.sum()) + int(len(si)), 0, int(len(ia)))
        self._count(np.concatenate([i1, si]), np.concatenate([i2, sj]))


def _sorted_runs(pid: NDArray[np.int64]) -> tuple[NDArray[np.int64], NDArray[np.int64], NDArray[np.int64]]:
    order = np.array(sorted(range(len(pid)), key=lambda idx: int(pid[idx])), dtype=np.int64)
    sp = pid[order]
    start = np.ones(len(sp), dtype=bool)
    start[1:] = sp[1:] != sp[:-1]
    first = np.nonzero(start)[0]
    size = np.diff(np.append(first, len(sp)))
    return order, first, size


def _pairs_alone(pid: NDArray[np.int64]) -> tuple[NDArray[np.int64], NDArray[np.int64]]:
    """The pairs alone on a pixel (exactly two), the lower index first, as Plate._meeting pairs them."""
    order, first, size = _sorted_runs(pid)
    i = first[size == 2]
    return order[i], order[i + 1]


def _alone(pid: NDArray[np.int64]) -> NDArray[np.int64]:
    """The chronons alone on their pixel."""
    order, first, size = _sorted_runs(pid)
    return order[first[size == 1]]


def reverse_both(p: Plate, sign: int = 1) -> Plate:
    """Theta for every meeting that is its own inverse (BothWaysPlate's two included): the meeting of the present
    tick first (on the boundary), then plate.reverse with the meeting held. The stack's pointers are kept."""
    q = copy_plate(p)
    meet = q.meet
    if meet:
        q._meeting(False)
    q.meet = False
    r = reverse(q, sign)
    r.meet = meet
    return r


# -- one arrow: the counts of the beginning and the matter excess (run 2721; tests/machine/test_one_arrow.py) -----------
def _shown(p: Plate) -> NDArray[np.bool_]:
    return np.ones(len(p.root), dtype=bool) if p.on is None else p.on.astype(bool)


def occupied_pixels(p: Plate) -> int:
    """K: the number of pixels on which a chronon is shown (a coarse-grained count of what the plate shows)."""
    pix = p.pixels()[_shown(p)]
    return int(len({(int(x), int(y)) for x, y in pix}))


def occupation_entropy(p: Plate) -> float:
    """H = - sum_x (n_x/N) ln(n_x/N), n_x the chronons shown on pixel x, N = sum n_x (Shannon, nats)."""
    pix = p.pixels()[_shown(p)]
    n = Counter((int(x), int(y)) for x, y in pix)
    tot = sum(n.values())
    return float(-sum(k / tot * np.log(k / tot) for k in n.values())) + 0.0 if tot else 0.0


def baryon_number(p: Plate) -> Any:
    """B of the chronons shown, each named by its root in the tick-0 frame (particles.invariants.baryon: a third a
    quark, minus a third an antiquark), a Fraction."""
    from physics import particles
    from physics.particles import invariants
    r0 = at_tick_zero_arr(p.root, p.t)[_shown(p)]
    return invariants.baryon(particles.particle(e8.ROOTS[int(i)]) for i in r0)


def lights(p: Plate) -> int:
    """N_gamma: the chronons shown on light's roots +-u2 (|sigma| = 2, in the tick-0 frame)."""
    r0 = at_tick_zero_arr(p.root, p.t)[_shown(p)]
    return int((np.abs(SIGMA[r0]) == 2).sum())


def baryon_to_photon(p: Plate) -> float:
    """eta_B on the plate: |B|/N_gamma (infinite when B != 0 and no light is shown; 0 when B = 0)."""
    b = abs(baryon_number(p))
    return 0.0 if b == 0 else float(b) / lights(p) if lights(p) else float('inf')
