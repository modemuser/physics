"""The raster's meetings, read by the modem on the machine's ticking raster (run 2743; the rules of runs 2133 to 2731).

The machine's raster (modem.screen.raster.Raster) only ticks: every chronon hops by its bit on link t mod 4 and turns,
(x, alpha) -> (x + g(alpha) n_j, w alpha). Finding two chronons on one pixel is the modem's (places are the modem's),
and so is what is done with them: this raster is the machine's with the meetings added on the tick's boundary. With
meet = False it is the machine's raster exactly.

The modes (put in, set by the caller; config.meeting_rules = 'found' replaces any of them by the found meeting):
    True         turning: <a, b> = -1: (a, b) -> (-b, -a); +1: (a, b) -> (b, a) (CRY-1579; an involution)
    'light'      annihilation in one event with a hidden root (the light the chronon turns into)
    'fuse'       two become one when a + b is a root of one wave only (CRY-973), the other hidden; a step back splits
    'pass'       passing the bit: (a, b) -> (s_theta a, s_theta b) on opposite bits
    'pass_both', 'fuse_both'   (BothWaysRaster) the two meetings forced by the raster's reversal (run 2719)
    'found'      (runs 2725 to 2728) two bare opposites become the two lights of modem.screen.meeting_rule.meet; two such
                 lights give the pair back; two bare whose sum is a root fuse by the bracket (run 2743), and a fused
                 one alone on the pixel of the one it holds splits; anything else passes
Theta, C and P of a raster with meetings (reverse, conjugate) carry the hidden roots too; the meeting of the present
tick sits on the tick's boundary.
"""
from __future__ import annotations

from collections import Counter
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics import config
from physics.math import e8
from physics.math.counts import ROOT_COUNT
from physics.modem.screen import raster as E
from physics.machine import tick
from physics.modem.screen.raster import (BIT, BIT_BOTH, BOUNDARY, CHARGE, DAYSUM, HOP, NEG, PROD, PURE, REFL,
                                         REVERSE_ROOT, SIGMA, THETA, TICK_POW, U2NEG, U2POS, at_tick_zero_arr,
                                         picture)

_where_mask_i16 = E._where_mask_i16
_where_mask_i32 = E._where_mask_i32
_where_mask_i64 = E._where_mask_i64


class Raster(E.Raster):
    """The machine's raster with the modem's meetings on the tick's boundary."""

    def __init__(self, L: int = 256, layout: str = 'ii') -> None:
        super().__init__(L, layout)
        self.meet: bool | str = False
        self.met: tuple[int, int, int] = (0, 0, 0)           # meetings on an empty raster (a put-in); last tick's counts
        self.log: list[tuple[int, NDArray[np.int32], NDArray[np.int16], NDArray[np.int16], NDArray[np.int32], NDArray[np.int16], NDArray[np.int16]]] = []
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
        self.held: NDArray[np.int64] | None = None           # 'found': the chronon a fused one holds (-1: none; run 2743)

    @property
    def off_t(self) -> NDArray[np.int64] | None:
        """The observer's reading of the tick of each held fusion, t - age (-1 for a chronon shown); the step never
        reads it."""
        if self.age is None or self.on is None:
            return None
        return np.where(self.on, -1, self.t - self.age).astype(np.int64)

    # -- the tick with the meetings on its boundary -------------------------------------------------------------
    def step(self, n: int = 1) -> None:
        for _ in range(n):
            self._sgn = 1
            mode = self._mode()
            if mode in ('light', 'found'):               # this meeting comes before the hop, so the lights part at once
                self._meeting(self.track)
            self.advance(self.on)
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
            if self.age is not None and self.on is not None:
                self.age[~self.on] -= 1                  # a held fusion is a tick younger
            self.retreat(self.on)
            if mode in ('light', 'found'):
                self._meeting(False)
                while self.log and self.log[-1][0] >= self.t:
                    self.log.pop()

    def jump(self, periods: int = 1) -> None:
        """Sixty ticks at once (free hop only)."""
        assert not self.meet, 'with meetings every tick must be stepped'
        super().jump(periods)

    def class_counts(self) -> NDArray[np.int64]:
        """rho[s + 2, y, x]: chronons of each of the five classes at each pixel (shown ones; a fused root of one wave
        drawn in the last colour)."""
        p = self.pixels()
        cls = self.sigma() + 2
        if self._mode() == 'fuse':
            cls = _where_mask_i32(PURE[self.root] > 0, 4, cls)                # one wave only: drawn in the last colour
        idx = cls * self.L * self.L + p[:, 1] * self.L + p[:, 0]
        if self.on is not None:
            idx = idx[self.on]
        return np.bincount(idx, minlength=5 * self.L * self.L).reshape(5, self.L, self.L)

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
            from physics import config
            if config.get("fusion_makes") == "any root":
                minus = pr == -1                                             # any root: steady parts add (run 2852)
            else:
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
                fallback = _where_mask_i16(E._SIGN[r0] > 0, np.full(len(r0), U2NEG, dtype=np.int16), np.full(len(r0), U2POS, dtype=np.int16))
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
        """The meeting the raster runs: its caller's mode, or 'found' when config's meeting_rules is 'found' and the raster
        meets at all (run 2731)."""
        if self.meet and config.get('meeting_rules') == 'found':
            return 'found'
        return self.meet

    def _found_meeting(self, log: bool = False) -> None:
        """The found meeting (runs 2725 to 2728, modem.screen.meeting_rule.meet; the bracket's fusion, run 2743), on the
        chronons shown:
            two alone on a pixel, both bare and opposite, b = -a:   (a, -a) -> (w^t e u2 hiding a0, w^t (-e) u2 hiding
                                              -a0),  a0 = w^-t a, e = sgn(a0) (modem.stack.signs);
            two lights shown opposite, hidden opposite, the first's move sgn of its hidden:   the pair (w^t a0, -w^t a0);
            two alone on a pixel, both bare, a + b a root (<a, b> = -1):   the bracket [E_a, E_b] = N E_(a+b)
                                              (modem.screen.meeting.fuse): the lower index shows a + b, the other is held,
                                              hidden on the pixel; each keeps its own tick-0 root in hid;
            a fused chronon shown alone on the pixel of the one it holds:   the two again, w^t a0 and w^t b0 (the
                                              fusion run back);
            anything else passes.
        A chronon carries in hid its polarisation (tick-0 frame) when it is a light and its own tick-0 root otherwise,
        and in held the one it holds (so a chronon carries all its state). An involution: done twice it gives back what
        went in, so it sits on the tick's boundary and Theta carries it to itself."""
        n = len(self.root)
        if self.hid is None or len(self.hid) != n:
            self.hid = at_tick_zero_arr(self.root, self.t).copy()
        if self.on is None or len(self.on) != n:
            self.on, self.mate = np.ones(n, dtype=bool), np.full(n, -1, dtype=np.int64)
            self.age = np.zeros(n, dtype=np.int64)
        if self.held is None or len(self.held) != n:
            self.held = np.full(n, -1, dtype=np.int64)
        p = self.pixels()
        pid = p[:, 1].astype(np.int64) * self.L + p[:, 0]
        pid_on = np.where(self.on, pid, -1 - np.arange(n, dtype=np.int64))       # a held chronon meets nothing
        ia, ib = _pairs_alone(pid_on)
        lone = _alone(pid_on)
        lone = lone[self.on[lone] & (self.held[lone] >= 0)]
        split = pid[self.held[lone]] == pid[lone]
        si = lone[split]
        sj = self.held[si]
        ra, rb = self.root[ia], self.root[ib]
        a0, b0 = at_tick_zero_arr(ra, self.t), at_tick_zero_arr(rb, self.t)
        ha, hb = self.hid[ia], self.hid[ib]
        bare = (ha == a0) & (hb == b0) & (self.held[ia] < 0) & (self.held[ib] < 0)
        make = bare & (b0 == NEG[a0])
        mover = np.where(a0 == U2POS, 1, np.where(a0 == U2NEG, -1, 0))
        back = ~make & (mover != 0) & (b0 == NEG[a0]) & (hb == NEG[ha]) & (mover == E._SIGN[ha])
        fuse = bare & (PROD[ra, rb] == -1)
        w = TICK_POW[self.t % tick.DAY]
        e = E._SIGN[a0[make]]
        up = np.where(e > 0, U2POS, U2NEG).astype(np.int16)
        self.root[ia[make]], self.root[ib[make]] = w[up], w[NEG[up]]
        self.root[ia[back]], self.root[ib[back]] = w[ha[back]], w[hb[back]]
        self.hid[ia[make]], self.hid[ib[make]] = a0[make], b0[make]
        self.hid[ia[back]], self.hid[ib[back]] = ha[back], hb[back]
        # the fusion run back: both show their own roots again (hid kept them in the tick-0 frame)
        self.root[si], self.root[sj] = w[self.hid[si]], w[self.hid[sj]]
        self.held[si], self.on[sj], self.mate[sj] = -1, True, -1
        # the bracket's fusion: a + b where <a, b> = -1, the other held
        i1, i2 = ia[fuse], ib[fuse]
        self.root[i1] = REFL[rb[fuse], ra[fuse]]
        self.held[i1], self.on[i2], self.mate[i2], self.age[i2] = i2, False, i1, 0
        k = make | back | fuse
        self.met = (int(k.sum()) + len(si), 0, int(len(ia)))
        self._count(np.concatenate([ia[k], si]), np.concatenate([ib[k], sj]))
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


# -- histories: every meeting is a vertex, every chronon between meetings a line ---------------------------------------
def vertices(raster: Raster, top: int = 6) -> dict[str, Any]:
    """The meetings so far, by what went in and what came out, with what each kind of vertex keeps. A row's a, b, c, d
    are root indices in the tick-0 frame (d = -1: the empty pixel), the pair in index order; the observer names them
    (labels.vertex_names)."""
    turn: Counter[tuple[int, int, int, int]] = Counter()
    swap = 0
    for t, _, ra, rb, pr, rc, rd in raster.log:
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


def history_picture(raster: Raster, size: int = 480, gain: float = 1.0, ghost: E.Raster | None = None) -> NDArray[np.uint8]:
    """Place against tick: across, the place along the raster's drift diagonal; up, the tick.  Colours as the raster's;
    a white dot at every meeting that turned a pair."""
    if not raster.hist:
        return picture(np.zeros((5, size, size), dtype=np.int64), gain)
    d = np.array({'ii': (1, 1), 'iii': (1, -1), 'i': (1, 0)}[raster.layout], dtype=np.int64)
    t0, t1 = raster.hist[0][0], raster.hist[-1][0]
    us = [h[1] @ d for h in raster.hist]
    gus = [h[1] @ d for h in ghost.hist] if ghost is not None else []      # the same start run without meetings
    lo, hi = min(int(u.min()) for u in us + gus), max(int(u.max()) for u in us + gus)
    nu, nt = min(size, max(hi - lo + 1, 8)), min(size, max(t1 - t0 + 1, 8))   # native where it fits, binned where not
    span_u, span_t = max(hi - lo, 1), max(t1 - t0, 1)
    raster.axes = dict(lo=lo, span_u=span_u, nu=nu, t0=t0, span_t=span_t, nt=nt)
    rho = np.zeros((5, nt, nu), dtype=np.int64)
    for (t, _, sg), u in zip(raster.hist, us):
        ch_arr = sg.astype(np.int64) + 2
        t_bin = ((t - t0) * (nt - 1)) // span_t
        u_bin = ((u - lo) * (nu - 1)) // span_u
        flat_idx = ch_arr * nu + u_bin
        rho[:, t_bin, :] += np.bincount(flat_idx, minlength=5 * nu).reshape(5, nu)
    img = picture(rho, gain)
    for t, pl, _ra, _rb, pr, _c, _d in raster.log:
        k = pr == -1
        if bool(k.any()) and t0 <= t <= t1:
            img[((t - t0) * (nt - 1)) // span_t, ((pl[k] @ d - lo) * (nu - 1)) // span_u, :3] = 255
    for (t, _, _), u in zip(ghost.hist if ghost is not None else [], gus):
        if t0 <= t <= t1:
            r, c = ((t - t0) * (nt - 1)) // span_t, ((u - lo) * (nu - 1)) // span_u
            dark = img[r, c, :3].sum(-1) == 0
            img[r, c[dark], :3] = 70                                         # grey where the raster's own trail is not
    rows = (np.arange(size) * nt) // size
    cols = (np.arange(size) * nu) // size
    return np.ascontiguousarray(img[rows[::-1]][:, cols])                    # the first tick at the bottom


# -- C and the raster's own reversal with the hidden roots (run 2718) ------------------------------------------------
_HIDDEN = ('hid', 'under_mate', 'under_own')


def conjugate(p: E.Raster) -> E.Raster:
    """C: every root to its opposite, the hidden ones too (in the tick-0 frame, which -1 commutes with)."""
    q = E.conjugate(p)
    for name in _HIDDEN:
        v = getattr(q, name, None)
        if v is not None:
            setattr(q, name, NEG[v])
    return q


def reverse(p: E.Raster, sign: int = 1) -> E.Raster:
    """Theta, the raster's own reversal (modem.screen.raster.reverse) with the meetings: for the meetings that are their own
    inverse (True, 'light', 'pass', 'found') the meeting of the present tick is applied first: it sits on the boundary
    of the tick, after the hop going forward, before it going back.  Hidden roots (tick-0 frame) go by c, since
    w^t c = c w^-t.  'fuse' is not its own inverse and gets none: a fused chronon keeps its fusion with its age carried
    to -age, as the tick of fusion f goes to -f (no reversal of a fusing raster exists; the target test says so)."""
    q = E.copy_raster(p)
    if isinstance(q, Raster) and q._mode() in (True, 'light', 'pass', 'found'):
        q._meeting(False)
    r = E.reverse(q, sign)
    m = REVERSE_ROOT[sign]
    for name in _HIDDEN:
        v = getattr(r, name, None)
        if v is not None:
            setattr(r, name, m[v])
    if isinstance(r, Raster):
        if r.age is not None and r.on is not None:
            r.age = np.where(r.on, 0, -r.age).astype(np.int64)
        r.met, r.log = (0, 0, 0), []
    return r


# -- one arrow: the meetings Theta keeps (run 2719; tests/machine/test_arrow.py) -----------------------------------
# With the meeting on the tick's boundary, Theta = Theta_0 M and Theta S^-1 Theta^-1 = (Theta_0 M Theta_0) H, so for an
# involution M the step is reversed exactly when the meeting is its own conjugate under c0. Passing reads the bit just
# hopped <a, theta> and passes theta; c0 theta = -w^-1 theta carries it to the bit about to hop <a, w^-1 theta> = g(a).
# The two bits that meet at the boundary span (theta, w^-1 theta), on which c0 swaps theta and -w^-1 theta: the root of
# the boundary is theta - <theta, w^-1 theta> w^-1 theta, kept or negated by c0, and the only one (test_arrow;
# modem.screen.raster.BOUNDARY).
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


class BothWaysRaster(Raster):
    """The raster with the two meetings forced by its reversal (both are their own inverse and their own conjugate by
    c0), beside the raster's own rules, which it runs unchanged:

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
    """The pairs alone on a pixel (exactly two), the lower index first, as Raster._meeting pairs them."""
    order, first, size = _sorted_runs(pid)
    i = first[size == 2]
    return order[i], order[i + 1]


def _alone(pid: NDArray[np.int64]) -> NDArray[np.int64]:
    """The chronons alone on their pixel."""
    order, first, size = _sorted_runs(pid)
    return order[first[size == 1]]


def reverse_both(p: E.Raster, sign: int = 1) -> E.Raster:
    """Theta for every meeting that is its own inverse (BothWaysRaster's two included): the meeting of the present
    tick first (on the boundary), then reverse with the meeting held. The stack's pointers are kept."""
    q = E.copy_raster(p)
    meet = getattr(q, 'meet', False)
    if meet:
        q._meeting(False)
    q.meet = False
    r = reverse(q, sign)
    r.meet = meet
    return r


# -- one arrow: the counts of the beginning and the matter excess (run 2721; tests/modem/modulation/test_one_arrow.py) -----------
def _shown(p: E.Raster) -> NDArray[np.bool_]:
    on = getattr(p, 'on', None)
    return np.ones(len(p.root), dtype=bool) if on is None else on.astype(bool)


def occupied_pixels(p: E.Raster) -> int:
    """K: the number of pixels on which a chronon is shown (a coarse-grained count of what the raster shows)."""
    pix = p.pixels()[_shown(p)]
    return int(len({(int(x), int(y)) for x, y in pix}))


def occupation_entropy(p: E.Raster) -> float:
    """H = - sum_x (n_x/N) ln(n_x/N), n_x the chronons shown on pixel x, N = sum n_x (Shannon, nats)."""
    pix = p.pixels()[_shown(p)]
    n = Counter((int(x), int(y)) for x, y in pix)
    tot = sum(n.values())
    return float(-sum(k / tot * np.log(k / tot) for k in n.values())) + 0.0 if tot else 0.0


def baryon_number(p: E.Raster) -> Any:
    """B of the chronons shown, each named by its root in the tick-0 frame (math.kind.invariants.baryon: a third a
    quark, minus a third an antiquark), a Fraction."""
    from physics.modem import kind as particles
    from physics.math.kind import invariants
    r0 = at_tick_zero_arr(p.root, p.t)[_shown(p)]
    return invariants.baryon(particles.particle(e8.ROOTS[int(i)]) for i in r0)


def lights(p: E.Raster) -> int:
    """N_gamma: the chronons shown on light's roots +-u2 (|sigma| = 2, in the tick-0 frame)."""
    r0 = at_tick_zero_arr(p.root, p.t)[_shown(p)]
    return int((np.abs(SIGMA[r0]) == 2).sum())


def baryon_to_photon(p: E.Raster) -> float:
    """eta_B on the raster: |B|/N_gamma (infinite when B != 0 and no light is shown; 0 when B = 0)."""
    b = abs(baryon_number(p))
    return 0.0 if b == 0 else float(b) / lights(p) if lights(p) else float('inf')
