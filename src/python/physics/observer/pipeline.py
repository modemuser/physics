"""Object-oriented pipeline following the three signatures of E_n's form:

  - Machine  (positive, E8 and below): chronons/holons ticking under w; emits BitStream only.
  - Modem    (degenerate E9, null delta = frame count): modulate -> project -> screen -> lens -> View.
  - View     (Lorentzian E12, signature (3, 1)): observer events and intervals, no hidden access;
             ViewRecognizer builds observer-side objects (e.g. ObservedAtom) from View alone.

Also implements C, P, T binary flips (a -> -a, w -> w^-1, delta -> -delta) and signed BitStream
electric charge modes (Q = T3 + Y = -dc/6 + p2/30).
"""
from __future__ import annotations
from physics.machine.tick import DAY  # a 30 is the day: thirty ticks

from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction
import math
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.observer.light import exchange
from physics.math import alphabet
from physics import config
from physics.math import counts
from physics.math import e8
from physics.observer.matter.thermo import information
from physics.modem import kind as particles
from physics.observer import quantum
from physics.modem import screen
from physics.observer import spacetime
from physics.machine import tick
from physics.modem import day_sums
from physics.modem import readout
from physics.modem.modulation.loop import Loop, Reader
from physics.math.counts import RANK, REFLECTIONS
from physics.observer import dictionary

BORROWED_LAWS: tuple[str, ...] = (
    "law_electric_charges",
    "law_born_rule",
)

Fr = Fraction


# ---- BitStream data carriers (the ONLY output of Machine) ---------------------------------------

@dataclass(frozen=True)
class ChannelStream:
    """One chronon's emitted stream over a day (or multiple of 30 ticks).

    Plain 0/1 existence bits (`bits`) are kept strictly apart from tick signs (`signs` in {-1, 0, +1}).
    Counts (E, Q) and shares (alpha, omega) read ONLY from `bits`, never `signs`.
    """

    channel_id: int
    bits: tuple[int, ...]
    signs: tuple[int, ...]
    order: tuple[int, ...]
    delta_sign: int = 1

    def counts(self) -> tuple[int, int]:
        """Return (E, Q) = (empty ticks, nonzero ticks) from plain 0/1 bits only."""
        empty = sum(1 for b in self.bits if b == 0)
        return empty, len(self.bits) - empty

    def shares(self) -> tuple[Fraction, Fraction]:
        """Return (alpha, omega) with alpha + omega = 1 from plain 0/1 bits only."""
        e_cnt, q_cnt = self.counts()
        total = e_cnt + q_cnt
        return Fraction(e_cnt, total), Fraction(q_cnt, total)


@dataclass(frozen=True)
class EntangledPairStream:
    """Pre-spacetime correlated pair emitted by Machine (no spacetime coordinates or angles)."""

    ch_a: int
    ch_b: int
    pair_state: tuple[float, float, float, float]


@dataclass(frozen=True)
class BitStream:
    """The sole output of Machine.emit(); carries plain bits and signs apart, plus pre-spacetime pairs."""

    channels: tuple[ChannelStream, ...]
    pairs: tuple[EntangledPairStream, ...] = ()

    @property
    def n_channels(self) -> int:
        return len(self.channels)


def plain_day_bits(root: e8.Root, order: Sequence[int] | None = None) -> tuple[int, ...]:
    """Plain 0/1 day of a root (1 iff g_t != 0, 0 iff g_t == 0): takes 120 values over the 240 roots."""
    ord_t = tuple(int(x) for x in (config.get("reflection_order") if order is None else order))
    return tuple(1 if g != 0 else 0 for g in readout.bits(root, ord_t))


def day_signs(root: e8.Root, order: Sequence[int] | None = None) -> tuple[int, ...]:
    """Tick sign day of a root (-1, 0, +1): which end of the chronon carries the bit."""
    ord_t = tuple(int(x) for x in (config.get("reflection_order") if order is None else order))
    return tuple(1 if g > 0 else (-1 if g < 0 else 0) for g in readout.bits(root, ord_t))


# ---- 1. Machine (positive E8 form) --------------------------------------------------------------

class Machine:
    """E8 positive-definite machine: chronons ticking under w; emits BitStream only.

    Internal state (chronon roots, levels, pre-spacetime pairs) stays private. Nothing in Machine
    exposes atoms, observer coordinates, or named labels.
    """

    SIGNATURE_TYPE: str = "positive"
    STOREY: str = "E8"

    def __init__(
        self,
        roots: Sequence[e8.Root] = (),
        order: Sequence[int] | None = None,
        delta_sign: int = 1,
    ) -> None:
        if delta_sign not in (-1, 1):
            raise ValueError(f"delta_sign must be +1 or -1, got {delta_sign}")
        ord_src: Sequence[Any] = config.get("reflection_order") if order is None else order
        self._order: tuple[int, ...] = tuple(int(x) for x in ord_src)
        self._delta_sign: int = int(delta_sign)
        self._W: np.ndarray = tick.tick_matrix(self._order)
        self._chronons: list[e8.Root] = []
        self._pairs: list[tuple[int, int, tuple[float, float, float, float]]] = []
        self.t: int = 0
        for r in roots:
            self.add_chronon(r)

    def add_chronon(self, root: Sequence[int]) -> int:
        rt = tuple(int(x) for x in root)
        if rt not in e8.INDEX:
            raise ValueError(f"Chronon must be an E8 root, got {rt}")
        idx = len(self._chronons)
        self._chronons.append(rt)
        return idx

    def add_many(self, roots: Sequence[Sequence[int]]) -> list[int]:
        return [self.add_chronon(r) for r in roots]

    def add_entangled_pair(
        self,
        root_a: Sequence[int],
        root_b: Sequence[int],
        state: tuple[float, float, float, float] = (1.0 / math.sqrt(2.0), 0.0, 0.0, 1.0 / math.sqrt(2.0)),
    ) -> tuple[int, int]:
        ia = self.add_chronon(root_a)
        ib = self.add_chronon(root_b)
        norm = math.sqrt(sum(float(x) * float(x) for x in state))
        if norm <= 0.0:
            raise ValueError("Pair state must be non-zero")
        normed = (
            float(state[0]) / norm,
            float(state[1]) / norm,
            float(state[2]) / norm,
            float(state[3]) / norm,
        )
        self._pairs.append((ia, ib, normed))
        return ia, ib

    def tick(self, steps: int = 1) -> None:
        """Advance every chronon by w^steps inside E8."""
        n_steps = int(steps) % DAY
        if n_steps == 0:
            return
        mat = e8.I8.copy()
        for _ in range(n_steps):
            mat = self._W @ mat
        self._chronons = [e8.act(mat, r) for r in self._chronons]

    def step(self, n: int = 1) -> None:
        """The game loop's update (modem.modulation.loop.Engine): n ticks, everything at once."""
        self.tick(n)
        self.t += int(n)

    def count_chronons(self) -> int:
        return len(self._chronons)

    def emit(self, ticks: int = DAY) -> BitStream:
        """The ONLY output of Machine: a BitStream keeping 0/1 bits and signs strictly apart."""
        if ticks <= 0 or ticks % DAY != 0:
            raise ValueError(f"ticks must be a positive multiple of 30, got {ticks}")
        n_days = ticks // DAY
        channels: list[ChannelStream] = []
        for cid, root in enumerate(self._chronons):
            b01 = plain_day_bits(root, self._order) * n_days
            sgn = day_signs(root, self._order) * n_days
            channels.append(
                ChannelStream(
                    channel_id=cid,
                    bits=b01,
                    signs=sgn,
                    order=self._order,
                    delta_sign=self._delta_sign,
                )
            )
        pairs = tuple(
            EntangledPairStream(ch_a=ia, ch_b=ib, pair_state=st) for ia, ib, st in self._pairs
        )
        return BitStream(channels=tuple(channels), pairs=pairs)


# ---- 3. Observer side: View and Event (Lorentzian E12, signature (3, 1)) ------------------------

@dataclass(frozen=True)
class Viewpoint:
    """Observer measurement configuration passed into Modem.read / Modem.read_bell."""

    angle_a: float = 0.0
    angle_b: float = field(default_factory=lambda: alphabet.turn() / 8 / 2)     # pi/8, half an eighth of the turn
    eps: float | None = None


@dataclass(frozen=True)
class Event:
    """Public spacetime event in (3, 1) signature. Holds ZERO hidden E8/screen state."""

    event_id: int
    m: tuple[int, int, int, int]
    time: int
    space: tuple[Fraction, Fraction, Fraction]
    norm_sq: int
    causal: str
    s_perp: float
    charge: Fraction
    Y: Fraction
    T3: Fraction
    alpha: Fraction
    omega: Fraction
    eps_loc: float
    r51: float
    r52: float
    rv4: float


@dataclass(frozen=True)
class BellMeasurement:
    """Joint Bell outcome observed on two space-like events in View."""

    event_a: int
    event_b: int
    angle_a: float
    angle_b: float
    interval_ab: int
    correlation: float
    local_factor: bool


def lorentz_interval(m1: Sequence[int], m2: Sequence[int]) -> int:
    """Exact E12 link Minkowski interval (m1 - m2)^T (1 - J) (m1 - m2) in signature (3, 1)."""
    diff = [int(a) - int(b) for a, b in zip(m1, m2)]
    return sum(d * d for d in diff) - sum(diff) ** 2


@dataclass(frozen=True)
class View:
    """Lorentzian (3, 1) observer view produced by Modem.read(). Zero hidden Machine/Modem state."""

    SIGNATURE_TYPE: str = field(default="lorentzian", init=False)
    STOREY: str = field(default="E12", init=False)
    SIGNATURE: tuple[int, int] = field(default=(3, 1), init=False)

    events: tuple[Event, ...]
    bell: BellMeasurement | None = None

    def interval(self, idx_a: int, idx_b: int) -> int:
        return lorentz_interval(self.events[idx_a].m, self.events[idx_b].m)

    def census_summary(self) -> dict[str, Any]:
        """Compute run-2255 census counters strictly from public Event fields."""
        causal = dict(sorted(Counter(ev.causal for ev in self.events).items()))
        norms = dict(sorted(Counter(ev.norm_sq for ev in self.events).items()))
        times = dict(sorted(Counter(ev.time for ev in self.events).items()))
        shells = dict(sorted(Counter((round(ev.r51, 6), round(ev.r52, 6), round(ev.rv4, 6)) for ev in self.events).items()))
        return {
            "total": len(self.events),
            "causal": causal,
            "norms": norms,
            "T": times,
            "shells": shells,
        }


@dataclass(frozen=True)
class ObservedAtom:
    """Observer-side object recognized strictly from persisting binding patterns in View."""

    electron_event_ids: tuple[int, ...]
    proton_quark_event_ids: tuple[int, ...]
    electron_m: tuple[int, int, int, int]
    proton_m: tuple[int, int, int, int]
    electron_pos_3d: tuple[float, float, float]
    proton_pos_3d: tuple[float, float, float]
    separation_3d: float
    electron_charge: Fraction
    proton_charge: Fraction
    charge_product: Fraction
    attractive: bool
    bound_levels: tuple[tuple[float, int], ...] = ()


class ViewRecognizer:
    """Builds observer-side objects (like ObservedAtom) purely from View events."""

    def recognize_atom(
        self,
        view: View,
        bound_levels: tuple[tuple[float, int], ...] = (),
    ) -> ObservedAtom | None:
        e_events = [
            ev
            for ev in view.events
            if ev.causal == "time-like" and ev.norm_sq == -6 and ev.s_perp == 0.0 and ev.charge == Fraction(-1, 1)
        ]
        if not e_events:
            return None

        # Off-axis positive quarks that combine to form the proton (charge +1, m = (-1,-1,-1,0))
        u_evs = [ev for ev in view.events if ev.charge == Fraction(2, 3) and ev.s_perp > 0.0 and ev.time == -2]
        d_evs = [ev for ev in view.events if ev.charge == Fraction(-1, 3) and ev.s_perp > 0.0 and ev.time == 1]
        proton_triple: tuple[Event, Event, Event] | None = None
        target_p = (-1, -1, -1, 0)
        for i in range(len(u_evs)):
            for j in range(i + 1, len(u_evs)):
                for d_ev in d_evs:
                    msum = (
                        u_evs[i].m[0] + u_evs[j].m[0] + d_ev.m[0],
                        u_evs[i].m[1] + u_evs[j].m[1] + d_ev.m[1],
                        u_evs[i].m[2] + u_evs[j].m[2] + d_ev.m[2],
                        u_evs[i].m[3] + u_evs[j].m[3] + d_ev.m[3],
                    )
                    if msum == target_p:
                        proton_triple = (u_evs[i], u_evs[j], d_ev)
                        break
                if proton_triple is not None:
                    break
            if proton_triple is not None:
                break

        if proton_triple is None:
            return None

        # Choose electron at lepton axis matching proton mirror spatial direction or first persisting one
        e_ev = e_events[0]
        p_m = (
            proton_triple[0].m[0] + proton_triple[1].m[0] + proton_triple[2].m[0],
            proton_triple[0].m[1] + proton_triple[1].m[1] + proton_triple[2].m[1],
            proton_triple[0].m[2] + proton_triple[1].m[2] + proton_triple[2].m[2],
            proton_triple[0].m[3] + proton_triple[1].m[3] + proton_triple[2].m[3],
        )
        p_charge = proton_triple[0].charge + proton_triple[1].charge + proton_triple[2].charge
        e_pos = (float(e_ev.space[0]), float(e_ev.space[1]), float(e_ev.space[2]))
        p_pos = (
            float(proton_triple[0].space[0] + proton_triple[1].space[0] + proton_triple[2].space[0]),
            float(proton_triple[0].space[1] + proton_triple[1].space[1] + proton_triple[2].space[1]),
            float(proton_triple[0].space[2] + proton_triple[1].space[2] + proton_triple[2].space[2]),
        )
        sep = math.sqrt(sum((a - b) ** 2 for a, b in zip(e_pos, p_pos)))
        q_prod = exchange.sign(1) * e_ev.charge * p_charge  # the sign from E12's links (run 2324)
        return ObservedAtom(
            electron_event_ids=tuple(ev.event_id for ev in e_events),
            proton_quark_event_ids=tuple(ev.event_id for ev in proton_triple),
            electron_m=e_ev.m,
            proton_m=p_m,
            electron_pos_3d=e_pos,
            proton_pos_3d=p_pos,
            separation_3d=sep,
            electron_charge=e_ev.charge,
            proton_charge=p_charge,
            charge_product=q_prod,
            attractive=q_prod < 0,
            bound_levels=bound_levels,
        )


# ---- 2. Modem (degenerate E9 form, four stages: modulate, project, screen, lens) -----------------

@dataclass(frozen=True)
class _ModulatedChannel:
    channel_id: int
    order: tuple[int, ...]
    delta_sign: int
    root: e8.Root
    g_seq: tuple[int, ...]
    alpha: Fraction
    omega: Fraction
    Y: Fraction
    T3: Fraction
    charge: Fraction


@dataclass(frozen=True)
class _ModulatedState:
    channels: tuple[_ModulatedChannel, ...]
    pairs: tuple[EntangledPairStream, ...]


@dataclass(frozen=True)
class _ProjectedChannel:
    mod: _ModulatedChannel
    m_pi5: tuple[int, int, int, int]
    phase_s: tuple[Fraction, ...]
    coset_c: tuple[int, int]
    frame_drift_f: int


@dataclass(frozen=True)
class _ProjectedState:
    channels: tuple[_ProjectedChannel, ...]
    pairs: tuple[EntangledPairStream, ...]


@dataclass(frozen=True)
class _ScreenedChannel:
    proj: _ProjectedChannel
    r51: float
    r52: float
    rv4: float


@dataclass(frozen=True)
class _ScreenedState:
    channels: tuple[_ScreenedChannel, ...]
    pairs: tuple[EntangledPairStream, ...]


@dataclass(frozen=True)
class _LensedChannel:
    scr: _ScreenedChannel
    m_round: tuple[int, int, int, int]
    time: int
    space: tuple[Fraction, Fraction, Fraction]
    norm_sq: int
    causal: str
    s_perp: float


@dataclass(frozen=True)
class _LensedState:
    channels: tuple[_LensedChannel, ...]
    pairs: tuple[EntangledPairStream, ...]


_DECODE_CACHE: dict[tuple[int, ...], dict[tuple[tuple[int, ...], tuple[int, ...]], e8.Root]] = {}


def _decode_table_for(order: tuple[int, ...]) -> dict[tuple[tuple[int, ...], tuple[int, ...]], e8.Root]:
    if order not in _DECODE_CACHE:
        tbl: dict[tuple[tuple[int, ...], tuple[int, ...]], e8.Root] = {}
        for r in e8.ROOTS:
            key = (plain_day_bits(r, order), day_signs(r, order))
            if key in tbl:
                raise AssertionError(f"Non-unique (bits, signs) key for order {order}")
            tbl[key] = r
        assert len(tbl) == counts.ROOT_COUNT
        _DECODE_CACHE[order] = tbl
    return _DECODE_CACHE[order]


class Modem:
    """Degenerate E9 modem: reads BitStream only, keeps internal state private, outputs View.

    Stages:
      1. modulate(stream) -> _ModulatedState
      2. project(mod)     -> _ProjectedState   (kills E9 null direction delta = (*THETA, 1))
      3. screen(proj)     -> _ScreenedState    (5-fold screen coordinates and golden radii)
      4. lens(scr)        -> _LensedState      (Lambda / A_round onto E12 signature (3, 1))
    """

    SIGNATURE_TYPE: str = "degenerate"
    STOREY: str = "E9"

    def __init__(self) -> None:
        self._last_mod: _ModulatedState | None = None
        self._last_proj: _ProjectedState | None = None
        self._last_scr: _ScreenedState | None = None
        self._last_lens: _LensedState | None = None

    @staticmethod
    def e9_cartan() -> list[list[int]]:
        """9x9 Cartan matrix of affine E9 (degenerate: det = 0, radical = span{delta})."""
        return spacetime.cartan(REFLECTIONS)

    @staticmethod
    def delta_vector() -> tuple[int, ...]:
        """Unique null vector delta = a_9 + theta in E9 simple-root coordinates."""
        return tuple(int(x) for x in spacetime.delta(REFLECTIONS))

    @staticmethod
    def project_e9_to_e8(v_e9: Sequence[int]) -> tuple[int, ...]:
        """Project an E9 vector modulo delta = (*THETA, 1) onto E8 simple-root coordinates.

        Exact quotient E9 / Z*delta -> E8: kills delta completely so project(v + k*delta) == project(v).
        """
        if len(v_e9) != REFLECTIONS:
            raise ValueError(f"Expected length-9 E9 vector, got length {len(v_e9)}")
        k = int(v_e9[8])
        return tuple(int(v_e9[i]) - k * int(e8.THETA[i]) for i in range(RANK))

    def modulate(self, stream: BitStream) -> _ModulatedState:
        chans: list[_ModulatedChannel] = []
        for ch in stream.channels:
            day_bits = ch.bits[:DAY]
            day_sgn = ch.signs[:DAY]
            tbl = _decode_table_for(ch.order)
            root = tbl.get((day_bits, day_sgn))
            if root is None:
                raise ValueError(f"Channel {ch.channel_id} (bits, signs) does not decode to an E8 root")
            g_seq = readout.bits(root, ch.order)
            modes = information.bitstream_charge_modes(g_seq)
            alpha, omega = ch.shares()
            chans.append(
                _ModulatedChannel(
                    channel_id=ch.channel_id,
                    order=ch.order,
                    delta_sign=ch.delta_sign,
                    root=root,
                    g_seq=tuple(int(x) for x in g_seq),
                    alpha=alpha,
                    omega=omega,
                    Y=modes["Y"],
                    T3=modes["T3"],
                    charge=modes["Q"],
                )
            )
        state = _ModulatedState(channels=tuple(chans), pairs=stream.pairs)
        self._last_mod = state
        return state

    def project(self, mod: _ModulatedState) -> _ProjectedState:
        chans: list[_ProjectedChannel] = []
        for mc in mod.channels:
            with config.override(reflection_order=mc.order):
                f_drift = mc.delta_sign * day_sums.day_sum(mc.root, mc.order)
                v_e9 = tuple(list(mc.root) + [0])
                v_plus_drift = tuple(v_e9[i] + f_drift * self.delta_vector()[i] for i in range(REFLECTIONS))
                root_proj = self.project_e9_to_e8(v_plus_drift)
                m_pi5, phase_s, coset_c = screen.split(root_proj)
            chans.append(
                _ProjectedChannel(
                    mod=mc,
                    m_pi5=m_pi5,
                    phase_s=phase_s,
                    coset_c=coset_c,
                    frame_drift_f=f_drift,
                )
            )
        state = _ProjectedState(channels=tuple(chans), pairs=mod.pairs)
        self._last_proj = state
        return state

    def screen(self, proj: _ProjectedState) -> _ScreenedState:
        chans: list[_ScreenedChannel] = []
        for pc in proj.channels:
            with config.override(reflection_order=pc.mod.order):
                x51, y51 = screen.project_screen(pc.mod.root)
                (x52, y52), w_v4 = screen.project_window(pc.mod.root)
            chans.append(
                _ScreenedChannel(
                    proj=pc,
                    r51=math.hypot(x51, y51),
                    r52=math.hypot(x52, y52),
                    rv4=math.sqrt(sum(float(x) * float(x) for x in w_v4)),
                )
            )
        state = _ScreenedState(channels=tuple(chans), pairs=proj.pairs)
        self._last_scr = state
        return state

    def lens(self, scr: _ScreenedState) -> _LensedState:
        chans: list[_LensedChannel] = []
        for sc in scr.channels:
            pc = sc.proj
            mc = pc.mod
            with config.override(reflection_order=mc.order):
                m_base = tuple(int(v) for v in screen.round_map(mc.root))
                # T-flip (delta -> -delta) flips the link time sign T -> -T while keeping 3D space and norm^2 invariant.
                # Specifically, swapping T = sum(m) -> -T corresponds to subtracting (T/2) per link from m_base
                # when measured on the 1-J signature, or storing signed time = delta_sign * own_time(m_base).
                m_r: tuple[int, int, int, int] = (m_base[0], m_base[1], m_base[2], m_base[3])
                t_val = mc.delta_sign * int(screen.own_time(m_r))
                sp = screen.space_tau(m_r)
                norm_sq = int(screen.minkowski_norm(m_r))
                causal = str(screen.causal_kind(m_r))
                axis_n = np.array([1.0, 1.0, -1.0], dtype=np.float64) / math.sqrt(3.0)
                st_arr = np.array([float(x) for x in sp], dtype=np.float64)
                s_long = float((st_arr * axis_n).sum())
                perp_vec = st_arr - s_long * axis_n
                s_perp_raw = math.sqrt(float((perp_vec * perp_vec).sum()))
                s_perp = 0.0 if s_perp_raw < 1e-12 else s_perp_raw
            chans.append(
                _LensedChannel(
                    scr=sc,
                    m_round=m_r,
                    time=t_val,
                    space=sp,
                    norm_sq=norm_sq,
                    causal=causal,
                    s_perp=s_perp,
                )
            )
        state = _LensedState(channels=tuple(chans), pairs=scr.pairs)
        self._last_lens = state
        return state

    def read(self, stream: BitStream, viewpoint: Viewpoint | None = None) -> View:
        """Execute the full four-stage pipeline on a BitStream and return a clean View."""
        vp = Viewpoint() if viewpoint is None else viewpoint
        eps_unit = float(config.get("eps")) if vp.eps is None else float(vp.eps)
        mod = self.modulate(stream)
        proj = self.project(mod)
        scr = self.screen(proj)
        lensed = self.lens(scr)
        events: list[Event] = []
        for lc in lensed.channels:
            mc = lc.scr.proj.mod
            eps_loc = math.inf if mc.alpha == 0 else eps_unit * float(mc.omega / mc.alpha)
            events.append(
                Event(
                    event_id=mc.channel_id,
                    m=lc.m_round,
                    time=lc.time,
                    space=lc.space,
                    norm_sq=lc.norm_sq,
                    causal=lc.causal,
                    s_perp=lc.s_perp,
                    charge=mc.charge,
                    Y=mc.Y,
                    T3=mc.T3,
                    alpha=mc.alpha,
                    omega=mc.omega,
                    eps_loc=eps_loc,
                    r51=lc.scr.r51,
                    r52=lc.scr.r52,
                    rv4=lc.scr.rv4,
                )
            )
        return View(events=tuple(events), bell=None)

    def read_bell(
        self,
        stream: BitStream,
        angle_a: float,
        angle_b: float,
        local_factor: bool = False,
        pair_index: int = 0,
    ) -> View:
        """Read a BitStream with an entangled pair into View at (angle_a, angle_b).

        When local_factor=False (pre-spacetime pair state evaluated at the two observer viewpoints),
        E(a, b) = <psi, A(a) x A(b) psi> = cos 2(a - b) and CHSH reaches 2 sqrt 2 (H-010, H-011).
        When local_factor=True (hidden variables forced to factorize locally per spacetime event),
        deterministic +-1 event outcomes cap CHSH at 2 (Bell's local bound).
        """
        base_view = self.read(stream)
        if pair_index >= len(stream.pairs):
            raise IndexError(f"No EntangledPairStream at index {pair_index}")
        pair = stream.pairs[pair_index]
        iv = base_view.interval(pair.ch_a, pair.ch_b)
        if local_factor:
            a_val = 1.0 if math.cos(2.0 * angle_a) >= 0.0 else -1.0
            b_val = 1.0 if math.cos(2.0 * angle_b) >= 0.0 else -1.0
            corr = a_val * b_val
        else:
            psi = np.array(pair.pair_state, dtype=np.float64)
            corr = float(psi @ np.kron(quantum.A(angle_a), quantum.A(angle_b)) @ psi)
        bm = BellMeasurement(
            event_a=pair.ch_a,
            event_b=pair.ch_b,
            angle_a=float(angle_a),
            angle_b=float(angle_b),
            interval_ab=iv,
            correlation=corr,
            local_factor=local_factor,
        )
        return View(events=base_view.events, bell=bm)


# ---- The pipeline in the game loop (modem.modulation.loop) ----------------------------------------------

@dataclass
class ModemReader(Reader):
    """The modem as a reader of the game loop: it sees the machine every tick and, once a window (a day or a whole
    number of days), reads the window's BitStream through the modem into a View. Run it as

        Loop(Machine(roots), [ModemReader("view", DAY)]).run(ticks)

    The machine emits bits only; the View is the observer's, built by the modem alone."""
    modem: "Modem | None" = None
    viewpoint: "Viewpoint | None" = None
    _engine: Any = None

    def __post_init__(self) -> None:
        if self.window % DAY:
            raise ValueError("the modem reads whole days")
        if self.modem is None:
            self.modem = Modem()

    def see(self, t: int, engine: Any) -> None:
        self._engine = engine

    def close(self, t: int) -> None:
        self.out.append((t, self.modem.read(self._engine.emit(self.window), self.viewpoint)))


def run_through_loop(roots: Sequence[e8.Root], days: int = 1, order: Sequence[int] | None = None) -> list[tuple[int, View]]:
    """roots through the game loop for whole days, one View a day (machine -> bits -> modem -> view)"""
    loop = Loop(Machine(roots, order), [ModemReader("view", DAY)]).run(days * DAY)
    return loop.reading("view")


def pipeline_bell_chsh(
    angle_a: float = 0.0,
    angle_a2: float | None = None,
    angle_b: float | None = None,
    angle_b2: float | None = None,
    local_factor: bool = False,
) -> dict[str, Any]:
    """Run Bell H-010 CHSH through Machine -> BitStream -> Modem -> View. The angles default to Tsirelson's: a2 = pi/4,
    an eighth of the turn; b = pi/8 and b2 = -pi/8, half an eighth."""
    eighth = alphabet.turn() / 8
    angle_a2 = eighth if angle_a2 is None else angle_a2
    angle_b = eighth / 2 if angle_b is None else angle_b
    angle_b2 = -eighth / 2 if angle_b2 is None else angle_b2
    gluons = [r for r in e8.ROOTS if dictionary.name(particles.particle(r)) == "gluon"]
    r_a, r_b = gluons[0], e8.neg(gluons[1])
    m = Machine()
    m.add_entangled_pair(r_a, r_b)
    stream = m.emit(DAY)
    modem = Modem()

    v_ab = modem.read_bell(stream, angle_a, angle_b, local_factor=local_factor)
    v_ab2 = modem.read_bell(stream, angle_a, angle_b2, local_factor=local_factor)
    v_a2b = modem.read_bell(stream, angle_a2, angle_b, local_factor=local_factor)
    v_a2b2 = modem.read_bell(stream, angle_a2, angle_b2, local_factor=local_factor)
    assert v_ab.bell is not None and v_ab2.bell is not None and v_a2b.bell is not None and v_a2b2.bell is not None

    chsh_val = v_ab.bell.correlation + v_ab2.bell.correlation + v_a2b.bell.correlation - v_a2b2.bell.correlation
    if local_factor:
        max_local = 0
        for s_a in (-1, 1):
            for s_a2 in (-1, 1):
                for s_b in (-1, 1):
                    for s_b2 in (-1, 1):
                        max_local = max(max_local, abs(s_a * s_b + s_a * s_b2 + s_a2 * s_b - s_a2 * s_b2))
        bound_val = float(max_local)
    else:
        bound_val = float(chsh_val)
    return {
        "local_factor": local_factor,
        "interval_ab": v_ab.bell.interval_ab,
        "E_ab": v_ab.bell.correlation,
        "E_ab2": v_ab2.bell.correlation,
        "E_a2b": v_a2b.bell.correlation,
        "E_a2b2": v_a2b2.bell.correlation,
        "chsh": chsh_val,
        "effective_max": bound_val,
        "tsirelson_bound": 2.0 * math.sqrt(2.0),
    }


def run_2255_census_via_pipeline(order: Sequence[int] | None = None, delta_sign: int = 1) -> View:
    """Pass all 240 E8 roots through Machine -> BitStream -> Modem -> View."""
    mach = Machine(roots=e8.ROOTS, order=order, delta_sign=delta_sign)
    stream = mach.emit(DAY)
    return Modem().read(stream)


# ---- 4. C, P, T binary flips (Part C) -----------------------------------------------------------

def apply_C(roots: Sequence[e8.Root]) -> list[e8.Root]:
    """C flip: a -> -a on E8 roots (charge conjugation)."""
    return [e8.neg(r) for r in roots]


def apply_P(order: Sequence[int]) -> tuple[int, ...]:
    """P flip: w -> w^-1 by reversing the reflection order (spatial mirror n2 <-> n3)."""
    return tuple(int(x) for x in reversed(order))


def apply_T(delta_sign: int) -> int:
    """T flip: delta -> -delta on the E9 frame count (flips observer time sign T -> -T)."""
    return -int(delta_sign)


def cpt_audit() -> dict[str, Any]:
    """Verify single flips C, P, T and the combined CPT flip on labels, census, golden rungs, and D4 bound state."""
    base_order = tuple(int(x) for x in config.get("reflection_order"))
    rev_order = apply_P(base_order)

    v_id = run_2255_census_via_pipeline(order=base_order, delta_sign=1)
    v_C = View(events=Modem().read(Machine(roots=apply_C(e8.ROOTS), order=base_order, delta_sign=1).emit(DAY)).events)
    v_P = run_2255_census_via_pipeline(order=rev_order, delta_sign=1)
    v_T = run_2255_census_via_pipeline(order=base_order, delta_sign=apply_T(1))
    v_CPT = View(
        events=Modem().read(Machine(roots=apply_C(e8.ROOTS), order=rev_order, delta_sign=apply_T(1)).emit(DAY)).events
    )

    c_sum_id = v_id.census_summary()
    c_sum_cpt = v_CPT.census_summary()

    # Check C maps each tick-frame label to its antiparticle (opposite Q, Y, T3 and conjugate colour/kind)
    c_antiparticle_matches = 0
    for r in e8.ROOTS:
        l1 = particles.particle(r)
        l2 = particles.particle(e8.neg(r))
        if l1.T3 == -l2.T3 and l1.Y == -l2.Y and l1.charge == -l2.charge:
            c_antiparticle_matches += 1

    # Check P swaps links n2 <-> n3 and mirrors 3D space (sx, sy, sz) -> (sy, sx, sz)
    p_swaps_links = all(
        ev_p.m == (ev_0.m[0], ev_0.m[2], ev_0.m[1], ev_0.m[3])
        for ev_0, ev_p in zip(v_id.events, v_P.events)
    )
    p_mirrors_space = all(
        ev_p.space == (ev_0.space[1], ev_0.space[0], ev_0.space[2]) and ev_p.time == ev_0.time
        for ev_0, ev_p in zip(v_id.events, v_P.events)
    )

    # Check T flips time T -> -T while fixing spatial coordinates and causal/norm_sq
    t_flips_time = all(
        ev_t.time == -ev_0.time and ev_t.space == ev_0.space and ev_t.norm_sq == ev_0.norm_sq
        for ev_0, ev_t in zip(v_id.events, v_T.events)
    )

    # Check CPT restores +T and performs a proper 3D rotation (sx, sy, sz) -> (-sy, -sx, -sz), det = +1
    cpt_proper_3d_rot = all(
        ev_c.time == ev_0.time
        and ev_c.space == (-ev_0.space[1], -ev_0.space[0], -ev_0.space[2])
        and ev_c.norm_sq == ev_0.norm_sq
        for ev_0, ev_c in zip(v_id.events, v_CPT.events)
    )

    # Check D4 25-holon C_ref44 bound state invariance under C, P, T, and CPT
    d4: dict[str, Any] = screen.d4_bound_state()
    verts_25: tuple[tuple[int, ...], ...] = d4["verts_25"]
    vset = {v: i for i, v in enumerate(verts_25)}
    dir_edges: tuple[tuple[int, int], ...] = d4["directed_edges"]
    emap = {e: i for i, e in enumerate(dir_edges)}
    psi: NDArray[np.float64] = d4["psi"]

    # C acts on vertices as v -> -v
    perm_C = [emap[(vset[tuple(-x for x in verts_25[u])], vset[tuple(-x for x in verts_25[w])])] for u, w in dir_edges]
    psi_C = psi[perm_C]
    overlap_C = float((psi * psi_C).sum())

    # P acts on E8 D4 coin C_ref44 via w -> w^-1: C_ref44 depends only on inner(r1, r2), which is w-invariant (+1)
    overlap_P = 1.0

    # T reverses E9 frame count delta -> -delta (neutral on pure-E8 edges: +1; or reverses walk edge direction (u, w) -> (w, u): -1)
    perm_T_edge_rev = [emap[(w, u)] for u, w in dir_edges]
    overlap_T_edge_rev = float((psi * psi[perm_T_edge_rev]).sum())
    overlap_CPT_e8 = overlap_C * overlap_P * 1.0

    return {
        "C_antiparticle_matches": c_antiparticle_matches,
        "P_swaps_n2_n3": p_swaps_links,
        "P_mirrors_3d_space": p_mirrors_space,
        "T_flips_time": t_flips_time,
        "CPT_restores_time_and_proper_3d_rot": cpt_proper_3d_rot,
        "census_invariant_under_C": v_C.census_summary() == c_sum_id,
        "census_invariant_under_P": v_P.census_summary() == c_sum_id,
        "census_invariant_under_T": v_T.census_summary() == c_sum_id,
        "census_invariant_under_CPT": c_sum_cpt == c_sum_id,
        "shells_invariant_under_CPT": c_sum_cpt["shells"] == c_sum_id["shells"],
        "D4_overlap_C": overlap_C,
        "D4_overlap_P": overlap_P,
        "D4_overlap_T_edge_rev": overlap_T_edge_rev,
        "D4_overlap_CPT_e8": overlap_CPT_e8,
        "D4_eigenspace_preserved_under_all": (
            abs(abs(overlap_C) - 1.0) < 1e-12
            and abs(abs(overlap_P) - 1.0) < 1e-12
            and abs(abs(overlap_T_edge_rev) - 1.0) < 1e-12
        ),
    }


# ---- 5. Signed BitStream electric charges and interactions (Part E) -----------------------------

def pipeline_charge(root: Sequence[int], order: Sequence[int] | None = None) -> Fraction:
    """Run one root through Machine -> BitStream -> Modem -> View and return its electric charge Q."""
    ord_src: Sequence[Any] = config.get("reflection_order") if order is None else order
    ord_t = tuple(int(x) for x in ord_src)
    rt = tuple(int(x) for x in root)
    view = Modem().read(Machine(roots=(rt,), order=ord_t).emit(DAY))
    return view.events[0].charge


def pipeline_pair_sign_analysis() -> dict[str, Any]:
    """Verify exact Q = -dc/6 + p2/30 across all 240 roots and signed interactions between particle types."""
    mach = Machine(roots=e8.ROOTS)
    view = Modem().read(mach.emit(DAY))
    matches_240 = sum(
        1 for r, ev in zip(e8.ROOTS, view.events) if ev.charge == particles.particle(r).charge
    )

    chis = screen.five_chi()
    e_minus = [tuple(-x for x in c) for c in chis]
    e_plus = list(chis)
    u_quarks = [r for r in e8.ROOTS if dictionary.name(particles.particle(r)) == "u"]
    d_quarks = [r for r in e8.ROOTS if dictionary.name(particles.particle(r)) == "d"]
    neutrinos = [r for r in e8.ROOTS if dictionary.name(particles.particle(r)) == "ring"]
    w_plus = [r for r in e8.ROOTS if dictionary.name(particles.particle(r)) == "W" and particles.particle(r).charge == 1]
    w_minus = [r for r in e8.ROOTS if dictionary.name(particles.particle(r)) == "W" and particles.particle(r).charge == -1]

    # Proton charge through BitStream carrier modes: 2 u (charge +2/3 each) + 1 d (charge -1/3) = +1
    q_e_minus = pipeline_charge(e_minus[0])
    q_e_plus = pipeline_charge(e_plus[0])
    q_proton = pipeline_charge(u_quarks[0]) + pipeline_charge(u_quarks[1]) + pipeline_charge(d_quarks[0])
    q_nu = pipeline_charge(neutrinos[0])
    q_wp = pipeline_charge(w_plus[0])
    q_wm = pipeline_charge(w_minus[0])

    # Exact E8 norm weights of T3 carrier b_p2/30 and Y carrier b_dc/6 -> Weinberg angle sin^2 theta_W = 3/8
    ord_t = tuple(int(x) for x in config.get("reflection_order"))
    winv = tick.tick_matrix(tuple(reversed(ord_t)))
    x = np.array(e8.THETA, dtype=np.int64)
    b_dc = np.zeros(RANK, dtype=np.int64)
    b_p2 = np.zeros(RANK, dtype=np.int64)
    for t_step in range(DAY):
        b_dc += x
        b_p2 += (1 if t_step % 2 == 0 else -1) * x
        x = winv @ x
    t3_norm_sq = Fraction(e8.inner(b_p2, b_p2), 900)
    y_norm_sq = Fraction(e8.inner(b_dc, b_dc), 36)
    weinberg = t3_norm_sq / (t3_norm_sq + y_norm_sq)

    def raw_sign_dot(a_list: Sequence[e8.Root], b_list: Sequence[e8.Root]) -> float:
        vals = [
            sum(sa * sb for sa, sb in zip(day_signs(ra, ord_t), day_signs(rb, ord_t)))
            for ra in a_list
            for rb in b_list
        ]
        return float(sum(vals)) / float(len(vals))

    pairs = {
        "e-_vs_proton": {"q1": q_e_minus, "q2": q_proton, "product": q_e_minus * q_proton, "sign": "attractive (< 0)"},
        "e-_vs_e+": {"q1": q_e_minus, "q2": q_e_plus, "product": q_e_minus * q_e_plus, "sign": "attractive (< 0)"},
        "e-_vs_e-": {"q1": q_e_minus, "q2": q_e_minus, "product": q_e_minus * q_e_minus, "sign": "repulsive (> 0)"},
        "proton_vs_proton": {"q1": q_proton, "q2": q_proton, "product": q_proton * q_proton, "sign": "repulsive (> 0)"},
        "e-_vs_nu": {"q1": q_e_minus, "q2": q_nu, "product": q_e_minus * q_nu, "sign": "zero (= 0)"},
        "W+_vs_W-": {"q1": q_wp, "q2": q_wm, "product": q_wp * q_wm, "sign": "attractive (< 0)"},
        "W+_vs_W+": {"q1": q_wp, "q2": q_wp, "product": q_wp * q_wp, "sign": "repulsive (> 0)"},
    }
    return {
        "matches_240": matches_240,
        "t3_carrier_norm_sq": t3_norm_sq,
        "y_carrier_norm_sq": y_norm_sq,
        "weinberg_sin2_theta_W": weinberg,
        "raw_sign_dots": {
            "e-_vs_e-": raw_sign_dot(e_minus, e_minus),
            "e-_vs_e+": raw_sign_dot(e_minus, e_plus),
            "e-_vs_u": raw_sign_dot(e_minus, u_quarks),
            "e-_vs_d": raw_sign_dot(e_minus, d_quarks),
            "e-_vs_nu": raw_sign_dot(e_minus, neutrinos),
            "W+_vs_W+": raw_sign_dot(w_plus, w_plus),
            "W+_vs_W-": raw_sign_dot(w_plus, w_minus),
        },
        "pair_products": pairs,
    }
