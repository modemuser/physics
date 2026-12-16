"""Gravity entangles two bodies: two possibilities for each body's place, each read in the other's clock (run 2594).

A body is at one place; an observer's grid of joint possibilities holds two possibilities for A's place, a_0 and a_1,
and two for B's, b_0 and b_1 (observers may not agree on which place a body is at). The grid is the table of the four
joint possibilities (i, j), "A at a_i, B at b_j". What a body sends is counts, one link a step; their far view at a place is the excess
u = M/(2 rho) and the clock N = (1 - u)/(1 + u) = alpha/omega (observer.spacetime.gravity, alphabet). The question is what the
modem shows of a body whose place has two possibilities:

  one amount for all possibilities ("as read"): the other body's counts summed over its places, read once; A at a_i
      turns by its clock N(u_read(a_i)), u_read = sum_j p_j u_j: a turn of each body's own place only;
  one amount for each ("each possibility", config turn_inside_each_possibility, QUA-038 old map): possibility (i, j)
      turns by the clock built from that possibility's counts.

The yardstick (QUA-033 old map): a product of two two-place bodies stays a product iff
    Delta = phi_00 + phi_11 - phi_01 - phi_10
is whole turns; the sharing is |sin(Delta/2)| (concurrence, from equal amounts), the tie of one body's two possible places read
alone |cos(Delta/2)|/2. The meeting's turn: each body reads the other's clock in full and the pair's part is counted
once, half of each reading (QUA-042 and GridInTime, old map):
    phi_ij = t [m_a (1 - N_b(d_ij)) + m_b (1 - N_a(d_ij))]/2 + own parts     (a lower clock turns less: e^{-i m N t})
    Delta = m_a m_b t (1/d_00 + 1/d_11 - 1/d_01 - 1/d_10) to first order in M/d       (Bose et al. 2017's phase)
with M = lam m (lam = 1: G = hbar = c = 1, a link the Planck length, a tick the Planck time).

The walk (1D, one link a step): psi <- S C(theta) psi, C = exp(-i theta sigma_x), S moves the upper component one link
right and the lower one left; cos w = cos theta cos k (walk.dirac1d_omega). In a clock N the coin turns by theta = m N
(config walk_turn_in_clock). Two walkers, two possibilities for each one's place: A's branch i walks in the clock of B's possibility j and B's
branch j in A's possibility i (each possibility), or both in the clock of the summed counts (as read). From the walked
states, with no reference:
    Y_A = arg<A_01|A_00> + arg<A_10|A_11>,   Y_B = arg<B_10|B_00> + arg<B_01|B_11>,
    Delta = (Y_A + Y_B)/2 (the pair once; joint phase -(r^A_ij + r^B_ij)/2, r what each read) or Y_A + Y_B (twice).
Counts one link a step ("one link a step"): the clock of possibility j at x is the one of b_j once t >= |x - b_j|,
before that the one of the centre where the body sat before the split.

Beyond the rest rate (corrections()): a moving body reads its clock by m/gamma, 1 - v^2/2 (the isotropic form with its
ruler: 1 + 3 v^2/2); the clock's second order, relative -M/(2d); counts one link a step, relative d/(cT); the pair
counted twice, a factor 2.
"""
from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics import config
from physics.observer.spacetime import gravity, net

BORROWED_LAWS: tuple[str, ...] = ()

Places = tuple[Any, Any]
SIGNS = ((0, 0, 1), (1, 1, 1), (0, 1, -1), (1, 0, -1))          # (i, j, sign) of the yardstick


# ---- the yardstick ----------------------------------------------------------------------------------------------------
def yardstick(phi: Any) -> Any:
    """Delta = phi_00 + phi_11 - phi_01 - phi_10 (any 2 x 2 table that indexes [i][j] or [i, j])."""
    return sum(sg * _at(phi, i, j) for i, j, sg in SIGNS)


def _at(t: Any, i: int, j: int) -> Any:
    try:
        return t[i, j]
    except (TypeError, IndexError, KeyError):
        return t[i][j]


def concurrence_of_table(m: NDArray[np.complex128]) -> float:
    """2 |M00 M11 - M01 M10| for a normalised 2 x 2 table of amounts."""
    return float(2 * abs(m[0, 0] * m[1, 1] - m[0, 1] * m[1, 0]))


def distances(places_a: Places, places_b: Places) -> dict[tuple[int, int], Any]:
    """d_ij = |a_i - b_j|."""
    return {(i, j): abs(places_a[i] - places_b[j]) for i in range(2) for j in range(2)}


def newton_yardstick(mm: Any, ticks: Any, d: dict[tuple[int, int], Any]) -> Any:
    """Delta at rest to first order: (G m_a m_b T/hbar) (1/d_00 + 1/d_11 - 1/d_01 - 1/d_10), mm = G m_a m_b/hbar."""
    return mm * ticks * sum(sg * Fraction(1) / d[i, j] if isinstance(d[i, j], (int, Fraction)) else sg / d[i, j]
                            for i, j, sg in SIGNS)


# ---- the turns at rest from the package's clock (exact) ---------------------------------------------------------------
def turns_at_rest(m_a: Fraction, m_b: Fraction, lam: Fraction, ticks: int, places_a: Places, places_b: Places,
                  rule: str | None = None, amounts: tuple[Fraction, Fraction] = (Fraction(1, 2), Fraction(1, 2)),
                  pair: str = "once") -> dict[tuple[int, int], Fraction]:
    """phi_ij over `ticks` for two held bodies, from gravity.clock (exact). 'each possibility': the meeting's turn,
    t [m_a (1 - N(lam m_b, d_ij)) + m_b (1 - N(lam m_a, d_ij))]/2 (pair once) or without the half (twice); own parts
    -(m_a + m_b) t. 'as read': A turns by its clock from B's counts summed with B's amounts p_j, u = sum_j p_j u(b_j),
    and B likewise: phi_ij = phi^A_i + phi^B_j."""
    rule = rule or config.get("turn_inside_each_possibility")
    half = Fraction(1, 2) if pair == "once" else Fraction(1)
    own = -(m_a + m_b) * ticks
    out: dict[tuple[int, int], Fraction] = {}
    for i, j in itertools.product(range(2), repeat=2):
        if rule == "each possibility":
            d = abs(places_a[i] - places_b[j])
            read = m_a * (1 - gravity.clock(lam * m_b, d)) + m_b * (1 - gravity.clock(lam * m_a, d))
        elif rule == "as read":
            ua = sum(amounts[k] * gravity.u_of(lam * m_b, abs(places_a[i] - places_b[k])) for k in range(2))
            ub = sum(amounts[k] * gravity.u_of(lam * m_a, abs(places_b[j] - places_a[k])) for k in range(2))
            read = m_a * (1 - (1 - ua) / (1 + ua)) + m_b * (1 - (1 - ub) / (1 + ub))
        else:
            raise ValueError(f"turn_inside_each_possibility: unknown rule {rule!r}")
        out[i, j] = own + ticks * half * read
    return out


def momentum_offset(M: Fraction, rho_left: Fraction, rho_right: Fraction, ticks: int, rule: str, found: int) -> Fraction:
    """A body with two possibilities for its place pulls a test body (gravity.static_acceleration, F_L and F_R from the
    two); it is
    then found at place `found`, which takes back F_found t. 'as read': the test body got the mean pull, the run is off by
    (F_L + F_R)/2 t - F_found t; 'each possibility': the test body got the pull of the place found, nothing is off."""
    f = (gravity.static_acceleration(M, rho_left), gravity.static_acceleration(M, rho_right))
    given = (f[0] + f[1]) / 2 if rule == "as read" else f[found]
    return given * ticks - f[found] * ticks


# ---- counts in time on the package's net --------------------------------------------------------------------------------
def net_average(lat: net.Net, p: NDArray[np.float64]) -> NDArray[np.float64]:
    """avg U: the mean over a place's eight links on the BCC net (the hop, symbol cos qx cos qy cos qz)."""
    return lat.apply(lat.symbol(), p)


def net_count(lat: net.Net, s: NDArray[np.float64], u: NDArray[np.float64]) -> float:
    """The one count s.U + U.K.U/2 with K = -(1 - avg)/g_net, g_net = pi/2, a quarter turn: K U = -s is the rule whose
    rest is gravity.net_green_box."""
    ku = -(u - net_average(lat, u)) / (alphabet.turn() / 4)
    return float(s @ u + u @ ku / 2)


def counts_in_time(lat: net.Net, u0: NDArray[np.float64], u1: NDArray[np.float64], s: Sequence[NDArray[np.float64]],
                   g: float, n: int) -> list[NDArray[np.float64]]:
    """U(t+2) = 2 avg U(t+1) + 2g s(t+1) - U(t): counts moving on the net (at rest, (1 - avg) U = g s)."""
    u = [u0, u1]
    while len(u) < n:
        t = len(u) - 2
        u.append(2 * net_average(lat, u[t + 1]) + 2 * g * s[t + 1] - u[t])
    return u


def tick_piece(lat: net.Net, u1: NDArray[np.float64], u2: NDArray[np.float64], src: NDArray[np.float64],
               g: float) -> float:
    """I(s U1) + (I(U1 avg U1) - I(U1 U2))/(2g): one tick's piece of the count, the counts' own part given to
    the earlier tick."""
    return float(src @ u1 + (u1 @ net_average(lat, u1) - u1 @ u2) / (2 * g))


def whole_tick_piece(lat: net.Net, u0: NDArray[np.float64], u1: NDArray[np.float64], u2: NDArray[np.float64],
                     src: NDArray[np.float64], g: float) -> float:
    """The same with the step's part shared half and half between its two ticks."""
    return float(src @ u1 + (u1 @ net_average(lat, u1) - (u1 @ u2) / 2 - (u0 @ u1) / 2) / (2 * g))


# ---- counts one link a step, held bodies (exact) -----------------------------------------------------------------------
def _centre(places: Places) -> Any:
    return Fraction(places[0] + places[1]) / 2


def arrived_turns(m_a: Fraction, m_b: Fraction, lam: Fraction, places_a: Places, places_b: Places,
                  ticks: int) -> dict[tuple[int, int], Fraction]:
    """phi_ij(T) with counts one link a step (exact, gravity.clock): at tick t A at a_i reads the clock of b_j if
    t >= d_ij, else of B's centre b_c (where B sat before the split); B likewise; half of each reading (pair once)."""
    a_c, b_c = _centre(places_a), _centre(places_b)
    out: dict[tuple[int, int], Fraction] = {}
    for i, j in itertools.product(range(2), repeat=2):
        d = abs(places_a[i] - places_b[j])
        da, db = abs(places_a[i] - b_c), abs(places_b[j] - a_c)
        before = min(ticks, d)
        after = max(ticks - d, 0)
        ra = before * (1 - gravity.clock(lam * m_b, da)) + after * (1 - gravity.clock(lam * m_b, d))
        rb = before * (1 - gravity.clock(lam * m_a, db)) + after * (1 - gravity.clock(lam * m_a, d))
        out[i, j] = (m_a * ra + m_b * rb) / 2
    return out


def retarded_yardstick(ticks: Any, mm: Any, places_a: Places, places_b: Places) -> Any:
    """Delta(T) at first order with counts one link a step: (mm/2) Sum+- [min(T, d_ij)(1/d^A_ci + 1/d^B_cj) +
    2 (T - d_ij)_+/d_ij], d^A_ci = |a_i - b_c|, d^B_cj = |b_j - a_c|."""
    a_c, b_c = _centre(places_a), _centre(places_b)
    tot = Fraction(0)
    for i, j, sg in SIGNS:
        d = abs(places_a[i] - places_b[j])
        tot += sg * (min(ticks, d) * (1 / abs(places_a[i] - b_c) + 1 / abs(places_b[j] - a_c))
                     + 2 * Fraction(max(ticks - d, 0)) / d)
    return mm * tot / 2


def retardation_offset(mm: Any, places_a: Places, places_b: Places) -> Any:
    """The late retarded yardstick minus Newton's: (mm/2) Sum+- d_ij (1/d^A_ci + 1/d^B_cj) (Sum+- 1 = 0)."""
    a_c, b_c = _centre(places_a), _centre(places_b)
    return mm * sum(sg * abs(places_a[i] - places_b[j]) * (1 / abs(places_a[i] - b_c) + 1 / abs(places_b[j] - a_c))
                    for i, j, sg in SIGNS) / 2


def first_tick_apart(places_a: Places, places_b: Places, half_width: int) -> int:
    """The last tick at which the walk with counts one link a step is bitwise a product: the front from the nearest far
    place and the edge of the other body's light cone (both one link a step) meet at 2t >= d_min - half_width + 1."""
    gap = min(abs(a - b) for a in places_a for b in places_b) - half_width + 1
    return math.ceil(gap / 2)


# ---- the walk ---------------------------------------------------------------------------------------------------------
def turn_in_clock(m: float, N: Any) -> Any:
    """The coin's angle in a clock N. An ansatz (config walk_turn_in_clock = "m N"): the mass angle turns with the local
    clock, theta = m N (BOD-014, QUA-004 old map), so a body at rest turns by m N a tick.
    ansatz: walk_turn_in_clock"""
    rule = config.get("walk_turn_in_clock")
    if rule != "m N":
        raise ValueError(f"walk_turn_in_clock: unknown rule {rule!r}")
    return m * N


def step(psi: NDArray[np.complex128], theta: NDArray[np.float64]) -> NDArray[np.complex128]:
    """One tick for a stack of walkers: psi (n, 2, L), theta (n, L). C(theta) = cos theta - i sin theta sigma_x, then
    the upper component one link right, the lower one left (periodic: the box is wider than the light cone)."""
    I = alphabet.i()  # the chronon's i
    c, s = np.cos(theta), np.sin(theta)
    up = c * psi[:, 0] - I * s * psi[:, 1]
    dn = c * psi[:, 1] - I * s * psi[:, 0]
    out = np.empty_like(psi)
    out[:, 0] = np.roll(up, 1, axis=-1)
    out[:, 1] = np.roll(dn, -1, axis=-1)
    return out


def step_matrix(theta: NDArray[np.float64]) -> NDArray[np.complex128]:
    """The tick as a matrix on (place, component), index 2 x + c, for a short line."""
    n = theta.shape[-1]
    out = np.zeros((2 * n, 2 * n), dtype=np.complex128)
    for col in range(2 * n):
        e = np.zeros((1, 2, n), dtype=np.complex128)
        e[0, col % 2, col // 2] = 1
        out[:, col] = step(e, theta[None])[0].T.reshape(-1)
    return out


def path_sum(steps: Sequence[NDArray[np.complex128]], i: int, j: int) -> complex:
    """Sum over paths i = p_0, p_1, ..., p_n = j of prod_t M_t[p_t+1, p_t] (steps taken in turn)."""
    n = steps[0].shape[0]
    total = 0j
    for mid in itertools.product(range(n), repeat=len(steps) - 1):
        path = (i, *mid, j)
        w = 1 + 0j
        for t, m in enumerate(steps):
            w *= m[path[t + 1], path[t]]
            if w == 0:
                break
        total += w
    return total


def sigma_x_basis(n: int) -> NDArray[np.complex128]:
    """Columns: on each place (1, 1)/sqrt2 (the coin's turn exp(-i theta)) and (1, -1)/sqrt2 (exp(+i theta))."""
    out = np.zeros((2 * n, 2 * n), dtype=np.complex128)
    for x in range(n):
        out[2 * x, 2 * x] = out[2 * x + 1, 2 * x] = out[2 * x, 2 * x + 1] = 1 / math.sqrt(2)
        out[2 * x + 1, 2 * x + 1] = -1 / math.sqrt(2)
    return out


def packet(x: NDArray[np.float64], centre: float, half_width: float) -> NDArray[np.complex128]:
    """A body at rest at `centre`: (1, 1)/sqrt2 times cos^2 of pi (x - centre)/(2 half_width) on |x - centre| <
    half_width, nothing outside (compact: the light cone is exact); pi z/2 is z quarter turns."""
    z = (x - centre) / half_width
    env = np.where(np.abs(z) < 1, np.cos(alphabet.turn() / 4 * z) ** 2, 0.0)
    psi = np.stack([env, env]).astype(np.complex128)
    return psi / math.sqrt(float(np.sum(np.abs(psi) ** 2)))


def motion_factor(theta: float, k: Any) -> Any:
    """dw/dtheta = sin theta cos k / sin w at cos w = cos theta cos k (1 at rest; m/gamma over m in the far view)."""
    w = np.arccos(np.cos(theta) * np.cos(k))
    return np.sin(theta) * np.cos(k) / np.sin(w)


def packet_motion_factor(psi: NDArray[np.complex128], theta: float) -> float:
    """<sin theta cos k / sin w> over the packet's momenta."""
    amp = np.fft.fft(psi, axis=-1)
    weight = np.sum(np.abs(amp) ** 2, axis=0)
    k = alphabet.turn() * np.fft.fftfreq(psi.shape[-1])
    return float(np.sum(weight * motion_factor(theta, k)) / np.sum(weight))


def _excess(x: NDArray[np.float64], src: float, M: float) -> NDArray[np.float64]:
    """u = M/(2 rho) (gravity.u_of), held at one link at the source's own place."""
    return M / (2 * np.maximum(np.abs(x - src), 1.0))


def clock_on_line(x: NDArray[np.float64], src: float, M: float) -> NDArray[np.float64]:
    """N = (1 - u)/(1 + u) on the line (gravity.clock as floats)."""
    u = _excess(x, src, M)
    return (1 - u) / (1 + u)


@dataclass
class PairRun:
    """Per tick 0..T: the walk's yardstick and its halves, the law m(1 - N) read by the walked states (combined the same
    way), the purity of one side, the concurrence, the tie of A's two possible places read alone; the last tick at which the
    walked states are bitwise a product; fall[i, j] A's branch i's shift towards B in possibility j at the end."""
    yardstick: NDArray[np.float64]
    y_a: NDArray[np.float64]
    y_b: NDArray[np.float64]
    law_walked: NDArray[np.float64]
    purity: NDArray[np.float64]
    concurrence: NDArray[np.float64]
    tie: NDArray[np.float64]
    product_until: int
    fall: NDArray[np.float64]


def _clocks(x: NDArray[np.float64], tick: int, M: float, other: Places, rule: str, arrival: str) -> NDArray[np.float64]:
    """The clocks one body's six walkers read: rows (own, other) = (0,0), (0,1), (1,0), (1,1) by the other's place, then
    two free rows (N = 1)."""
    centre = (other[0] + other[1]) / 2
    u = []
    for j in range(2):
        if arrival == "one link a step":
            u.append(np.where(np.abs(x - other[j]) <= tick, _excess(x, other[j], M), _excess(x, centre, M)))
        elif arrival == "at once":
            u.append(_excess(x, other[j], M))
        else:
            raise ValueError(f"arrival: unknown {arrival!r}")
    if rule == "as read":
        u = [(u[0] + u[1]) / 2] * 2
    elif rule != "each possibility":
        raise ValueError(f"turn_inside_each_possibility: unknown rule {rule!r}")
    n = [(1 - v) / (1 + v) for v in u]
    one = np.ones_like(x)
    return np.stack([n[0], n[1], n[0], n[1], one, one])


def _sigma_x(psi: NDArray[np.complex128]) -> NDArray[np.float64]:
    """psi^+ sigma_x psi at each place: what the coin's turn reads there (a change d theta(x) of the turn changes the
    phase by sum_x d theta(x) psi^+ sigma_x psi)."""
    return 2 * np.real(np.conj(psi[:, 0]) * psi[:, 1])


def _gram(psi: NDArray[np.complex128]) -> NDArray[np.complex128]:
    flat = psi.reshape(psi.shape[0], -1)
    return flat.conj() @ flat.T                                     # G[p, q] = <psi_p|psi_q>


def walk_pair(m_a: float, m_b: float, lam: float, places_a: Places, places_b: Places, half_width: int, ticks: int,
              l_box: int, rule: str | None = None, pair_part: str = "once", arrival: str = "at once") -> PairRun:
    """Two walkers, two possibilities for each one's place, each read in the other's clock, for `ticks` ticks on a line of l_box places. rule
    defaults to config turn_inside_each_possibility (INTERPRETATION, QUA-038 old map)."""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    half = full_turn / 2                                 # unwrap into (-half turn, half turn]
    rule = rule or config.get("turn_inside_each_possibility")
    if pair_part not in ("once", "twice"):
        raise ValueError(f"pair_part: unknown {pair_part!r}")
    x = np.arange(l_box, dtype=np.float64) - l_box // 2
    alpha = np.stack([packet(x, places_a[i], half_width) for i in (0, 0, 1, 1, 0, 1)])
    beta = np.stack([packet(x, places_b[j], half_width) for j in (0, 1, 0, 1, 0, 1)])
    rows = {(0, 0): 0, (0, 1): 1, (1, 0): 2, (1, 1): 3}
    b_order = [0, 2, 1, 3, 4, 5]                                   # B's clock rows (j, i) -> the grid's (i, j)
    n_t = ticks + 1
    out = {k: np.zeros(n_t) for k in ("ya", "yb", "la", "lb", "pur", "conc", "tie")}
    law_a, law_b = np.zeros(4), np.zeros(4)
    prev = {k: np.zeros(n) for k, n in (("ya", 2), ("yb", 2), ("ra", 4), ("rb", 4))}
    acc = {k: np.zeros(n) for k, n in (("ya", 2), ("yb", 2), ("ra", 4), ("rb", 4))}
    product_until, still = -1, True
    for t in range(n_t):
        ga, gb = _gram(alpha), _gram(beta)
        now = {"ya": np.array([np.angle(ga[1, 0]), np.angle(ga[2, 3])]),
               "yb": np.array([np.angle(gb[2, 0]), np.angle(gb[1, 3])]),
               "ra": np.array([np.angle(ga[4 + i, rows[i, j]]) for (i, j) in rows]),
               "rb": np.array([np.angle(gb[4 + j, rows[i, j]]) for (i, j) in rows])}
        for key, val in now.items():
            jump = (val - prev[key] + half) % full_turn - half
            acc[key] = acc[key] + jump if t else val
            prev[key] = val
        out["ya"][t], out["yb"][t] = float(np.sum(acc["ya"])), float(np.sum(acc["yb"]))
        out["la"][t] = sum(sg * law_a[rows[i, j]] for i, j, sg in SIGNS)
        out["lb"][t] = sum(sg * law_b[rows[i, j]] for i, j, sg in SIGNS)
        chi = -(acc["ra"] + acc["rb"]) / 2 if pair_part == "once" else np.zeros(4)
        c = np.exp(I * chi) / 2
        g_a, g_b = ga[:4, :4], gb[:4, :4]
        xm = (c[:, None] * c.conj()[None, :]) * g_b.T              # X[n, n'] = c_n conj(c_n') <beta_n'|beta_n>
        norm = np.trace(xm @ g_a).real
        pur = float(np.trace(xm @ g_a @ xm @ g_a).real) / norm ** 2
        out["pur"][t] = pur
        out["conc"][t] = math.sqrt(max(2 * (1 - pur), 0.0))
        # the tie of A's two possible places: the block of rho_A from place 1 to place 0, its Hilbert-Schmidt norm
        xs = np.array([xm[rows[0, j], rows[1, j]] for j in range(2)])
        blk = sum(xs[j] * np.conj(xs[k]) * ga[rows[0, k], rows[0, j]] * ga[rows[1, j], rows[1, k]]
                  for j in range(2) for k in range(2))
        out["tie"][t] = math.sqrt(max(float(np.real(blk)), 0.0)) / norm
        same = (np.array_equal(alpha[0], alpha[1]) and np.array_equal(alpha[2], alpha[3])
                and np.array_equal(beta[0], beta[2]) and np.array_equal(beta[1], beta[3]))
        if still and same:
            product_until = t
        else:
            still = False
        if t == ticks:
            break
        na = _clocks(x, t, lam * m_b, places_b, rule, arrival)
        nb = _clocks(x, t, lam * m_a, places_a, rule, arrival)[b_order]
        law_a += m_a * np.sum(_sigma_x(alpha[:4]) * (1 - na[:4]), axis=1)
        law_b += m_b * np.sum(_sigma_x(beta[:4]) * (1 - nb[:4]), axis=1)
        alpha = step(alpha, turn_in_clock(m_a, na))
        beta = step(beta, turn_in_clock(m_b, nb))
    scale = 1 / 2 if pair_part == "once" else 1
    fall = np.zeros((2, 2))
    toward = 1 if places_b[0] > places_a[0] else -1
    for (i, j), r in rows.items():
        dens = np.sum(np.abs(alpha[r]) ** 2, axis=0)
        fall[i, j] = toward * (float(np.sum(dens * x)) - places_a[i])
    return PairRun(yardstick=scale * (out["ya"] + out["yb"]), y_a=out["ya"], y_b=out["yb"],
                   law_walked=scale * (out["la"] + out["lb"]), purity=out["pur"], concurrence=out["conc"],
                   tie=out["tie"], product_until=product_until, fall=fall)


# ---- beyond the rest rate, as formulas ---------------------------------------------------------------------------------
def corrections() -> dict:
    """The next orders (sympy), each a factor on the rest rate:
      motion: the walk's cos w = cos theta cos k in the far view, w^2 = theta^2 + k^2, dw/dtheta at theta = m to second
              order in k/m: 1 - (k/m)^2/2 (the body's own clock m/gamma);
      isotropic_motion: H = N sqrt(m^2 + p^2/psi^4), N = (1-u)/(1+u), psi^2 = (1+u)^2 (the package's clock and ruler),
              -dH/d(2u) at u = 0 over m: 1 + (3/2)(k/m)^2;
      clock: (1 - N)/(2u) at u = M/(2d) to first order: 1 - M/(2d);
      both_in_full: the pair counted twice over once: 2."""
    import sympy as sp
    k, m, eps, th, u, M, d = sp.symbols("k m epsilon theta u M d", positive=True)
    one_less = sp.series(1 - sp.cos(eps * th) * sp.cos(eps * k), eps, 0, 3).removeO()    # 1 - cos w = w^2/2 + ...
    w2 = sp.expand(2 * one_less / eps ** 2)
    dw = sp.diff(sp.sqrt(w2), th).subs(th, m)
    motion = sp.series(dw.subs(k, eps * k), eps, 0, 3).removeO().subs(eps, 1)
    N = (1 - u) / (1 + u)
    H = N * sp.sqrt(m ** 2 + k ** 2 / ((1 + u) ** 2) ** 2)
    coupling = -sp.diff(H, u).subs(u, 0) / 2 / m
    iso = sp.series(coupling.subs(k, eps * k), eps, 0, 3).removeO().subs(eps, 1)
    read = sp.series((1 - N) / (2 * u), u, 0, 2).removeO().subs(u, M / (2 * d))
    once, twice = sp.Rational(1, 2), sp.Integer(1)
    return {"motion": sp.simplify(motion), "isotropic_motion": sp.simplify(iso), "clock": sp.expand(read),
            "both_in_full": twice / once}


# ---- C, P and T of the walk's state (run 2720) ------------------------------------------------------------------------
# A state is (psi (n, 2, L), theta (n, L)): the walkers and the field of coin angles they walk in (a source, carried).

def conjugate(s: tuple[NDArray[np.complex128], NDArray[np.float64]]) -> tuple[NDArray[np.complex128], NDArray[np.float64]]:
    """C = sigma_z K: the lower component negated, the one i conjugated; the field kept (a clock is C-even)."""
    psi, theta = s
    out = psi.conj().copy()
    out[:, 1] *= -1
    return out, theta


def invert(s: tuple[NDArray[np.complex128], NDArray[np.float64]]) -> tuple[NDArray[np.complex128], NDArray[np.float64]]:
    """P: x -> -x (periodic) with the two components exchanged (sigma_x); the field reflected with it."""
    psi, theta = s
    idx = (-np.arange(psi.shape[-1])) % psi.shape[-1]
    return psi[:, ::-1][..., idx], theta[..., idx]


def reverse(s: tuple[NDArray[np.complex128], NDArray[np.float64]]) -> tuple[NDArray[np.complex128], NDArray[np.float64]]:
    """T = sigma_x K C(theta): the coin of the tick's boundary, then the one i conjugated and the components exchanged.
    With U = S C(theta): T U T^-1 = U^-1 for every field, and T^2 = 1."""
    psi, theta = s
    I = alphabet.i()  # the chronon's i
    c, sn = np.cos(theta), np.sin(theta)
    up = c * psi[:, 0] - I * sn * psi[:, 1]
    dn = c * psi[:, 1] - I * sn * psi[:, 0]
    return np.stack([dn.conj(), up.conj()], axis=1), theta
