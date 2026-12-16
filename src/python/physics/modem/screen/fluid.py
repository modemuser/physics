"""The fluid in observer space: the chronons of the screen seen from far on the screen (run 2732).

A chronon is (x, a): x a holon (a point of E8's lattice), a a root, its edge. A tick of the screen (modem.screen.quasicrystal.
Holons, run 2409), for the three rules kept there:
    x -> x + k(w a) a,  a -> w a,     k_bit(b) = [<b, theta> != 0],  k_signed(b) = <b, theta>,  k_every(b) = 1.
Over a day (w^30 = 1) a chronon moves by its day drift D(a) = sum_(t < 30) k(w^(t+1) a) w^t a, the same for every root
of a ring (D(w a) = D(a)); its far-view velocity is v(a) = P D(a) / 30, P the screen part (V_(5,1), modem.screen).
The far view, a Gaussian kernel K_R of width R on the screen:
    rho(y) = sum_i K_R(y - X_i),   j(y) = sum_i v_i K_R(y - X_i),   Pi(y) = sum_i v_i v_i^T K_R(y - X_i),
X_i the screen part of the chronon's holon. A gas at rest: every shown holon (A4 = E8 cap V_5, the hidden part in the
window, modem.screen.quasicrystal.window) within a screen radius, with its 240 chronons, one along each root.

The module also holds the walk's packet (the far view's Lorentz test): E(q) with cos E = cos m cos qx cos qy cos qz,
observer.spacetime.net's dispersion plus m (the guard test reads it there), and the law q / sqrt(q^2 + m^2).

No Setting is read or added: the rules are Holons's, the kernel and the radii are numerics of the far view.
"""
from __future__ import annotations

import math
from functools import lru_cache
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet, e8
from physics.math.counts import DAY, ROOT_COUNT
from physics.math.e8 import bracket as B
from physics.modem.screen import quasicrystal as holons
from physics.machine import tick
from physics.modem import screen
from physics.cache import freeze

ROOTS: NDArray[np.int64] = np.array(e8.ROOTS, dtype=np.int64)
RULES = holons.Holons.RULES


@lru_cache(maxsize=1)
def ring_step() -> NDArray[np.int64]:
    """perm[i] = the index of w a_i: the tick on the roots"""
    index = {tuple(int(v) for v in r): i for i, r in enumerate(ROOTS)}
    w = tick.tick_matrix()
    return freeze(np.array([index[tuple(int(v) for v in w @ r)] for r in ROOTS], dtype=np.int64))


@lru_cache(maxsize=4)
def bits(rule: str) -> NDArray[np.int64]:
    """k(w a) for each root a: whether (bit), by how much (signed) or always (every) the chronon crosses its edge"""
    assert rule in RULES, rule
    g = ROOTS[ring_step()] @ np.asarray(e8.CARTAN, dtype=np.int64) @ np.asarray(e8.THETA, dtype=np.int64)
    return {"bit": (g != 0).astype(np.int64), "signed": g.astype(np.int64), "every": np.ones_like(g)}[rule]


class Gas:
    """Chronons on the screen, all at once: x (N x 8 holons), r (N root indices). Holons with no meeting."""

    def __init__(self, x: Any, r: Any, rule: str = "bit") -> None:
        self.x = np.array(x, dtype=np.int64).reshape(-1, len(ROOTS[0]))
        self.r = np.array(r, dtype=np.int64).reshape(-1)
        self.rule = rule
        self.t = 0

    def copy(self) -> "Gas":
        g = Gas(self.x.copy(), self.r.copy(), self.rule)
        g.t = self.t
        return g

    def step(self, n: int = 1) -> None:
        k, perm = bits(self.rule), ring_step()
        for _ in range(n):
            self.x = self.x + k[self.r][:, None] * ROOTS[self.r]
            self.r = perm[self.r]
            self.t += 1


@lru_cache(maxsize=4)
def day_drift(rule: str) -> NDArray[np.int64]:
    """D(a) for every root (240 x 8): where a chronon that starts on a stands after one day"""
    gas = Gas(np.zeros_like(ROOTS), np.arange(ROOT_COUNT), rule)
    gas.step(DAY)
    assert (gas.r == np.arange(ROOT_COUNT)).all()
    return gas.x


@lru_cache(maxsize=1)
def _parts() -> tuple[NDArray[np.float64], NDArray[np.float64], NDArray[np.float64]]:
    eye = np.eye(len(ROOTS[0]))
    P = np.array([screen.project_screen(e) for e in eye]).T
    Hd = np.array([screen.project_window(e)[0] for e in eye]).T
    V4 = np.array([screen.project_window(e)[1] for e in eye]).T
    return freeze((P, Hd, V4))


def screen_part(v: Any) -> NDArray[np.float64]:
    return np.asarray(v, dtype=np.float64) @ _parts()[0].T


def hidden_part(v: Any) -> NDArray[np.float64]:
    return np.asarray(v, dtype=np.float64) @ _parts()[1].T


def place_part(v: Any) -> NDArray[np.float64]:
    """the part in V_4, where the holon sits in spacetime"""
    return np.asarray(v, dtype=np.float64) @ _parts()[2].T


def velocities(rule: str) -> NDArray[np.float64]:
    """v(a) = P D(a) / 30 for every root: the far view's velocity per tick"""
    return screen_part(day_drift(rule)) / DAY


def front_speed(rule: str) -> float:
    """c of the far view: the fastest drift, the front of a spreading gas"""
    return float(np.linalg.norm(velocities(rule), axis=1).max())


def _inside(q: NDArray[np.float64], poly: Sequence[tuple[float, float]], tol: float = 1e-12) -> NDArray[np.bool_]:
    ok = np.ones(len(q), dtype=bool)
    for i in range(len(poly)):
        a, b = poly[i - 1], poly[i]
        ok &= (b[0] - a[0]) * (q[:, 1] - a[1]) - (b[1] - a[1]) * (q[:, 0] - a[0]) >= -tol
    return ok


@lru_cache(maxsize=8)
def shown_holons(radius: float) -> NDArray[np.int64]:
    """the shown holons at our place within a screen radius: A4's points (E8 coefficients) with the hidden part in the
    window (A4 enumerated to norm radius^2 + 2: the window lies within norm 2)"""
    basis = np.array(screen.a4_basis(), dtype=np.int64)
    gram = basis @ np.asarray(e8.CARTAN, dtype=np.int64) @ basis.T
    pts = np.array(B.lattice_vectors_up_to(radius ** 2 + 2, gram), dtype=np.int64) @ basis
    keep = (np.linalg.norm(screen_part(pts), axis=1) <= radius) & is_seen(pts)
    return pts[keep]


def is_seen(x: Any, tol: float = 1e-9) -> NDArray[np.bool_]:
    """a holon the screen shows at our place: in A4 (no part in V_4) with its hidden part in the window"""
    x = np.asarray(x)
    win = holons.window()
    return (np.abs(place_part(x)).max(axis=1) < tol) & _inside(hidden_part(x), win)


def at_rest(radius: float, rule: str = "bit", copies: int = 1, tilt: Sequence[float] | None = None) -> Gas:
    """every shown holon within the radius with its 240 chronons (times `copies`); with a tilt n, the chronons whose
    velocity has v.n > 0 are counted twice (a flowing gas)"""
    hol = shown_holons(radius)
    r = np.tile(np.arange(ROOT_COUNT), len(hol))
    x = np.repeat(hol, ROOT_COUNT, axis=0)
    if tilt is not None:
        ahead = velocities(rule)[r] @ np.asarray(tilt, dtype=float) > 0
        x, r = np.concatenate([x, x[ahead]]), np.concatenate([r, r[ahead]])
    return Gas(np.tile(x, (copies, 1)), np.tile(r, copies), rule)


def _kernel(y: NDArray[np.float64], X: NDArray[np.float64], R: float) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """K_R(y - X) (len(y) x len(X)) and y - X"""
    d = y[:, None, :] - X[None, :, :]
    return np.exp(-(d * d).sum(axis=2) / (2 * R * R)) / (alphabet.turn() * R * R), d


def _merge(*arrays: NDArray[np.float64]) -> tuple[list[NDArray[np.float64]], NDArray[np.float64]]:
    """rows that agree in every array merged, with their counts as weights"""
    stacked = np.round(np.concatenate(arrays, axis=1), 9)
    u, inv, cnt = np.unique(stacked, axis=0, return_inverse=True, return_counts=True)
    out, k = [], 0
    for a in arrays:
        out.append(u[:, k:k + a.shape[1]])
        k += a.shape[1]
    return out, cnt.astype(np.float64)


def far_view(gas: Gas, y: NDArray[np.float64], R: float, chunk: int = 256) -> tuple[NDArray[np.float64], ...]:
    """rho (M), j (M x 2), Pi (M x 2 x 2) at the points y"""
    (X, v), wgt = _merge(screen_part(gas.x), velocities(gas.rule)[gas.r])
    rho, j, Pi = [], [], []
    for s in range(0, len(y), chunk):
        K, _ = _kernel(y[s:s + chunk], X, R)
        K = K * wgt
        rho.append(K.sum(axis=1))
        j.append(K @ v)
        Pi.append(np.einsum("mn,ni,nj->mij", K, v, v))
    return np.concatenate(rho), np.concatenate(j), np.concatenate(Pi)


def _grid(X: NDArray[np.float64], R: float) -> NDArray[np.float64]:
    lo, hi = X.min(axis=0) - 4 * R, X.max(axis=0) + 4 * R
    step = R / 2
    gx, gy = np.arange(lo[0], hi[0] + step, step), np.arange(lo[1], hi[1] + step, step)
    return np.stack(np.meshgrid(gx, gy, indexing="ij"), axis=-1).reshape(-1, 2)


def _transport_remainder(X0: NDArray[np.float64], X1: NDArray[np.float64], q: NDArray[np.float64], R: float,
                         chunk: int = 256) -> float:
    """|| sum_i q_i [K(y - X1_i) - K(y - X0_i)] + sum_i q_i (Delta_i . grad K)(y - Xm_i) || / || the change ||,
    Delta = X1 - X0, Xm = (X0 + X1)/2, q the carried amount (1 for the count, v for the momentum); over a grid"""
    (A, Bm, Q), wgt = _merge(X0, X1, q)
    D, M = Bm - A, (A + Bm) / 2
    y = _grid(np.concatenate([A, Bm]), R)
    change, rem = [], []
    for s in range(0, len(y), chunk):
        ys = y[s:s + chunk]
        K0, _ = _kernel(ys, A, R)
        K1, _ = _kernel(ys, Bm, R)
        Km, d = _kernel(ys, M, R)
        grad_term = -(np.einsum("mnk,nk->mn", d, D) / (R * R)) * Km        # Delta . grad_y K(y - Xm)
        c = ((K1 - K0) * wgt) @ Q
        change.append(c)
        rem.append(c + (grad_term * wgt) @ Q)
    ch, re = np.concatenate(change), np.concatenate(rem)
    return float(np.linalg.norm(re) / np.linalg.norm(ch))


def continuity_remainder(gas: Gas, R: float) -> float:
    """one tick: rho(t + 1) - rho(t) + div j(t + 1/2), relative to the change of rho"""
    nxt = gas.copy()
    nxt.step()
    return _transport_remainder(screen_part(gas.x), screen_part(nxt.x), np.ones((len(gas.r), 1)), R)


def momentum_remainder(gas: Gas, R: float) -> float:
    """one day: g(t + 30) - g(t) + 30 div Pi(t + 15), g = sum v K, relative to the change of g"""
    nxt = gas.copy()
    nxt.step(DAY)
    v = velocities(gas.rule)[gas.r]
    X0, X1 = screen_part(gas.x), screen_part(nxt.x)
    assert np.allclose(X1 - X0, DAY * v)
    return _transport_remainder(X0, X1, v, R)


def seen_share_after(ticks: Sequence[int], rule: str = "bit", radius: float = 6) -> tuple[float, ...]:
    """of the chronons on shown holons at our place, the share still on one after each number of ticks"""
    gas = at_rest(radius, rule)
    n0 = int(is_seen(gas.x).sum())
    out = []
    for t in sorted(ticks):
        gas.step(t - gas.t)
        out.append(float(is_seen(gas.x).sum()) / n0)
    return tuple(out)


def rest_flux(rule: str) -> NDArray[np.float64]:
    """Pi / rho of the gas at rest, read straight from the drifts: sum_a v(a) v(a)^T / 240"""
    v = velocities(rule)
    return v.T @ v / ROOT_COUNT


def pressure_at_rest(radius: float, rule: str = "bit", copies: int = 1, R: float = 4) -> tuple[float, float]:
    """(p, rho) at the centre of a gas at rest: p = tr Pi / 2"""
    rho, _, Pi = far_view(at_rest(radius, rule, copies), np.zeros((1, 2)), R)
    return float(np.trace(Pi[0]) / 2), float(rho[0])


def sound_over_front(rule: str) -> tuple[float, ...]:
    """c_s / c along the flux's two axes, c_s^2 = dp/drho = <v_n^2> for the free gas (larger first)"""
    ev = np.sort(np.linalg.eigvalsh(rest_flux(rule)))[::-1]
    return tuple(float(math.sqrt(e) / front_speed(rule)) for e in ev)


def _axes(rule: str) -> tuple[NDArray[np.float64], NDArray[np.float64], float]:
    ev, vec = np.linalg.eigh(rest_flux(rule))
    return vec[:, 1], vec[:, 0], float(ev[1])


def sound_wave_miss(rule: str = "bit", l_wave: float = 4) -> tuple[float, float, float]:
    """A density wave cos(k.y) on the gas at rest, k along the faster axis, wavelength l_wave days of the front: the
    free gas carries it as A(t) = <cos(k . P d_a(t))> over the 240 chronons, d_a(t) a chronon's displacement after t
    ticks (exact for free streaming). Returns (wavelength, A after one sound period, max |A - cos(c_s k t)| over two)."""
    e, _, lam_max = _axes(rule)
    cs = math.sqrt(lam_max)
    wavelength = l_wave * DAY * front_speed(rule)
    k = alphabet.turn() / wavelength
    period = int(round(wavelength / cs))
    gas = Gas(np.zeros_like(ROOTS), np.arange(ROOT_COUNT), rule)
    A = [1.0]
    for _ in range(2 * period):
        gas.step()
        A.append(float(np.cos(k * screen_part(gas.x) @ e).mean()))
    t = np.arange(len(A))
    return wavelength, A[period], float(np.abs(np.array(A) - np.cos(cs * k * t)).max())


def euler_closure(rule: str = "bit", radius: float = 8, R: float = 4) -> tuple[float, float]:
    """the eigenvalues of Pi/rho - u u^T at the centre of a flowing gas (chronons with v.n > 0 counted twice, n the
    faster axis), u = j/rho"""
    e, _, _ = _axes(rule)
    rho, j, Pi = far_view(at_rest(radius, rule, tilt=tuple(e)), np.zeros((1, 2)), R)
    u = j[0] / rho[0]
    ev = np.linalg.eigvalsh(Pi[0] / rho[0] - np.outer(u, u))
    return float(ev[0]), float(ev[1])


def shear_nu(rule: str = "bit", l_wave: float = 4, steps: int = 10 ** 5) -> tuple[float | None, float | None]:
    """A shear wave: transverse momentum u_y ~ cos(k x), k along the faster axis. Free streaming carries it as
    C(t) = sum v_y^2 cos(k v_x t) / sum v_y^2. nu = ln2 / (k^2 t_half) at k and 2k (None if C never halves within
    `steps` ticks)."""
    e, f, _ = _axes(rule)
    v = velocities(rule)
    vx, vy = v @ e, v @ f
    k0 = alphabet.turn() / (l_wave * DAY * front_speed(rule))
    t = np.arange(steps)
    out: list[float | None] = []
    for k in (k0, 2 * k0):
        C = (vy[:, None] ** 2 * np.cos(k * vx[:, None] * t[None, :])).sum(axis=0) / (vy ** 2).sum()
        below = np.nonzero(C <= 1 / 2)[0]
        out.append(None if len(below) == 0 else math.log(2) / (k * k * float(t[below[0]])))
    return out[0], out[1]


def walk_energy(Q: NDArray[np.float64], m: float) -> NDArray[np.float64]:
    """E(q): cos E = cos m cos qx cos qy cos qz (the last axis of Q holds q)"""
    c = math.cos(m) * np.prod(np.cos(Q), axis=-1)
    return np.arccos(np.clip(c, -1.0, 1.0))


def packet_velocity(q0: float, n: NDArray[np.float64], m: float, points: int = 41,
                    width: float = 4) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """A Gaussian packet in momentum, mean q0 n, standard deviation q0/4 (`width` per side of the momentum box): the
    walk's group velocity grad E and the law's q / sqrt(q^2 + m^2), each averaged over the packet's momenta."""
    sigma = q0 / 4
    u = np.linspace(-width, width, points)
    U = np.stack(np.meshgrid(u, u, u, indexing="ij"), axis=-1).reshape(-1, 3)
    wgt = np.exp(-(U * U).sum(axis=1) / 2)
    Q = q0 * np.asarray(n, dtype=float)[None, :] + sigma * U
    E = walk_energy(Q, m)
    c, s = np.cos(Q), np.sin(Q)
    grad = np.stack([s[:, 0] * c[:, 1] * c[:, 2], c[:, 0] * s[:, 1] * c[:, 2], c[:, 0] * c[:, 1] * s[:, 2]], axis=1)
    grad = math.cos(m) * grad / np.sin(E)[:, None]
    law = Q / np.sqrt((Q * Q).sum(axis=1) + m * m)[:, None]
    return (wgt @ grad) / wgt.sum(), (wgt @ law) / wgt.sum()
