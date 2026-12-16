"""The fluid where the observer is: walkers meeting on E12's net (run 2739).

Runs 2732 and 2733 (modem.fluid, modem.meeting_fluid) put the chronon gas on the screen, E9's holon net: the tick turns
the screen's momentum by a fifth of a turn a tick, so the screen keeps no momentum and no fluid forms. Here the gas lives
where the observer is: on E12's net (spacetime.net: the places of a body-centred cubic net, all coordinates even or all
odd, eight links (+-1, +-1, +-1)), whose translations keep momentum (Noether).

A walker:
    q          its quasi-momentum, in the net's Brillouin zone |q_i| + |q_j| <= pi (the places are body-centred cubic,
               their reciprocal face-centred: the zone is the rhombic dodecahedron, one mode a place);
    E(q)       the walk's own quasi-energy, cos E = cos m cos qx cos qy cos qz (spacetime.net's dispersion plus m);
    v = grad E its far-view velocity, a step: X -> X + v; its place is the place of the net nearest X (a body is never in
               two places);
    internal   a vector of g = E8, at the meetings' equilibrium (run 2733: equal weight on the 248 states).

A meeting: two walkers at one place at one step. Their internal states meet by E9's bracket, U = exp(i theta Omega) on
g (x) g (run 2727, run 2733). A meeting at one place and one step is a contact: its amplitude does not depend on the
momenta (a delta in position is a constant in momentum). The scattered part of the pair is (U - 1)|in>, the s-wave's
S - 1, so the pair scatters with the chance |(U - 1)/2 |in>|^2 = sum_lambda |<lambda|in>|^2 sin^2(theta lambda/2)
(S = e^(2 i delta): sin^2 delta), and at the internal equilibrium with the mean over g (x) g,

    P(theta) = (1 / 248^2) sum over the spectrum of Omega of sin^2(theta lambda / 2).

A pair that scatters takes its new momenta uniformly in d^3q3 delta(E1 + E2 - E3 - E4), q4 = q1 + q2 - q3 (Fermi's
golden rule with a constant amplitude): the net's translations keep the quasi-momentum, the step's the quasi-energy.
Three or more at one place: every pair meets once, in a random order (no pair is preferred).

theta: the bracket does not fix it; read as one full turn, as run 2733 read it (scatter_chance gives P at any theta).
Units: hbar = k_B = 1: energy and temperature are phases a step, lengths the net's coordinates; c = 1, the walk's
long-wave speed. Thermodynamic sums are over the zone with one mode a place for each internal state.

No Setting is read or added: theta is read as run 2733 read it; the temperatures, densities and boxes are the state of
a gas and the numerics of the far view.
"""
from __future__ import annotations

from collections.abc import Mapping
import math
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache
from typing import Any

import numpy as np
from numpy.typing import NDArray
from scipy import optimize

from physics import alphabet
from physics.e8 import bracket as B
from physics.modem import meeting_fluid as MF
from physics.cache import freeze

Arr = NDArray[np.float64]


# --------------------------------------------------------------------------------------------- the walk's dispersion
def energy(q: Any, m: float = 0.0) -> Arr:
    """E(q), cos E = cos m cos qx cos qy cos qz: the walk's quasi-energy, rest included."""
    q = np.asarray(q, dtype=float)
    c = math.cos(m) * np.prod(np.cos(q), axis=-1)
    return np.arccos(np.clip(c, -1.0, 1.0))


def velocity(q: Any, m: float = 0.0) -> Arr:
    """v = grad E: cos m (sin qx cos qy cos qz, ...) / sin E."""
    q = np.asarray(q, dtype=float)
    c, s = np.cos(q), np.sin(q)
    cm = math.cos(m)
    prod = cm * c[..., 0] * c[..., 1] * c[..., 2]
    sin_e = np.sqrt(np.maximum((1 - prod) * (1 + prod), 1e-300))
    g = np.stack([s[..., 0] * c[..., 1] * c[..., 2], c[..., 0] * s[..., 1] * c[..., 2], c[..., 0] * c[..., 1] * s[..., 2]],
                 axis=-1)
    out: Arr = cm * g / sin_e[..., None]
    return out


def in_zone(q: Any) -> NDArray[np.bool_]:
    """Whether q lies in the net's Brillouin zone, |q_i| + |q_j| <= pi for every pair of axes."""
    a = np.abs(np.asarray(q, dtype=float))
    worst = np.maximum(np.maximum(a[..., 0] + a[..., 1], a[..., 1] + a[..., 2]), a[..., 0] + a[..., 2])
    return worst <= alphabet.half_turn() + 1e-12


def zone_radius(n: Any) -> Arr:
    """The distance from 0 to the zone's boundary along the unit vectors n."""
    a = np.abs(np.asarray(n, dtype=float))
    worst = np.maximum(np.maximum(a[..., 0] + a[..., 1], a[..., 1] + a[..., 2]), a[..., 0] + a[..., 2])
    out: Arr = alphabet.half_turn() / worst
    return out


# --------------------------------------------------------------------------------------------- the meeting's chance
@lru_cache(maxsize=1)
def pair_spectrum() -> Mapping[Fraction, int]:
    """Omega's eigenvalues on all of g (x) g with their multiplicities (run 2733's blocks by weight)."""
    two_hv = 2 * B.dual_coxeter_number()
    out: Counter[Fraction] = Counter()
    for _d, (ev, _vec) in MF._eigen().items():                     # noqa: SLF001 (run 2733's blocks, read)
        k = np.rint(ev * two_hv)
        assert np.abs(ev * two_hv - k).max() < 1e-9
        for v, c in zip(*np.unique(k.astype(np.int64), return_counts=True)):
            out[Fraction(int(v), two_hv)] += int(c)
    return freeze(dict(out))


def scatter_chance(theta: float) -> float:
    """P(theta) = <sin^2(theta lambda / 2)> over g (x) g: the chance that a meeting at the internal equilibrium scatters."""
    spec = pair_spectrum()
    tot = sum(spec.values())
    return float(sum(c * math.sin(theta * float(lam) / 2) ** 2 for lam, c in spec.items()) / tot)


@lru_cache(maxsize=4)
def pair_scatter_chances(theta: float) -> Arr:
    """For every ordered pair (p, q) of the orthonormal one-body basis (index p * 248 + q): its chance to scatter,
    sum_j |<j|pq>|^2 sin^2(theta lambda_j / 2)."""
    dim = B.dimension()
    out = np.zeros(dim * dim)
    eig = MF._eigen()                                                # noqa: SLF001
    for d, (idx, _m) in MF._blocks().items():                        # noqa: SLF001
        ev, vec = eig[d]
        s2 = np.sin(theta * ev / 2) ** 2                             # (nb, d)
        out[idx] = np.einsum("bij,bj->bi", vec ** 2, s2)
    return freeze(out)


def conjugate_scatter_chance_defect(theta: float) -> float:
    """C: max over pairs of |chance(p, q) - chance(Cp, Cq)|, C sending E_a to E_-a and the Cartan to minus itself; and
    the mean over the pairs equals scatter_chance (a guard of the two routes)."""
    from physics import e8
    from physics.counts import ROOT_COUNT
    dim = B.dimension()
    neg = np.arange(dim)
    neg[:ROOT_COUNT] = [e8.INDEX[e8.Root(-r)] for r in e8.ROOT_ARRAY]
    ch = pair_scatter_chances(theta).reshape(dim, dim)
    route = abs(float(ch.mean()) - scatter_chance(theta))
    return max(float(np.abs(ch - ch[np.ix_(neg, neg)]).max()), route)


# --------------------------------------------------------------------------------------------- the meeting's momenta
def _unit_vectors(n: int, rng: np.random.Generator) -> Arr:
    d = rng.normal(size=(n, 3))
    out: Arr = d / np.linalg.norm(d, axis=1, keepdims=True)
    return out


_K_START = 0.125        # number: numerics, the first bracket along a ray, doubled until the shell is crossed
_NEWTON_STEPS = 24      # numerics: Newton inside the bracket; a ray not settled to 1e-13 by then is dropped
_K_LIMIT = 8.0          # numerics: beyond this no crossing is sought (the zone's diameter is below 2 pi)


def _shell_k(h: Arr, d: Arr, etot: Arr, m: float) -> tuple[Arr, Arr, NDArray[np.bool_]]:
    """Along q3 = h + k d, q4 = h - k d: the first bracketed k > 0 with E(q3) + E(q4) = etot (doubling, then Newton
    kept inside the bracket); the weight k^2/|g'(k)|; whether found."""
    n = len(h)

    def g_and_slope(k: Arr) -> tuple[Arr, Arr]:
        a, b = h + k[:, None] * d, h - k[:, None] * d
        g = energy(a, m) + energy(b, m) - etot
        gp = np.einsum("ij,ij->i", d, velocity(a, m) - velocity(b, m))
        return g, gp

    g0 = 2 * energy(h, m) - etot
    lo = np.zeros(n)
    hi = np.full(n, _K_START)
    found = np.zeros(n, dtype=bool)
    while True:
        open_ = ~found & (hi <= _K_LIMIT)
        if not open_.any():
            break
        g, _ = g_and_slope(hi)
        hit = open_ & (g > 0)
        found |= hit
        lo = np.where(open_ & ~hit, hi, lo)
        hi = np.where(open_ & ~hit, 2 * hi, hi)
    ok = found & (g0 <= 0)
    hi = np.where(ok, hi, 1.0)
    lo = np.where(ok, lo, 0.0)
    k = (lo + hi) / 2
    for _ in range(_NEWTON_STEPS):
        g, gp = g_and_slope(k)
        pos = g > 0
        hi = np.where(pos, k, hi)
        lo = np.where(pos, lo, k)
        newton = k - g / np.where(np.abs(gp) > 1e-300, gp, 1e-300)
        inside = (newton >= lo) & (newton <= hi)
        k_next = np.where(inside, newton, (lo + hi) / 2)
        if ((np.abs(g) < 1e-14) | (hi - lo < 1e-13))[ok].all():
            break
        k = k_next
    g, gp = g_and_slope(k)
    ok &= np.abs(g) < 1e-13
    w = np.where(ok, k * k / np.maximum(np.abs(gp), 1e-300), 0.0)
    return k, w, ok


def shell_sample(q1: Any, q2: Any, m: float, rng: np.random.Generator) -> tuple[Arr, Arr, NDArray[np.bool_]]:
    """New momenta (q3, q4) for scattering pairs: uniform in d^3q3 delta(E1 + E2 - E3 - E4), q3 + q4 = q1 + q2.
    The ray q3 = h + k d from the half-sum h, d uniform on the sphere, weighted by the Jacobian k^2/|d.(v3 - v4)| by
    rejection (bound: twice the largest of 8 trial rays, raised when a draw exceeds it). Returns (q3, q4, ok)."""
    q1, q2 = np.atleast_2d(np.asarray(q1, dtype=float)), np.atleast_2d(np.asarray(q2, dtype=float))
    n = len(q1)
    h = (q1 + q2) / 2
    etot = energy(q1, m) + energy(q2, m)
    trials = 8
    d0 = _unit_vectors(n * trials, rng).reshape(n, trials, 3)
    _, w0, ok0 = _shell_k(np.repeat(h, trials, axis=0), d0.reshape(-1, 3), np.repeat(etot, trials), m)
    bound = 2.0 * w0.reshape(n, trials).max(axis=1)
    ok = ok0.reshape(n, trials).all(axis=1) & (bound > 0)
    q3, q4 = q1.copy(), q2.copy()
    todo = np.nonzero(ok)[0]
    per = 16                                                          # number: numerics, draws a pending pair a round
    while len(todo):
        nt = len(todo)
        d = _unit_vectors(nt * per, rng)
        k, w, okk = _shell_k(np.repeat(h[todo], per, axis=0), d, np.repeat(etot[todo], per), m)
        acc = (okk & (rng.random(nt * per) * np.repeat(bound[todo], per) < w)).reshape(nt, per)
        bound[todo] = np.maximum(bound[todo], w.reshape(nt, per).max(axis=1))
        got = acc.any(axis=1)
        first = np.argmax(acc, axis=1)                                 # the first accepted draw, in draw order
        sel = np.arange(nt) * per + first
        idx = todo[got]
        q3[idx] = h[idx] + k[sel[got], None] * d[sel[got]]
        q4[idx] = h[idx] - k[sel[got], None] * d[sel[got]]
        todo = todo[~got]
    return q3, q4, ok


@lru_cache(maxsize=1)
def _symmetric_directions(n_mu: int = 24, n_phi: int = 48) -> tuple[Arr, Arr]:  # number: quadrature nodes
    """Gauss-Legendre in cos(theta) times an even number of equal steps in the azimuth: a set of unit vectors with
    weights (summing to 4 pi), closed under d -> -d with equal weights."""
    turn = alphabet.turn()
    mu, wmu = np.polynomial.legendre.leggauss(n_mu)
    az = (np.arange(n_phi) + 0.5) * turn / n_phi
    st = np.sqrt(1 - mu ** 2)
    d = np.stack([np.outer(st, np.cos(az)), np.outer(st, np.sin(az)), np.outer(mu, np.ones(n_phi))], axis=-1).reshape(-1, 3)
    return freeze((d, np.outer(wmu, np.full(n_phi, turn / n_phi)).ravel()))


def shell_weight(P: Any, E: Any, m: float) -> Arr:
    """Z(P, E) = integral dOmega k^2/|g'(k)| over the shell (a quadrature closed under d -> -d): the kernel's
    normalisation, the same for the pair and its time-reversed (-P, E)."""
    P, E = np.atleast_2d(np.asarray(P, dtype=float)), np.atleast_1d(np.asarray(E, dtype=float))
    dirs, wd = _symmetric_directions()
    nd = len(dirs)
    h = np.repeat(P / 2, nd, axis=0)
    d = np.tile(dirs, (len(P), 1))
    _, w, _ = _shell_k(h, d, np.repeat(E, nd), m)
    out: Arr = w.reshape(len(P), nd) @ wd
    return out


# --------------------------------------------------------------------------------------------- Juttner on the net
@lru_cache(maxsize=1)
def _quadrature(n_r: int = 160, n_mu: int = 48, n_phi: int = 96) -> tuple[Arr, Arr]:  # number: quadrature nodes
    """Points q of the zone and weights w with sum w f(q) = the mean of f over the zone (one mode a place): spherical
    coordinates, r mapped by r = R (e^(a s) - 1)/(e^a - 1), R the zone's radius along the direction."""
    turn = alphabet.turn()
    mu, wmu = np.polynomial.legendre.leggauss(n_mu)
    phi = (np.arange(n_phi) + 0.5) * turn / n_phi
    st = np.sqrt(1 - mu ** 2)
    dirs = np.stack([np.outer(st, np.cos(phi)), np.outer(st, np.sin(phi)), np.outer(mu, np.ones(n_phi))], axis=-1).reshape(-1, 3)
    wdir = np.outer(wmu, np.full(n_phi, turn / n_phi)).ravel()
    s, ws = np.polynomial.legendre.leggauss(n_r)
    s, ws = (s + 1) / 2, ws / 2
    a = 6.0                                                            # numerics: the map's crowding near r = 0
    R = zone_radius(dirs)
    r = R[:, None] * (np.exp(a * s) - 1)[None, :] / (math.exp(a) - 1)
    dr = R[:, None] * (a * np.exp(a * s))[None, :] / (math.exp(a) - 1)
    q = (dirs[:, None, :] * r[..., None]).reshape(-1, 3)
    w = (wdir[:, None] * r * r * dr * ws[None, :]).ravel()
    zone_volume = turn ** 3 / 4                                        # (2 pi)^3 / 4: the cell of a place has volume 4
    return freeze((q, w / zone_volume))


@dataclass(frozen=True)
class Sums:
    """Sums over the zone of f = exp(-beta E + b.q), a place and an internal state: Z, <E>, <E^2>, <q>, <v_i q_j>, <E v>."""
    Z: float
    E1: float
    E2: float
    q: Arr
    vq: Arr
    Ev: Arr


@lru_cache(maxsize=64)
def _sums(beta: float, b: tuple[float, float, float], m: float) -> Sums:
    q, w = _quadrature()
    E = energy(q, m)
    v = velocity(q, m)
    f = w * np.exp(-beta * E + q @ np.asarray(b))
    return freeze(Sums(float(f.sum()), float(f @ E), float(f @ (E * E)), f @ q, np.einsum("n,ni,nj->ij", f, v, q), (f * E) @ v))


def thermo(T: float, m: float = 0.0) -> dict[str, float]:
    """The Juttner gas on the net at rest: Z1 (a place, an internal state), e = <E> and c_v = de/dT a walker, p/n = T."""
    s = _sums(1 / T, (0.0, 0.0, 0.0), m)
    e = s.E1 / s.Z
    cv = (s.E2 / s.Z - e * e) / (T * T)
    return {"Z1": s.Z, "e": e, "cv": cv, "p_over_n": T}


def stress_at_rest(T: float, m: float = 0.0) -> Arr:
    """Pi_ij / n = <v_i q_j> at rest, a walker (the momentum flux: a walker carries q at v)."""
    s = _sums(1 / T, (0.0, 0.0, 0.0), m)
    out: Arr = s.vq / s.Z
    return out


def sound_speed(T: float, m: float = 0.0) -> float:
    """c_s^2 = (dp/d eps) at fixed s/n = T (c_v + 1) / (c_v (e + T)) a walker (p = n T for any dispersion; the first law
    at fixed s/n: d eps = (eps + p) dn/n)."""
    th = thermo(T, m)
    return math.sqrt(T * (th["cv"] + 1) / (th["cv"] * (th["e"] + T)))


def perfect_fluid_defect(T0: float, u: Any, m: float = 0.0) -> float:
    """The boosted Juttner gas exp(-gamma (E - u.q)/T0) on the net against the perfect fluid of its rest frame,
    T^00 = w g^2 - p, T^0i = T^i0 = w g^2 u_i, T^ij = w g^2 u_i u_j + p delta_ij (g = gamma), where on the net
    T^00 = <E>, T^0i = <q_i>, T^i0 = <E v_i>, T^ij = <v_i q_j>: max |difference| / (w g^2)."""
    u = np.asarray(u, dtype=float)
    g = 1 / math.sqrt(1 - float(u @ u))
    lab = _sums(g / T0, tuple(float(x) for x in g * u / T0), m)        # type: ignore[arg-type]
    rest = _sums(1 / T0, (0.0, 0.0, 0.0), m)
    p0 = rest.Z * T0
    w0 = rest.E1 + p0
    t_lab = np.zeros((4, 4))
    t_lab[0, 0] = lab.E1
    t_lab[0, 1:] = lab.q
    t_lab[1:, 0] = lab.Ev
    t_lab[1:, 1:] = lab.vq
    U = g * np.concatenate([[1.0], u])
    t_pf = w0 * np.outer(U, U) - p0 * np.diag([1.0, -1.0, -1.0, -1.0])
    return float(np.abs(t_lab - t_pf).max() / (w0 * g * g))


def entropy_per_walker(n: float, T: float, m: float = 0.0) -> float:
    """Boltzmann's count, s = sum over modes and the 248 internal states of -f (ln f - 1), a walker:
    s/n = 1 + e/T - mu/T, mu/T = ln(n / (248 Z1)), n walkers a place."""
    th = thermo(T, m)
    mu_t = math.log(n / (B.dimension() * th["Z1"]))
    return 1 + th["e"] / T - mu_t


def occupation(n: float, T: float, m: float = 0.0) -> float:
    """f at q = 0: n / (248 Z1) e^(m/T)... read as the fugacity e^(mu/T) (Boltzmann's count asks it well below one)."""
    return n / (B.dimension() * thermo(T, m)["Z1"])


def eta_over_s(nu: float, n: float, T: float, m: float = 0.0) -> float:
    """eta/s = nu (eps + p) / s = nu (e + T) / (s a walker), hbar = k_B = 1."""
    return nu * (thermo(T, m)["e"] + T) / entropy_per_walker(n, T, m)


def temperature_of(e_mean: float, m: float = 0.0) -> float:
    """T with <E> = e_mean on the net."""
    return float(optimize.brentq(lambda t: thermo(t, m)["e"] - e_mean, 0.02, 1.0, xtol=1e-12))  # number: the search bracket


@lru_cache(maxsize=16)
def _log_bound(T: float, m: float, tp: float, bmax: float) -> float:
    """The largest log of exp(-(E - m)/T + b.q) / exp(-r/T') over the zone (|b| <= bmax), with a margin."""
    qz, _ = _quadrature()
    r = np.linalg.norm(qz, axis=1)
    return freeze(float((-(energy(qz, m) - m) / T + r / tp + bmax * r).max()) + 0.01)


def juttner_sample(N: int, T: float, m: float, rng: np.random.Generator, b: Any = None) -> Arr:
    """N momenta from f ~ exp(-E/T + b.q) on the zone (b a vector or one a walker): rejection from an isotropic
    proposal r^2 e^(-r/T') (T' = 2 T), against a bound computed over the zone (checked on every draw)."""
    bb = np.zeros((N, 3)) if b is None else np.broadcast_to(np.asarray(b, dtype=float), (N, 3)).copy()
    bmax = float(np.linalg.norm(bb, axis=1).max())
    tp = 2 * T
    log_bound = _log_bound(T, m, tp, round(bmax, 6) + 1e-6)
    out = np.empty((N, 3))
    todo = np.arange(N)
    while len(todo):
        k = len(todo)
        rr = rng.gamma(3.0, tp, size=k)
        q = _unit_vectors(k, rng) * rr[:, None]
        logr = -(energy(q, m) - m) / T + rr / tp + np.einsum("ij,ij->i", bb[todo], q)
        inz = in_zone(q)
        assert (logr[inz] <= log_bound + 1e-9).all(), "the rejection bound is too low"
        acc = inz & (np.log(rng.random(k)) < logr - log_bound)
        out[todo[acc]] = q[acc]
        todo = todo[~acc]
    return out


# --------------------------------------------------------------------------------------------- the gas of walkers
class Gas:
    """Walkers on E12's net in a periodic box (Lx, Ly, Lz) (even sides): far-view positions x, momenta q; each step every
    walker moves by v(q), then the walkers at one place meet pairwise and scatter with the chance P(theta)."""

    def __init__(self, box: Any, x: Any, q: Any, m: float, rng: np.random.Generator, meet: bool = True,
                 theta: float | None = None) -> None:
        self.box = np.asarray(box, dtype=np.int64)
        assert (self.box % 2 == 0).all() and (self.box >= 4).all()
        self.x = np.asarray(x, dtype=float) % self.box
        self.q = np.asarray(q, dtype=float).copy()
        self.m = float(m)
        self.rng = rng
        self.meet = meet
        self.chance = scatter_chance(alphabet.turn() if theta is None else theta)
        self.E = energy(self.q, self.m)
        self.v = velocity(self.q, self.m)
        self.t = 0
        self.meetings = 0
        self.scatterings = 0
        self.umklapp = 0
        self.unfound = 0

    @classmethod
    def uniform(cls, box: Any, n: float, T: float, m: float, rng: np.random.Generator, meet: bool = True,
                b: Any = None) -> "Gas":
        boxa = np.asarray(box, dtype=float)
        N = int(round(n * float(np.prod(boxa)) / 4))
        x = rng.random((N, 3)) * boxa
        bb = None if b is None else b(x)
        return cls(box, x, juttner_sample(N, T, m, rng, bb), m, rng, meet)

    @property
    def N(self) -> int:
        return len(self.q)

    def places(self) -> NDArray[np.int64]:
        """The code of the place nearest each walker: the nearer of the nearest all-even and the nearest all-odd point."""
        ev = 2 * np.round(self.x / 2)
        od = 2 * np.floor(self.x / 2) + 1
        use_odd = ((self.x - od) ** 2).sum(axis=1) < ((self.x - ev) ** 2).sum(axis=1)
        p = np.where(use_odd[:, None], od, ev).astype(np.int64) % self.box
        return (p[:, 0] * self.box[1] + p[:, 1]) * self.box[2] + p[:, 2]

    def reverse(self) -> None:
        """T: every momentum reversed (v(-q) = -v(q))."""
        self.q = -self.q
        self.v = velocity(self.q, self.m)

    def step(self) -> None:
        self.x = (self.x + self.v) % self.box
        self.t += 1
        if self.meet:
            self._meet()

    def _pairs(self) -> NDArray[np.int64]:
        """Every pair at one place, in a random order within each place."""
        codes = self.places()
        order = np.argsort(codes + self.rng.random(self.N) * 0.5, kind="stable")
        c = codes[order]
        starts = np.concatenate([[0], np.nonzero(np.diff(c))[0] + 1])
        sizes = np.diff(np.concatenate([starts, [self.N]]))
        two = starts[sizes == 2]
        pairs = [np.stack([order[two], order[two + 1]], axis=1)]
        for s, k in zip(starts[sizes > 2], sizes[sizes > 2]):
            members = order[s:s + k]
            pp = np.array([(members[i], members[j]) for i in range(k) for j in range(i + 1, k)], dtype=np.int64)
            pairs.append(pp[self.rng.permutation(len(pp))])
        return np.concatenate(pairs) if pairs else np.zeros((0, 2), dtype=np.int64)

    def _scatter(self, pr: NDArray[np.int64]) -> None:
        i, j = pr[:, 0], pr[:, 1]
        q3, q4, ok = shell_sample(self.q[i], self.q[j], self.m, self.rng)
        self.unfound += int((~ok).sum())
        self.umklapp += int((~in_zone(q3[ok])).sum() + (~in_zone(q4[ok])).sum())
        self.q[i], self.q[j] = q3, q4
        for idx in (i, j):
            self.E[idx] = energy(self.q[idx], self.m)
            self.v[idx] = velocity(self.q[idx], self.m)
        self.scatterings += int(ok.sum())

    def _meet(self) -> None:
        pairs = self._pairs()
        self.meetings += len(pairs)
        if not len(pairs):
            return
        hit = pairs[self.rng.random(len(pairs)) < self.chance]
        if not len(hit):
            return
        walkers, counts = np.unique(hit.ravel(), return_counts=True)
        shared = set(walkers[counts > 1].tolist())
        lone = np.array([not (a in shared or b in shared) for a, b in hit], dtype=bool)
        if lone.any():
            self._scatter(hit[lone])                                  # disjoint pairs commute
        for pr in hit[~lone]:                                          # pairs sharing a walker, in their order
            self._scatter(pr[None, :])

    def total_momentum(self) -> Arr:
        out: Arr = self.q.sum(axis=0)
        return out

    def total_energy(self) -> float:
        return float(self.E.sum())

    def stress(self) -> Arr:
        """Pi_ij / n = <v_i q_j> over the walkers."""
        out: Arr = np.einsum("ni,nj->ij", self.v, self.q) / self.N
        return out


# --------------------------------------------------------------------------------------------- relaxation from beams
@dataclass
class Relaxation:
    t: list[int] = field(default_factory=list)
    H: Arr = field(default_factory=lambda: np.zeros(0))
    stress: list[Arr] = field(default_factory=list)
    stress_error: float = 0.0
    H_juttner: float = 0.0
    H_noise: float = 0.0
    T: float = 0.0
    final_energies: Arr = field(default_factory=lambda: np.zeros(0))
    juttner_energies: Arr = field(default_factory=lambda: np.zeros(0))
    scatterings: int = 0
    umklapp: int = 0


@lru_cache(maxsize=8)
def _bins(T: float, m: float) -> tuple[Arr, Arr]:
    """The coarse grid of H: 12 energy bins (0 to 12 T above the rest, the last open) times 4 bins of |cos| to the x
    axis; G_b the share of the zone's modes in each bin (from the quadrature)."""
    e_edges = m + T * np.arange(13, dtype=float)                       # number: twelve energy bins of width T
    e_edges[-1] = np.inf
    a_edges = np.linspace(0.0, 1.0, 5)
    q, w = _quadrature()
    G = _histogram(q, m, e_edges, a_edges, w)
    return freeze((np.asarray([e_edges, a_edges], dtype=object), G))


def _histogram(q: Arr, m: float, e_edges: Arr, a_edges: Arr, w: Arr | None = None) -> Arr:
    E = energy(q, m)
    r = np.maximum(np.linalg.norm(q, axis=1), 1e-300)
    a = np.abs(q[:, 0]) / r
    h, _, _ = np.histogram2d(E, a, bins=[e_edges, a_edges], weights=w)
    out: Arr = h.ravel() / h.sum()
    return out


def coarse_h(q: Arr, m: float, T: float) -> float:
    """H a walker on the coarse grid: sum_b p_b ln(p_b / G_b)."""
    (e_edges, a_edges), G = _bins(T, m)
    p = _histogram(q, m, e_edges, a_edges)
    nz = p > 0
    return float((p[nz] * np.log(p[nz] / G[nz])).sum())


def relax_from_beams(box: Any, n: float, q0: float, m: float, steps: int, every: int, seed: int) -> Relaxation:
    """A homogeneous gas, half the walkers at +q0 x and half at -q0 x (total momentum nought), left to meet."""
    rng = np.random.default_rng(seed)
    boxa = np.asarray(box, dtype=float)
    N = int(round(n * float(np.prod(boxa)) / 4))
    x = rng.random((N, 3)) * boxa
    q = np.zeros((N, 3))
    q[: N // 2, 0] = q0
    q[N // 2:, 0] = -q0
    gas = Gas(box, x, q, m, rng)
    T = temperature_of(gas.total_energy() / N, m)
    out = Relaxation(T=T)
    hs = []
    for t in range(steps + 1):
        if t % every == 0:
            out.t.append(t)
            hs.append(coarse_h(gas.q, m, T))
            out.stress.append(gas.stress())
        if t < steps:
            gas.step()
    out.H = np.asarray(hs)
    vq = gas.v[:, 0] * gas.q[:, 0]
    out.stress_error = float(vq.std() / math.sqrt(N))
    ref = [coarse_h(juttner_sample(N, T, m, rng), m, T) for _ in range(8)]
    out.H_juttner, out.H_noise = float(np.mean(ref)), float(np.std(ref, ddof=1))
    out.final_energies = gas.E.copy()
    out.juttner_energies = energy(juttner_sample(4 * N, T, m, rng), m)
    out.scatterings, out.umklapp = gas.scatterings, gas.umklapp
    return out


# --------------------------------------------------------------------------------------------- velocity waves
@dataclass
class Waves:
    T: float = 0.0
    n: float = 0.0
    k: tuple[float, float] = (0.0, 0.0)
    nu: tuple[float, float] = (0.0, 0.0)
    sound_speed: float = 0.0
    sound_damping: float = 0.0
    meetings: int = 0
    scatterings: int = 0
    umklapp: int = 0
    total_momentum: Arr = field(default_factory=lambda: np.zeros((0, 3)))
    total_energy: Arr = field(default_factory=lambda: np.zeros(0))
    count_kept: bool = False
    continuity_defect: float = 0.0
    series: dict[str, Arr] = field(default_factory=dict)


def velocity_waves(box: Any, n: float, T: float, m: float, U: float, steps: int, seed: int) -> Waves:
    """A gas at T with u_y = U (sin k1 x + sin k2 x), u_x = U sin k1 x (k1 = 2 pi / L_x, k2 = 2 k1), f ~ exp(-(E - u.q)/T):
    the transverse waves' decay gives nu, the longitudinal wave's oscillation c_s."""
    rng = np.random.default_rng(seed)
    turn = alphabet.turn()
    k1 = turn / float(box[0])
    k2 = 2 * k1

    def boost(x: Arr) -> Arr:
        b = np.zeros_like(x)
        b[:, 1] = U * (np.sin(k1 * x[:, 0]) + np.sin(k2 * x[:, 0])) / T
        b[:, 0] = U * np.sin(k1 * x[:, 0]) / T
        return b

    gas = Gas.uniform(box, n, T, m, rng, b=boost)
    N0 = gas.N
    i_ = alphabet.i()
    gy1, gy2, gx1, P, En = [], [], [], [], []
    cont = []
    nk_prev = None
    for t in range(steps + 1):
        s1, s2 = np.sin(k1 * gas.x[:, 0]), np.sin(k2 * gas.x[:, 0])
        gy1.append(2 * float(gas.q[:, 1] @ s1) / N0)
        gy2.append(2 * float(gas.q[:, 1] @ s2) / N0)
        gx1.append(2 * float(gas.q[:, 0] @ s1) / N0)
        if t % 100 == 0:
            P.append(gas.total_momentum())
            En.append(gas.total_energy())
        if t < 200:                                                  # number: steps checked for continuity
            ph = np.exp(i_ * k1 * gas.x[:, 0])
            nk, jk = complex(ph.sum()), complex(ph @ gas.v[:, 0])
            if nk_prev is not None:
                cont.append((nk - nk_prev[0], i_ * k1 * nk_prev[1]))
            nk_prev = (nk, jk)
        if t < steps:
            gas.step()
    dn = np.array([a for a, _ in cont])
    pred = np.array([b for _, b in cont])
    out = Waves(T=T, n=n, k=(k1, k2), meetings=gas.meetings, scatterings=gas.scatterings, umklapp=gas.umklapp)
    out.total_momentum, out.total_energy = np.asarray(P), np.asarray(En)
    out.count_kept = gas.N == N0
    out.continuity_defect = float(np.abs(dn - pred).max() / np.abs(pred).max())
    ts = np.arange(steps + 1, dtype=float)
    out.series = {"t": ts, "gy1": np.asarray(gy1), "gy2": np.asarray(gy2), "gx1": np.asarray(gx1)}
    tau = 1 / (n * gas.chance)                                         # the mean free time, steps
    t0 = int(3 * tau)
    nus = []
    for g, k in ((out.series["gy1"], k1), (out.series["gy2"], k2)):
        sel = ts >= t0
        popt, _ = optimize.curve_fit(lambda t, a, r: a * np.exp(-r * (t - t0)), ts[sel], g[sel], p0=(g[t0], 1e-4))
        nus.append(float(popt[1] / (k * k)))
    out.nu = (nus[0], nus[1])
    g = out.series["gx1"]
    cs0 = sound_speed(T, m)
    popt, _ = optimize.curve_fit(lambda t, a, r, w, ph: a * np.exp(-r * t) * np.cos(w * t + ph), ts, g,
                                 p0=(g[0], 1e-5, cs0 * k1, 0.0))
    out.sound_speed = float(abs(popt[2]) / k1)
    out.sound_damping = float(popt[1])
    return out
