"""The fluid where the observer is: walkers meeting on E12's net (run 2739).

Runs 2732 and 2733 (modem.screen.fluid, modem.screen.meeting_fluid) put the chronon gas on the screen, E9's screen: the tick turns
the screen's momentum by a fifth of a turn a tick, so the screen keeps no momentum and no fluid forms. Here the gas lives
where the observer is: on E12's net (observer.spacetime.net: the places of a body-centred cubic net, all coordinates even or all
odd, eight links (+-1, +-1, +-1)), whose translations keep momentum (Noether).

A walker:
    q          its quasi-momentum, in the net's Brillouin zone |q_i| + |q_j| <= pi (the places are body-centred cubic,
               their reciprocal face-centred: the zone is the rhombic dodecahedron, one mode a place);
    E(q)       the walk's own quasi-energy, cos E = cos m cos qx cos qy cos qz (observer.spacetime.net's dispersion plus m);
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

from physics.math import alphabet, e8
from physics.math.counts import RANK, ROOT_COUNT
from physics.math.e8 import bracket as B
from physics.modem.screen import meeting_fluid as MF
from physics.cache import freeze

Arr = NDArray[np.float64]
_HALF_TURN: float = alphabet.half_turn()


# --------------------------------------------------------------------------------------------- the walk's dispersion
def energy(q: Any, m: float = 0.0) -> Arr:
    """E(q), cos E = cos m cos qx cos qy cos qz: the walk's quasi-energy, rest included."""
    q = np.asarray(q, dtype=float)
    cq = np.cos(q)
    c = math.cos(m) * (cq[..., 0] * cq[..., 1] * cq[..., 2])
    return np.arccos(np.minimum(np.maximum(c, -1.0), 1.0))


def velocity(q: Any, m: float = 0.0) -> Arr:
    """v = grad E: cos m (sin qx cos qy cos qz, ...) / sin E."""
    _, out = _energy_and_velocity(q, m)
    return out


def _energy_and_velocity(q: Any, m: float = 0.0) -> tuple[Arr, Arr]:
    """Joint (E, grad E) from one cos(q), sin(q), cos(E) pass."""
    q = np.asarray(q, dtype=float)
    c, s = np.cos(q), np.sin(q)
    c0, c1, c2 = c[..., 0], c[..., 1], c[..., 2]
    s0, s1, s2 = s[..., 0], s[..., 1], s[..., 2]
    cm = math.cos(m)
    c12 = c1 * c2
    prod = cm * c0 * c12
    E = np.arccos(np.minimum(np.maximum(prod, -1.0), 1.0))
    inv_sin = cm / np.sqrt(np.maximum((1.0 - prod) * (1.0 + prod), 1e-300))
    v = np.empty_like(c)
    v[..., 0] = s0 * c12 * inv_sin
    v[..., 1] = c0 * s1 * c2 * inv_sin
    v[..., 2] = c0 * c1 * s2 * inv_sin
    return E, v


def in_zone(q: Any) -> NDArray[np.bool_]:
    """Whether q lies in the net's Brillouin zone, |q_i| + |q_j| <= pi for every pair of axes."""
    a = np.abs(np.asarray(q, dtype=float))
    worst = np.maximum(np.maximum(a[..., 0] + a[..., 1], a[..., 1] + a[..., 2]), a[..., 0] + a[..., 2])
    return worst <= _HALF_TURN + 1e-12


def zone_radius(n: Any) -> Arr:
    """The distance from 0 to the zone's boundary along the unit vectors n."""
    a = np.abs(np.asarray(n, dtype=float))
    worst = np.maximum(np.maximum(a[..., 0] + a[..., 1], a[..., 1] + a[..., 2]), a[..., 0] + a[..., 2])
    out: Arr = _HALF_TURN / worst
    return out


# --------------------------------------------------------------------------------------------- the meeting's chance
@lru_cache(maxsize=1)
def pair_spectrum() -> Mapping[Fraction, int]:
    """Omega's eigenvalues on all of g (x) g with their multiplicities (one representative block per Weyl orbit)."""
    dim = B.dimension()
    two_hv = 2 * B.dual_coxeter_number()
    wt = np.zeros((dim, RANK), dtype=np.int64)
    wt[:ROOT_COUNT] = e8.ROOT_ARRAY
    tot = (wt[:, None, :] + wt[None, :, :]).reshape(-1, RANK)
    keys = tot @ (9 ** np.arange(RANK, dtype=np.int64))
    _, first_idx, inv, counts = np.unique(keys, return_index=True, return_inverse=True, return_counts=True)
    uniq_w = tot[first_idx]
    uniq_n = np.einsum("ni,ij,nj->n", uniq_w, e8.CARTAN, uniq_w)
    ad = B.ad_matrices().astype(float)
    pinv = np.linalg.inv(B.invariant_form().astype(float))
    nz_mu, nz_nu = np.nonzero(np.abs(pinv) > 1e-12)
    g1 = np.eye(dim)
    g1[ROOT_COUNT:, ROOT_COUNT:] = e8.CARTAN.astype(float)
    out: Counter[Fraction] = Counter()
    seen: set[int] = set()
    for uid, (n2, cnt) in enumerate(zip(uniq_n.tolist(), counts.tolist())):
        if n2 in seen:
            continue
        seen.add(n2)
        orbit_mult = int((uniq_n == n2).sum())
        pairs = np.nonzero(inv == uid)[0]
        p, q = pairs // dim, pairs % dim
        om = np.zeros((cnt, cnt))
        for mu, nu in zip(nz_mu, nz_nu):
            om += pinv[mu, nu] * ad[mu][np.ix_(p, p)] * ad[nu][np.ix_(q, q)]
        om /= two_hv
        l_blk = np.linalg.cholesky(g1[np.ix_(p, p)] * g1[np.ix_(q, q)])
        s = l_blk.T @ om @ np.linalg.inv(l_blk.T)
        ev = np.linalg.eigvalsh((s + s.T) / 2)
        k = np.rint(ev * two_hv)
        assert np.abs(ev * two_hv - k).max() < 1e-9
        for v, c in zip(*np.unique(k.astype(np.int64), return_counts=True)):
            out[Fraction(int(v), two_hv)] += int(c) * orbit_mult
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
    from physics.math import e8
    from physics.math.counts import ROOT_COUNT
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


def _shell_k(h: Arr, d: Arr, etot: Arr, m: float, *,
             ch: Arr | None = None, sh: Arr | None = None, g0: Arr | None = None) -> tuple[Arr, Arr, NDArray[np.bool_]]:
    """Along q3 = h + k d, q4 = h - k d: the first bracketed k > 0 with E(q3) + E(q4) = etot (doubling, then Newton
    kept inside the bracket); the weight k^2/|g'(k)|; whether found."""
    n = len(h)
    if n == 0:
        return np.zeros(0), np.zeros(0), np.zeros(0, dtype=bool)
    cm = math.cos(m)
    if ch is None or sh is None:
        ch, sh = np.cos(h), np.sin(h)
    if g0 is None:
        p0 = cm * (ch[:, 0] * ch[:, 1] * ch[:, 2])
        p0.clip(-1.0, 1.0, out=p0)
        g0 = 2.0 * np.arccos(p0) - etot

    lo = np.zeros(n)
    hi = np.full(n, _K_START)
    found = np.zeros(n, dtype=bool)
    act = np.nonzero(g0 <= 0)[0]
    if len(act):
        da_b, ch_b, sh_b, et_b = d[act], ch[act], sh[act], etot[act]
        act_b = act
        hi_step = _K_START
        while len(act_b) and hi_step <= _K_LIMIT:
            kd = hi_step * da_b
            ckd, skd = np.cos(kd), np.sin(kd)
            ca = ch_b * ckd - sh_b * skd
            cb = ch_b * ckd + sh_b * skd
            pa = cm * (ca[:, 0] * ca[:, 1] * ca[:, 2])
            pb = cm * (cb[:, 0] * cb[:, 1] * cb[:, 2])
            pa.clip(-1.0, 1.0, out=pa)
            pb.clip(-1.0, 1.0, out=pb)
            g = np.arccos(pa) + np.arccos(pb) - et_b
            hit = g > 0
            if hit.any():
                found[act_b[hit]] = True
            keep = ~hit
            if not keep.any():
                break
            act_b = act_b[keep]
            da_b, ch_b, sh_b, et_b = da_b[keep], ch_b[keep], sh_b[keep], et_b[keep]
            lo[act_b] = hi_step
            hi_step *= 2.0
            hi[act_b] = hi_step

    def eval_g_gp(ka: Arr, da: Arr, ch_a: Arr, sh_a: Arr, et_a: Arr) -> tuple[Arr, Arr]:
        kd = ka[:, None] * da
        ckd, skd = np.cos(kd), np.sin(kd)
        ca = ch_a * ckd - sh_a * skd
        cb = ch_a * ckd + sh_a * skd
        sa = sh_a * ckd + ch_a * skd
        sb = sh_a * ckd - ch_a * skd
        ca0, ca1, ca2 = ca[:, 0], ca[:, 1], ca[:, 2]
        cb0, cb1, cb2 = cb[:, 0], cb[:, 1], cb[:, 2]
        pa = cm * (ca0 * ca1 * ca2)
        pb = cm * (cb0 * cb1 * cb2)
        pa.clip(-1.0, 1.0, out=pa)
        pb.clip(-1.0, 1.0, out=pb)
        g = np.arccos(pa) + np.arccos(pb) - et_a
        inva = cm / np.sqrt(np.maximum((1.0 - pa) * (1.0 + pa), 1e-300))
        invb = cm / np.sqrt(np.maximum((1.0 - pb) * (1.0 + pb), 1e-300))
        gp = (
            (da[:, 0] * sa[:, 0] * ca1 * ca2 + da[:, 1] * ca0 * sa[:, 1] * ca2 + da[:, 2] * ca0 * ca1 * sa[:, 2]) * inva
            - (da[:, 0] * sb[:, 0] * cb1 * cb2 + da[:, 1] * cb0 * sb[:, 1] * cb2 + da[:, 2] * cb0 * cb1 * sb[:, 2]) * invb
        )
        return g, gp

    ok = found & (g0 <= 0)
    hi = np.where(ok, hi, 1.0)
    lo = np.where(ok, lo, 0.0)
    k = 0.5 * (lo + hi)
    g_final = np.zeros(n)
    gp_final = np.zeros(n)
    act = np.nonzero(ok)[0]
    if len(act):
        da, ch_a, sh_a, et_a = d[act], ch[act], sh[act], etot[act]
        lo_a, hi_a, ka = lo[act], hi[act], k[act]
        for _ in range(_NEWTON_STEPS):
            g, gp = eval_g_gp(ka, da, ch_a, sh_a, et_a)
            pos = g > 0
            hi_a = np.where(pos, ka, hi_a)
            lo_a = np.where(pos, lo_a, ka)
            done = (np.abs(g) < 1e-14) | ((hi_a - lo_a < 1e-13) & (np.abs(g) < 1e-13))
            if done.any():
                d_act = act[done]
                k[d_act] = ka[done]
                g_final[d_act] = g[done]
                gp_final[d_act] = gp[done]
                keep = ~done
                if not keep.any():
                    act = act[:0]
                    break
                act = act[keep]
                da, ch_a, sh_a, et_a = da[keep], ch_a[keep], sh_a[keep], et_a[keep]
                lo_a, hi_a, ka, g, gp = lo_a[keep], hi_a[keep], ka[keep], g[keep], gp[keep]
            newton = ka - g / np.where(np.abs(gp) > 1e-300, gp, 1e-300)
            ka = np.where((newton >= lo_a) & (newton <= hi_a), newton, 0.5 * (lo_a + hi_a))
        if len(act):
            g_final[act], gp_final[act] = eval_g_gp(ka, da, ch_a, sh_a, et_a)
            k[act] = ka
    ok &= np.abs(g_final) < 1e-13
    w = np.where(ok, k * k / np.maximum(np.abs(gp_final), 1e-300), 0.0)
    return k, w, ok


def shell_sample(q1: Any, q2: Any, m: float, rng: np.random.Generator) -> tuple[Arr, Arr, NDArray[np.bool_]]:
    """New momenta (q3, q4) for scattering pairs: uniform in d^3q3 delta(E1 + E2 - E3 - E4), q3 + q4 = q1 + q2.
    The ray q3 = h + k d from the half-sum h, d uniform on the sphere, weighted by the Jacobian k^2/|d.(v3 - v4)| by
    rejection (bound: twice the largest of 8 trial rays, raised when a draw exceeds it). Returns (q3, q4, ok)."""
    q1, q2 = np.atleast_2d(np.asarray(q1, dtype=float)), np.atleast_2d(np.asarray(q2, dtype=float))
    n = len(q1)
    h = 0.5 * (q1 + q2)
    etot = energy(q1, m) + energy(q2, m)
    ch_p, sh_p = np.cos(h), np.sin(h)
    p0 = math.cos(m) * (ch_p[:, 0] * ch_p[:, 1] * ch_p[:, 2])
    g0_p = 2.0 * np.arccos(np.minimum(np.maximum(p0, -1.0), 1.0)) - etot
    trials = 8
    d0 = _unit_vectors(n * trials, rng).reshape(n, trials, 3)
    _, w0, ok0 = _shell_k(np.repeat(h, trials, axis=0), d0.reshape(-1, 3), np.repeat(etot, trials), m,
                          ch=np.repeat(ch_p, trials, axis=0), sh=np.repeat(sh_p, trials, axis=0),
                          g0=np.repeat(g0_p, trials))
    bound = 2.0 * w0.reshape(n, trials).max(axis=1)
    ok = ok0.reshape(n, trials).all(axis=1) & (bound > 0)
    q3, q4 = q1.copy(), q2.copy()
    todo = np.nonzero(ok)[0]
    per = 16                                                          # number: numerics, draws a pending pair a round
    while len(todo):
        nt = len(todo)
        d = _unit_vectors(nt * per, rng)
        k, w, okk = _shell_k(np.repeat(h[todo], per, axis=0), d, np.repeat(etot[todo], per), m,
                             ch=np.repeat(ch_p[todo], per, axis=0), sh=np.repeat(sh_p[todo], per, axis=0),
                             g0=np.repeat(g0_p[todo], per))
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
def _build_spherical_quadrature(n_r: int, mu: Arr, wmu: Arr, phi: Arr, dphi: float) -> tuple[Arr, Arr]:
    """Spherical quadrature on the given (mu, phi) slice with r mapped by r = R (e^(a s) - 1)/(e^a - 1)."""
    turn = alphabet.turn()
    n_phi = len(phi)
    st = np.sqrt(1 - mu ** 2)
    dirs = np.stack([np.outer(st, np.cos(phi)), np.outer(st, np.sin(phi)), np.outer(mu, np.ones(n_phi))], axis=-1).reshape(-1, 3)
    wdir = np.outer(wmu, np.full(n_phi, dphi)).ravel()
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


@lru_cache(maxsize=1)
def _quadrature(n_r: int = 160, n_mu: int = 48, n_phi: int = 96) -> tuple[Arr, Arr]:  # number: quadrature nodes
    """Points q of the zone and weights w with sum w f(q) = the mean of f over the zone (one mode a place): spherical
    coordinates, r mapped by r = R (e^(a s) - 1)/(e^a - 1), R the zone's radius along the direction."""
    turn = alphabet.turn()
    mu, wmu = np.polynomial.legendre.leggauss(n_mu)
    phi = (np.arange(n_phi) + 0.5) * turn / n_phi
    return _build_spherical_quadrature(n_r, mu, wmu, phi, turn / n_phi)


@lru_cache(maxsize=1)
def _quadrature_octant(n_r: int = 160, n_mu: int = 48, n_phi: int = 96) -> tuple[Arr, Arr]:  # number: quadrature nodes
    """Positive octant (qx, qy, qz > 0) of _quadrature (exact 1/8 slice by mu -> -mu and phi -> +-phi, pi - phi)."""
    turn = alphabet.turn()
    mu, wmu = np.polynomial.legendre.leggauss(n_mu)
    phi = (np.arange(n_phi // 4) + 0.5) * turn / n_phi
    return _build_spherical_quadrature(n_r, mu[n_mu // 2:], wmu[n_mu // 2:], phi, turn / n_phi)


@lru_cache(maxsize=1)
def _quadrature_half_octant(n_r: int = 160, n_mu: int = 48, n_phi: int = 96) -> tuple[Arr, Arr]:  # number: quadrature nodes
    """D_4h fundamental domain (qx > qy > 0, qz > 0) of _quadrature (exact 1/16 slice including qx <-> qy)."""
    turn = alphabet.turn()
    mu, wmu = np.polynomial.legendre.leggauss(n_mu)
    phi = (np.arange(n_phi // 8) + 0.5) * turn / n_phi
    return _build_spherical_quadrature(n_r, mu[n_mu // 2:], wmu[n_mu // 2:], phi, turn / n_phi)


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
    if b == (0.0, 0.0, 0.0):
        q, w = _quadrature_half_octant()
        E, v = _energy_and_velocity(q, m)
        f = 16.0 * w * np.exp(-beta * E)  # number: 16-fold D4h half-octant multiplicity
        vq_xy = 0.5 * float((f * (v[:, 0] * q[:, 0] + v[:, 1] * q[:, 1])).sum())
        vq_zz = float((f * (v[:, 2] * q[:, 2])).sum())
        vq = np.diag([vq_xy, vq_xy, vq_zz])
        return freeze(Sums(float(f.sum()), float(f @ E), float(f @ (E * E)), np.zeros(3), vq, np.zeros(3)))
    q, w = _quadrature_octant()
    E, v = _energy_and_velocity(q, m)
    u = q * np.asarray(b, dtype=float)[None, :]
    au = np.abs(u)
    base = w * np.exp(-beta * E + au.sum(axis=1))
    ex = np.exp(-2.0 * au)
    cp = 1.0 + ex
    sp = np.where(u >= 0.0, 1.0 - ex, ex - 1.0)
    f_even = base * cp[:, 0] * cp[:, 1] * cp[:, 2]
    f_odd = np.empty_like(q)
    f_odd[:, 0] = base * sp[:, 0] * cp[:, 1] * cp[:, 2]
    f_odd[:, 1] = base * cp[:, 0] * sp[:, 1] * cp[:, 2]
    f_odd[:, 2] = base * cp[:, 0] * cp[:, 1] * sp[:, 2]
    vq = np.zeros((3, 3))
    vq[0, 0] = float((f_even * v[:, 0] * q[:, 0]).sum())
    vq[1, 1] = float((f_even * v[:, 1] * q[:, 1]).sum())
    vq[2, 2] = float((f_even * v[:, 2] * q[:, 2]).sum())
    f01 = base * sp[:, 0] * sp[:, 1] * cp[:, 2]
    f02 = base * sp[:, 0] * cp[:, 1] * sp[:, 2]
    f12 = base * cp[:, 0] * sp[:, 1] * sp[:, 2]
    vq[0, 1] = float((f01 * v[:, 0] * q[:, 1]).sum())
    vq[1, 0] = float((f01 * v[:, 1] * q[:, 0]).sum())
    vq[0, 2] = float((f02 * v[:, 0] * q[:, 2]).sum())
    vq[2, 0] = float((f02 * v[:, 2] * q[:, 0]).sum())
    vq[1, 2] = float((f12 * v[:, 1] * q[:, 2]).sum())
    vq[2, 1] = float((f12 * v[:, 2] * q[:, 1]).sum())
    return freeze(Sums(float(f_even.sum()), float(f_even @ E), float(f_even @ (E * E)),
                       (f_odd * q).sum(axis=0), vq, (f_odd * (E[:, None] * v)).sum(axis=0)))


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
    qz, _ = _quadrature_half_octant()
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


_PERM3: NDArray[np.int64] = np.array([[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]], dtype=np.int64)


@lru_cache(maxsize=32)
def _triu(k: int) -> tuple[NDArray[np.int64], NDArray[np.int64]]:
    return np.triu_indices(k, 1)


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
        self.E, self.v = _energy_and_velocity(self.q, self.m)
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
        bx, by, bz = int(self.box[0]), int(self.box[1]), int(self.box[2])
        x0, x1, x2 = self.x[:, 0], self.x[:, 1], self.x[:, 2]
        k0, k1, k2 = np.rint(0.5 * x0), np.rint(0.5 * x1), np.rint(0.5 * x2)
        d0, d1, d2 = x0 - 2.0 * k0, x1 - 2.0 * k1, x2 - 2.0 * k2
        odd = (np.abs(d0) + np.abs(d1) + np.abs(d2)) > 1.5  # number: L1 Voronoi midpoint between BCC even and odd sublattices
        p0 = (2 * k0.astype(np.int64) + np.where(odd, np.where(d0 >= 0.0, 1, -1), 0)) % bx
        p1 = (2 * k1.astype(np.int64) + np.where(odd, np.where(d1 >= 0.0, 1, -1), 0)) % by
        p2 = (2 * k2.astype(np.int64) + np.where(odd, np.where(d2 >= 0.0, 1, -1), 0)) % bz
        return (p0 * by + p1) * bz + p2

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
        vol = int(self.box[0]) * int(self.box[1]) * int(self.box[2])
        if vol <= 4_000_000:  # number: bincount allocation guard
            counts = np.bincount(codes)
            w_multi = np.nonzero(counts[codes] >= 2)[0]
            if not len(w_multi):
                return np.zeros((0, 2), dtype=np.int64)
            c_multi = codes[w_multi]
            order = np.argsort(c_multi, kind="mergesort")
            w_sorted = w_multi[order]
            c_sorted = c_multi[order]
        else:
            order = np.argsort(codes, kind="mergesort")
            w_sorted = order
            c_sorted = codes[order]
        starts = np.concatenate([[0], np.nonzero(np.diff(c_sorted))[0] + 1])
        sizes = np.diff(np.concatenate([starts, [len(c_sorted)]]))
        pairs: list[NDArray[np.int64]] = []
        two = starts[sizes == 2]
        if len(two):
            a, b = w_sorted[two], w_sorted[two + 1]
            flip = self.rng.random(len(two)) < 0.5
            pairs.append(np.stack([np.where(flip, b, a), np.where(flip, a, b)], axis=1))
        three = starts[sizes == 3]
        if len(three):
            m3 = len(three)
            a, b, c = w_sorted[three], w_sorted[three + 1], w_sorted[three + 2]
            p3 = np.empty((m3, 3, 2), dtype=np.int64)
            p3[:, 0, 0], p3[:, 0, 1] = a, b
            p3[:, 1, 0], p3[:, 1, 1] = a, c
            p3[:, 2, 0], p3[:, 2, 1] = b, c
            perm = _PERM3[self.rng.integers(0, 6, size=m3)]
            p3 = p3[np.arange(m3)[:, None], perm].reshape(-1, 2)
            flip3 = self.rng.random(3 * m3) < 0.5
            pairs.append(np.where(flip3[:, None], p3[:, ::-1], p3))
        for s, k in zip(starts[sizes > 3], sizes[sizes > 3]):
            members = self.rng.permutation(w_sorted[s:s + k])
            ii, jj = _triu(int(k))
            pp = np.stack([members[ii], members[jj]], axis=1)
            pairs.append(pp[self.rng.permutation(len(pp))])
        return np.concatenate(pairs) if pairs else np.zeros((0, 2), dtype=np.int64)

    def _scatter(self, pr: NDArray[np.int64]) -> None:
        i, j = pr[:, 0], pr[:, 1]
        q3, q4, ok = shell_sample(self.q[i], self.q[j], self.m, self.rng)
        self.unfound += int((~ok).sum())
        if ok.any():
            i_ok, j_ok = i[ok], j[ok]
            q3_ok, q4_ok = q3[ok], q4[ok]
            self.umklapp += int((~in_zone(q3_ok)).sum() + (~in_zone(q4_ok)).sum())
            self.q[i_ok], self.q[j_ok] = q3_ok, q4_ok
            ij = np.concatenate([i_ok, j_ok])
            self.E[ij], self.v[ij] = _energy_and_velocity(self.q[ij], self.m)
            self.scatterings += len(i_ok)

    def _meet(self) -> None:
        pairs = self._pairs()
        self.meetings += len(pairs)
        if not len(pairs):
            return
        hit = pairs[self.rng.random(len(pairs)) < self.chance]
        if not len(hit):
            return
        cnt = np.bincount(hit.ravel(), minlength=self.N)
        lone = (cnt[hit[:, 0]] == 1) & (cnt[hit[:, 1]] == 1)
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
    q, w = _quadrature_octant()
    G = _histogram(q, m, e_edges, a_edges, 8.0 * w)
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
