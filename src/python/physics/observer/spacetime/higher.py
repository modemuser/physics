"""Higher storeys above E9 (E10..E16, run 2541): d = n - 9 space directions and k = n - 8 null links.

Generalises the screen's null-link kinematics, d-dimensional sphere area and Green's function fall-off,
Tangherlini black holes from the modem's shares (d >= 3), Coxeter-boost shares, and d = 3 uniqueness.

The other link sets at E16, seen from ours (run 2245, CRY-2095): E16's eight null links with Gram 1 - J, a set of our
kind the span of four of them (ours E12's four), what two sets share, where a link outside ours lands, and the overlap
of whole sets (the product of their principal cosines), exactly.
"""
from __future__ import annotations

import functools
import itertools
import math
from fractions import Fraction
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.observer import spacetime
from physics.math.alphabet import BETH, DALETH
from physics.math.e8 import series as S
from physics.math.counts import LINKS, RANK, REFLECTIONS


def space_dim(n: int) -> int:
    """Number of spatial directions beside E8 in E_n (n >= 10): d = n - 9."""
    if n < 10:
        raise ValueError(f"Expected n >= 10, got {n}")
    return n - REFLECTIONS


def link_count(n: int) -> int:
    """Number of null links spanning the complement of E8 in E_n (n >= 9): k = n - 8."""
    if n < REFLECTIONS:
        raise ValueError(f"Expected n >= 9, got {n}")
    return n - RANK


def link_kinematics(counts: Sequence[int | Fraction], n: int) -> dict[str, Fraction]:
    """Exact Minkowski kinematics on k = n - 8 null links with Gram matrix I_k - J_k.

    With E = (sum c_j)/k, T^2 = ((k - 1)/k)(sum c_j)^2, and |p|^2 = sum (c_j - E)^2,
    the invariant mass squared m^2 = (sum c_j)^2 - sum c_j^2 equals T^2 - |p|^2 identically.
    """
    k = link_count(n)
    cs = [Fraction(x) for x in counts]
    if len(cs) != k:
        raise ValueError(f"Expected {k} link counts for E{n}, got {len(cs)}")
    s = sum(cs, Fraction(0))
    e_avg = s / k
    t_sq = Fraction(k - 1, k) * s * s
    p_sq = sum(((c - e_avg) ** 2 for c in cs), Fraction(0))
    mass_sq = s * s - sum((c * c for c in cs), Fraction(0))
    return {
        "E": e_avg,
        "T_sq": t_sq,
        "p_sq": p_sq,
        "mass_sq": mass_sq,
        "norm_sq": -mass_sq,
    }


def simplex_vectors(d: int) -> NDArray[np.float64]:
    """Tight-frame simplex vectors v_1..v_(d+1) in R^d with sum v_j = 0, <v_i, v_j> = delta_ij - 1/(d+1),
    and sum v_j v_j^T = I_d (projection of the k = d + 1 null links orthogonal to observer time)."""
    if d < 1:
        raise ValueError(f"Expected d >= 1, got {d}")
    k = d + 1
    proj = np.eye(k, dtype=np.float64) - np.ones((k, k), dtype=np.float64) / k
    vals, vecs = np.linalg.eigh(proj)
    keep = vals > 0.5
    return np.asarray(vecs[:, keep], dtype=np.float64)


def walk_symbol(q: Sequence[float] | NDArray[np.float64], d: int) -> float:
    """Scalar hop symbol P_d(q) = (1/k) sum_{j=1}^k cos(q . v_j) on the k-link A_d^* lattice."""
    verts = simplex_vectors(d)
    q_arr = np.asarray(q, dtype=np.float64)
    return float(np.mean(np.cos(verts @ q_arr)))


def walk_light_speed(n: int) -> float:
    """Long-wavelength scalar walk light speed 1/sqrt(k) on k = n - 8 tight-frame simplex links."""
    return 1.0 / math.sqrt(link_count(n))


def walk_scale_unit(n: int) -> float:
    """Walk length unit sqrt(d daleth / 2) in d = n - 9 spatial directions (3 sqrt(5) at E12)."""
    return math.sqrt(space_dim(n) * DALETH / 2.0)


def period_energy_fraction(n: int) -> Fraction:
    """Single-link share of a k-day period on k = n - 8 links: E_{k daleth}/(mc^2) = 1/(n - 8)."""
    return Fraction(1, link_count(n))


def sphere_area_coeff(d: int) -> tuple[Fraction, int]:
    """Exact (rational_coeff, pi_power) such that the (d-1)-sphere area Omega_{d-1} = coeff * pi**pi_power."""
    if d < 1:
        raise ValueError(f"Expected d >= 1, got {d}")
    if d == 1:
        return Fraction(2), 0
    if d == 2:
        return Fraction(2), 1
    prev_c, prev_p = sphere_area_coeff(d - 2)
    return prev_c * Fraction(2, d - 2), prev_p + 1


def green_falloff(d: int) -> dict[str, Any]:
    """Behaviour of the d-dimensional Laplacian Green's function (point source)."""
    if d == 1:
        return {"d": 1, "kind": "linear", "decays": False, "asymptotically_flat_horizon": False}
    if d == 2:
        return {"d": 2, "kind": "logarithmic", "decays": False, "asymptotically_flat_horizon": False}
    if d >= 3:
        c, p = sphere_area_coeff(d)
        return {
            "d": d,
            "kind": "power",
            "exponent": d - 2,
            "force_exponent": d - 1,
            "omega_coeff": c,
            "omega_pi_power": p,
            "decays": True,
            "asymptotically_flat_horizon": True,
        }
    raise ValueError(f"Expected d >= 1, got {d}")


def tangherlini_clock_ruler(mu: Fraction, rho: Fraction, d: int) -> dict[str, Fraction]:
    """Isotropic Tangherlini shares for d >= 3: u = mu/(4 rho^(d-2)), N = (1-u)/(1+u), psi^2 = (1+u)^2,
    areal power R^(d-2) = rho^(d-2) psi^2, satisfying N^2 = 1 - mu / R^(d-2) identically over Fractions."""
    if d < 3:
        raise ValueError(f"Asymptotically flat Tangherlini horizon requires d >= 3, got d={d}")
    mu_f, rho_f = Fraction(mu), Fraction(rho)
    rho_pow = rho_f ** (d - 2)
    u = mu_f / (4 * rho_pow)
    n_clk = (1 - u) / (1 + u)
    psi2 = (1 + u) ** 2
    r_pow = rho_pow * psi2
    return {
        "u": u,
        "N": n_clk,
        "psi2": psi2,
        "R_pow": r_pow,
        "horizon_R_pow": mu_f,
    }


def ehrenfest_stable_orbits(d: int) -> bool:
    """Stable bound Kepler/Coulomb orbits exist iff d > 2 and 4 - d > 0 (d = 3 only)."""
    return d > 2 and (4 - d) > 0


def gauge_coupling_length_dim(d: int) -> int:
    """Classical length dimension [g^2] = d - 3 of a gauge coupling in d space dimensions (zero iff d = 3)."""
    return d - 3


def has_four_link_year(n: int) -> bool:
    """True iff k * daleth == beth for k = n - 8 links (E12 only)."""
    return link_count(n) * DALETH == BETH


def coxeter_boost_state(n: int, turns: int = 1) -> dict[str, Any]:
    """Modem shares, thermodynamics, clocks, and link-stack counts on E_n (n >= 10) after `turns` Coxeter turns."""
    lam = S.stretch_exact(n)
    y = float(turns) * math.log(lam)
    u = math.tanh(y)
    n_clk = lam ** (-2 * turns)
    alpha = 1.0 / (1.0 + lam ** (2 * turns))
    omega = 1.0 / (1.0 + lam ** (-2 * turns))
    four_ao = 1.0 / (math.cosh(y) ** 2)
    psi = 2.0 * omega
    inv_t = -2.0 * y
    entropy_nat = math.log(2.0 * math.cosh(y)) - y * math.tanh(y)
    clks = S.clocks(n)
    k = link_count(n)
    return {
        "n": n,
        "d": space_dim(n),
        "k": k,
        "lambda": lam,
        "y": y,
        "u": u,
        "N": n_clk,
        "alpha": alpha,
        "omega": omega,
        "four_alpha_omega": four_ao,
        "psi": psi,
        "inv_T": inv_t,
        "entropy_nat": entropy_nat,
        "topological_entropy": math.log(lam),
        "link_bits": math.log2(k),
        "link_stacks": len(spacetime.link_stacks(n)),
        "clocks": clks,
        "has_clock_3": any(c % 3 == 0 for c in clks),
        "has_step": spacetime.has_step(k),
        "turns_available": spacetime.turns_available(k),
    }


# -- the other link sets at E16, seen from ours (run 2245, CRY-2095) --------------------------------------------------
# E16 = E8 and eight null links (n = RANK + RANK): their Gram is 1 - J (CRY-1609). A link set of our kind is the span of
# LINKS of them (CRY-899); ours, A, is E12's LINKS links, the first of E16's. A vector is written by its coefficients on
# the eight links; every product is taken with the Gram.

E16 = RANK + RANK


@functools.lru_cache(maxsize=None)
def _link_gram_k(k: int) -> tuple[tuple[Fraction, ...], ...]:
    """spacetime.link_gram(k + RANK), computed once a storey"""
    return tuple(tuple(row) for row in spacetime.link_gram(k + RANK))


def _gram(links: Sequence[int], other: Sequence[int] | None = None) -> list[list[Fraction]]:
    g = _link_gram_k(E16 - RANK)
    return [[g[i][j] for j in (links if other is None else other)] for i in links]


def _ours() -> tuple[int, ...]:
    return tuple(range(LINKS))


def _solve(m: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    """the exact solution of m x = b (m invertible), by Gauss-Jordan elimination in fractions"""
    a = [row[:] + [v] for row, v in zip(m, b)]
    n = len(a)
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[p] = a[p], a[c]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c] / a[c][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [a[i][n] / a[i][i] for i in range(n)]


def project_on_links(v: Sequence[Fraction | int], links: Sequence[int]) -> tuple[Fraction, ...]:
    """the orthogonal projection of v (coefficients on E16's eight links) onto the span of `links` (two or more, whose
    Gram is invertible), as coefficients on the eight links"""
    g = _link_gram_k(E16 - RANK)
    rhs = [sum((g[i][k] * Fraction(v[k]) for k in range(len(g))), Fraction(0)) for i in links]
    c = _solve(_gram(links), rhs)
    out = [Fraction(0)] * len(g)
    for ci, i in zip(c, links):
        out[i] += ci
    return tuple(out)


def _link(i: int) -> tuple[int, ...]:
    return tuple(int(k == i) for k in range(E16 - RANK))


def _sum_of(links: Sequence[int]) -> tuple[int, ...]:
    return tuple(int(k in links) for k in range(E16 - RANK))


def _multiple_of(v: Sequence[Fraction], w: Sequence[int]) -> Fraction:
    """c with v = c w (w with a non-zero entry); raises when v is no multiple of w"""
    i = next(k for k, x in enumerate(w) if x)
    c = Fraction(v[i]) / w[i]
    if any(Fraction(a) != c * b for a, b in zip(v, w)):
        raise ValueError(f"{v} is not a multiple of {w}")
    return c


def shared_signature(k: int) -> tuple[int, int, int]:
    """(positive, negative, zero) of the Gram on k of E16's links: the span two link sets share when they share k links
    (CRY-2095): a (k - 1) + 1 spacetime for k >= 2, a ray of light for k = 1"""
    ev = np.linalg.eigvalsh(np.array(_gram(tuple(range(k))), dtype=float))
    tol = 10 ** -9
    return int((ev > tol).sum()), int((ev < -tol).sum()), int((abs(ev) <= tol).sum())


def outside_link_projections() -> dict[int, Fraction]:
    """for every link j outside ours, c with P_A(n_j) = c T_A, T_A the sum of our links: where it lands in ours"""
    A = _ours()
    return {j: _multiple_of(project_on_links(_link(j), A), _sum_of(A)) for j in range(len(A), E16 - RANK)}


def squared_length_of_the_outside_link() -> Fraction:
    """<c T_A, c T_A> of an outside link's projection (one value for every outside link): negative, time-like"""
    (c,) = set(outside_link_projections().values())
    t = _sum_of(_ours())
    g = spacetime.link_gram(E16)
    return c * c * sum((g[i][j] * t[i] * t[j] for i in range(len(t)) for j in range(len(t))), Fraction(0))


def all_links_on_every_set() -> Fraction:
    """c with P_S(sum of the eight links) = c T_S, the same for every link set S of our kind: one rest frame for all"""
    every = _sum_of(tuple(range(E16 - RANK)))
    (c,) = {_multiple_of(project_on_links(every, S), _sum_of(S))
            for S in itertools.combinations(range(E16 - RANK), LINKS)}
    return c


def set_overlap(B: Sequence[int], A: Sequence[int] | None = None) -> Fraction:
    """the product of the principal cosines between link sets A (ours by default) and B: |det G_AB| /
    sqrt|det G_AA det G_BB|, exact (the root is whole on E16's sets)"""
    A = _ours() if A is None else tuple(A)
    num = abs(spacetime.det(_gram(A, B)))
    den2 = abs(spacetime.det(_gram(A)) * spacetime.det(_gram(tuple(B))))
    root = math.isqrt(int(den2))
    if Fraction(root * root) != den2:
        raise ValueError(f"the overlap of {A} and {B} is not rational: det product {den2}")
    return num / root


def overlaps_by_shared_links() -> dict[int, list[Fraction]]:
    """k -> the overlaps with ours of every link set of our kind sharing k links with ours"""
    A = _ours()
    out: dict[int, list[Fraction]] = {}
    for B in itertools.combinations(range(E16 - RANK), LINKS):
        out.setdefault(len(set(A) & set(B)), []).append(set_overlap(B))
    return out


def overlap_of_the_others() -> Fraction:
    """the sum of the overlaps with ours of the other link sets of our kind: how much of them overlaps ours, in units
    of ours (the lead CRY-2095 reads it as the weight of the others, dark matter; that reading is not in the package)"""
    by_k = overlaps_by_shared_links()
    return sum((sum(v, Fraction(0)) for k, v in by_k.items() if k != LINKS), Fraction(0))


# -- how another set is read in ours, any storey (run 2702) -----------------------------------------------------------
# k null links with Gram 1 - J (E_(8+k)); a set of m of them; ours, A, the first m. Two readings of another set B: as a
# vector (its body at rest T_B, or its light along its own links, projected onto A and read with the package's mass law
# m^2 = -<v, v>, spacetime.link_reading), or as a whole set (its four-volume, the product of the principal cosines).

def _gram_k(k: int, links: Sequence[int], other: Sequence[int] | None = None) -> list[list[Fraction]]:
    g = _link_gram_k(k)
    return [[g[i][j] for j in (links if other is None else other)] for i in links]


def _form_k(k: int, v: Sequence[Fraction | int], w: Sequence[Fraction | int]) -> Fraction:
    g = _link_gram_k(k)
    return sum((g[i][j] * Fraction(v[i]) * Fraction(w[j]) for i in range(k) for j in range(k)), Fraction(0))


def _project_k(k: int, v: Sequence[Fraction | int], links: Sequence[int]) -> tuple[Fraction, ...]:
    """the orthogonal projection of v (coefficients on the k links) onto the span of `links`, with the Gram 1 - J"""
    g = _link_gram_k(k)
    rhs = [sum((g[i][j] * Fraction(v[j]) for j in range(k)), Fraction(0)) for i in links]
    c = _solve(_gram_k(k, links), rhs)
    out = [Fraction(0)] * k
    for ci, i in zip(c, links):
        out[i] += ci
    return tuple(out)


def _indicator(k: int, links: Sequence[int]) -> tuple[int, ...]:
    return tuple(int(i in links) for i in range(k))


def landing_share(k: int, m: int) -> Fraction:
    """c with P_A(n_j) = c T_A for a link n_j outside a set A of m of the k links: (1 - J_m) c 1 = -1 gives
    c = 1/(m - 1), at rest along A's own time (1/3 for a set of four)"""
    A = tuple(range(m))
    return _multiple_of(_project_k(k, _indicator(k, (m,)), A), _indicator(k, A))


@functools.lru_cache(maxsize=None)
def _blades(k: int, m: int) -> tuple[Fraction, ...]:
    """det G_AB / |det G_AA| for every other set B of m of the k links (ours A the first m), the sets in the links'
    own order: the signed overlap of two sets as unit four-volumes (|det G_BB| = |det G_AA|, one value for every set)"""
    A = tuple(range(m))
    den = abs(spacetime.det(_gram_k(k, A)))
    return tuple(spacetime.det(_gram_k(k, A, B)) / den for B in _others(k, m))


def blade_overlap_sum(k: int, m: int, power: int = 1) -> Fraction:
    """sum over the other sets B of m of the k links of |det G_AB / det G_AA| ** power: the product of the principal
    cosines (power 1) or its square (power 2); m (k - m)/(m - 1) ** power, only the sets sharing m - 1 links counting"""
    return sum((abs(b) ** power for b in _blades(k, m)), Fraction(0))


def signed_blade_sum(k: int, m: int) -> Fraction:
    """the same with the sign of det G_AB kept"""
    return sum(_blades(k, m), Fraction(0))


def _others(k: int, m: int) -> list[tuple[int, ...]]:
    A = tuple(range(m))
    return [B for B in itertools.combinations(range(k), m) if B != A]


def projected_mass_squared_by_shared(k: int = E16 - RANK, m: int = LINKS) -> dict[int, Fraction]:
    """s -> m^2(P_A T_B) / m^2(T_A) for a set B sharing s links with ours, the mass read by spacetime.link_reading on
    the first such set; every other set sharing s links gives the same squared length"""
    A = tuple(range(m))
    _, q_a = spacetime.link_reading(_indicator(k, A), k + RANK)
    out: dict[int, Fraction] = {}
    seen: dict[int, Fraction] = {}
    for B in _others(k, m):
        s, p = len(set(A) & set(B)), _project_k(k, _indicator(k, B), A)
        q = _form_k(k, p, p)
        if s not in seen:
            seen[s] = q
            out[s] = spacetime.link_reading(p, k + RANK)[1] / q_a
            if out[s] != q / _form_k(k, _indicator(k, A), _indicator(k, A)):
                raise ValueError("the Gram and spacetime.link_reading disagree")
        elif q != seen[s]:
            raise ValueError(f"sets sharing {s} links read differently")
    return out


def projected_mass_squared_of_the_others(k: int = E16 - RANK, m: int = LINKS) -> Fraction:
    """sum over the other sets of m^2(P_A T_B) / m^2(T_A): their bodies at rest, read quadratically"""
    A = tuple(range(m))
    t_a = _indicator(k, A)
    return sum((_form_k(k, p, p) for p in (_project_k(k, _indicator(k, B), A) for B in _others(k, m))),
               Fraction(0)) / _form_k(k, t_a, t_a)


def projected_mass_of_the_others(k: int = E16 - RANK, m: int = LINKS) -> float:
    """sum over the other sets of m(P_A T_B) / m(T_A): their bodies at rest, each read with the package's mass law"""
    A = tuple(range(m))
    t_a = _indicator(k, A)
    q_a = _form_k(k, t_a, t_a)
    return sum(math.sqrt(_form_k(k, p, p) / q_a) for p in (_project_k(k, _indicator(k, B), A) for B in _others(k, m)))


def projected_energy_of_the_others(k: int = E16 - RANK, m: int = LINKS) -> Fraction:
    """sum over the other sets of <T_B, T_A>/<T_A, T_A>: their bodies' energy along our time, in units of ours"""
    A = tuple(range(m))
    t_a = _indicator(k, A)
    return sum((_form_k(k, _indicator(k, B), t_a) for B in _others(k, m)), Fraction(0)) / _form_k(k, t_a, t_a)


def projected_light_of_the_others(k: int = E16 - RANK, m: int = LINKS) -> Fraction:
    """their light along their own links outside ours, each landing as landing_share T_A, summed, in units of T_A"""
    A = set(range(m))
    return sum((len(set(B) - A) for B in _others(k, m)), 0) * landing_share(k, m)


def unshared_mass_by_shared(k: int = E16 - RANK, m: int = LINKS) -> dict[int, Fraction]:
    """s -> m(P_A(sum of B's links outside ours)) / m(T_A), with the package's mass law (spacetime.link_reading): what is
    new in B, read here, (m - s)/(m - 1) of our body; equal to the overlap of the whole sets at s = m - 1 only"""
    A = tuple(range(m))
    _, q_a = spacetime.link_reading(_indicator(k, A), k + RANK)
    out: dict[int, Fraction] = {}
    for B in _others(k, m):
        s = len(set(A) & set(B))
        if s in out:
            continue
        _, q = spacetime.link_reading(_project_k(k, _indicator(k, tuple(set(B) - set(A))), A), k + RANK)
        r = q / q_a
        num, den = math.isqrt(r.numerator), math.isqrt(r.denominator)
        if Fraction(num * num, den * den) != r:
            raise ValueError(f"mass ratio squared {r} is not a square")
        out[s] = Fraction(num, den)
    return out


def landing_speed_squared_by_shared(what: str, k: int = E16 - RANK, m: int = LINKS) -> dict[int, Fraction]:
    """s -> the squared speed, in units of light's, at which a part of another set B (sharing s links with ours, A)
    lands in ours (run 2802): with p = P_A(v), its time part is c T_A, c = <p, T_A>/<T_A, T_A>, and
    speed^2 = 1 - <p, p>/<c T_A, c T_A>, the space part over the time part. `what` is "new" (v = the sum of B's links
    outside ours) or "body" (v = T_B, B's body at rest, shared links and all); one value for every set sharing s."""
    A = tuple(range(m))
    t_a = _indicator(k, A)
    q_a = _form_k(k, t_a, t_a)
    out: dict[int, Fraction] = {}
    for B in _others(k, m):
        s = len(set(A) & set(B))
        v = _indicator(k, B if what == "body" else tuple(set(B) - set(A)))
        p = _project_k(k, v, A)
        c = _form_k(k, p, t_a) / q_a
        speed2 = 1 - _form_k(k, p, p) / (c * c * q_a)
        if out.setdefault(s, speed2) != speed2:
            raise ValueError(f"sets sharing {s} links land at different speeds")
    return out


# -- the window two sets share, and the law both ways (run 2804) -------------------------------------------------------
# Two sets sharing s links share the span of those links, the window. Everything here is in fractions on E16's links.

def new_in(B: Sequence[int], A: Sequence[int], k: int = E16 - RANK) -> tuple[int, ...]:
    """the sum of B's links outside A: what is new in B for A"""
    return _indicator(k, tuple(sorted(set(B) - set(A))))


def speed_squared_of(v: Sequence[Fraction | int], A: Sequence[int], k: int = E16 - RANK) -> Fraction:
    """the squared speed, in units of light's, at which v lands in the set A: p = P_A(v), time part c T_A,
    speed^2 = 1 - <p, p>/<c T_A, c T_A>"""
    A = tuple(A)
    t_a = _indicator(k, A)
    q_a = _form_k(k, t_a, t_a)
    p = _project_k(k, v, A)
    c = _form_k(k, p, t_a) / q_a
    return 1 - _form_k(k, p, p) / (c * c * q_a)


def window_speed_squared_by_shared(k: int = E16 - RANK, m: int = LINKS) -> dict[int, Fraction]:
    """s -> the squared speed in ours of the window's own rest frame, the sum of the s shared links (s >= 1)"""
    A = tuple(range(m))
    return {s: speed_squared_of(_indicator(k, A[:s]), A, k) for s in range(m - 1, 0, -1)}


def new_through_the_window_speed_squared(k: int = E16 - RANK, m: int = LINKS) -> dict[int, Fraction]:
    """s -> the squared speed in ours of what is new in a set sharing s links (s >= 2), landed on the window alone
    (the span of the shared links) and not on the whole of ours: it moves with the window"""
    A = tuple(range(m))
    out: dict[int, Fraction] = {}
    for s in range(m - 1, 1, -1):
        B = A[:s] + tuple(range(m, 2 * m - s))
        out[s] = speed_squared_of(_project_k(k, new_in(B, A, k), A[:s]), A, k)
    return out


def principal_cosines_squared(B: Sequence[int], A: Sequence[int] | None = None) -> tuple[Fraction, ...]:
    """the squared principal cosines between link sets A (ours by default) and B, sorted: the eigenvalues of
    G_AA^-1 G_AB G_BB^-1 G_BA, exact (sympy on fractions); their product is set_overlap squared"""
    import sympy as sp
    A = _ours() if A is None else tuple(A)
    B = tuple(B)
    r = lambda rows: sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in rows])
    mat = r(_gram(A)).inv() * r(_gram(A, B)) * r(_gram(B)).inv() * r(_gram(B, A))
    out: list[Fraction] = []
    for ev, mult in mat.eigenvals().items():
        out += [Fraction(int(ev.p), int(ev.q))] * mult
    return tuple(sorted(out))


def window_drift(B: Sequence[int], k: int = E16 - RANK, m: int = LINKS) -> tuple[Fraction, ...]:
    """the velocity in ours of the window shared with B, as coefficients on the links: with w the sum of the shared
    links and c T_A its time part, (w - c T_A)/c, the space part for one unit of our time T_A"""
    A = tuple(range(m))
    t_a = _indicator(k, A)
    w = _indicator(k, tuple(sorted(set(A) & set(B))))
    c = _form_k(k, w, t_a) / _form_k(k, t_a, t_a)
    return tuple((Fraction(x) - c * y) / c for x, y in zip(w, t_a))


# -- where another set's places land (run 2803) -----------------------------------------------------------------------
# A place of a set is a whole-number sum of its links. Landed on ours by the projection, a place of B has coefficients
# M c on our links, M the landing matrix (a column for each link of B) and c whole numbers.

def landing_matrix(B: Sequence[int], k: int = E16 - RANK, m: int = LINKS) -> list[list[Fraction]]:
    """M with M[i][j] the coefficient on our link i of the landing of B's link j"""
    A = tuple(range(m))
    cols = [_project_k(k, _indicator(k, (j,)), A)[:m] for j in B]
    return [[cols[j][i] for j in range(len(B))] for i in range(m)]


def landing_rank(B: Sequence[int]) -> int:
    """the number of independent directions of ours that B's places land on (exact, by elimination)"""
    a = [row[:] for row in landing_matrix(B)]
    rank = 0
    for c in range(len(a[0])):
        p = next((r for r in range(rank, len(a)) if a[r][c] != 0), None)
        if p is None:
            continue
        a[rank], a[p] = a[p], a[rank]
        for r in range(len(a)):
            if r != rank and a[r][c] != 0:
                f = a[r][c] / a[rank][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[rank])]
        rank += 1
    return rank


def share_of_its_places_on_ours(B: Sequence[int]) -> Fraction | None:
    """for a set landing on all four directions: |det M|, the share of its places that land on a place of ours when
    every place of ours is among the landed ones (the landed places hold ours with index 1/|det M|); None when the
    landing is many to one"""
    if landing_rank(B) < LINKS:
        return None
    return abs(spacetime.det(landing_matrix(B)))


def every_place_of_ours_is_reached(B: Sequence[int]) -> bool:
    """whether each place of ours is the landing of a place of B: M c = e_i has a whole solution for each link of ours"""
    M = landing_matrix(B)
    if landing_rank(B) < LINKS:
        return False
    return all(x.denominator == 1
               for i in range(LINKS) for x in _solve([row[:] for row in M], [Fraction(int(r == i)) for r in range(LINKS)]))


def space_dimensions_reached() -> dict[int, int]:
    """d -> how many of the other sets land on d directions of our space (and on our time): 3 is all of space, 2 a
    plane, 1 a line, 0 a point"""
    out: dict[int, int] = {}
    for B in _others(E16 - RANK, LINKS):
        d = landing_rank(B) - 1
        out[d] = out.get(d, 0) + 1
    return out


def landings_on_a_box(B: Sequence[int], reach: int) -> dict[str, int]:
    """counted, not by the determinant: over the places of B with every coefficient from -reach to reach, how many land
    on a place of ours, on how many different places of ours, and the most on one"""
    M = landing_matrix(B)
    hits: dict[tuple[Fraction, ...], int] = {}
    for c in itertools.product(range(-reach, reach + 1), repeat=len(B)):
        p = tuple(sum((M[i][j] * c[j] for j in range(len(B))), Fraction(0)) for i in range(LINKS))
        if all(x.denominator == 1 for x in p):
            hits[p] = hits.get(p, 0) + 1
    return {"on_ours": sum(hits.values()), "places_of_ours": len(hits), "most_on_one": max(hits.values())}


# -- where two sets can meet (run 2805) -------------------------------------------------------------------------------
# A place of the eight-link lattice is a whole-number sum of the eight links; the links are independent, so it has one
# writing. A place of a set is one whose coefficients sit on the set's links.

def _places_on_a_box(S: Sequence[int], reach: int, k: int = E16 - RANK) -> set[tuple[int, ...]]:
    out: set[tuple[int, ...]] = set()
    for c in itertools.product(range(-reach, reach + 1), repeat=len(S)):
        p = [0] * k
        for i, x in zip(S, c):
            p[i] = x
        out.add(tuple(p))
    return out


def common_places_on_a_box(A: Sequence[int], B: Sequence[int], reach: int) -> int:
    """counted: the places of A with every coefficient from -reach to reach that are also places of B"""
    return len(_places_on_a_box(A, reach) & _places_on_a_box(B, reach))


def share_of_common_places(A: Sequence[int], B: Sequence[int], reach: int) -> Fraction:
    """common_places_on_a_box over the places of A on the box"""
    return Fraction(common_places_on_a_box(A, B, reach), len(_places_on_a_box(A, reach)))


# -- content that runs along the one link outside ours (run 2806) -----------------------------------------------------

def run_along(start: Sequence[int], link: int, steps: int) -> tuple[int, ...]:
    """the place reached from `start` (coefficients on the eight links) after `steps` steps along one link"""
    return tuple(x + steps * int(i == link) for i, x in enumerate(start))


def place_in_our_space(x: Sequence[Fraction | int], k: int = E16 - RANK, m: int = LINKS) -> tuple[Fraction, ...]:
    """where a place of the eight-link lattice lands in our space: p = P_A(x) less its part along our time,
    p - c T_A with c = <p, T_A>/<T_A, T_A>, as coefficients on the links"""
    A = tuple(range(m))
    t_a = _indicator(k, A)
    p = _project_k(k, x, A)
    c = _form_k(k, p, t_a) / _form_k(k, t_a, t_a)
    return tuple(Fraction(a) - c * b for a, b in zip(p, t_a))


def steps_at_which_runs_meet(start1: Sequence[int], link1: int, start2: Sequence[int], link2: int,
                             steps: int) -> tuple[int, ...]:
    """the steps t from 0 to `steps` at which two runs, one link a step each, are on one place"""
    return tuple(t for t in range(steps + 1) if run_along(start1, link1, t) == run_along(start2, link2, t))


def weight_of_the_new_link_content(count: str, k: int = E16 - RANK, m: int = LINKS) -> Fraction:
    """the weight here, in units of ours, of content along the one link outside ours, each landing as landing_share
    T_A: counted "by set" (once for every set sharing m - 1 links with ours) or "by link" (once for every outside
    link, whatever sets hold it)"""
    A = set(range(m))
    if count == "by set":
        return sum(1 for B in _others(k, m) if len(set(B) & A) == m - 1) * landing_share(k, m)
    if count == "by link":
        return (k - m) * landing_share(k, m)
    raise ValueError(count)


# -- the sets sharing two links, by pairing; Koide's cone on three links (run 2807) -----------------------------------

def sets_by_pairing(k: int = E16 - RANK, m: int = LINKS) -> dict[tuple[tuple[int, ...], tuple[int, ...]], list[tuple[int, ...]]]:
    """the sets sharing two links with ours, by the pairing of our four links they keep: (the pair kept, the pair left
    over), written with the smaller pair first"""
    A = tuple(range(m))
    out: dict[tuple[tuple[int, ...], tuple[int, ...]], list[tuple[int, ...]]] = {}
    for B in _others(k, m):
        kept = tuple(sorted(set(B) & set(A)))
        if len(kept) == 2:
            rest = tuple(sorted(set(A) - set(kept)))
            out.setdefault((min(kept, rest), max(kept, rest)), []).append(tuple(B))
    return dict(sorted(out.items()))


def landing_readings(B: Sequence[int]) -> tuple[Fraction, ...]:
    """what the landing says of a set B: its overlap with ours, the rank of its landing, its squared principal
    cosines, and its body's landed mass squared (-<p, p>, p = P_A(T_B)) and squared speed"""
    k = E16 - RANK
    p = _project_k(k, _indicator(k, B), _ours())
    return ((set_overlap(B), Fraction(landing_rank(B))) + principal_cosines_squared(B)
            + (-_form_k(k, p, p), speed_squared_of(_indicator(k, B), _ours())))


def koide_cone(a: Sequence[int | Fraction]) -> Fraction:
    """3 sum a^2 - 2 (sum a)^2: zero exactly when Q = sum a^2/(sum a)^2 is 2/3"""
    return 3 * sum((Fraction(x) * x for x in a), Fraction(0)) - 2 * sum((Fraction(x) for x in a), Fraction(0)) ** 2


def whole_points_on_koides_cone(reach: int) -> tuple[tuple[int, int, int], ...]:
    """the whole-number amounts (a, b, c), not all zero, from -reach to reach, on Koide's cone"""
    r = range(-reach, reach + 1)
    return tuple((a, b, c) for a in r for b in r for c in r if (a, b, c) != (0, 0, 0) and koide_cone((a, b, c)) == 0)

# -- a sum of our own links read as energy, momentum and mass (run 2812) ---------------------------------------------

def link_sum_reading(s: int, k: int = E16 - RANK, m: int = LINKS) -> dict[str, Fraction | None]:
    """the sum v of s of our m links in our rest frame (time along T_A): E^2 = <v, T_A>^2/|<T_A, T_A>|,
    m^2 = |<v, v>|; its speed^2 = 1 - m^2/E^2, m^2/(4 E^2), and the clock (E - p)/(E + p) = (1 - u)/(1 + u) when the
    speed u is a fraction (None when it is not)"""
    A = tuple(range(m))
    t_a, v = _indicator(k, A), _indicator(k, A[:s])
    e2 = _form_k(k, v, t_a) ** 2 / abs(_form_k(k, t_a, t_a))
    m2 = abs(_form_k(k, v, v))
    speed2 = 1 - m2 / e2
    root = Fraction(math.isqrt(speed2.numerator), math.isqrt(speed2.denominator))
    clock = (1 - root) / (1 + root) if root * root == speed2 else None
    return {"speed squared": speed2, "mass over twice the energy, squared": m2 / (4 * e2), "clock": clock}


def light_like_parts_of_three_links(k: int = E16 - RANK, m: int = LINKS) -> tuple[Fraction, Fraction]:
    """the two light-like directions in the plane of v = n_1 + n_2 + n_3 and T_A are the dropped link n_4 and
    v - n_4 (both null for the Gram 1 - J); v = (v - n_4) + n_4 and T_A = (v - n_4) + 2 n_4: v's parts over T_A's,
    the smaller scaled to 1"""
    A = tuple(range(m))
    v, n = _indicator(k, A[:m - 1]), _indicator(k, A[m - 1:])
    other = tuple(a - b for a, b in zip(v, n))
    assert _form_k(k, n, n) == 0 and _form_k(k, other, other) == 0
    parts = (Fraction(1, 1), Fraction(1, 2))                 # v's coefficients (1, 1) over T_A's (1, 2)
    assert tuple(a + b for a, b in zip(other, n)) == v
    assert tuple(a + 2 * b for a, b in zip(other, n)) == _indicator(k, A)
    low = min(parts)
    return tuple(sorted(x / low for x in parts))  # type: ignore[return-value]

def energy_of_link_sum(s: int, k: int = E16 - RANK, m: int = LINKS) -> Fraction:
    """the energy of the sum of s of our m links along our time T_A, in units of <T_A, T_A>: <v, T_A>/<T_A, T_A>
    (s/m: each link carries the same)"""
    A = tuple(range(m))
    t_a = _indicator(k, A)
    return _form_k(k, _indicator(k, A[:s]), t_a) / _form_k(k, t_a, t_a)
