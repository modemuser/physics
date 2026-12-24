"""What has no mass (run 2902).

The clocks carry E = (6/5) Y^2 + 30 T3^2 + 10 b_3 + 6 b_5 and p = -12 Y T3 (ONE-560, ONE-248), so

    E -+ p = (6/5) (Y +- 5 T3)^2 + 10 b_3 + 6 b_5,    m^2 = (E - p)(E + p):

a vector with colour (b_3 > 0) has m > 0 whatever it is joined from; m = 0 with E > 0 is Y = +-5 T3 with no colour and
nothing on the ring of five. Roots that sum to nought have m = 0 and E = 0. The other reading: a mass belongs to a
join, and the Higgs E_h (ONE-623) joins; a state it kills both ways, [h, x] = [h^T, x] = 0, is joined to nothing and
has no mass, the textbook's rule for the force carriers. Put in: that rule as the machine's.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("a state the Higgs joins to nothing has no mass",)
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8


def probes() -> list[tuple[int, ...]]:
    from physics.observer.particles import one_formula as F
    return F.probes()


def energy(v) -> int:
    from physics.observer.particles import one_formula as F
    return F.energy(v)


def momentum(v) -> int:
    from physics.observer.particles import one_formula as F
    return F.momentum(v)


def charges(v) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """(Y, T3, b_3, b_5)"""
    from physics.modem.modulation import lepton_power as LP
    from physics.observer.particles import one_formula as F
    Y, T3, b3, _ = F.charges(v)
    return Y, T3, b3, LP.ring_brightness(tuple(v))


def light_cone(v) -> tuple[int, int]:
    return energy(v) - momentum(v), energy(v) + momentum(v)


def light_cone_from_charges(v) -> tuple[Fraction, Fraction]:
    from physics.math import counts
    Y, T3, b3, b5 = charges(v)
    rest = counts.HOUR * b3 + 6 * b5
    return tuple(Fraction(6, 5) * (Y + s * 5 * T3) ** 2 + rest for s in (1, -1))      # number: day over the ring, ONE-197


def _named(name: str) -> list[tuple[int, ...]]:
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    return [tuple(int(x) for x in r) for r in e8.ROOTS if D.name(P.particle(r)) == name]


def _sums(n: int) -> list[tuple[int, ...]]:
    """n different gluon roots whose colours cancel"""
    g = _named("gluon")
    s = [tuple(sum(x) for x in zip(*c)) for c in itertools.combinations(g, n)]
    return [v for v in s if charges(v)[2] == 0]


def _energy_and_mass(vs) -> set[tuple[int, int]]:
    return {(energy(v), energy(v) ** 2 - momentum(v) ** 2) for v in vs}


def gluon_pairs() -> set[tuple[int, int]]:
    return _energy_and_mass(_sums(2))


def gluon_triangles() -> set[tuple[int, int]]:
    return _energy_and_mass(_sums(3))


@mass_cache()
def smallest_light() -> tuple[tuple[int, ...], ...]:
    """the shortest lattice vectors with E = |p| > 0: whole combinations of two generators of the plane that has
    neither colour nor ring (the kernel of the two brightnesses)"""
    import sympy as sp
    pr = probes()
    n = len(pr[0])
    out = {}
    for name, k in (("b3", 2), ("b5", 3)):
        d = [charges(pr[i])[k] for i in range(n)]
        G = sp.zeros(n, n)
        it = iter(pr[n:])
        for i in range(n):
            G[i, i] = d[i]
            for j in range(i + 1, n):
                G[i, j] = G[j, i] = (charges(next(it))[k] - d[i] - d[j]) / 2
        out[name] = G
    ker = sp.Matrix.vstack(out["b3"], out["b5"]).nullspace()
    a, b = [tuple(int(x) for x in v * sp.ilcm(*[sp.fraction(x)[1] for x in v])) for v in ker]
    Ya, Ta, Yb, Tb = *charges(a)[:2], *charges(b)[:2]
    found = []
    for s in (1, -1):                                             # x (Ya - 5 s Ta) + y (Yb - 5 s Tb) = 0
        p, q = Ya - 5 * s * Ta, Yb - 5 * s * Tb
        x, y = -q, p
        v = [x * i + y * j for i, j in zip(a, b)]
        den = math.lcm(*(Fraction(t).denominator for t in v))
        w = [int(t * den) for t in v]
        g = math.gcd(*w)
        found.append(tuple(t // g for t in w))
    return tuple(found)


@mass_cache()
def _joins() -> tuple[np.ndarray, ...]:
    """ad of the Higgs of the down quarks and leptons and of the up quarks' (ONE-623), each with its reverse: the
    adjoint in E8's invariant form, which on the Cartan directions is not the plain transpose"""
    from physics.math import counts, e8
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    n = len(e8.ROOTS)
    D = np.array([np.diag(a)[:n] for a in M._ads()[n:]])
    G = np.eye(counts.DIMENSION)
    G[n:, n:] = D @ D.T / (2 * counts.DAY)
    out = []
    for h in (S._higgs("leptons"), S._higgs("up")):
        H = S._ad_of(h)
        out += [H, np.linalg.solve(G, H.T @ G)]
    return tuple(out)


def reverse_is_in_the_algebra() -> bool:
    """each reverse is itself ad of an element of E8 (the reversed roots)"""
    from physics.observer.particles import mode_apart as M
    A = M._ads().reshape(len(M._ads()), -1).T
    for R in _joins()[1::2]:
        x, *_ = np.linalg.lstsq(A, R.ravel(), rcond=None)
        if not np.allclose(A @ x, R.ravel(), atol=TOL):
            return False
    return True


def _killed(x: np.ndarray) -> bool:
    return all(np.linalg.norm(H @ x) < TOL for H in _joins())


def generations_joined() -> dict[str, bool]:
    """is every root of the three generations of a charged fermion moved by a Higgs?"""
    from physics.math import counts
    from physics.observer.particles import lifted_wheel as LW
    one = np.eye(counts.DIMENSION)
    return {n: not any(_killed(one[LW._idx(r)]) for g in LW.generation_roots(n) for r in g)
            for pair in LW.SECTORS.values() for n in pair}


def massless_dimension() -> int:
    """how many of the 248 no Higgs moves"""
    from physics.observer.particles import mode_apart as M
    return M._null(np.concatenate(_joins())).shape[1]


@mass_cache()
def roots_kept() -> Mapping[str, tuple[int, int]]:
    """name -> (roots the Higgs joins to nothing, roots of the name)"""
    from physics.math import counts, e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    out: dict[str, list[int]] = {}
    one = np.eye(counts.DIMENSION)
    for i, r in enumerate(e8.ROOTS):
        c = out.setdefault(D.name(P.particle(r)), [0, 0])
        c[0] += _killed(one[i])
        c[1] += 1
    return {n: (a, b) for n, (a, b) in sorted(out.items())}


def _cartan(value) -> np.ndarray:
    """the Cartan element that reads value(root) on every root"""
    from physics.math import counts, e8
    from physics.observer.particles import mode_apart as M
    n = len(e8.ROOTS)
    D = np.array([np.diag(a)[:n] for a in M._ads()[n:]]).T
    want = np.array([float(value(r)) for r in e8.ROOTS])
    x, *_ = np.linalg.lstsq(D, want, rcond=None)
    assert np.allclose(D @ x, want)
    out = np.zeros(counts.DIMENSION)
    out[n:] = x
    return out / np.linalg.norm(out)


def neutral_kept() -> dict[str, bool]:
    """the four neutral carriers as Cartan directions; the Z at E8's sin^2 = 3/8 (ONE-465), orthogonal to the photon"""
    from physics.math import e8
    from physics.modem import kind as P
    a, b, *_ = _named("gluon")
    c = next(g for g in _named("gluon") if abs(e8.inner(e8.Root(a), e8.Root(g))) == 1)
    inner = lambda x: lambda r: e8.inner(e8.Root(x), r)
    q = lambda r: P.particle(r).charge
    z = lambda r: P.particle(r).T3 - Fraction(3, 8) * P.particle(r).charge      # number: sin^2 theta_W at E8's scale, ONE-465
    return {"gluon 3": _killed(_cartan(inner(a))),
            "gluon 8": _killed(_cartan(lambda r: 2 * inner(c)(r) - e8.inner(e8.Root(a), e8.Root(c)) * inner(a)(r))),
            "photon": _killed(_cartan(q)), "Z": _killed(_cartan(z))}


def report() -> str:
    return f"no Higgs moves {massless_dimension()} of the 248; roots: " + ", ".join(f"{n} {a} of {b}" for n, (a, b) in roots_kept().items() if a)


def reachable_phase(sector: str) -> tuple[float, float]:
    """delta = (1 - u^2)/4 of the sector's body with any weight from nought up on colour and on the ring: p is the
    charges' alone, E at least the two clocks'"""
    from physics.observer.particles import one_formula as F
    lo = 1.0
    for Y, T3, *_ in F.bodies(sector):
        E0, p = Fraction(6, 5) * Y ** 2 + 30 * T3 ** 2, 12 * Y * T3      # number: the clocks' weights, ONE-560
        lo = min(lo, float((1 - (p / E0) ** 2) / 4))
    return lo, 1 / 4                                                   # number: the side product at u = 0


DOWN_NEEDS = (0.1551, 0.1577)          # number: the phase the measured down ratios need, ONE-619, ONE-629; a reading


def report_down() -> str:
    lo, hi = reachable_phase("down")
    return f"the down's phase stays in {lo:.4f}-{hi:.4f} whatever colour and the ring weigh; needed {DOWN_NEEDS[0]}-{DOWN_NEEDS[1]}"


def massless_algebra() -> dict:
    """dimension, centre, and Killing form over E8's own if it is one number, of what no Higgs moves"""
    from physics.math import counts
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    N = M._null(np.concatenate(_joins())).real
    A = np.array([S._ad_of(x) for x in N.T])
    own = np.array([N.T @ a @ N for a in A])
    closed = all(np.allclose(a @ N, N @ o, atol=TOL) for a, o in zip(A, own))
    big, small = (np.einsum("aij,bji->ab", X, X, optimize=True) for X in (A, own))
    r = float(np.sum(small * big) / np.sum(big * big))
    return {"closed": closed, "dimension": N.shape[1],
            "centre": M._null(np.concatenate([o for o in own])).shape[1],
            "killing_ratio": Fraction(r).limit_denominator(counts.DAY) if np.allclose(small, r * big, atol=1e-6) else None}
