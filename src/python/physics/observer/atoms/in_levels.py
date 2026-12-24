"""The atom in levels: hydrogen's ladder from the package's own objects, with no gap (run 2854).

The chain, each link computed exactly (sympy) here:
    1. The motion. The walk's mass shell (observer.quantum.walk; proven, CRY-611, CRY-623): a body of mass angle m has
       cos omega = cos m prod_a cos p_a (p the momentum, k = 2p the walk's argument). With omega = m + E,
       E = p^2 / (2 M) + O(p^4),  M = tan m.
    2. Light's static field. Light's branch of the walk has the phases e^(+-i w), cos w = prod_a cos q_a = 1 - lambda(q)
       (checked on the walk's matrices), so an amplitude on it obeys psi_(t+1) + psi_(t-1) = 2 cos w psi_t; a charge
       feeding it J each tick holds the static field psi = J / (2 - 2 cos w) = J / (2 lambda(q)) (the kernel of
       observer.light.kernel, there read as |1 - e^(i w)|^-2; here derived); in the far view, q -> 0, it is J / q^2.
    3. Attraction. Light meets the electron with charge q_e = light_charge(e) and the opposite of its frame (the proton,
       ONE-579) with -q_e: the product is -q_e^2 < 0, so the two attract with strength g > 0.
    3b. The level equation. A level is a stationary state of the atom's tick, the free tick times light's phase at the
       body's place; their phases add at leading order, e^(eA) e^(eB) = e^(e(A + B) + e^2 [A, B]/2 + ...), e the
       binding per tick, small in the far view: the level is an eigenvalue of p^2/2M + V.
    4. Fock's projection (observer.light.fock): xi = (2 p0 p, p0^2 - p^2)/(p0^2 + p^2) puts momentum space on the sphere
       S^3; it is chordal, |p - p'|^2 = (p0^2 + p^2)(p0^2 + p'^2)|xi - xi'|^2/(4 p0^2), and conformal.
       With p0^2 = -2 M E the atom's equation (E - p^2/2M) phi = -(g / 2 pi^2) int phi(p')/|p - p'|^2 becomes
       Phi = (g M / p0) K Phi, K the kernel 1/(2 pi^2 |xi - xi'|^2) on the sphere.
    5. The sphere's eigenvalue. K acts on the harmonics of degree k as one number (Funk and Hecke):
       |S^2| int_0^pi f(cos chi) U_k(cos chi)/(k + 1) sin^2 chi dchi = 1/(k + 1) exactly.
So p0 = g M / n with n = k + 1, E_n = -g^2 M / (2 n^2): the level n holds the (k + 1)^2 = n^2 harmonics of degree k,
and E_n / E_1 = 1/n^2 whatever g and m. Leading order in the far view (the atom large against a link): the next orders
are the walk's p^4 and light's O(1), the fine structure (observer.atoms.hydrogen, through the lens).

Nothing is read from config: m and g stay symbols and cancel.

The electron's two states (run 2855). On the massive walk (observer.quantum.walk.mass_tick: both hands met by the mass,
CRY-617) each of the two branches that reach the mass at rest, omega (cos phi = prod cos(k_a/2)) and theta
(cos 2 phi = prod cos k_a), holds two states at positive energy and two at negative, and on each positive pair the
walk's spin generators (observer.quantum.spin) have J^2 = 3/4: spin one half, the electron's two states. But the two
doublets have one phase at rest and part only as k^4, so in the far view each orbital state holds both: 4 n^2, twice
hydrogen's 2 n^2. The doubling (Nielsen and Ninomiya 1981; CRY-636, CRY-2093) lands on the atom.
Tests: tests/observer/atoms/test_atom_in_levels.py.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache

from collections.abc import Mapping
from physics.math import alphabet
from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def _sp():
    import sympy as sp
    return sp


@lru_cache(maxsize=1)
def motion() -> object:
    """1/(2M) for the walk's mass shell: the coefficient a in omega = m + a p^2 + O(p^4), with p along any direction;
    returns M (= tan m, a sympy expression in the symbol m)."""
    sp = _sp()
    m, t, a = sp.symbols("m t a", positive=True)
    v = sp.symbols("v1:4", real=True)
    shell = sp.cos(m + a * t ** 2) - sp.cos(m) * sp.prod([sp.cos(t * x) for x in v])
    second = sp.series(shell, t, 0, 4).removeO().coeff(t, 2)
    (sol,) = sp.solve(sp.Eq(second, 0), a)
    v2 = sum(x * x for x in v)
    M = sp.simplify(v2 / (2 * sol))
    return M, m


def walk_matrices_agree() -> bool:
    """the formulas typed above are the walk's own: on its matrices (observer.quantum.walk) the massless tick has the
    phases +-w with cos w = prod cos(k_a/2), and the massive tick's phases are arccos(cos m cos phi), at sample k, m"""
    import numpy as np
    from physics.observer.quantum import walk
    rng = np.random.default_rng(2854)  # number: a seed, the run's number
    for _ in range(6):
        k = rng.uniform(-1.5, 1.5, 3)  # number: sample momenta
        m = float(rng.uniform(0.1, 1.2))  # number: sample mass angles
        if np.abs(walk.phases(walk.tick(k)) - walk.expected_phases(k)).max() > 1e-12:
            return False
        if walk.mass_shell_residual(k, m) > 1e-12:
            return False
    return True


@lru_cache(maxsize=1)
def light_static_field() -> bool:
    """x = e^(+-i w) solve x^2 - 2 cos w x + 1 = 0, so light's amplitude obeys psi_(t+1) + psi_(t-1) = 2 cos w psi_t;
    a steady source J gives the static psi = J / (2 (1 - cos w)); with 1 - cos w = lambda(q), t^2 psi(t v)/J -> 1/|v|^2
    as t -> 0 (the 2 of 2 lambda against the q^2/2 of lambda)."""
    sp = _sp()
    t = sp.symbols("t", positive=True)
    w, J, psi = sp.symbols("w J psi", real=True)
    v = sp.symbols("v1:4", positive=True)
    x = sp.symbols("x")
    roots_ok = all(sp.simplify(sp.expand_complex((x ** 2 - 2 * sp.cos(w) * x + 1).subs(x, sp.exp(s * alphabet.i_exact() * w)))) == 0
                   for s in (1, -1))
    (static,) = sp.solve(sp.Eq(psi + psi - 2 * sp.cos(w) * psi, J), psi)
    static_ok = sp.simplify(static - J / (2 * (1 - sp.cos(w)))) == 0
    lam = 1 - sp.prod([sp.cos(t * y) for y in v])
    far = sp.simplify(sp.limit(t ** 2 / (2 * lam), t, 0) - 1 / sum(y * y for y in v)) == 0
    return bool(roots_ok and static_ok and far)


@lru_cache(maxsize=1)
def phases_add() -> bool:
    """e^(eA) e^(eB) and e^(e(A + B)) agree to first order in e and differ at second order by e^2 [A, B]/2 (A, B not
    commuting symbols)"""
    sp = _sp()
    e = sp.symbols("e")
    A, B = sp.symbols("A B", commutative=False)

    def exp2(X):
        return 1 + e * X + e ** 2 * X * X / 2
    lhs = sp.expand(exp2(A) * exp2(B))
    rhs = sp.expand(exp2(A + B))
    first = sp.expand(lhs.coeff(e, 1) - rhs.coeff(e, 1)) == 0
    second = sp.expand(lhs.coeff(e, 2) - rhs.coeff(e, 2) - (A * B - B * A) / 2) == 0
    return bool(first and second)


def attraction() -> bool:
    """the electron and the opposite of its frame meet light with charges whose product is negative"""
    from physics.modem.stack import both_hands
    from physics.observer import light
    e = both_hands.left()[0]
    q = light.light_charge(e)
    return q * light.light_charge(tuple(-x for x in e)) < 0


@tick_cache()
def sphere_eigenvalue(k: int) -> Fraction:
    """K = 1/(2 pi^2 |xi - xi'|^2) on the harmonics of degree k of S^3, by Funk and Hecke, exactly:
    |S^2| / (2 pi^2) int_0^pi U_k(cos chi)/(k + 1) sin^2 chi / (2 (1 - cos chi)) dchi, with
    sin^2 chi / (1 - cos chi) = 1 + cos chi."""
    sp = _sp()
    chi = sp.symbols("chi")
    integrand = sp.expand((1 + sp.cos(chi)) * sp.chebyshevu(k, sp.cos(chi))) / (2 * (k + 1))
    value = 4 * alphabet.half_turn_exact() / (2 * alphabet.half_turn_exact() ** 2) * sp.integrate(integrand, (chi, 0, alphabet.half_turn_exact()))
    value = sp.nsimplify(sp.simplify(value))
    assert value.is_Rational, value
    return Fraction(int(value.p), int(value.q))


@tick_cache(maxsize=1)
def chain() -> Mapping[str, bool]:
    """each link of the chain, checked exactly"""
    from physics.observer.light import fock
    sp = _sp()
    M, m = motion()
    return {
        "motion": sp.simplify(M - sp.tan(m)) == 0 and walk_matrices_agree(),
        "light's static field": light_static_field(),
        "attraction": attraction(),
        "the tick's phases add": phases_add(),
        "projection": fock.chordal_identity_holds() and fock.volume_identity_holds(),
        "the sphere's eigenvalue": all(sphere_eigenvalue(k) == Fraction(1, k + 1) for k in range(8)),
    }


@tick_cache()
def _energy(n: int) -> object:
    """E_n = -p0^2/(2M) with p0 = g M lambda_(n-1), g and m symbols (exact)"""
    sp = _sp()
    g = sp.symbols("g", positive=True)
    M, _ = motion()
    lam = sphere_eigenvalue(n - 1)
    p0 = g * M * sp.Rational(lam.numerator, lam.denominator)
    return -p0 ** 2 / (2 * M)


def level(n: int) -> Fraction:
    """E_n / E_1, exactly: g and the mass angle cancel"""
    sp = _sp()
    r = sp.simplify(_energy(n) / _energy(1))
    assert r.is_Rational, r
    return Fraction(int(r.p), int(r.q))


_DIRECTION = (0.3, 0.5, 0.81)  # number: a sample direction
_MASS_ANGLE = 0.7  # number: a sample mass angle for the counts below (any in (0, pi/2) gives the same counts)


def _branch(branch: str, size: float, m: float = _MASS_ANGLE):
    """the massive walk's eigenvalues and eigenvectors at momentum `size` along _DIRECTION, and the indices of the
    branch's positive and negative phases"""
    import math
    import numpy as np
    from physics.observer.quantum import walk
    d = np.asarray(_DIRECTION) / np.linalg.norm(_DIRECTION)
    k = size * d
    values, vectors = np.linalg.eig(walk.mass_tick(k, m))
    phase = np.angle(values)
    inner = walk.cos_omega(k) if branch == "omega" else math.cos(walk.theta_of(k))
    target = math.acos(math.cos(m) * inner)
    return vectors, np.where(abs(phase - target) < 1e-11)[0], np.where(abs(phase + target) < 1e-11)[0]


def branch_states(branch: str) -> tuple[int, int]:
    """(states at positive energy, at negative) on a massive branch, the same at every sampled momentum and mass"""
    counts = set()
    for size in (0.1, 0.4, 0.9):
        for m in (0.3, _MASS_ANGLE, 1.2):  # number: sample mass angles
            _, plus, minus = _branch(branch, size, m)
            counts.add((len(plus), len(minus)))
    (only,) = counts
    return only


def branch_spin_squared(branch: str) -> Fraction:
    """J^2 of the walk's spin generators on the branch's positive pair (near rest), read as a fraction"""
    import numpy as np
    from physics.observer.quantum import spin
    vectors, plus, _ = _branch(branch, 0.1)
    q, _ = np.linalg.qr(vectors[:, plus])
    j = spin._spin_generators_16()
    values = np.linalg.eigvals(q.conj().T @ sum(g @ g for g in j) @ q).real
    (value,) = {Fraction(round(float(v) * 4), 4) for v in values}
    assert np.abs(values - float(value)).max() < 1e-3
    return value


def doublet_parting_ratio(factor: int) -> float:
    """(Omega - Theta) at momentum 0.3 over the same at 0.3 / factor: factor^4 if they part as the fourth power"""
    import math
    from physics.observer.quantum import walk

    def gap(size: float) -> float:
        import numpy as np
        k = size * np.asarray(_DIRECTION) / np.linalg.norm(_DIRECTION)
        c = math.cos(_MASS_ANGLE)
        return math.acos(c * walk.cos_omega(k)) - math.acos(c * math.cos(walk.theta_of(k)))
    return gap(0.3) / gap(0.3 / factor)  # number: a small sample momentum


def states_at_rest() -> int:
    """the walk's positive-energy spin-one-half states that reach the mass at rest: both branches' pairs"""
    return sum(branch_states(b)[0] for b in ("omega", "theta"))


def states(n: int, with_spin: bool = False) -> int:
    """the harmonics of degree n - 1 on the sphere: the states at level n; with_spin: times the walk's positive-energy
    states at rest, which the far view does not tell apart"""
    from physics.observer.light import fock
    assert sphere_eigenvalue(n - 1) == Fraction(1, n)
    orbital = fock.harmonic_count(n)
    return orbital * states_at_rest() if with_spin else orbital


def line(hi: int, lo: int) -> Fraction:
    """the line from level hi down to level lo, in units of |E_1|: E_hi - E_lo"""
    return light_given_off(hi, lo)


def limit(lo: int) -> Fraction:
    """the series limit, from the continuum (E = 0, p0 = 0) down to level lo"""
    return Fraction(0) - (-level(lo))


def light_given_off(hi: int, lo: int) -> Fraction:
    """the tick keeps its phase: the atom at hi becomes the atom at lo and light, so light carries E_hi - E_lo (units
    of |E_1|, E_n = -level(n))"""
    return (-level(hi)) - (-level(lo))
