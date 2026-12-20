"""One spinning charge, two g's (runs 2707, 2710). Chapter: tests/observer/spacetime/test_kerr_newman.py.

From the package (modem.translation.walk_spin, run 2186, CRY-1975): the walk's link current j_N, read at the twelve conditional
sub-steps, has for a positive-energy spin-1/2 state at rest, wide packet,

    sum_x x x j_N = 2 S / tan m,    orbital part L / tan m        (v = q / tan m from cos w = cos m cos q)

so the electromagnetic g (charge rides the number current) is g_EM = 2 (Dirac). The translations' momentum density
pi = Re psi^dag q psi has, at q = 0, sum x x pi = L and no spin part: Re[i u^dag d_b (q_a u)]_(q=0) = Re[i delta_ab].

Gravity, the same state (run 2710: forced, no setting). The far field's angular momentum is a conserved charge: for a
free walker it cannot change, so the gravitomagnetic source is the momentum density whose first moment is the walk's
own conserved generator of rotations (Belinfante 1940; Kobzarev and Okun 1962). The package finds that generator from
the step itself: to first order in q (the wide packet, all the far field reads) the rotation about axis c,

    (q_a d_b - q_b d_a) W(q, m) + i [G_c, W(q, m)] = 0      (a, b, c cyclic),

has one traceless solution G_c up to the step's internal symmetries (which commute with all three G and are left
out: the least solution). The three close, [G_x, G_y] = i G_z, Casimir 0, 3/4 and 2, and on the walker's spin-up
state at rest <G_z> = <S_z> = 1/2 at every m. Neither L alone, nor L + 2S (the link current's moment), nor L + S on all
sixteen components is kept; L + G is. So J = L + S on the walker, S counted once, and the source is
pi_B = pi + curl(g)/2, g = psi^dag G psi (Belinfante's form, int x x curl(g)/2 = int g): its first moment is L + S, so
spin drags once per unit S, orbit once per unit L:

    g_grav = (<G_z> + spin part of pi's moment)/<S_z> = 1 at every m.

The number current (link current) carries the charge: it is electromagnetism's source (g_EM = 2), not gravity's; it
is not conserved as a moment (L + 2S is not kept by the step).

PUT IN (config 'spinning_exterior' = 'kerr', extended here with the charge): the exterior is Kerr-Newman's,
    Delta = r^2 - 2Mr + a^2 + Q^2,  Sigma = r^2 + a^2 cos^2 theta,  A = Q r/Sigma (dt - a sin^2 theta dphi),
the clock N^2 = Delta Sigma/((r^2 + a^2)^2 - a^2 Delta sin^2 theta) stops at r_+ = M + sqrt(M^2 - a^2 - Q^2), only
for a^2 + Q^2 <= M^2. The electron (CODATA, geometric units M = G m/c^2, a = hbar/(2 m c), Q = e sqrt(G/(4 pi eps0))/c^2)
is beyond that by 44 orders: no stop. The package's electron is the walker, not Kerr-Newman's interior: its far fields
are Coulomb's Q/r^2 (put in: Gauss), the walk's dipole g Q J/(2M) = Q a, and the ring's -2J sin^2(theta)/r
(spinning.ring_far_field_coefficient).
"""
from __future__ import annotations

import math

import numpy as np
import sympy as sp

from physics.math import alphabet
from physics import config
from physics.modem.translation import walk_spin as W
from physics.observer.spacetime import higher, spinning

_FD = 1e-4          # finite-difference step in momentum (numerics)


def _kerr() -> None:
    if config.get("spinning_exterior") != "kerr":
        raise NotImplementedError("no spinning exterior but Kerr's is coded")


# ---------------------------------------------------------------- the put-in exterior

def kn_potential_far() -> sp.Expr:
    """lim r A_phi / (Q a sin^2 theta) of A = Q r/Sigma (dt - a sin^2 theta dphi): the dipole's sign and size."""
    r, a, Q, th = sp.symbols("r a Q theta", positive=True)
    A_phi = -Q * r / (r**2 + a**2 * sp.cos(th) ** 2) * a * sp.sin(th) ** 2
    return sp.limit(r * A_phi / (Q * a * sp.sin(th) ** 2), r, sp.oo)


def kn_dipole_over_qa() -> sp.Expr:
    """mu/(Q a): A_phi = -mu sin^2(theta)/r far away."""
    _kerr()
    return -kn_potential_far()


def kn_g() -> sp.Expr:
    """g = 2 M mu/(Q J), J = M a."""
    M, a, Q = sp.symbols("M a Q", positive=True)
    return sp.simplify(2 * M * kn_dipole_over_qa() * Q * a / (Q * M * a))


def clock_sq(M: float, a: float, Q: float, r: float, th: float) -> float:
    """N^2 of the observer turning with the frame (Kerr-Newman, put in); refused beyond the stop (run 2710)."""
    _kerr()
    rp = clock_stop(M, a, Q)
    if rp is not None and r < rp:
        from physics.observer.spacetime import gravity
        raise gravity.beyond_the_stop(f"r = {r}")
    D, S = r * r - 2 * M * r + a * a + Q * Q, r * r + (a * math.cos(th)) ** 2
    return D * S / ((r * r + a * a) ** 2 - a * a * D * math.sin(th) ** 2)


def clock_stop(M: float, a: float, Q: float):
    """r_+ = M + sqrt(M^2 - a^2 - Q^2); None when a^2 + Q^2 > M^2."""
    _kerr()
    d = M * M - a * a - Q * Q
    return None if d < 0 else M + math.sqrt(d)


# ---------------------------------------------------------------- the walk: two currents of one state

def g_em(m: float) -> float:
    """The walk's electromagnetic g: the link current's Gordon split (the same code as observer.particles.anomalous_moment.dirac_g)."""
    return 2 * W.gordon_ratio(m)


def momentum_spin_moment(m: float) -> float:
    """Antisymmetric z part of sum x_b pi_a per unit S for pi = Re psi^dag q psi: Re[i u^dag d_b (q_a u)] at q = 0."""
    I = alphabet.i()
    ref = W.spin_up_at_rest(m)
    u0 = ref / np.linalg.norm(ref)

    def u_of(q):
        v = W._octet_projector(q, m) @ ref
        v = v / np.linalg.norm(v)
        return v * np.exp(-I * np.angle(u0.conj() @ v))

    def d(b, a):
        e = np.zeros(3)
        e[b] = _FD
        return (e[a] * u_of(e) - (-e[a]) * u_of(-e)) / (2 * _FD)

    Mba = lambda b, a: float(np.real(I * u0.conj() @ d(b, a)))
    sz = float(np.real(ref.conj() @ W.spin_generators()[2] @ ref))
    return (Mba(0, 1) - Mba(1, 0)) / sz


_ROT_FD = 1e-5      # finite-difference step for the step's first-order change (numerics)
_ROT_RCOND = 1e-7   # below this relative singular value a direction is one of the step's internal symmetries (numerics)
_CYCLIC = ((1, 2), (2, 0), (0, 1))   # the plane (a, b) turned about axis c


def _hermitian_basis(n: int) -> list[np.ndarray]:
    """an orthonormal basis of the n x n Hermitian matrices (Frobenius)"""
    I = alphabet.i()
    out = []
    for j in range(n):
        for k in range(j, n):
            e = np.zeros((n, n), complex)
            e[j, k] = e[k, j] = 1
            out.append(e if j == k else e / math.sqrt(2))
            if j != k:
                f = np.zeros((n, n), complex)
                f[j, k], f[k, j] = I, -I
                out.append(f / math.sqrt(2))
    return out


def _first_order(m: float):
    """W(0, m) and dW/dq_a at q = 0 (central differences)."""
    n = W.SPACE
    w0 = W.pair_step(np.zeros(n), m)
    w1 = [(W.pair_step(_ROT_FD * np.eye(n)[a], m) - W.pair_step(-_ROT_FD * np.eye(n)[a], m)) / (2 * _ROT_FD)
          for a in range(n)]
    return w0, w1


def _rotation_equations(m: float, axis: int, G: np.ndarray, homogeneous: bool) -> np.ndarray:
    """[G, W0] and, per q_a, i [G, dW/dq_a] + (the orbit's change of W about `axis`): zero when L + G keeps the step."""
    I = alphabet.i()
    w0, w1 = _first_order(m)
    a_, b_ = _CYCLIC[axis]
    c = lambda X: G @ X - X @ G
    rows = [c(w0).ravel()]
    for k in range(W.SPACE):
        orbit = 0 if homogeneous else ((w1[b_] if k == a_ else 0) - (w1[a_] if k == b_ else 0))
        rows.append((I * c(w1[k]) + orbit).ravel())
    return np.concatenate(rows)


_GENERATORS: dict = {}


def rotation_generators(m: float) -> tuple[np.ndarray, ...]:
    """(G_x, G_y, G_z): the least traceless Hermitian G_c with which L + G keeps the step to first order in q."""
    if m not in _GENERATORS:
        basis = _hermitian_basis(4 * W.LINKS)
        out = []
        for axis in range(W.SPACE):
            A = np.array([_rotation_equations(m, axis, B, True) for B in basis]).T
            b = -_rotation_equations(m, axis, np.zeros_like(basis[0]), False)
            x = np.linalg.lstsq(np.vstack([A.real, A.imag]), np.concatenate([b.real, b.imag]), rcond=_ROT_RCOND)[0]
            out.append(sum(c * B for c, B in zip(x, basis)))
        _GENERATORS[m] = tuple(out)
    return _GENERATORS[m]


def rotation_residual(m: float, K: np.ndarray, axis: int = 2) -> float:
    """How far L + K misses keeping the step about `axis` at first order, relative to the orbit's own change."""
    miss = _rotation_equations(m, axis, K, False)
    orbit = _rotation_equations(m, axis, np.zeros_like(K), False)
    return float(np.linalg.norm(miss) / np.linalg.norm(orbit))


def rotation_casimir(m: float) -> np.ndarray:
    """The eigenvalues of G_x^2 + G_y^2 + G_z^2: j(j + 1)."""
    return np.linalg.eigvalsh(sum(g @ g for g in rotation_generators(m)))


def rest_spin(m: float, K: np.ndarray | None = None) -> float:
    """<K> on the walker's spin-up state at rest; K the walk's spin S_z when not given."""
    ref = W.spin_up_at_rest(m)
    u = ref / np.linalg.norm(ref)
    K = W.spin_generators()[2] if K is None else K
    return float(np.real(u.conj() @ K @ u))


def source_spin_moment(m: float) -> float:
    """The spin part of the gravitomagnetic source's first moment per unit S: pi's own (none) plus Belinfante's
    curl(g)/2 term, whose moment is <G_z> (int x x curl(g)/2 = int g)."""
    return (momentum_spin_moment(m) + rest_spin(m, rotation_generators(m)[2])) / rest_spin(m)


def g_grav(m: float) -> float:
    """The spin/orbit drag ratio of the same state, per unit J: the source's spin moment per unit S over its orbit
    moment per unit L (pi = Re psi^dag q psi: L, by construction of the translations)."""
    orbit_per_L = 1
    return source_spin_moment(m) / orbit_per_L


# ---------------------------------------------------------------- the electron

def electron_geometric(G: float, c: float, hb: float, me: float, e: float, eps0: float) -> tuple[float, float, float]:
    """(M, a, Q) in metres: G m/c^2, hbar/(2 m c) (spin one half: the walk's octet), e sqrt(G/(4 pi eps0))/c^2;
    the constants handed in by the caller (CODATA)."""
    return G * me / c**2, hb / (2 * me * c), e * math.sqrt(G / (2 * alphabet.turn() * eps0)) / c**2


def max_link_flux(m: float = 0.3, n: int = 8) -> float:  # number: a mass angle for the check
    """The largest link flux of one tick of a normed spin-up packet on a small periodic net."""
    ref = W.spin_up_at_rest(m)
    x = np.arange(n) - n / 2
    f = np.exp(-(x[:, None, None] ** 2 + x[None, :, None] ** 2 + x[None, None, :] ** 2) / (n / 2))
    psi = ref[:, None, None, None] * f[None]
    psi = psi / np.sqrt((np.abs(psi) ** 2).sum())
    _, flux = W.real_step(psi, m)
    return float(np.abs(flux).max())


def electron(constants: tuple, m: float = 0.3) -> dict:  # number: a mass angle for the check
    """The package's electron: stop, g, far fields (powers and coefficients), bound on its link fluxes; constants
    (G, c, hbar, m_e, e, eps0) handed in by the caller (CODATA)."""
    M, a, Q = electron_geometric(*constants)
    g = g_em(m)
    return {"clock_stop": clock_stop(M, a, Q), "g": g,
            "electric_power": -int(higher.green_falloff(higher.space_dim(12))["force_exponent"]),  # Coulomb from E12 d=3 Green fall-off
            "dipole_over_qa": g / 2,                                # mu = g Q J/(2M), J = M a
            "gravitomagnetic": spinning.ring_far_field_coefficient(),
            "max_link_flux": max_link_flux(m)}
