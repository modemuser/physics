"""One spinning charge, two g's (run 2707). Chapter: tests/spacetime/test_kerr_newman.py.

From the package (modem.walk_spin, run 2186, CRY-1975): the walk's link current j_N, read at the twelve conditional
sub-steps, has for a positive-energy spin-1/2 state at rest, wide packet,

    sum_x x x j_N = 2 S / tan m,    orbital part L / tan m        (v = q / tan m from cos w = cos m cos q)

so the electromagnetic g (charge rides the number current) is g_EM = 2 (Dirac). The translations' momentum density
pi = Re psi^dag q psi has, at q = 0, sum x x pi = L and no spin part: Re[i u^dag d_b (q_a u)]_(q=0) = Re[i delta_ab].

Gravity, the same state (setting 'spin_drag_source'): the boosted rest field (two_bodies, k = 4) needs the rest excess's
velocity. Read as the walk's own number current ('link current'), the spin/orbit drag ratio is the same 2 as g_EM:
spin counted twice (EIN-083, CRY-1975). The symmetric source (m j_N + pi)/2 gives

    g_grav = (m 2/tan m) / (m/tan m + 1) = 2r/(1+r),   r = m/tan m = 1 - m^2/3 - ...,   so 1 - m^2/6 + ...

exactly 1 only if the energy weight is the inertial mass tan m. Searched in the package for what forces either the
symmetrisation or that weight: the boosted rest field is a symmetric tensor by construction (h_0i = h_i0) but takes
the velocity as given; the clock and ruler (gravity) are static; the modem reads frequencies, and the walk's rest
frequency is m, not tan m. Not found: (c) stays an expected failure.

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

from physics import alphabet, config
from physics.modem import walk_spin as W
from physics.spacetime import spinning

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
    """N^2 of the observer turning with the frame (Kerr-Newman, put in)."""
    _kerr()
    D, S = r * r - 2 * M * r + a * a + Q * Q, r * r + (a * math.cos(th)) ** 2
    return D * S / ((r * r + a * a) ** 2 - a * a * D * math.sin(th) ** 2)


def clock_stop(M: float, a: float, Q: float):
    """r_+ = M + sqrt(M^2 - a^2 - Q^2); None when a^2 + Q^2 > M^2."""
    _kerr()
    d = M * M - a * a - Q * Q
    return None if d < 0 else M + math.sqrt(d)


# ---------------------------------------------------------------- the walk: two currents of one state

def g_em(m: float) -> float:
    """The walk's electromagnetic g: the link current's Gordon split (the same code as particles.anomalous_moment.dirac_g)."""
    return 2 * W.gordon_ratio(m)


def current_orbit_coefficient(m: float) -> float:
    """v/q of the walk's w band at rest, from cos w = cos m cos q: 1/tan m (finite difference of the package's shell)."""
    q = _FD
    w = W._omegas(np.array([q, 0.0, 0.0]), m)[0]
    return 2 * (w - m) / q**2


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


def g_grav(m: float) -> float:
    """The spin/orbit drag ratio of the same state, per unit J, with the source of 'spin_drag_source'."""
    spin_j = g_em(m) / math.tan(m)                  # 2/tan m per unit S
    orbit_j = current_orbit_coefficient(m)          # 1/tan m per unit L
    how = config.get("spin_drag_source")
    if how == "link current":
        return spin_j / orbit_j
    if how == "symmetric":
        return (m * spin_j + momentum_spin_moment(m)) / (m * orbit_j + 1)
    raise ValueError(f"spin_drag_source: {how!r}")


def drag_reason() -> str:
    m = 0.3  # number: a mass angle for the reason
    r = m / math.tan(m)
    return (f"with the package's source ({config.get('spin_drag_source')}) spin drags {g_grav(m):.4f} per unit J at "
            f"m = {m} (g_EM's 2); the symmetric source gives 2r/(1+r) = {2 * r / (1 + r):.4f}, 1 only with the energy "
            f"weight tan m: nothing in the package forces the symmetrisation or that weight")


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
            "electric_power": -2,                                   # Coulomb's Q/r^2, put in (Gauss)
            "dipole_over_qa": g / 2,                                # mu = g Q J/(2M), J = M a
            "gravitomagnetic": spinning.ring_far_field_coefficient(),
            "max_link_flux": max_link_flux(m)}
