"""The walk on the four links of a place and its published relatives.  Paper, Part III section 2.

Quaternion turns.  The four links of a place are Psi = psi_0 + psi_1 e_x + psi_2 e_y + psi_3 e_z; L_a (R_a) is left (right)
multiplication by e_a: L_a^2 = R_a^2 = -1, L_x L_y = L_z, every L_a commutes with every R_b [L CRY-608].
The tick (CRY-611, run 1653):
    F_a = cos(k_a/2) - sin(k_a/2) L_a,   A = F_z F_y F_x,   B = F_x F_y F_z,   S8 = J/4 - 1 (J all ones, 8 x 8),
    V*(k) = Rev diag(A, B) S8        (Rev swaps the two blocks of four)
    spectrum: 0, pi, +-omega, +-theta, +-(pi - theta) as phases;  cos omega = prod cos(k_a/2),  cos 2 theta = cos kx cos ky cos kz.
The right-hand tick V_R uses R_a; with w = (1 + e_x + e_y + e_z)/2, T2 = diag(L_wbar C, L_wbar C), T1 = -S8 T2 one has
    T1 V_L T1^T = V_R^T [L CRY-623],  K = [[0, -T1^T], [T1, 0]],  K^2 = -1,  K U = U^T K,  U = diag(V_L, V_R)
    mass:  W = (cos m - sin m K) U  is orthogonal, W + W^T = cos m (U + U^T),  so  cos(omega) = cos m cos(phi)  [L CRY-623, CRY-726].
The Weyl step on the forward block: A = 1_2 x W(k),  W = exp(i kz sz/2) exp(i ky sy/2) exp(i kx sx/2)  [C CRY-636],  cos E = ccc - sss
(c = cos(k/2), s = sin(k/2)), the published BCC walk of Bisio, D'Ariano, Perinotti, Tosini (arXiv:1601.04842); odd in k.
Floats (these are spectra); the identities hold to 1e-12.
"""
from __future__ import annotations

import math
from typing import Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet

I4: NDArray[np.float64] = np.eye(4, dtype=np.float64)
Z4: NDArray[np.float64] = np.zeros((4, 4), dtype=np.float64)


def _block2x2(
    a: NDArray[np.float64],
    b: NDArray[np.float64],
    c: NDArray[np.float64],
    d: NDArray[np.float64],
) -> NDArray[np.float64]:
    r0, c0 = a.shape
    r1, c1 = d.shape
    out = np.zeros((r0 + r1, c0 + c1), dtype=np.float64)
    out[:r0, :c0] = a
    out[:r0, c0:] = b
    out[r0:, :c0] = c
    out[r0:, c0:] = d
    return out


Rev: NDArray[np.float64] = _block2x2(Z4, I4, I4, Z4)
S8: NDArray[np.float64] = np.ones((8, 8), dtype=np.float64) / 4 - np.eye(8, dtype=np.float64)


def _qmul(a: NDArray[np.float64], b: NDArray[np.float64]) -> NDArray[np.float64]:
    a0, a1, a2, a3 = float(a[0]), float(a[1]), float(a[2]), float(a[3])
    b0, b1, b2, b3 = float(b[0]), float(b[1]), float(b[2]), float(b[3])
    return np.array(
        [
            a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
        ],
        dtype=np.float64,
    )


_E: NDArray[np.float64] = np.eye(4, dtype=np.float64)
L: list[NDArray[np.float64]] = [np.array([_qmul(_E[a], _E[b]) for b in range(4)], dtype=np.float64).T for a in (1, 2, 3)]
R: list[NDArray[np.float64]] = [np.array([_qmul(_E[b], _E[a]) for b in range(4)], dtype=np.float64).T for a in (1, 2, 3)]
_W: NDArray[np.float64] = np.array([0.5, 0.5, 0.5, 0.5], dtype=np.float64)
_WBAR: NDArray[np.float64] = _W * np.array([1.0, -1.0, -1.0, -1.0], dtype=np.float64)
CONJ: NDArray[np.float64] = np.array([[1., 0., 0., 0.], [0., -1., 0., 0.], [0., 0., -1., 0.], [0., 0., 0., -1.]], dtype=np.float64)
LWBAR: NDArray[np.float64] = np.array([_qmul(_WBAR, _E[b]) for b in range(4)], dtype=np.float64).T


def F(a: int, k: float, G: Sequence[NDArray[np.float64]] = L) -> NDArray[np.float64]:
    """F_a = cos(k/2) - sin(k/2) G_a (a = 0, 1, 2 for x, y, z)."""
    return math.cos(k / 2) * I4 - math.sin(k / 2) * G[a]


def blocks(k: Sequence[float] | NDArray[np.float64], G: Sequence[NDArray[np.float64]] = L) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    k_arr = np.asarray(k, dtype=np.float64)
    a_mat = F(2, float(k_arr[2]), G) @ F(1, float(k_arr[1]), G) @ F(0, float(k_arr[0]), G)
    b_mat = F(0, float(k_arr[0]), G) @ F(1, float(k_arr[1]), G) @ F(2, float(k_arr[2]), G)
    return a_mat, b_mat


def tick(k: Sequence[float] | NDArray[np.float64], G: Sequence[NDArray[np.float64]] = L) -> NDArray[np.float64]:
    """V*(k) = Rev diag(A, B) S8, a real orthogonal 8 x 8 matrix."""
    a_mat, b_mat = blocks(k, G)
    diag_ab = _block2x2(a_mat, Z4, Z4, b_mat)
    return Rev @ diag_ab @ S8


def phases(M: NDArray[np.float64]) -> NDArray[np.float64]:
    vals = np.angle(np.linalg.eigvals(M))
    return np.array(sorted(float(x) for x in vals), dtype=np.float64)


def cos_omega(k: Sequence[float] | NDArray[np.float64]) -> float:
    """cos(omega) = prod cos(k_a/2): the scalar pair's law."""
    return float(np.prod(np.cos(np.asarray(k, dtype=np.float64) / 2)))


def theta_of(k: Sequence[float] | NDArray[np.float64]) -> float:
    """theta with cos 2 theta = cos kx cos ky cos kz (0 <= theta <= pi/2)."""
    return 0.5 * math.acos(float(np.prod(np.cos(np.asarray(k, dtype=np.float64)))))


def expected_phases(k: Sequence[float] | NDArray[np.float64]) -> NDArray[np.float64]:
    w, th = math.acos(cos_omega(k)), theta_of(k)
    half = alphabet.half_turn()                          # pi, the half turn
    vals = sorted([0.0, half, w, -w, th, -th, half - th, th - half])
    return np.array(vals, dtype=np.float64)


def T1() -> NDArray[np.float64]:
    mm = LWBAR @ CONJ
    t2 = _block2x2(mm, Z4, Z4, mm)
    return -S8 @ t2


def pair_tick(k: Sequence[float] | NDArray[np.float64]) -> NDArray[np.float64]:
    """U = diag(V_L, V_R), 16 x 16 (the tower's two hands)."""
    vl, vr = tick(k, L), tick(k, R)
    z8 = np.zeros((8, 8), dtype=np.float64)
    return _block2x2(vl, z8, z8, vr)


def K_swap() -> NDArray[np.float64]:
    t = T1()
    z8 = np.zeros((8, 8), dtype=np.float64)
    return _block2x2(z8, -t.T, t, z8)


def mass_tick(k: Sequence[float] | NDArray[np.float64], m: float) -> NDArray[np.float64]:
    """W = (cos m - sin m K) U: the tick with a mass meeting; real orthogonal 16 x 16."""
    return (math.cos(m) * np.eye(16, dtype=np.float64) - math.sin(m) * K_swap()) @ pair_tick(k)


def mass_shell_residual(k: Sequence[float] | NDArray[np.float64], m: float) -> float:
    """Largest distance between the phases of W and arccos(cos m cos phi) over the phases phi of U (as |omega| sets)."""
    ev_vals = sorted(float(abs(x)) for x in np.angle(np.linalg.eigvals(mass_tick(k, m))))
    ph_u = np.angle(np.linalg.eigvals(pair_tick(k)))
    pred_vals = sorted(float(abs(math.acos(max(-1.0, min(1.0, math.cos(m) * math.cos(float(x))))))) for x in ph_u)
    return max(abs(a - b) for a, b in zip(ev_vals, pred_vals))


# ---- the Weyl step (forward block) -------------------------------------------------------------------
def pauli() -> list[NDArray[np.complex128]]:
    """sigma_x, sigma_y, sigma_z, with the chronon's i (read once per call)."""
    I = alphabet.i()  # the chronon's i
    return [np.array([[0, 1], [1, 0]], dtype=np.complex128), np.array([[0, -I], [I, 0]], dtype=np.complex128),
            np.array([[1, 0], [0, -1]], dtype=np.complex128)]


def _exp_sigma(a: int, q: float) -> NDArray[np.complex128]:
    I = alphabet.i()  # the chronon's i
    return math.cos(q / 2) * np.eye(2, dtype=np.complex128) + I * math.sin(q / 2) * pauli()[a]


def weyl_step(q: Sequence[float] | NDArray[np.float64]) -> NDArray[np.complex128]:
    """W(q) = exp(i qz sz/2) exp(i qy sy/2) exp(i qx sx/2) in SU(2)."""
    q_arr = np.asarray(q, dtype=np.float64)
    return _exp_sigma(2, float(q_arr[2])) @ _exp_sigma(1, float(q_arr[1])) @ _exp_sigma(0, float(q_arr[0]))


def weyl_cos_E(q: Sequence[float] | NDArray[np.float64]) -> float:
    """cos E = ccc - sss with c = cos(q/2), s = sin(q/2): the published law, odd in q."""
    c, s = np.cos(np.asarray(q, dtype=np.float64) / 2), np.sin(np.asarray(q, dtype=np.float64) / 2)
    return float(np.prod(c) - np.prod(s))


def weyl_E(q: Sequence[float] | NDArray[np.float64]) -> float:
    return math.acos(max(-1.0, min(1.0, weyl_cos_E(q))))


def weyl_nodes() -> list[tuple[float, float, float]]:
    """Nodes (E = 0) of the Weyl step on the 4 pi torus, among q_a = (pi/2) * n_a, n_a in 0..7 (half angles at multiples of pi/2):
    16 of them [C CRY-636]."""
    out: list[tuple[float, float, float]] = []
    quarter = alphabet.turn() / 4                        # pi/2, the quarter turn
    for n0 in range(8):
        for n1 in range(8):
            for n2 in range(8):
                q = (n0 * quarter, n1 * quarter, n2 * quarter)
                if abs(weyl_cos_E(q) - 1) < 1e-12:
                    out.append(q)
    return out


def node_chirality(q: Sequence[float] | NDArray[np.float64], h: float = 1e-5) -> int:
    """Sign of det[m_1 m_2 m_3] where W(q + dq) = 1 + i sum_j (m_j . sigma) dq_j near a node (W = 1 there)."""
    I = alphabet.i()  # the chronon's i
    sig = pauli()
    q_arr = np.asarray(q, dtype=np.float64)
    m: list[list[float]] = []
    for j in range(3):
        d = np.zeros(3, dtype=np.float64)
        d[j] = h
        d_mat = (weyl_step(q_arr + d) - weyl_step(q_arr - d)) / (2 * h) / I
        m.append([float((d_mat @ s)[0, 0].real + (d_mat @ s)[1, 1].real) / 2.0 for s in sig])
    return int(np.sign(np.linalg.det(np.array(m, dtype=np.float64))))


# ---- the 1D Dirac walk and its Klein step --------------------------------------------------------------
def dirac1d_omega(k: float, m: float) -> float:
    """omega(k) = arccos(n cos k), n = sqrt(1 - m^2) (Bisio, D'Ariano, Tosini); with n = cos(mu): arccos(cos mu cos k)."""
    return math.acos(math.sqrt(1 - m * m) * math.cos(k))


def klein_plateau_width(m: float, k: float, steps: int = 20001) -> float:
    """Width of the set of step heights phi for which the energy-matching condition omega(k') = omega(k) - phi has no real
    solution k' on the band +-omega: scanned on a fine grid.  Published: 2 arccos(n)."""
    n = math.sqrt(1 - m * m)
    w0 = dirac1d_omega(k, m)
    half = alphabet.half_turn()                                   # pi, the half turn
    lo, hi = math.acos(n), half - math.acos(n)               # |E| of the bands runs from arccos n to pi - arccos n
    phis = np.linspace(w0 - half, w0 + half, steps)
    e_vals = w0 - phis                                            # the energy to be matched on the right
    blocked = ~(((np.abs(e_vals) >= lo - 1e-15) & (np.abs(e_vals) <= hi + 1e-15)))
    # the plateau is the connected blocked set around E = 0 (phi = w0)
    c = min(range(steps), key=lambda idx: abs(float(phis[idx]) - w0))
    a = c
    while a > 0 and bool(blocked[a - 1]):
        a -= 1
    b = c
    while b < steps - 1 and bool(blocked[b + 1]):
        b += 1
    return float(phis[b] - phis[a])


# ---- the walk's law on the four link momenta (Physics/SpaceTime/WalkOnLinksLaw) -------------------------------------
def link_momenta(a: float, b: float, c: float, nu: float) -> tuple[float, float, float, float]:
    """p_1..p_4 = (a+b+c-nu, a-b-c-nu, -a+b-c-nu, -a-b+c-nu): half angles a, b, c (k = 2(a,b,c)) and the time momentum nu."""
    return (a + b + c - nu, a - b - c - nu, -a + b - c - nu, -a - b + c - nu)


def law_F(a: float, b: float, c: float, nu: float) -> float:
    """F = (1/4) sum cos p_i = cos a cos b cos c cos nu - sin a sin b sin c sin nu;  the walk's law is cos omega = F  [L CRY-089]."""
    return sum(math.cos(p) for p in link_momenta(a, b, c, nu)) / 4


def law_omega(a: float, b: float, c: float, nu: float) -> float:
    return math.acos(max(-1.0, min(1.0, law_F(a, b, c, nu))))


def law_eps(a: float, b: float, c: float, nu: float) -> float:
    """eps = the largest link momentum, the smallness parameter of the Lean bounds."""
    return max(abs(p) for p in link_momenta(a, b, c, nu))


def lorentz_violation_delta4(a: float, b: float, c: float, nu: float) -> float:
    """Delta_4 = 2 a b c nu - (a^2 b^2 + b^2 c^2 + c^2 a^2 + nu^2 (a^2 + b^2 + c^2))/3  [L CRY-168]."""
    return 2 * a * b * c * nu - (a * a * b * b + b * b * c * c + c * c * a * a + nu * nu * (a * a + b * b + c * c)) / 3
