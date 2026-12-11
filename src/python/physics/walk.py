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

import numpy as np

I4 = np.eye(4)
Z4 = np.zeros((4, 4))
Rev = np.block([[Z4, I4], [I4, Z4]])
S8 = np.ones((8, 8)) / 4 - np.eye(8)


def _qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return np.array([a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
                     a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0])


_E = np.eye(4)
L = [np.array([_qmul(_E[a], _E[b]) for b in range(4)]).T for a in (1, 2, 3)]     # left turns L_x, L_y, L_z
R = [np.array([_qmul(_E[b], _E[a]) for b in range(4)]).T for a in (1, 2, 3)]     # right turns
_W = np.array([.5, .5, .5, .5])
_WBAR = _W * np.array([1, -1, -1, -1])
CONJ = np.diag([1., -1., -1., -1.])
LWBAR = np.array([_qmul(_WBAR, _E[b]) for b in range(4)]).T


def F(a: int, k: float, G=L) -> np.ndarray:
    """F_a = cos(k/2) - sin(k/2) G_a (a = 0, 1, 2 for x, y, z)."""
    return math.cos(k / 2) * I4 - math.sin(k / 2) * G[a]


def blocks(k, G=L) -> tuple[np.ndarray, np.ndarray]:
    k = np.asarray(k, float)
    A = F(2, k[2], G) @ F(1, k[1], G) @ F(0, k[0], G)
    B = F(0, k[0], G) @ F(1, k[1], G) @ F(2, k[2], G)
    return A, B


def tick(k, G=L) -> np.ndarray:
    """V*(k) = Rev diag(A, B) S8, a real orthogonal 8 x 8 matrix."""
    A, B = blocks(k, G)
    return Rev @ np.block([[A, Z4], [Z4, B]]) @ S8


def phases(M: np.ndarray) -> np.ndarray:
    return np.sort(np.angle(np.linalg.eigvals(M)))


def cos_omega(k) -> float:
    """cos(omega) = prod cos(k_a/2): the scalar pair's law."""
    return float(np.prod(np.cos(np.asarray(k, float) / 2)))


def theta_of(k) -> float:
    """theta with cos 2 theta = cos kx cos ky cos kz (0 <= theta <= pi/2)."""
    return 0.5 * math.acos(float(np.prod(np.cos(np.asarray(k, float)))))


def expected_phases(k) -> np.ndarray:
    w, th = math.acos(cos_omega(k)), theta_of(k)
    return np.sort(np.array([0, math.pi, w, -w, th, -th, math.pi - th, th - math.pi]))


def T1() -> np.ndarray:
    Mm = LWBAR @ CONJ
    T2 = np.block([[Mm, Z4], [Z4, Mm]])
    return -S8 @ T2


def pair_tick(k) -> np.ndarray:
    """U = diag(V_L, V_R), 16 x 16 (the tower's two hands)."""
    VL, VR = tick(k, L), tick(k, R)
    Z8 = np.zeros((8, 8))
    return np.block([[VL, Z8], [Z8, VR]])


def K_swap() -> np.ndarray:
    t = T1()
    return np.block([[np.zeros((8, 8)), -t.T], [t, np.zeros((8, 8))]])


def mass_tick(k, m: float) -> np.ndarray:
    """W = (cos m - sin m K) U: the tick with a mass meeting; real orthogonal 16 x 16."""
    return (math.cos(m) * np.eye(16) - math.sin(m) * K_swap()) @ pair_tick(k)


def mass_shell_residual(k, m: float) -> float:
    """Largest distance between the phases of W and arccos(cos m cos phi) over the phases phi of U (as |omega| sets)."""
    ev = np.sort(np.abs(np.angle(np.linalg.eigvals(mass_tick(k, m)))))
    phU = np.angle(np.linalg.eigvals(pair_tick(k)))
    pred = np.sort(np.abs(np.arccos(np.cos(m) * np.cos(phU))))
    return float(np.max(np.abs(ev - pred)))


# ---- the Weyl step (forward block) -------------------------------------------------------------------
_SIG = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]


def _exp_sigma(a: int, q: float) -> np.ndarray:
    return math.cos(q / 2) * np.eye(2) + 1j * math.sin(q / 2) * _SIG[a]


def weyl_step(q) -> np.ndarray:
    """W(q) = exp(i qz sz/2) exp(i qy sy/2) exp(i qx sx/2) in SU(2)."""
    q = np.asarray(q, float)
    return _exp_sigma(2, q[2]) @ _exp_sigma(1, q[1]) @ _exp_sigma(0, q[0])


def weyl_cos_E(q) -> float:
    """cos E = ccc - sss with c = cos(q/2), s = sin(q/2): the published law, odd in q."""
    c, s = np.cos(np.asarray(q, float) / 2), np.sin(np.asarray(q, float) / 2)
    return float(np.prod(c) - np.prod(s))


def weyl_E(q) -> float:
    return math.acos(max(-1.0, min(1.0, weyl_cos_E(q))))


def weyl_nodes() -> list[tuple]:
    """Nodes (E = 0) of the Weyl step on the 4 pi torus, among q_a = (pi/2) * n_a, n_a in 0..7 (half angles at multiples of pi/2):
    16 of them [C CRY-636]."""
    out = []
    grid = [0, 1, 2, 3, 4, 5, 6, 7]
    for n in np.array(np.meshgrid(grid, grid, grid)).reshape(3, -1).T:
        q = tuple(float(x) * math.pi / 2 for x in n)
        if abs(weyl_cos_E(q) - 1) < 1e-12:
            out.append(q)
    return out


def node_chirality(q, h: float = 1e-5) -> int:
    """Sign of det[m_1 m_2 m_3] where W(q + dq) = 1 + i sum_j (m_j . sigma) dq_j near a node (W = 1 there)."""
    q = np.asarray(q, float)
    m = []
    for j in range(3):
        d = np.zeros(3)
        d[j] = h
        D = (weyl_step(q + d) - weyl_step(q - d)) / (2 * h) / 1j
        m.append([np.real(np.trace(D @ s)) / 2 for s in _SIG])
    return int(np.sign(np.linalg.det(np.array(m))))


# ---- the 1D Dirac walk and its Klein step --------------------------------------------------------------
def dirac1d_omega(k: float, m: float) -> float:
    """omega(k) = arccos(n cos k), n = sqrt(1 - m^2) (Bisio, D'Ariano, Tosini); with n = cos(mu): arccos(cos mu cos k)."""
    return math.acos(math.sqrt(1 - m * m) * math.cos(k))


def klein_plateau_width(m: float, k: float, steps: int = 20001) -> float:
    """Width of the set of step heights phi for which the energy-matching condition omega(k') = omega(k) - phi has no real
    solution k' on the band +-omega: scanned on a fine grid.  Published: 2 arccos(n)."""
    n = math.sqrt(1 - m * m)
    w0 = dirac1d_omega(k, m)
    lo, hi = math.acos(n), math.pi - math.acos(n)            # |E| of the bands runs from arccos n to pi - arccos n
    phis = np.linspace(w0 - math.pi, w0 + math.pi, steps)
    E = w0 - phis                                            # the energy to be matched on the right
    blocked = ~(((np.abs(E) >= lo - 1e-15) & (np.abs(E) <= hi + 1e-15)))
    # the plateau is the connected blocked set around E = 0 (phi = w0)
    c = int(np.argmin(np.abs(phis - w0)))
    a = c
    while a > 0 and blocked[a - 1]:
        a -= 1
    b = c
    while b < steps - 1 and blocked[b + 1]:
        b += 1
    return float(phis[b] - phis[a])


# ---- the walk's law on the four link momenta (Physics/SpaceTime/WalkOnLinksLaw) -------------------------------------
def link_momenta(a: float, b: float, c: float, nu: float) -> tuple:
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
