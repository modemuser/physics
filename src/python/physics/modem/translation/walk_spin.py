"""The walk's spin, a root's map to the walk's components, and where the families' spin one half sits (run 2573).

1. The pair step (run 2186, CRY-1975, rebuilt here from the quaternion turns; the modem may not read the application's
   observer.quantum.walk). Four links of a place hold a quaternion Psi = psi_0 + psi_1 e_x + psi_2 e_y + psi_3 e_z; L_a (R_a) is
   left (right) multiplication by e_a. With q the site momentum,

       F_a(q) = cos q_a - sin q_a G_a,   V_G(q) = Rev diag(F_z F_y F_x, F_x F_y F_z) S8,   S8 = J/4 - 1,
       W(q, m) = (cos m - i sin m X16) diag(V_L, V_R),   X16 = [[0, T1^T], [T1, 0]],   T1 V_L T1^T = V_R^T.

   Every F_a is a conditional shift by one unit, P+ = (1 - i G_a)/2 forward and P- = (1 + i G_a)/2 backward, with
   orthogonal ranges, so the flux through the link x -> x + e_a in that sub-step is |P+ phi(x)|^2 - |P- phi(x + e_a)|^2
   and rho(t + 1) - rho(t) = -div j holds exactly. The tick's moment of that current, for a positive-energy spin-1/2
   state at rest, in the limit of a wide packet:

       sum_x x x j = 2 S / tan m   (orbital part L / tan m):   Gordon's split with g = 2.

2. The rest sector. At q = 0 the spin-1/2 octet of one hand is (u, -u), u a quaternion on the four forward links, and
   the walk's spin generators there are J_a = s (i/2) G_a: the walk's spin is the left (right hand: right) turn of one
   chronon, Casimir 3/4 on all of it.

3. A root on the walk's components. The bit of tick t, g_t(a) = <w^(t+1) a, theta>, goes onto link l(t)
   (modem.stack.links); a root's link counts are x_t = sum_(s<t) g_s e_l(s) and its step p_t = g_t e_l(t). The screen's
   angular momentum is the bilinear form K_a[i][j] = (s_i x s_j)_a of the tetrahedron's corners:

       sigma(a) = sum_t x_t^T K_x p_t / (4 YEAR)            (= run 2571's screen spin)

   and for a complex chronon psi = x + i p the walk's spin is <psi| (i/2) G_b |psi> = -x^T G_b p. In
   so(4) = su(2)_L + su(2)_R each K_a is a left turn plus a right turn of equal size; carried into the screen's axes
   (x <- (z, y), y <- (x, z), z <- (y, x) for the left and right hand) the two hands' walk spins S~L, S~R give

       sigma_a(a) = (S~L_a + S~R_a)/2,   S~L_y = -S~R_y,  S~L_z = -S~R_z   (every root),

   the screen's spin of a root is the mean of its two chronons' spins. The two are equal, along the screen's axis, on
   the 28 roots of the tick's clocks (gluons +1/2 each, W -1/2, ring -2/5, -1/10) and on 2 u + 2 u^c only.

4. E9's theta (itself a Qbar root). j = 1/2 under theta's su(2) on the 112 roots with <b, theta> odd: 92 of the
   families and 20 force and ring roots; the -1 space of an involution of E8 on the 248 has dimension 0, 112 or 128,
   so no element of E8 gives the 200 family roots a sign of their own.

5. E12's so(3). The rotations of E12's three space axes, pulled back to the four links (they keep E12's link Gram and
   the observer's time w = sum n_i), have Casimir 0 + 2 + 2 + 2 on the link space: time j = 0, space j = 1. A root's
   loop, a path in that space, carries j = 0 and 1 only. Spin 1/2 is the left half of that rotation, the turn of one
   chronon. The year's link amplitude is the day sum on every link,

       u(a) = sum_t g_t e_l(t) = f(a) (1, 1, 1, 1) = 2 f(a) w,   w = (1 + e_x + e_y + e_z)/2,  f = -6 Y,

   non-zero on the 212 roots with hypercharge (the 200 of the families and the 12 X), zero on the 28 of the clocks;
   for the screen it is time (j = 0), for the left turn a chronon of spin 1/2.
"""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics.math import alphabet, counts
from physics.math.alphabet import BETH
from physics.cache import freeze, tick_cache
from physics.math.e8 import CARTAN, ROOTS, THETA, Root, inner
from physics.machine import tick
from physics.modem.translation import angular_momentum as AM
from physics.modem.stack import links
from physics.modem.modem import SCREEN_LINKS
from physics.observer import spacetime
from physics.observer.dictionary import names as dictionary  # the names only (sides.DEBTS)

HANDS = 2
LINKS = counts.LINKS
SPACE = counts.SPACE
CORNERS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))   # the screen's tetrahedron (modem.modem)


# ---- 1. the pair step --------------------------------------------------------------------------------------------

def _qmul(a, b) -> np.ndarray:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return np.array([a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
                     a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0], dtype=float)


_E4 = np.eye(LINKS)
LEFT: tuple[np.ndarray, ...] = tuple(np.array([_qmul(_E4[a], _E4[b]) for b in range(LINKS)]).T for a in (1, 2, 3))
RIGHT: tuple[np.ndarray, ...] = tuple(np.array([_qmul(_E4[b], _E4[a]) for b in range(LINKS)]).T for a in (1, 2, 3))
S8 = np.ones((2 * LINKS, 2 * LINKS)) / LINKS - np.eye(2 * LINKS)
REV = np.kron(np.array([[0, 1], [1, 0]]), np.eye(LINKS))
GROUPS = tuple((slice(k * LINKS, (k + 1) * LINKS), G, order)           # four groups of four: forward A, backward B
               for k, (G, order) in enumerate(((LEFT, (0, 1, 2)), (LEFT, (2, 1, 0)),
                                               (RIGHT, (0, 1, 2)), (RIGHT, (2, 1, 0)))))


def t1() -> np.ndarray:
    """T1 = -S8 diag(L_wbar C, L_wbar C), w = (1 + e_x + e_y + e_z)/2, C the quaternion conjugation."""
    wbar = np.ones(LINKS) / 2 * np.array([1, -1, -1, -1])
    lw = np.array([_qmul(wbar, _E4[b]) for b in range(LINKS)]).T
    mm = lw @ np.diag([1, -1, -1, -1])
    z = np.zeros((LINKS, LINKS))
    return -S8 @ np.block([[mm, z], [z, mm]])


def _f(a: int, q, G) -> np.ndarray:
    return math.cos(q[a]) * np.eye(LINKS) - math.sin(q[a]) * G[a]


def hand(q, G) -> np.ndarray:
    """V_G(q) = Rev diag(F_z F_y F_x, F_x F_y F_z) S8, q the site momentum (one unit a sub-step)."""
    q = np.asarray(q, dtype=float)
    a_blk = _f(2, q, G) @ _f(1, q, G) @ _f(0, q, G)
    b_blk = _f(0, q, G) @ _f(1, q, G) @ _f(2, q, G)
    z = np.zeros((LINKS, LINKS))
    return REV @ np.block([[a_blk, z], [z, b_blk]]) @ S8


@lru_cache(maxsize=1)
def x16() -> np.ndarray:
    t = t1()
    z = np.zeros((2 * LINKS, 2 * LINKS))
    return freeze(np.block([[z, t.T], [t, z]]).astype(complex))


def _mass(m: float) -> np.ndarray:
    I = alphabet.i()  # the chronon's i
    return math.cos(m) * np.eye(4 * LINKS) - I * math.sin(m) * x16()


def pair_step(q, m: float) -> np.ndarray:
    """W(q, m) = (cos m - i sin m X16) diag(V_L(q), V_R(q)), sixteen components."""
    z = np.zeros((2 * LINKS, 2 * LINKS))
    return _mass(m) @ np.block([[hand(q, LEFT), z], [z, hand(q, RIGHT)]])


def _qgrid(n: int) -> np.ndarray:
    q1 = alphabet.turn() * np.fft.fftfreq(n)
    return np.stack(np.meshgrid(q1, q1, q1, indexing="ij"), -1)


def momentum_step(psi: np.ndarray, m: float) -> np.ndarray:
    """One tick through W(q, m) on a periodic box, psi (16, n, n, n), psi(x) = sum_q e^(iqx) psi(q)."""
    n = psi.shape[1]
    qs = _qgrid(n).reshape(-1, SPACE)
    c = np.fft.fftn(psi, axes=(1, 2, 3)).reshape(4 * LINKS, -1)
    out = np.stack([pair_step(q, m) @ c[:, i] for i, q in enumerate(qs)], axis=1)
    return np.fft.ifftn(out.reshape(psi.shape), axes=(1, 2, 3))


def real_step(psi: np.ndarray, m: float) -> tuple[np.ndarray, np.ndarray]:
    """One tick in real space and its link fluxes: flux[a][x] is the net amount through the link x -> x + e_a."""
    I = alphabet.i()  # the chronon's i
    s16 = np.kron(np.eye(HANDS), S8)
    r16 = np.kron(np.eye(HANDS), REV)
    phi = np.einsum("ij,j...->i...", s16, psi)
    out = np.empty_like(phi)
    flux = np.zeros((SPACE,) + psi.shape[1:])
    for sl, G, order in GROUPS:
        f = phi[sl]
        for a in order:
            fp = np.einsum("ij,j...->i...", (np.eye(LINKS) - I * G[a]) / 2, f)
            fm = np.einsum("ij,j...->i...", (np.eye(LINKS) + I * G[a]) / 2, f)
            flux[a] += (np.abs(fp) ** 2).sum(0) - np.roll((np.abs(fm) ** 2).sum(0), -1, axis=a)
            f = np.roll(fp, 1, axis=1 + a) + np.roll(fm, -1, axis=1 + a)
        out[sl] = f
    return np.einsum("ij,j...->i...", _mass(m) @ r16, out), flux


def _hand_spin(G) -> tuple[list[np.ndarray], int]:
    """The spin-1/2 generators of one hand at rest (8 x 8), from dV/dk at k = 2q = 0, and the sign that makes
    [J_x, J_y] = i J_z."""
    I = alphabet.i()  # the chronon's i
    v0 = REV @ S8
    w, vecs = np.linalg.eigh(v0)
    basis = vecs[:, np.isclose(w, 1)]
    z = np.zeros((LINKS, LINKS))
    gens = []
    for a in range(SPACE):
        dv = -REV @ np.block([[G[a], z], [z, G[a]]]) @ S8 / 2       # dV/dk_a at k = 0
        g = basis.T @ dv @ basis / I
        gens.append((g + g.conj().T) / 2)
    cas = sum(g @ g for g in gens)
    ew, ev = np.linalg.eigh(cas)
    sub = ev[:, ew > 1 / 2]
    g4 = [sub.conj().T @ g @ sub for g in gens]
    sign = 1 if np.allclose(g4[0] @ g4[1] - g4[1] @ g4[0], I * g4[2]) else -1
    q4 = basis @ sub
    return [sign * q4 @ g @ q4.conj().T for g in g4], sign


@lru_cache(maxsize=1)
def spin_generators() -> tuple[np.ndarray, ...]:
    """JT_a = diag(J_L,a, T1 J_L,a T1^T) on the sixteen components."""
    jl, _ = _hand_spin(LEFT)
    t = t1()
    z = np.zeros((2 * LINKS, 2 * LINKS))
    return freeze(tuple(np.block([[j, z], [z, t @ j @ t.T]]) for j in jl))


def rest_sector_spin(G) -> tuple[list[np.ndarray], int]:
    """One hand's spin generators restricted to the rest sector (u, -u)/sqrt2, u on the four forward links."""
    j8, sign = _hand_spin(G)
    b = np.vstack([np.eye(LINKS), -np.eye(LINKS)]) / math.sqrt(2)
    return [b.T @ j @ b for j in j8], sign


def _eig_unitary(u: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Orthonormal eigenvectors of a unitary (a generic Hermitian combination) and its eigenphases."""
    I = alphabet.i()  # the chronon's i
    h = (u + u.conj().T) / 2 + math.sqrt(2) * (u - u.conj().T) / (2 * I)
    _, v = np.linalg.eigh(h)
    lam = np.einsum("ia,ij,ja->a", v.conj(), u, v)
    return np.angle(lam), v


def _omegas(q, m: float) -> tuple[float, float]:
    """The two positive-energy spin-1/2 bands: cos w = cos m prod cos q_a; cos t = cos m cos phi_t,
    cos 2 phi_t = prod cos 2 q_a."""
    q = np.asarray(q, dtype=float)
    pw = math.acos(max(-1.0, min(1.0, float(np.prod(np.cos(q))))))
    pt = math.acos(max(-1.0, min(1.0, float(np.prod(np.cos(2 * q)))))) / 2
    return math.acos(math.cos(m) * math.cos(pw)), math.acos(math.cos(m) * math.cos(pt))


def _octet_projector(q, m: float, tol: float = 1e-7) -> np.ndarray:
    I = alphabet.i()  # the chronon's i
    ph, v = _eig_unitary(pair_step(q, m))
    ow, ot = _omegas(q, m)
    use = (np.abs(np.exp(I * ph) - np.exp(-I * ow)) < tol) | (np.abs(np.exp(I * ph) - np.exp(-I * ot)) < tol)
    return v[:, use] @ v[:, use].conj().T


def spin_up_at_rest(m: float, split_eps: float = 0.05) -> np.ndarray:
    """A positive-energy spin-up state at rest of the w-type doublet (told from the t-type along a generic direction)."""
    I = alphabet.i()  # the chronon's i
    ph, v = _eig_unitary(pair_step(np.zeros(SPACE), m))
    sel = np.abs(np.exp(I * ph) - np.exp(-I * m)) < 1e-8
    basis, _ = np.linalg.qr(v[:, sel])
    jz = basis.conj().T @ spin_generators()[2] @ basis
    ev, ef = np.linalg.eigh((jz + jz.conj().T) / 2)
    up = basis @ ef[:, ev > 1 / 4]   # number: halfway between S_z = 0 and 1/2: the selection holds -1/2, -1/2, 0, 1/2, 1/2, and its 0 comes out of the solver with either sign
    direction = np.array([1, 2, 3])
    qg = split_eps * direction / np.linalg.norm(direction)
    ph_q, v_q = _eig_unitary(pair_step(qg, m))
    ow, _ = _omegas(qg, m)
    isw = np.abs(np.exp(I * ph_q) - np.exp(-I * ow)) < 1e-9
    pw = v_q[:, isw] @ v_q[:, isw].conj().T
    mx = up.conj().T @ pw @ up
    _, f2 = np.linalg.eigh((mx + mx.conj().T) / 2)
    return up @ f2[:, -1]


def _substeps(q) -> list[tuple[int, np.ndarray, np.ndarray]]:
    """(axis a, alpha_a = -i G_a, O_s) for the twelve sub-steps: O_s maps psi(q) to the group's state before s."""
    I = alphabet.i()  # the chronon's i
    s16 = np.kron(np.eye(HANDS), S8)
    out = []
    for sl, G, order in GROUPS:
        o = s16[sl, :].astype(complex)
        for a in order:
            out.append((a, -I * G[a], o.copy()))
            o = _f(a, q, G) @ o
    return out


def link_current_moment(m: float, ref: np.ndarray, fd_step: float = 1e-4) -> np.ndarray:
    """M_ba = lim (wide packet) sum_x x_b j_a(x) per tick for psi(q) = f(q) P_+(q) ref / |..|, f a real Gaussian:
    Re[i u^dag V_a d_b u + u^dag K_ba u] at q = 0, V_a = sum_s O_s^dag alpha_a O_s, K_ba = sum_s i O_s^dag alpha_a d_b O_s."""
    I = alphabet.i()  # the chronon's i
    zero = np.zeros(SPACE)
    base = _substeps(zero)
    h = 1e-6
    d_o = []
    for b in range(SPACE):
        e = np.zeros(SPACE)
        e[b] = h
        d_o.append([(p[2] - n[2]) / (2 * h) for p, n in zip(_substeps(e), _substeps(-e))])
    V = [np.zeros((4 * LINKS, 4 * LINKS), complex) for _ in range(SPACE)]
    K = np.zeros((SPACE, SPACE, 4 * LINKS, 4 * LINKS), complex)
    for i, (a, al, o) in enumerate(base):
        V[a] += o.conj().T @ al @ o
        for b in range(SPACE):
            K[b, a] += I * o.conj().T @ al @ d_o[b][i]
    u0 = ref / np.linalg.norm(ref)

    def u_of(q):
        v = _octet_projector(q, m) @ ref
        v = v / np.linalg.norm(v)
        return v * np.exp(-I * np.angle(u0.conj() @ v))

    du = []
    for b in range(SPACE):
        e = np.zeros(SPACE)
        e[b] = fd_step
        du.append((u_of(e) - u_of(-e)) / (2 * fd_step))
    return np.array([[float(np.real(I * u0.conj() @ V[a] @ du[b] + u0.conj() @ K[b, a] @ u0)) for a in range(SPACE)]
                     for b in range(SPACE)])


def gordon_ratio(m: float) -> float:
    """(sum x x j)_z tan m / (2 S_z) for the spin-up state at rest: 1 is Gordon's split with g = 2."""
    ref = spin_up_at_rest(m)
    M = link_current_moment(m, ref)
    sz = float(np.real(ref.conj() @ spin_generators()[2] @ ref))
    return (M[0, 1] - M[1, 0]) * math.tan(m) / (2 * sz)


# ---- 3. a root on the walk's components ---------------------------------------------------------------------------

@tick_cache()
def _bit_rows() -> tuple[tuple[int, ...], ...]:
    """row_t with g_t(a) = row_t . a over a year (the modem's convention, modem.demodulation.durations.link_map)."""
    w = np.asarray(tick.tick_matrix(), dtype=np.int64)
    r = np.asarray(THETA, dtype=np.int64) @ np.asarray(CARTAN, dtype=np.int64) @ w
    out = []
    for _ in range(BETH):
        out.append(tuple(int(x) for x in r))
        r = r @ w
    return freeze(tuple(out))


def link_steps(a: Root) -> list[tuple[int, int]]:
    """(link, bit) for every tick of a year."""
    return [(links.link(t), int(np.dot(row, a))) for t, row in enumerate(_bit_rows())]


def year_amplitude(a: Root) -> tuple[int, ...]:
    """u(a) = sum_t g_t e_l(t): the year's bits on each link."""
    u = [0] * LINKS
    for l, g in link_steps(a):
        u[l] += g
    return tuple(u)


@lru_cache(maxsize=1)
def screen_cross() -> tuple[np.ndarray, ...]:
    """K_a[i][j] = (s_i x s_j)_a, whole, s_i the tetrahedron's corners."""
    s = np.array(CORNERS, dtype=np.int64)
    return freeze(tuple(np.array([[int(np.cross(s[i], s[j])[a]) for j in range(LINKS)] for i in range(LINKS)])
                        for a in range(SPACE)))


def _bilinear(a: Root, form: np.ndarray) -> int:
    """sum_t x_t^T form p_t over a year (x_t the link counts before tick t, p_t = g_t e_l(t))."""
    x = np.zeros(LINKS, dtype=np.int64)
    total = 0
    for l, g in link_steps(a):
        total += int(x @ form[:, l]) * g
        x[l] += g
    return total


def sigma_from_links(a: Root) -> Fraction:
    """sigma(a) = sum_t x_t^T K_x p_t / (4 YEAR)."""
    return Fraction(_bilinear(a, screen_cross()[0]), LINKS * BETH)


def _whole(G) -> list[np.ndarray]:
    return [np.rint(g).astype(np.int64) for g in G]


def screen_turn_split() -> tuple[np.ndarray, np.ndarray]:
    """(alpha, beta) with K_a = sum_b alpha_ab L_b + sum_b beta_ab R_b (tr L_b^T L_c = 4 delta_bc)."""
    lw, rw = _whole(LEFT), _whole(RIGHT)
    K = screen_cross()
    alpha = np.array([[np.trace(lw[b].T @ K[a]) / LINKS for b in range(SPACE)] for a in range(SPACE)])
    beta = np.array([[np.trace(rw[b].T @ K[a]) / LINKS for b in range(SPACE)] for a in range(SPACE)])
    for a in range(SPACE):
        assert np.allclose(sum(alpha[a, b] * lw[b] + beta[a, b] * rw[b] for b in range(SPACE)), K[a])
    return alpha, beta


def _half_form(G, axis: int = 0) -> np.ndarray:
    """4 x (the left or right part of K_axis), whole."""
    gw = _whole(G)
    K = screen_cross()[axis]
    return sum(int(np.trace(gw[b].T @ K)) * gw[b] for b in range(SPACE))


def sigma_halves(a: Root, axis: int = 0) -> tuple[Fraction, Fraction]:
    """(sigma_L, sigma_R) along a screen axis: the left and right chronon's parts of the screen spin."""
    den = LINKS * LINKS * BETH
    return (Fraction(_bilinear(a, _half_form(LEFT, axis)), den),
            Fraction(_bilinear(a, _half_form(RIGHT, axis)), den))


def screen_frame_spins(a: Root) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
    """(S~L, S~R): each chronon's walk spin carried into the screen's axes, S~_a = 2 sigma_a (its half);
    sigma_a = (S~L_a + S~R_a)/2."""
    halves = [sigma_halves(a, axis) for axis in range(SPACE)]
    return tuple(2 * h[0] for h in halves), tuple(2 * h[1] for h in halves)


def chronon_frame() -> tuple[np.ndarray, np.ndarray]:
    """The maps from each hand's walk spin to the screen's axes: S~L = A S^L, S~R = B S^R,
    A = -alpha / (2 s_L), B = -beta / (2 s_R) (s the hands' signs of J = s (i/2) G)."""
    alpha, beta = screen_turn_split()
    return -alpha / (2 * rest_sector_spin(LEFT)[1]), -beta / (2 * rest_sector_spin(RIGHT)[1])


def root_walk_spin(a: Root, G) -> tuple[Fraction, ...]:
    """The walk's spin of one hand for the chronon psi_t = x_t + i p_t, per tick over a year:
    S_b = sum_t <psi_t| s (i/2) G_b |psi_t> / YEAR = -s sum_t x_t^T G_b p_t / YEAR."""
    _, sign = rest_sector_spin(G)
    return tuple(Fraction(-sign * _bilinear(a, g), BETH) for g in _whole(G))


# ---- 4. E9's theta and the involutions of E8 ----------------------------------------------------------------------

def theta_doublets() -> frozenset:
    """The roots with <b, theta> odd: j = 1/2 under the su(2) of E9's node."""
    th = Root(THETA)
    return frozenset(b for b in ROOTS if inner(b, th) % 2)


def theta_doublet_names() -> Counter:
    return Counter(dictionary.name(b, order=tick.order_in_use()) for b in theta_doublets())


def theta_partner_names() -> Counter:
    """(name of b, name of b - theta) for the 56 roots with <b, theta> = 1: the doublets of E9's node."""
    th = Root(THETA)
    return Counter((dictionary.name(b, order=tick.order_in_use()), dictionary.name(Root(b - th), order=tick.order_in_use())) for b in ROOTS if inner(b, th) == 1)


def involution_minus_dimensions() -> tuple[int, ...]:
    """dim of the -1 space on the 248 of exp(i pi h) for the 256 classes h in E8/2E8 (the Cartan is +1)."""
    return tuple(sorted(n for n, k in AM.half_whole_class_sizes().items() for _ in range(k)))


# ---- 5. E12's so(3) on the screen, and the chronon's half -----------------------------------------------------------

def e12_link_gram() -> np.ndarray:
    """<n_i, n_j> of E12's four null links (spacetime.null_links)."""
    ns = spacetime.null_links(12)
    return np.array([[float(spacetime.form(12, u, v)) for v in ns] for u in ns])


@lru_cache(maxsize=1)
def space_rotations() -> tuple[np.ndarray, ...]:
    """G_a = M^-1 E_a M on link coordinates, M the screen's links (rows t, x, y, z), E_a v = e_a x v on space."""
    M = np.asarray(SCREEN_LINKS, dtype=float)
    out = []
    for a in range(SPACE):
        E = np.zeros((LINKS, LINKS))
        for b in range(SPACE):
            E[1:, 1 + b] = np.cross(np.eye(SPACE)[a], np.eye(SPACE)[b])
        out.append(np.linalg.solve(M, E @ M))
    return freeze(tuple(out))


def rotation_casimir() -> np.ndarray:
    """-sum G_a^2: j(j + 1) on the link space."""
    return -sum(g @ g for g in space_rotations())


def loop_spins(a: Root) -> set[int]:
    """The j present in a root's year loop {x_t} under E12's so(3): 0 if it has a time part, 1 if a space part."""
    M = np.asarray(SCREEN_LINKS, dtype=float)
    x = np.zeros(LINKS)
    out: set[int] = set()
    for l, g in link_steps(a):
        x[l] += g
        X = M @ x
        if abs(X[0]) > 1e-9:
            out.add(0)
        if np.linalg.norm(X[1:]) > 1e-9:
            out.add(1)
    return out


def left_spin_casimir(u) -> Fraction:
    """<u| sum_a ((i/2) L_a)^2 |u> / <u|u>, exact: the left turn's Casimir on the quaternion u."""
    uw = np.asarray(u, dtype=np.int64)
    num = sum(int(uw @ (-(g @ g)) @ uw) for g in _whole(LEFT))
    return Fraction(num, LINKS * int(uw @ uw))
