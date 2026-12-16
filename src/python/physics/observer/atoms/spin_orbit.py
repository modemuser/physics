"""Spin-orbit coupling from the package's Dirac: the Breit-Pauli terms, Hund's third rule, the fine structure (run 2741).

The package's Dirac. Near k = 0 the walk's Weyl step W(q) = exp(i qz sz/2) exp(i qy sy/2) exp(i qx sx/2)
(observer.quantum.walk.weyl_step) and its mirror W(q)^+ (the other hand), coupled by the mass meeting cos m - i sin m beta
(beta swaps the hands, as walk.mass_tick's K does), make one step U(q, m) = e^(-i H). Its generator, read off the walk,

    H(p, m) = sum_a p_a A_a + m B,    A_a = i dlog U/dp_a,  B = i dlog U/dm  at 0      (dirac_generators)

obeys Clifford's algebra {A_a, A_b} = 2 c^2 delta_ab, {A_a, B} = 0, B^2 = 1 with c = 1/2 (light at half a cube side a
tick): Dirac's Hamiltonian, E^2 = m^2 + c^2 p^2, the walk's own dispersion near k = 0 (tested against mass_tick).

The reduction (Foldy and Wouthuysen 1950). With the canonical positive-energy spinors u(p) = (E + H(p)) u_0 /
sqrt(2E(E + m)), u_0 the rest spinors (B = +1), a potential V couples p to p' = p + q through the 2 x 2 vertex

    u(p')^+ u(p) = 1 - d c^2 q^2/m^2 + i s c^2 sigma.(p' x p)/m^2 + O(p^4/m^4),   E(p) = m + c^2 p^2/(2m) - k c^4 p^4/m^3,

sigma_a = -(i/(2 c^2)) eps_abc A_b A_c on the rest spinors (rest_spin). foldy_wouthuysen computes d, s, k from the
package's matrices (1/8, 1/4, 1/8); with grad V <-> i q V(q) and lap V <-> -q^2 V(q) the electron's Hamiltonian to
order 1/c^2 is Pauli's with the Breit-Pauli terms (Bethe and Salpeter 1957, sec. 12):

    H = p^2/(2m) + V - k p^4/(m^3 c^2) + d lap V/(m^2 c^2) + s sigma.(grad V x p)/(m^2 c^2),

and for a central V, sigma.(grad V x p) = (2/r) V'(r) L.S: the spin-orbit term (2 s/(m^2 c^2)) (1/r) V' L.S. In
Hartree units (m = 1, c = 1/alpha) breit_pauli_alpha4 averages these over Schroedinger's hydrogen states.

Many electrons. H_so = sum_i zeta(r_i) l_i.s_i with zeta(r) = 2 s alpha^2 (1/r) dV/dr in the atom's own field: the
nucleus and the others' charge, (1/r) dV/dr = (Z - N_others(r))/r^3 by Gauss (N_others the other electrons' charge
inside r, from the exact-exchange field's orbitals, observer.atoms.field.hartree_fock). LEFT OUT: the two-body Breit-Pauli
terms beyond this screening (spin-other-orbit, the exchange part of spin-same-orbit, spin-spin) and core
polarization. On a subshell's modes (observer.quantum.fermions.net_modes, as observer.atoms.many_electron) l.s is diagonalized with the
repulsion; J is read on the levels.

Standard physics used: Coulomb's potential, the central field; nothing typed of Dirac's levels or of Hund's rules.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction
from functools import lru_cache
from typing import Callable, NamedTuple

import numpy as np
import scipy.sparse as sp
from scipy.linalg import expm, logm

from physics.math import alphabet
from physics import config
from physics.cache import disk_cache, freeze

BORROWED_LAWS: tuple[str, ...] = ("law_coulomb_1_over_r", "law_pauli_antisymmetry")

LETTERS = "SPDFGHI"
FW_EPS_STEPS = (2e-2, 1e-2)                  # numerics: the momenta (in m/c) of the reduction's Richardson pair
ALPHA_STEPS = (0.01, 0.02, 0.03, 0.04)       # numerics: the alphas on which a level's alpha^4 term is fitted
QUAD_POINTS = 200                            # numerics: quad's subdivisions


# ------------------------------------------------------------------------------------------------ the package's Dirac

def _pocket_step(q: np.ndarray, m: float) -> np.ndarray:
    """U(q, m) = (cos m - i sin m beta) diag(W(q), W(q)^+): the Weyl step and its mirror, the mass meeting between."""
    from physics.observer.quantum import walk
    i = alphabet.i()
    w = walk.weyl_step(q)
    z = np.zeros((2, 2), dtype=complex)
    beta = np.block([[z, np.eye(2)], [np.eye(2), z]])
    return (math.cos(m) * np.eye(4) - i * math.sin(m) * beta) @ np.block([[w, z], [z, w.conj().T]])


def _generator(q: np.ndarray, m: float) -> np.ndarray:
    """H with U = exp(-i H)."""
    return alphabet.i() * logm(_pocket_step(q, m))


@lru_cache(maxsize=None)
def _generators() -> tuple[tuple[np.ndarray, ...], np.ndarray, float]:
    h = 1e-5
    e = np.eye(3)
    A = tuple((_generator(h * e[a], 0.0) - _generator(-h * e[a], 0.0)) / (2 * h) for a in range(3))
    B = (_generator(np.zeros(3), h) - _generator(np.zeros(3), -h)) / (2 * h)
    c = math.sqrt(float(np.linalg.eigvalsh(A[0] @ A[0]).max()))
    return freeze((A, B, c))


def dirac_generators() -> tuple[list[np.ndarray], np.ndarray, float]:
    """([A_x, A_y, A_z], B, c): the package's Dirac H = sum p_a A_a + m B, read off the walk's step at q = m = 0."""
    A, B, c = _generators()
    return [a.copy() for a in A], B.copy(), c


def light_speed() -> float:
    """c of the package's Dirac, links per tick: A_a^2 = c^2."""
    return _generators()[2]


def dirac_hamiltonian(p: np.ndarray, m: float) -> np.ndarray:
    A, B, _ = _generators()
    return sum(float(p[a]) * A[a] for a in range(3)) + m * B


@lru_cache(maxsize=None)
def _rest() -> np.ndarray:
    """u_0: the two rest spinors, B = +1."""
    _, B, _ = _generators()
    e, v = np.linalg.eigh((B + B.conj().T) / 2)
    return freeze(v[:, e > 0])


def rest_spin() -> list[np.ndarray]:
    """sigma_a = u_0^+ Sigma_a u_0, Sigma_a = -(i/(2 c^2)) eps_abc A_b A_c: the spin the package's Dirac carries at rest."""
    A, _, c = _generators()
    i = alphabet.i()
    u0 = _rest()
    out = []
    for a in range(3):
        b, d = (a + 1) % 3, (a + 2) % 3
        sig = -(i / (2 * c * c)) * (A[b] @ A[d] - A[d] @ A[b])
        out.append(u0.conj().T @ sig @ u0)
    return out


def _spinor(p: np.ndarray, m: float) -> np.ndarray:
    H = dirac_hamiltonian(p, m)
    E = float(np.linalg.eigvalsh(H).max())
    u = (E * np.eye(4) + H) @ _rest()                               # norm^2 2E(E + m); taken as the matrices give it
    g, w = np.linalg.eigh(u.conj().T @ u)
    return u @ (w / np.sqrt(g)) @ w.conj().T


def _fw_at(eps: float) -> dict[str, float]:
    """The three coefficients at momenta eps m/c (m = 1), each with its O(eps^2) remainder."""
    c = light_speed()
    m = float(np.linalg.eigvalsh(dirac_hamiltonian(np.zeros(3), 1.0)).max())   # the rest energy as the matrices give it
    p, pp = np.array([eps / c, 0, 0]), np.array([0, eps / c, 0])
    M = _spinor(pp, 1.0).conj().T @ _spinor(p, 1.0)
    s = rest_spin()
    q = pp - p
    n = np.cross(pp, p)
    a0 = np.trace(M).real / 2
    a_n = sum(np.trace(s[k] @ M) / 2 * n[k] for k in range(3)) / float(n @ n)    # component along p' x p
    H0, H = dirac_hamiltonian(np.zeros(3), 1.0), dirac_hamiltonian(p, 1.0)
    e2 = float(np.linalg.eigvalsh(H @ H).max() - np.linalg.eigvalsh(H0 @ H0).max())   # E^2 - m^2: no near-equal difference
    p2 = float(p @ p)
    return {"darwin": (1 - a0) * m * m / (c * c * float(q @ q)),
            "spin_orbit": float(a_n.imag) * m * m / (c * c),
            "kinetic": -(e2 / (math.sqrt(m * m + e2) + m) - c * c * p2 / (2 * m)) * m ** 3 / (c ** 4 * p2 * p2)}


def foldy_wouthuysen() -> dict[str, float]:
    """{darwin d, spin_orbit s, kinetic k} of the reduction, from the package's Dirac (Richardson in eps: the O(eps^2)
    remainder taken out between eps and eps/2)."""
    big, small = (_fw_at(eps) for eps in FW_EPS_STEPS)
    return {key: (4 * small[key] - big[key]) / 3 for key in big}


# ------------------------------------------------------------------------------------------------ one electron

def _radial(n: int, l: int) -> Callable[[float], float]:
    """Schroedinger's hydrogen R_nl(r) (Z = 1, Hartree units), normalized numerically."""
    from scipy.integrate import quad
    from scipy.special import eval_genlaguerre
    f = lambda r: (2 * r / n) ** l * math.exp(-r / n) * eval_genlaguerre(n - l - 1, 2 * l + 1, 2 * r / n)
    norm = quad(lambda r: (f(r) * r) ** 2, 0, np.inf, limit=QUAD_POINTS)[0]
    return lambda r: f(r) / math.sqrt(norm)


def _mean(R: Callable[[float], float], g: Callable[[float], float]) -> float:
    from scipy.integrate import quad
    return quad(lambda r: R(r) ** 2 * g(r) * r * r, 0, np.inf, limit=QUAD_POINTS)[0]


def breit_pauli_alpha4(n: int, l: int, j: float, part: str | None = None) -> float:
    """The Breit-Pauli alpha^2 terms with the reduction's coefficients, averaged over hydrogen's (n, l) and j = l +- 1/2,
    in units m alpha^4 (Z = 1): mass-velocity -k <p^4> with p^4 = 4 (E - V)^2, Darwin d <lap V> = d R_n0(0)^2
    (lap V = 4 pi delta, |psi(0)|^2 = R(0)^2/(4 pi)), spin-orbit 2 s <(1/r) V'> <L.S> with (1/r) V' = 1/r^3, L.S = (j(j+1) - l(l+1) - 3/4)/2.
    part: 'kinetic', 'darwin' or 'spin_orbit' alone."""
    co = foldy_wouthuysen()
    R = _radial(n, l)
    E = -1 / (2 * n * n)
    terms = {"kinetic": -co["kinetic"] * 4 * (E * E + 2 * E * _mean(R, lambda r: 1 / r) + _mean(R, lambda r: 1 / r ** 2)),
             "darwin": co["darwin"] * (R(0.0) ** 2 if l == 0 else 0.0),     # lap V = 4 pi delta: 4 pi |psi(0)|^2 = R(0)^2
             "spin_orbit": 0.0 if l == 0 else
             2 * co["spin_orbit"] * _mean(R, lambda r: 1 / r ** 3) * (j * (j + 1) - l * (l + 1) - 0.5 * (0.5 + 1)) / 2}
    return terms[part] if part else sum(terms.values())


def alpha4_coefficient(level: Callable[[float], float]) -> float:
    """The alpha^4 coefficient of an energy E(alpha) = c2 alpha^2 + c4 alpha^4 + c6 alpha^6 + c8 alpha^8 + ..., fitted on
    ALPHA_STEPS."""
    a = np.array(ALPHA_STEPS)
    M = np.array([[x ** 2, x ** 4, x ** 6, x ** 8] for x in a])
    return float(np.linalg.solve(M, np.array([level(float(x)) for x in a]))[1])


# ------------------------------------------------------------------------------------------------ a subshell's modes

class ModeOperators(NamedTuple):
    ls: sp.csr_matrix
    lx: sp.csr_matrix
    ly: sp.csr_matrix
    lz: sp.csr_matrix
    sx: sp.csr_matrix
    sy: sp.csr_matrix
    sz: sp.csr_matrix


@lru_cache(maxsize=None)
def _mode_operators(l: int) -> ModeOperators:
    """On the subshell's modes (as observer.atoms.many_electron): sum_i l_i.s_i, and L, S, J as components."""
    from physics.observer.atoms import many_electron
    from physics.observer.quantum import fermions
    c = many_electron._operators(l)[0]
    places = 2 * l + 1
    dag = [[op.conj().T for op in row] for row in c]
    # L_z built here: on the sixteens' basis it is imaginary, and many_electron keeps only the real part of its own
    lz = sum((m * (dag[m + l][s] @ c[m + l][s]) for m in range(-l, l + 1) for s in (0, 1)),
             sp.csr_matrix(c[0][0].shape, dtype=complex))
    UP, DOWN = fermions.UP, fermions.DOWN
    i = alphabet.i()
    zero = sp.csr_matrix(c[0][0].shape, dtype=complex)
    lp = sum((math.sqrt(l * (l + 1) - m * (m + 1)) * (dag[m + 1 + l][s] @ c[m + l][s])
              for m in range(-l, l) for s in (0, 1)), zero)
    sx, sy, sz = fermions.net_spin(places)
    lx, ly = (lp + lp.conj().T) / 2, (lp - lp.conj().T) / (2 * i)
    # one-body l.s = sum over the modes of (l)_(m m') . (s)_(sigma sigma') c+_(m sigma) c_(m' sigma'):
    # l_z s_z + (l_+ s_- + l_- s_+)/2, each a one-body operator on the modes
    ls = zero
    for m in range(-l, l + 1):
        ls = ls + 0.5 * m * (dag[m + l][UP] @ c[m + l][UP] - dag[m + l][DOWN] @ c[m + l][DOWN])
    for m in range(-l, l):
        a = math.sqrt(l * (l + 1) - m * (m + 1))                          # <m+1| l_+ |m>
        ls = ls + 0.5 * a * (dag[m + 1 + l][DOWN] @ c[m + l][UP])         # l_+ s_-: m -> m+1, up -> down
        ls = ls + 0.5 * a * (dag[m + l][UP] @ c[m + 1 + l][DOWN])         # l_- s_+: m+1 -> m, down -> up
    return ModeOperators(sp.csr_matrix(ls), sp.csr_matrix(lx), sp.csr_matrix(ly), sp.csr_matrix(lz), sx, sy, sz)


def _on_states(l: int, k: int) -> tuple[np.ndarray, dict[str, np.ndarray]]:
    from physics.observer.atoms import many_electron
    B = many_electron._states(l, k)
    ops = _mode_operators(l)
    return B, {key: B.conj().T @ (op @ B) for key, op in ops._asdict().items()}


def subshell_operators(l: int, k: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """(sum_i l_i.s_i, J_x, J_y, J_z) on the k-electron states of a subshell of angular momentum l."""
    _, o = _on_states(l, k)
    return o["ls"], o["lx"] + o["sx"], o["ly"] + o["sy"], o["lz"] + o["sz"]


def time_reversed(h: np.ndarray, jy: np.ndarray) -> np.ndarray:
    """T h T^-1 with T = exp(-i pi J_y) K on the modes' states (K: complex conjugation in the occupation basis)."""
    u = expm(-alphabet.i() * alphabet.half_turn() * jy)
    return u @ h.conj() @ u.conj().T


def _quantum(x2: float) -> Fraction:
    """x from x(x + 1) = x2, a whole or half number."""
    x = (-1 + math.sqrt(1 + 4 * max(x2, 0.0))) / 2
    return Fraction(round(2 * x), 2)


def levels(l: int, k: int, f_k: dict[int, float], zeta: float) -> list[tuple[str, Fraction, float]]:
    """[(2S+1 L, J, energy)] of k electrons in the subshell: the repulsion (radial integrals F^k) and zeta sum_i l_i.s_i
    diagonalized together, one row a J level, lowest first. S and L read on each level (good to zeta/term spacing)."""
    from physics.observer.atoms import many_electron
    B, h = many_electron.repulsion(l, k, f_k)
    _, o = _on_states(l, k)
    H = h + zeta * o["ls"]
    H = (H + H.conj().T) / 2
    jx, jy, jz = o["lx"] + o["sx"], o["ly"] + o["sy"], o["lz"] + o["sz"]
    J2 = jx @ jx + jy @ jy + jz @ jz
    S2 = o["sx"] @ o["sx"] + o["sy"] @ o["sy"] + o["sz"] @ o["sz"]
    L2 = o["lx"] @ o["lx"] + o["ly"] @ o["ly"] + o["lz"] @ o["lz"]
    e, v = np.linalg.eigh(H)
    out: list[tuple[str, Fraction, float]] = []
    for idx in range(len(e)):
        if out and abs(e[idx] - out[-1][2]) < 1e-12 * (1 + abs(e[idx])) + 1e-14:
            continue
        x = v[:, idx]
        J = _quantum(float(np.vdot(x, J2 @ x).real))
        S = _quantum(float(np.vdot(x, S2 @ x).real))
        L = _quantum(float(np.vdot(x, L2 @ x).real))
        out.append((f"{int(2 * S) + 1}{LETTERS[int(L)]}", J, float(e[idx])))
    return out


# ------------------------------------------------------------------------------------------------ the atom's own field

def _field(z: int, cfg: tuple[tuple[str, int], ...]):
    from physics.observer.atoms.field import hartree_fock as X
    return X.solve(z, X.hund(dict(cfg)))


@disk_cache
def _zeta(z: int, subshell: str, cfg: tuple[tuple[str, int], ...]) -> float:
    st = _field(z, cfg)
    b = st["basis"]
    n, l = int(subshell[:-1]), "spdfg".index(subshell[-1])
    P = st["coef"][(l, 0)][:, n - l - 1] @ b.l(l)["chi"]
    rho = sum(q * Q * Q for _, _, q, Q in st["orbitals"])
    inside = lambda f: np.cumsum(f * b.w) - 0.5 * f * b.w
    others = inside(rho) - inside(P * P)                               # the other electrons' charge inside r
    alpha = float(config.get("alpha_em"))
    s = foldy_wouthuysen()["spin_orbit"]
    return float(2 * s * alpha * alpha * np.sum(P * P * (z - others) / b.r ** 3 * b.w))


def zeta(z: int, subshell: str, cfg: dict[str, int] | None = None) -> float:
    """zeta_nl = 2 s alpha^2 int P_nl^2 (Z - N_others(r))/r^3 dr, E_h: the spin-orbit strength of a subshell in the
    atom's own field (cfg: the configuration; default the one the screened field builds, observer.atoms.valence)."""
    from physics.observer.atoms import valence
    c = cfg or valence.built_configuration(z)
    return _zeta(z, subshell, tuple(sorted(c.items())))


def _open(cfg: dict[str, int]) -> list[str]:
    return [o for o, k in cfg.items() if 0 < k < 2 * (2 * "spdfg".index(o[-1]) + 1)]


def _j(J: Fraction) -> str:
    return str(J.numerator) if J.denominator == 1 else f"{J.numerator}/{J.denominator}"


def ground_levels(z: int) -> list[tuple[str, Fraction, float]]:
    """The open subshell's levels of the neutral atom (repulsion with the atom's own F^k, spin-orbit with its own zeta)."""
    from physics.observer.atoms import many_electron, valence
    cfg = valence.built_configuration(z)
    open_ = _open(cfg)
    if not open_:
        return [("1S", Fraction(0), 0.0)]
    assert len(open_) == 1, open_
    o = open_[0]
    l = "spdfg".index(o[-1])
    return levels(l, cfg[o], many_electron.slater_integrals(z, o), zeta(z, o))


def ground_level(z: int) -> tuple[str, str]:
    """(2S+1 L, J) of the neutral atom's ground level."""
    term, J, _ = ground_levels(z)[0]
    return term, _j(J)


def ground_multiplet(z: int) -> dict[Fraction, float]:
    """{J: energy} of the ground term's levels, E_h."""
    lv = ground_levels(z)
    return {J: e for t, J, e in lv if t == lv[0][0]}


def doublet(z: int, subshell: str) -> float:
    """E(j = l + 1/2) - E(j = l - 1/2) of one electron moved from the ground's outer subshell to `subshell`, E_h."""
    from physics.observer.atoms import many_electron, valence
    cfg = dict(valence.built_configuration(z))
    cfg[many_electron._outer(cfg)] -= 1
    cfg[subshell] = cfg.get(subshell, 0) + 1
    cfg = {o: k for o, k in cfg.items() if k}
    l = "spdfg".index(subshell[-1])
    lv = {J: e for _, J, e in levels(l, 1, {}, zeta(z, subshell, cfg))}
    return lv[Fraction(2 * l + 1, 2)] - lv[Fraction(2 * l - 1, 2)]


def helium_2_3p() -> dict[Fraction, float]:
    """{J: energy} of helium's 1s2p 3P from the 2p electron's spin-orbit zeta_2p l_2.s_2 in the 1s2p field: on the
    product of the two spins and the 2p's l (12 states), the triplet's levels by J, E_h."""
    i = alphabet.i()
    zt = zeta(2, "2p", {"1s": 1, "2p": 1})
    half = [np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -i], [i, 0]]) / 2, np.diag([0.5, -0.5])]
    lp = np.diag([math.sqrt(2), math.sqrt(2)], -1)                     # <m+1|l_+|m> on m = -1, 0, 1
    lv = [(lp + lp.T) / 2, (lp - lp.T) / (2 * i), np.diag([-1.0, 0.0, 1.0])]
    I2, I3 = np.eye(2), np.eye(3)
    s1 = [np.kron(np.kron(x, I2), I3) for x in half]
    s2 = [np.kron(np.kron(I2, x), I3) for x in half]
    L = [np.kron(np.kron(I2, I2), x) for x in lv]
    S = [a + b for a, b in zip(s1, s2)]
    J = [a + b for a, b in zip(L, S)]
    S2 = sum(x @ x for x in S)
    J2 = sum(x @ x for x in J)
    trip = np.linalg.eigh(S2)[1][:, np.isclose(np.linalg.eigvalsh(S2), 2)]  # S = 1
    H = trip.conj().T @ (zt * sum(a @ b for a, b in zip(L, s2))) @ trip
    e, v = np.linalg.eigh((H + H.conj().T) / 2)
    out: dict[Fraction, float] = {}
    for idx in range(len(e)):
        x = trip @ v[:, idx]
        out.setdefault(_quantum(float(np.vdot(x, J2 @ x).real)), float(e[idx]))
    return out
