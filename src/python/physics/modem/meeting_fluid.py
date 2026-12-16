"""The chronon gas with meetings: E9's bracket turns the chronons that meet on a holon (run 2733).

Run 2732 (modem.fluid) let the chronons of the holon net hop with no meeting: a free gas. Here two chronons on one holon
at one tick meet by the bracket's two-body meeting (run 2727, e8.bracket), now on every pair of states of g = E8, not
only on the pairs of weight nought:

    Omega = (1 / 2 h^v) sum (.|.)^-1_(mu nu) ad b_mu (x) ad b_nu
          = (1 / 60) [ <wt p, wt q>  on b_p (x) b_q   -   sum_c ad E_c (x) ad E_-c ],      U(theta) = exp(i theta Omega).

It keeps the weight wt p + wt q, so g (x) g splits into blocks by weight: one of 304 (weight nought: 240 opposite pairs,
64 Cartan pairs), 240 of 72 (a root c: 56 root pairs, (E_c, H), (H, E_c)), 2160 of 14 (norm 4), 6720 of 2 (norm 6: a
pair and its exchange), 240 of 1 (norm 8: (a, a)). In an orthonormal frame of the Hermitian form -K(theta_c x*, y) (the
roots orthonormal, the Cartan by C's Cholesky factor, C = L L^T) Omega is real symmetric, U unitary.

A chronon's one-body state sigma is read by its weight after each meeting (a body is never in two places: its edge is
read): populations f(a) on the 240 root vectors and an 8 x 8 density rho on the Cartan (weight nought: a chronon with no
edge, resting). Boltzmann's count (Stosszahlansatz): the partner is drawn from sigma, every chronon meets once a tick:

    Phi(sigma) = [T1 + T2] D[ U (sigma (x) sigma) U^+ ] / (2 Tr sigma),

T1, T2 the two marginals, D the reading by weight. Then the tick of the holon net (machine.holons.HolonNet): a chronon on
root a hops by d(a) = k(w a) a and turns to w a; a Cartan chronon stays, its vector turned by w.

The far view: the uniform 8D gas, perturbed by e^(i K.x) with K.x = kappa . P x (P the screen part, as modem.fluid):
    M(kappa) = turn o hop(kappa) o Phi'(sigma_eq),     hop(kappa): f(a) -> e^(-i kappa . P d(a)) f(a),
on 304 coordinates (240 root populations, the 64 entries of rho). Its eigenvalues are e^(-i omega) a tick.

theta: the bracket does not fix it. Every function takes it; the run reads one full turn a tick (U = exp(2 pi i Omega),
the meeting's period then the day, run 2727) and tests what must not depend on it at several values.

No Setting is read or added.
"""
from __future__ import annotations

from collections.abc import Mapping
import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from typing import Any

import numpy as np
import scipy.sparse as sp
from numpy.typing import NDArray

from physics import alphabet, e8
from physics.counts import RANK, ROOT_COUNT
from physics.e8 import bracket as B
from physics.machine import tick as TK
from physics.modem import fluid as FL
from physics.cache import freeze

DIM: int = ROOT_COUNT + RANK                          # 248
NCOORD: int = ROOT_COUNT + RANK * RANK                # 304: root populations + the Cartan's density entries
_R: NDArray[np.int64] = e8.ROOT_ARRAY
_C: NDArray[np.int64] = e8.CARTAN
_I: complex = alphabet.i()


# ------------------------------------------------------------------------------------------------- the frame
@lru_cache(maxsize=1)
def _cholesky() -> NDArray[np.float64]:
    """L with C = L L^T: the orthonormal Cartan vectors are the columns of L^-T (in the H_i)."""
    return freeze(np.linalg.cholesky(_C.astype(float)))


@lru_cache(maxsize=1)
def _frame() -> NDArray[np.float64]:
    """T: the orthonormal one-body basis in the Chevalley basis (roots as they are, Cartan by L^-T)."""
    t = np.eye(DIM)
    t[ROOT_COUNT:, ROOT_COUNT:] = np.linalg.inv(_cholesky().T)
    return freeze(t)


def _weights() -> NDArray[np.int64]:
    wt = np.zeros((DIM, RANK), dtype=np.int64)
    wt[:ROOT_COUNT] = _R
    return wt


@lru_cache(maxsize=1)
def _omega_orthonormal() -> sp.csr_matrix:
    """Omega on g (x) g (index p * 248 + q) in the orthonormal frame: (T^-1 (x) T^-1) Omega (T (x) T)."""
    a = B.ad_matrices()
    neg = np.array([e8.INDEX[e8.Root(-r)] for r in _R], dtype=np.int64)
    wt = _weights()
    diag = (wt @ _C @ wt.T).astype(float).ravel()                         # <wt p, wt q> (the Cartan part)
    om = sp.diags(diag).tocsr()
    for c in range(ROOT_COUNT):                                           # (.|.)^-1 pairs E_c with E_-c, coefficient -1
        ac = sp.csr_matrix(a[c].astype(float))
        an = sp.csr_matrix(a[neg[c]].astype(float))
        om = om - sp.kron(ac, an, format="csr")
    om = om / (2 * B.dual_coxeter_number())
    t = sp.csr_matrix(_frame())
    tinv = sp.csr_matrix(np.linalg.inv(_frame()))
    return freeze((sp.kron(tinv, tinv) @ om @ sp.kron(t, t)).tocsr())


@lru_cache(maxsize=1)
def _blocks() -> Mapping[int, tuple[NDArray[np.int64], NDArray[np.float64]]]:
    """By block size d: (index (nb, d) of pair states, Omega (nb, d, d)) for every weight block."""
    wt = _weights()
    tot = (wt[:, None, :] + wt[None, :, :]).reshape(-1, RANK)
    _, blk = np.unique(tot, axis=0, return_inverse=True)
    blk = blk.ravel()
    order = np.argsort(blk, kind="stable")
    sizes = np.bincount(blk)
    starts = np.concatenate([[0], np.cumsum(sizes)[:-1]])
    loc = np.empty(len(blk), dtype=np.int64)
    loc[order] = np.arange(len(blk)) - np.repeat(starts, sizes)
    om = _omega_orthonormal().tocoo()
    assert (blk[om.row] == blk[om.col]).all()                             # Omega keeps the weight
    out: dict[int, tuple[NDArray[np.int64], NDArray[np.float64]]] = {}
    for d in sorted(set(sizes.tolist())):
        ids = np.nonzero(sizes == d)[0]
        pos = -np.ones(len(sizes), dtype=np.int64)
        pos[ids] = np.arange(len(ids))
        idx = np.empty((len(ids), d), dtype=np.int64)
        members = order[np.isin(blk[order], ids)]
        idx[pos[blk[members]], loc[members]] = members
        mat = np.zeros((len(ids), d, d))
        keep = pos[blk[om.row]] >= 0
        mat[pos[blk[om.row[keep]]], loc[om.row[keep]], loc[om.col[keep]]] = om.data[keep]
        out[d] = (idx, mat)
    return freeze(out)


def block_census() -> dict[int, int]:
    return {d: len(v[0]) for d, v in _blocks().items()}


def symmetry_defect() -> float:
    return max(float(np.abs(m - m.transpose(0, 2, 1)).max()) for _, m in _blocks().values())


def zero_block_spectrum() -> dict[Fraction, int]:
    """Omega's eigenvalues on the weight-nought block, as fractions of 1/(2 h^v)."""
    idx, m = _blocks()[ROOT_COUNT + RANK * RANK]
    two_hv = 2 * B.dual_coxeter_number()
    out: Counter[Fraction] = Counter()
    for x in np.linalg.eigvalsh(m[0]):
        k = int(round(x * two_hv))
        assert abs(x * two_hv - k) < 1e-9
        out[Fraction(k, two_hv)] += 1
    return dict(out)


@lru_cache(maxsize=1)
def _eigen() -> Mapping[int, tuple[NDArray[np.float64], NDArray[np.float64]]]:
    return freeze({d: np.linalg.eigh((m + m.transpose(0, 2, 1)) / 2) for d, (_, m) in _blocks().items()})


@lru_cache(maxsize=8)
def _unitaries(theta: float) -> Mapping[int, NDArray[np.complex128]]:
    out = {}
    for d, (ev, vec) in _eigen().items():
        out[d] = np.einsum("bij,bj,bkj->bik", vec, np.exp(_I * theta * ev), vec)
    return freeze(out)


def unitarity_defect(theta: float) -> float:
    worst = 0.0
    for d, u in _unitaries(float(theta)).items():
        eye = np.eye(d)[None]
        worst = max(worst, float(np.abs(np.einsum("bji,bjk->bik", u.conj(), u) - eye).max()))
    return worst


# ------------------------------------------------------------------------------------------- the one-body state
class State:
    """sigma: populations f (240) on the root vectors and rho (8 x 8, Hermitian) on the orthonormal Cartan."""

    def __init__(self, f: Any, rho: Any) -> None:
        self.f = np.asarray(f, dtype=float).reshape(ROOT_COUNT)
        self.rho = np.asarray(rho, dtype=complex).reshape(RANK, RANK)

    def matrix(self) -> NDArray[np.complex128]:
        s = np.zeros((DIM, DIM), dtype=complex)
        s[np.arange(ROOT_COUNT), np.arange(ROOT_COUNT)] = self.f
        s[ROOT_COUNT:, ROOT_COUNT:] = self.rho
        return s

    @staticmethod
    def read(s: NDArray[Any]) -> "State":
        """D: the reading by weight (root populations, the Cartan block)."""
        return State(np.real(np.diag(s)[:ROOT_COUNT]), s[ROOT_COUNT:, ROOT_COUNT:])

    def vector(self) -> NDArray[np.complex128]:
        return np.concatenate([self.f.astype(complex), self.rho.ravel()])


def uniform() -> State:
    return State(np.full(ROOT_COUNT, 1 / DIM), np.eye(RANK) / DIM)


def random_state(rng: np.random.Generator) -> State:
    f = rng.random(ROOT_COUNT)
    z = rng.normal(size=(RANK, RANK)) + _I * rng.normal(size=(RANK, RANK))
    rho = z @ z.conj().T / RANK * 0.05                                         # number: a random test state's Cartan scale
    t = f.sum() + np.trace(rho).real
    return State(f / t, rho / t)


def gibbs(lam: Any) -> State:
    """sigma ~ exp(<lambda, wt>): exp(<lambda, a>) on E_a, one on each Cartan vector (weight nought)."""
    x = np.exp(_R @ _C @ np.asarray(lam, dtype=float))
    z = x.sum() + RANK
    return State(x / z, np.eye(RANK) / z)


def far_start() -> State:
    """All chronons on six roots, three and their opposites (weight sum nought), none on the Cartan."""
    f = np.zeros(ROOT_COUNT)
    picks = [0, 1, 2]
    share = 1 / (2 * len(picks))
    for i in picks:
        f[i] += share
        f[e8.INDEX[e8.Root(-_R[i])]] += share
    return State(f, np.zeros((RANK, RANK)))


def count(s: State) -> float:
    return float(s.f.sum() + np.trace(s.rho).real)


def weight(s: State) -> NDArray[np.float64]:
    return s.f @ _R


def entropy(s: State) -> float:
    p = np.concatenate([s.f, np.linalg.eigvalsh((s.rho + s.rho.conj().T) / 2)])
    p = p[p > 1e-300]
    return float(-(p * np.log(p)).sum())


def is_state(s: State, tol: float = 1e-12) -> bool:
    herm = np.abs(s.rho - s.rho.conj().T).max() < tol
    return bool(herm and s.f.min() > -tol and np.linalg.eigvalsh((s.rho + s.rho.conj().T) / 2).min() > -tol)


def distance(s: State, t: State) -> float:
    return float(max(np.abs(s.f - t.f).max(), np.abs(s.rho - t.rho).max()))


def conjugate(s: State) -> State:
    """sigma*: the complex conjugate (time reversal is antiunitary)."""
    return State(s.f, s.rho.conj())


def charge_conjugate(s: State) -> State:
    """C: E_a <-> E_-a, H -> -H (the Cartan density is unchanged: (-1) rho (-1) = rho)."""
    neg = np.array([e8.INDEX[e8.Root(-r)] for r in _R], dtype=np.int64)
    return State(s.f[neg], s.rho)


# --------------------------------------------------------------------------------------------- the meeting in a gas
def _marginals(d: int, idx: NDArray[np.int64], y: NDArray[np.complex128], out: NDArray[np.complex128]) -> None:
    """out += T1 Y + T2 Y read by weight (only entries that survive the reading are summed)."""
    p, q = idx // DIM, idx % DIM
    pi, pj = p[:, :, None], p[:, None, :]
    qi, qj = q[:, :, None], q[:, None, :]
    cart_p = (pi >= ROOT_COUNT) & (pj >= ROOT_COUNT)
    cart_q = (qi >= ROOT_COUNT) & (qj >= ROOT_COUNT)
    m1 = (qi == qj) & ((pi == pj) | cart_p)
    m2 = (pi == pj) & ((qi == qj) | cart_q)
    for m, a, b in ((m1, pi, pj), (m2, qi, qj)):
        bb, ii, jj = np.nonzero(m)
        np.add.at(out, (np.broadcast_to(a, m.shape)[bb, ii, jj], np.broadcast_to(b, m.shape)[bb, ii, jj]), y[bb, ii, jj])


def _bilinear(s1: NDArray[np.complex128], s2: NDArray[np.complex128], theta: float,
              only: dict[int, NDArray[np.int64]] | None = None) -> NDArray[np.complex128]:
    """(T1 + T2) U (s1 (x) s2) U^+, read by weight (248 x 248); `only` restricts each size class to some blocks (those
    where s1 (x) s2 can be nonzero)."""
    out = np.zeros((DIM, DIM), dtype=complex)
    for d, u in _unitaries(float(theta)).items():
        idx = _blocks()[d][0]
        if only is not None:
            idx, u = idx[only[d]], u[only[d]]
            if len(idx) == 0:
                continue
        p, q = idx // DIM, idx % DIM
        x = s1[p[:, :, None], p[:, None, :]] * s2[q[:, :, None], q[:, None, :]]
        live = np.abs(x).reshape(len(x), -1).max(axis=1) > 0
        if not live.any():
            continue
        x, ul = x[live], u[live]
        sup = (np.abs(x).max(axis=2) > 0) | (np.abs(x).max(axis=1) > 0)        # the support of x in each block
        width = int(sup.sum(axis=1).max())
        if width < d:                                                          # y = U_J x_JJ U_J^+ on the support only
            cols = np.argsort(~sup, axis=1, kind="stable")[:, :width]
            keep = np.take_along_axis(sup, cols, axis=1)
            xs = np.take_along_axis(np.take_along_axis(x, cols[:, :, None], axis=1), cols[:, None, :], axis=2)
            xs = xs * (keep[:, :, None] & keep[:, None, :])
            us = np.take_along_axis(ul, cols[:, None, :], axis=2)
            y = us @ xs @ us.conj().transpose(0, 2, 1)
        else:
            y = ul @ x @ ul.conj().transpose(0, 2, 1)
        _marginals(d, idx[live], y, out)
    return out


def collide(s: State, theta: float) -> State:
    """Phi: every chronon meets one partner drawn from sigma (Boltzmann's count), read by weight after."""
    m = s.matrix()
    return State.read(_bilinear(m, m, theta) / (2 * count(s)))


@lru_cache(maxsize=1)
def turn_permutation() -> NDArray[np.int64]:
    return freeze(FL.ring_step())


@lru_cache(maxsize=1)
def _cartan_turn() -> NDArray[np.float64]:
    """w on the orthonormal Cartan: L^T w L^-T."""
    lc = _cholesky()
    return freeze(lc.T @ TK.tick_matrix().astype(float) @ np.linalg.inv(lc.T))


def turn(s: State) -> State:
    f = np.empty(ROOT_COUNT)
    f[turn_permutation()] = s.f
    mw = _cartan_turn()
    return State(f, mw @ s.rho @ mw.T)


def tick(s: State, theta: float) -> State:
    """One tick of a homogeneous gas: the meetings, then the turn (the hop moves nothing of a uniform gas)."""
    return turn(collide(s, theta))


def screen_turn_degrees() -> float:
    P = FL._parts()[0]
    r = P @ TK.tick_matrix() @ np.linalg.pinv(P)
    return float(np.degrees(np.arctan2(r[1, 0], r[0, 0])))


# ------------------------------------------------------------------------------------------------- the far view
def hop_vectors(rule: str) -> NDArray[np.int64]:
    """d(a) = k(w a) a: the hop of a chronon on root a this tick (HolonNet's rules)."""
    return FL.bits(rule)[:, None] * _R


def velocities(rule: str) -> NDArray[np.float64]:
    """The screen part of the hop, per tick (Cartan chronons rest)."""
    return FL.screen_part(hop_vectors(rule))


def front_speed(rule: str) -> float:
    return float(np.linalg.norm(velocities(rule), axis=1).max())


def far_view(s: State, rule: str) -> tuple[float, NDArray[np.float64], NDArray[np.float64]]:
    """(rho, j, Pi) of a homogeneous gas: the count, the current and the momentum flux of the hop."""
    v = velocities(rule)
    return count(s), s.f @ v, np.einsum("a,ai,aj->ij", s.f, v, v)


def screen_momentum(s: State) -> NDArray[np.float64]:
    """g = sum sigma(a) P a: the screen part of the weight the meetings keep."""
    return FL.screen_part(weight(s))


def screen_direction(i: int) -> NDArray[np.float64]:
    """lambda with <lambda, a> = (P a)_i for every a: a weight's chemical potential along a screen axis."""
    P = FL._parts()[0]
    return np.linalg.solve(_C.astype(float), P[i])


def rest_stress_eigenvalues(rule: str) -> tuple[float, float]:
    rho, _, Pi = far_view(uniform(), rule)
    ev = np.sort(np.linalg.eigvalsh(Pi / rho))[::-1]
    return float(ev[0]), float(ev[1])


def stress_axis(rule: str, axis: int = 0) -> NDArray[np.float64]:
    """The unit screen vector along the rest stress's larger (axis 0) or smaller (axis 1) eigenvalue."""
    rho, _, Pi = far_view(uniform(), rule)
    ev, vec = np.linalg.eigh(Pi / rho)
    return vec[:, 1 - axis]


def sound_speed(rule: str, axis: int = 0) -> float:
    """c_s^2 = dp/drho = n.Pi.n / rho (the counts' equation of state is linear in the count)."""
    return math.sqrt(rest_stress_eigenvalues(rule)[axis])


def sound_over_front(rule: str) -> tuple[float, float]:
    c = front_speed(rule)
    return sound_speed(rule, 0) / c, sound_speed(rule, 1) / c


def euler_closure(rule: str, mach: float = 0.5) -> tuple[float, float]:
    """The eigenvalues of Pi/rho - u u^T in the flowing Gibbs gas, lambda = mach x the screen direction of the faster
    stress axis (an 8D chemical potential of the weight)."""
    e = stress_axis(rule, 0)
    lam = mach * (e[0] * screen_direction(0) + e[1] * screen_direction(1))
    rho, j, Pi = far_view(gibbs(lam), rule)
    u = j / rho
    ev = np.linalg.eigvalsh(Pi / rho - np.outer(u, u))
    return float(ev[0]), float(ev[1])


def eta_over_s(rule: str) -> float:
    raise NotImplementedError("eta and s in units with hbar = k_B = 1 are not built")


# ---------------------------------------------------------------------------------------------- linear response
def count_covector() -> NDArray[np.float64]:
    n = np.zeros(NCOORD)
    n[:ROOT_COUNT] = 1
    n[ROOT_COUNT:] = np.eye(RANK).ravel()
    return n


def current_covector(rule: str) -> NDArray[np.float64]:
    j = np.zeros((2, NCOORD))
    j[:, :ROOT_COUNT] = velocities(rule).T
    return j


def _equilibrium_vector() -> NDArray[np.complex128]:
    return uniform().vector()


def _root_columns(theta: float) -> NDArray[np.complex128]:
    """(T1 + T2) D U (E_a (x) 1) U^+ for the 240 root inputs at once: E_a (x) 1 is diagonal on the pairs (a, q), so
    U (.) U^+ = sum_i u_i u_i^+ over those pairs i (u_i the column of U)."""
    out = np.zeros((NCOORD, ROOT_COUNT), dtype=complex)
    for d, u in _unitaries(float(theta)).items():
        idx = _blocks()[d][0]
        p, q = idx // DIM, idx % DIM
        prob = np.abs(u) ** 2                                                  # (block, out k, in i)
        for slot in (p, q):
            b, k, i = np.nonzero((slot[:, :, None] < ROOT_COUNT) & (p[:, None, :] < ROOT_COUNT))
            np.add.at(out, (slot[b, k], p[b, i]), prob[b, k, i])
        for b in np.nonzero((p >= ROOT_COUNT).any(axis=1))[0]:
            ins = np.nonzero(p[b] < ROOT_COUNT)[0]
            for mine, other in ((p[b], q[b]), (q[b], p[b])):
                cpos = np.nonzero(mine >= ROOT_COUNT)[0]
                for x in np.unique(other[cpos]):
                    pos = cpos[other[cpos] == x]
                    pos = pos[np.argsort(mine[pos])]
                    m = mine[pos] - ROOT_COUNT
                    amp = u[b][np.ix_(pos, ins)]                               # (Cartan m, input)
                    blk = amp[:, None, :] * amp.conj()[None, :, :]             # (m, n, input)
                    rows = ROOT_COUNT + (m[:, None] * RANK + m[None, :])
                    np.add.at(out, (np.broadcast_to(rows[:, :, None], blk.shape), np.broadcast_to(p[b][ins], blk.shape)), blk)
    return out / DIM - _equilibrium_vector()[:, None]


@lru_cache(maxsize=8)
def linear_meeting(theta: float) -> NDArray[np.complex128]:
    """Phi'(sigma_eq) on the 304 coordinates: eps -> (T1 + T2) D U (eps (x) 1) U^+ / 248 - Tr(eps) sigma_eq."""
    eye = np.eye(DIM, dtype=complex)
    slot1 = {d: idx // DIM for d, (idx, _) in _blocks().items()}
    cart = {d: np.nonzero((p >= ROOT_COUNT).any(axis=1))[0] for d, p in slot1.items()}
    cols = [_root_columns(theta)]
    for k in range(ROOT_COUNT, NCOORD):
        e = np.zeros(NCOORD, dtype=complex)
        e[k] = 1
        eps = State.__new__(State)
        eps.f, eps.rho = e[:ROOT_COUNT].real, e[ROOT_COUNT:].reshape(RANK, RANK)
        out = _bilinear(eps.matrix(), eye, theta, cart) / DIM - np.trace(eps.rho) * eye / DIM
        cols.append(np.concatenate([np.diag(out)[:ROOT_COUNT], out[ROOT_COUNT:, ROOT_COUNT:].ravel()])[:, None])
    return freeze(np.concatenate(cols, axis=1))


def linear_meeting_columns_slow(theta: float, columns: Any) -> NDArray[np.complex128]:
    """Some columns of the same, one basis input at a time through Phi's own bilinear map (a guard on the fast ones)."""
    eye = np.eye(DIM, dtype=complex)
    cols = []
    for k in columns:
        e = np.zeros(NCOORD, dtype=complex)
        e[k] = 1
        eps = State.__new__(State)
        eps.f, eps.rho = e[:ROOT_COUNT].real, e[ROOT_COUNT:].reshape(RANK, RANK)
        out = _bilinear(eps.matrix(), eye, theta) / DIM - (e[:ROOT_COUNT].sum() + np.trace(eps.rho)) * eye / DIM
        cols.append(np.concatenate([np.diag(out)[:ROOT_COUNT], out[ROOT_COUNT:, ROOT_COUNT:].ravel()]))
    return np.array(cols).T


@lru_cache(maxsize=1)
def _turn_matrix() -> NDArray[np.float64]:
    t = np.zeros((NCOORD, NCOORD))
    t[turn_permutation(), np.arange(ROOT_COUNT)] = 1
    mw = _cartan_turn()
    t[ROOT_COUNT:, ROOT_COUNT:] = np.kron(mw, mw)
    return freeze(t)


def linear_tick(kappa: Any, theta: float, rule: str) -> NDArray[np.complex128]:
    """M(kappa) = turn o hop(kappa) o Phi'(sigma_eq)."""
    phase = np.ones(NCOORD, dtype=complex)
    phase[:ROOT_COUNT] = np.exp(-_I * velocities(rule) @ np.asarray(kappa, dtype=float))
    return _turn_matrix() @ (phase[:, None] * linear_meeting(float(theta)))


def modes(kappa: Any, theta: float, rule: str) -> NDArray[np.complex128]:
    return np.linalg.eigvals(linear_tick(kappa, theta, rule))


def _slow(kappa_vec: NDArray[np.float64], theta: float, rule: str) -> tuple[NDArray[np.complex128], NDArray[np.complex128]]:
    lam, vec = np.linalg.eig(linear_tick(kappa_vec, theta, rule))
    order = np.argsort(np.abs(lam - 1))
    return lam[order], vec[:, order]


def slow_mode_summary(kappa: float, theta: float = alphabet.turn(), rule: str = "bit", n: int = 6) -> list[tuple[float, float]]:
    """(phase speed -arg(lambda)/kappa, decay (1 - |lambda|)/kappa^2) of the n modes nearest one, kappa along the
    faster stress axis."""
    lam, _ = _slow(kappa * stress_axis(rule, 0), theta, rule)
    return [(round(float(-np.angle(x) / kappa), 4), round(float((1 - abs(x)) / kappa ** 2), 4)) for x in lam[:n]]


def density_mode_speeds(kappa: float, theta: float = alphabet.turn(), rule: str = "bit") -> list[float]:
    return [s for s, _ in slow_mode_summary(kappa, theta, rule, 3)]


def relaxation_gap(theta: float) -> float:
    """1 - the largest |eigenvalue| of the linearised meeting besides the nine kept quantities: the share of a
    disturbance the meetings remove a tick (the inverse of the mean free time in ticks)."""
    ev = np.sort(np.abs(np.linalg.eigvals(linear_meeting(float(theta)))))[::-1]
    return float(1 - ev[1 + RANK])


def axis_velocity(rule: str) -> NDArray[np.float64]:
    """V = <p1 v> / sqrt(<p1^2>) at equilibrium, p1 = <a, the still line's unit>, v the screen hop: the current carried
    by the momentum along the still line, per unit of its spread."""
    p1 = _R @ _C @ still_line()
    v = velocities(rule)
    w = np.full(ROOT_COUNT, 1 / DIM)
    return (w * p1) @ v / math.sqrt((w * p1 * p1).sum())


def _overlap(vec: NDArray[np.complex128], cov: NDArray[np.float64]) -> NDArray[np.float64]:
    return np.abs(cov @ vec) / (np.linalg.norm(cov) * np.linalg.norm(vec, axis=0))


def _momentum_covector(direction8: NDArray[np.float64]) -> NDArray[np.float64]:
    m = np.zeros(NCOORD)
    m[:ROOT_COUNT] = _R @ direction8
    return m


def in_plane_shear_nu(kappa: float, theta: float, rule: str) -> float | None:
    """nu of a slow mode carrying the screen momentum transverse to kappa (kappa along the faster stress axis), or None:
    a mode within |lambda - 1| < 10 c kappa whose eigenvector overlaps that momentum by more than a half."""
    e, f = stress_axis(rule, 0), stress_axis(rule, 1)
    lam, vec = _slow(kappa * e, theta, rule)
    P = FL._parts()[0]
    cov = np.zeros(NCOORD)
    cov[:ROOT_COUNT] = (_R @ P.T) @ f
    ov = _overlap(vec, cov)
    near = np.abs(lam - 1) < 10 * front_speed(rule) * kappa
    pick = np.nonzero(near & (ov > 0.5))[0]
    return None if len(pick) == 0 else float(-math.log(abs(lam[pick[0]])) / kappa ** 2)


@lru_cache(maxsize=1)
def still_line() -> NDArray[np.float64]:
    """The tick's still line P1 (w v = v), a unit vector in the Cartan metric (root coordinates)."""
    p1 = np.array(TK.day_vector(), dtype=float)
    return freeze(p1 / math.sqrt(p1 @ _C @ p1))


def still_line_momentum(s: State) -> float:
    """sum sigma(a) <a, P1>: the weight's part along the still line (a unit vector)."""
    return float(weight(s) @ _C @ still_line())


def still_line_mode(kappa_vec: Any, theta: float, rule: str) -> complex | None:
    """The eigenvalue of M(kappa) of the slow mode carrying the momentum along the still line: among the modes within
    |lambda - 1| < 10 c kappa, the one whose eigenvector overlaps the covector <a, P1> the most (None below a half)."""
    kv = np.asarray(kappa_vec, dtype=float)
    lam, vec = _slow(kv, theta, rule)
    k = float(np.linalg.norm(kv))
    cov = _momentum_covector(_C @ still_line())
    ov = _overlap(vec, cov)
    near = np.nonzero(np.abs(lam - 1) < 10 * front_speed(rule) * k)[0]
    if len(near) == 0:
        return None
    best = near[np.argmax(ov[near])]
    return None if ov[best] < 0.5 else complex(lam[best])


def still_line_shear_nu(kappa_vec: Any, theta: float, rule: str) -> float | None:
    """nu = -ln|lambda| / kappa^2 of that mode (whether it travels is not asked here)."""
    lam = still_line_mode(kappa_vec, theta, rule)
    k = float(np.linalg.norm(np.asarray(kappa_vec, dtype=float)))
    return None if lam is None else float(-math.log(abs(lam)) / k ** 2)
