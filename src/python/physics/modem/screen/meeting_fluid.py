"""The chronon gas with meetings: E9's bracket turns the chronons that meet on a holon (run 2733).

Run 2732 (modem.screen.fluid) let the chronons of the screen hop with no meeting: a free gas. Here two chronons on one holon
at one tick meet by the bracket's two-body meeting (run 2727, math.e8.bracket), now on every pair of states of g = E8, not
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

T1, T2 the two marginals, D the reading by weight. Then the tick of the screen (modem.screen.quasicrystal.Holons): a chronon on
root a hops by d(a) = k(w a) a and turns to w a; a Cartan chronon stays, its vector turned by w.

The far view: the uniform 8D gas, perturbed by e^(i K.x) with K.x = kappa . P x (P the screen part, as modem.screen.fluid):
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

from physics.math import alphabet, e8
from physics.math.counts import RANK, ROOT_COUNT
from physics.math.e8 import bracket as B
from physics.machine import tick as TK
from physics.modem import day_sums
from physics.modem.screen import fluid as FL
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
        phase = np.exp(_I * theta * ev)
        out[d] = (vec * phase[:, None, :]) @ vec.transpose(0, 2, 1)
    return freeze(out)


def unitarity_defect(theta: float) -> float:
    worst = 0.0
    for d, u in _unitaries(float(theta)).items():
        eye = np.eye(d)[None]
        worst = max(worst, float(np.abs(u.conj().transpose(0, 2, 1) @ u - eye).max()))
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
@lru_cache(maxsize=1)
def _marginal_maps() -> Mapping[int, tuple[NDArray[np.int64], NDArray[np.int64], NDArray[np.int64], NDArray[np.int64]]]:
    """Static (bb, ii, jj, flat_out) scatter indices for (T1 + T2) read by weight on each block size class."""
    out: dict[int, tuple[NDArray[np.int64], NDArray[np.int64], NDArray[np.int64], NDArray[np.int64]]] = {}
    for d, (idx, _) in _blocks().items():
        p, q = idx // DIM, idx % DIM
        pi, pj = p[:, :, None], p[:, None, :]
        qi, qj = q[:, :, None], q[:, None, :]
        cart_p = (pi >= ROOT_COUNT) & (pj >= ROOT_COUNT)
        cart_q = (qi >= ROOT_COUNT) & (qj >= ROOT_COUNT)
        m1 = (qi == qj) & ((pi == pj) | cart_p)
        m2 = (pi == pj) & ((qi == qj) | cart_q)
        b1, i1, j1 = np.nonzero(m1)
        r1 = np.broadcast_to(pi, m1.shape)[b1, i1, j1]
        c1 = np.broadcast_to(pj, m1.shape)[b1, i1, j1]
        b2, i2, j2 = np.nonzero(m2)
        r2 = np.broadcast_to(qi, m2.shape)[b2, i2, j2]
        c2 = np.broadcast_to(qj, m2.shape)[b2, i2, j2]
        bb = np.concatenate([b1, b2])
        ii = np.concatenate([i1, i2])
        jj = np.concatenate([j1, j2])
        flat_out = np.concatenate([r1, r2]) * DIM + np.concatenate([c1, c2])
        out[d] = (bb, ii, jj, flat_out)
    return freeze(out)


def _marginals(d: int, live_idx: NDArray[np.int64], y: NDArray[np.complex128], out_flat: NDArray[np.complex128]) -> None:
    """out_flat += (T1 Y + T2 Y) read by weight using static marginal maps for block indices `live_idx`."""
    nb = len(_blocks()[d][0])
    bb, ii, jj, flat_out = _marginal_maps()[d]
    remap = np.full(nb, -1, dtype=np.int64)
    remap[live_idx] = np.arange(len(live_idx), dtype=np.int64)
    yb = remap[bb]
    keep = yb >= 0
    if not keep.any():
        return
    vals = y[yb[keep], ii[keep], jj[keep]]
    fo = flat_out[keep]
    out_flat += (
        np.bincount(fo, weights=vals.real, minlength=DIM * DIM)
        + _I * np.bincount(fo, weights=vals.imag, minlength=DIM * DIM)
    )


def _is_weight_diagonal(s: NDArray[Any]) -> bool:
    """True when s vanishes outside the 240 root diagonals and the 8 x 8 Cartan block."""
    if s.shape != (DIM, DIM):
        return False
    r = s[:ROOT_COUNT, :ROOT_COUNT]
    return (
        not np.any(s[:ROOT_COUNT, ROOT_COUNT:])
        and not np.any(s[ROOT_COUNT:, :ROOT_COUNT])
        and int(np.count_nonzero(r)) == int(np.count_nonzero(np.diag(r)))
    )


@lru_cache(maxsize=1)
def _weight_maps() -> Mapping[str, Any]:
    """Static E8 weight-block maps separating pure-root classes (1, 2, 14) from Cartan-bearing ones (72, 304)."""
    blks = _blocks()
    d1, d2, d14, d72, d304 = sorted(blks)
    p1 = blks[d1][0][:, 0] // DIM

    p2, q2 = blks[d2][0] // DIM, blks[d2][0] % DIM
    a2 = np.zeros((ROOT_COUNT, ROOT_COUNT), dtype=float)
    a2[p2, q2] = 1.0

    p14, q14 = blks[d14][0] // DIM, blks[d14][0] % DIM
    a14 = np.zeros((ROOT_COUNT, ROOT_COUNT), dtype=float)
    a14[p14, q14] = 1.0
    m14_t = np.zeros((ROOT_COUNT, len(p14)), dtype=float)
    m14_t[p14, np.arange(len(p14))[:, None]] = 1.0

    idx72 = blks[d72][0]
    p72, q72 = idx72 // DIM, idx72 % DIM
    nb72 = len(idx72)
    r72_pos = np.nonzero((p72 < ROOT_COUNT) & (q72 < ROOT_COUNT))[1].reshape(nb72, -1)
    r72 = int(r72_pos.shape[1])
    p72_pos = np.empty((nb72, RANK), dtype=np.int64)
    q72_pos = np.empty((nb72, RANK), dtype=np.int64)
    for b in range(nb72):
        cp = np.nonzero(p72[b] >= ROOT_COUNT)[0]
        p72_pos[b] = cp[np.argsort(p72[b, cp])]
        cq = np.nonzero(q72[b] >= ROOT_COUNT)[0]
        q72_pos[b] = cq[np.argsort(q72[b, cq])]
    perm72 = np.concatenate([r72_pos, p72_pos, q72_pos], axis=1)
    c72 = q72[np.arange(nb72), p72_pos[:, 0]]
    rp72 = np.take_along_axis(p72, r72_pos, axis=1)
    rq72 = np.take_along_axis(q72, r72_pos, axis=1)
    cols_r = np.arange(nb72 * r72)
    s72_r = sp.csr_matrix(
        (np.ones(2 * nb72 * r72), (np.concatenate([rp72.ravel(), rq72.ravel()]), np.concatenate([cols_r, cols_r]))),
        shape=(ROOT_COUNT, nb72 * r72),
    )
    r72_in = sp.csr_matrix((np.ones(nb72 * r72), (cols_r, rp72.ravel())), shape=(nb72 * r72, ROOT_COUNT))
    flat72_pp = (rp72[:, :, None] * ROOT_COUNT + rp72[:, None, :]).ravel()
    flat72_qp = (rq72[:, :, None] * ROOT_COUNT + rp72[:, None, :]).ravel()
    flat72_cp = (c72[:, None] * ROOT_COUNT + rp72).ravel()
    flat72_pc = (rp72 * ROOT_COUNT + c72[:, None]).ravel()
    flat72_qc = (rq72 * ROOT_COUNT + c72[:, None]).ravel()

    idx304 = blks[d304][0][0]
    p304, q304 = idx304 // DIM, idx304 % DIM
    r304_pos = np.nonzero((p304 < ROOT_COUNT) & (q304 < ROOT_COUNT))[0]
    c304_raw = np.nonzero((p304 >= ROOT_COUNT) & (q304 >= ROOT_COUNT))[0]
    c_key = (p304[c304_raw] - ROOT_COUNT) * RANK + (q304[c304_raw] - ROOT_COUNT)
    c304_pos = c304_raw[np.argsort(c_key)]
    perm304 = np.concatenate([r304_pos, c304_pos])

    return freeze({
        "d14": d14, "d72": d72, "d304": d304, "r72": r72,
        "p1": p1,
        "a2": a2, "d2_deg": a2.sum(axis=1),
        "p14": p14, "q14": q14, "a14": a14, "d14_deg": a14.sum(axis=1), "m14_t": m14_t,
        "perm72": perm72, "c72": c72, "rp72": rp72, "rq72": rq72,
        "s72_r": s72_r, "r72_in": r72_in,
        "flat72_pp": flat72_pp, "flat72_qp": flat72_qp, "flat72_cp": flat72_cp,
        "flat72_pc": flat72_pc, "flat72_qc": flat72_qc,
        "perm304": perm304, "rp304": p304[r304_pos], "rq304": q304[r304_pos],
    })


@lru_cache(maxsize=8)
def _theta_blocks(theta: float) -> Mapping[str, Any]:
    """Permuted theta-dependent slices of U(theta) on classes 14, 72, and 304."""
    wm = _weight_maps()
    u = _unitaries(float(theta))

    d14, d72, d304, r72 = wm["d14"], wm["d72"], wm["d304"], wm["r72"]
    n72_p = r72 + RANK
    prob14_0 = np.abs(u[d14][0]) ** 2
    a14, b14, c14 = float(prob14_0[0, 0]), float(prob14_0[0, d14 - 1]), float(prob14_0[0, 1])

    perm72 = wm["perm72"]
    u72 = np.take_along_axis(np.take_along_axis(u[d72], perm72[:, :, None], axis=1), perm72[:, None, :], axis=2)
    u72_all_r = u72[:, :, :r72]
    u72_all_p = u72[:, :, r72:n72_p]
    u72_all_q = u72[:, :, n72_p:]

    perm304 = wm["perm304"]
    u304 = u[d304][0][np.ix_(perm304, perm304)]
    u304_rr = u304[:ROOT_COUNT, :ROOT_COUNT]
    u304_rc = u304[:ROOT_COUNT, ROOT_COUNT:]
    u304_cr = u304[ROOT_COUNT:, :ROOT_COUNT]
    u304_cc = u304[ROOT_COUNT:, ROOT_COUNT:]

    u72_pr = u72_all_r[:, r72:n72_p, :]
    u72_qr = u72_all_r[:, n72_p:, :]
    u72_pp = u72_all_p[:, r72:n72_p, :]
    u72_qp = u72_all_p[:, n72_p:, :]
    u72_pq = u72_all_q[:, r72:n72_p, :]
    u72_qq = u72_all_q[:, n72_p:, :]

    return freeze({
        "k14_diag": a14 + b14 - 2 * c14,
        "k14_sum": 2 * c14,
        "u72_all_r": u72_all_r, "prob72_all_r": np.abs(u72_all_r) ** 2,
        "u72_all_p": u72_all_p, "u72_all_p_c": u72_all_p.conj(),
        "u72_all_q": u72_all_q, "u72_all_q_c": u72_all_q.conj(),
        "u72_pr": u72_pr, "u72_pr_c_flat": u72_pr.conj().transpose(0, 2, 1).reshape(-1, RANK),
        "u72_qr": u72_qr, "u72_qr_c_flat": u72_qr.conj().transpose(0, 2, 1).reshape(-1, RANK),
        "u72_pp": u72_pp, "u72_pp_ct": u72_pp.conj().transpose(0, 2, 1),
        "u72_qp": u72_qp, "u72_qp_ct": u72_qp.conj().transpose(0, 2, 1),
        "u72_pq": u72_pq, "u72_pq_ct": u72_pq.conj().transpose(0, 2, 1),
        "u72_qq": u72_qq, "u72_qq_ct": u72_qq.conj().transpose(0, 2, 1),
        "prob304_rr": np.abs(u304_rr) ** 2,
        "u304_rc": u304_rc, "u304_rc_c": u304_rc.conj(),
        "u304_cr": u304_cr, "u304_cr_ct": u304_cr.conj().T,
        "u304_cc": u304_cc, "u304_cc_ct": u304_cc.conj().T,
    })


def _bilinear_weight_diag_parts(
    f1: NDArray[Any], rho1: NDArray[Any], f2: NDArray[Any], rho2: NDArray[Any], theta: float,
) -> tuple[NDArray[np.complex128], NDArray[np.complex128]]:
    """(T1 + T2) D[U (s1 x s2) U^+] on weight-diagonal inputs s_k = diag(f_k) (+) rho_k, returning (f_out, rho_out)."""
    wm = _weight_maps()
    tb = _theta_blocks(float(theta))

    # d = 1 (scalar phase) and d = 2 (theta-independent trace)
    f_out = np.zeros(ROOT_COUNT, dtype=complex)
    p1 = wm["p1"]
    f_out[p1] += 2 * f1[p1] * f2[p1]
    a2 = wm["a2"]
    f_out += f1 * (a2 @ f2) + f2 * (a2 @ f1)

    # d = 14 (diagonal root pairs with 3-parameter |U|^2)
    a14 = wm["a14"]
    s_blk = (f1[wm["p14"]] * f2[wm["q14"]]).sum(axis=1)
    f_out += tb["k14_diag"] * (f1 * (a14 @ f2) + f2 * (a14 @ f1)) + tb["k14_sum"] * (wm["m14_t"] @ s_blk)

    # d = 72 (56 root pairs + 8 (c, H) + 8 (H, c) per root c)
    c72 = wm["c72"]
    x_r72 = f1[wm["rp72"]] * f2[wm["rq72"]]
    f1c, f2c = f1[c72], f2[c72]
    u_all_p, u_all_q = tb["u72_all_p"], tb["u72_all_q"]
    y_diag72 = (
        (tb["prob72_all_r"] @ x_r72[:, :, None])[..., 0]
        + ((u_all_p @ rho1) * tb["u72_all_p_c"]).sum(axis=2) * f2c[:, None]
        + ((u_all_q @ rho2) * tb["u72_all_q_c"]).sum(axis=2) * f1c[:, None]
    )
    r72 = wm["r72"]
    n72_p = r72 + RANK
    f_out += wm["s72_r"] @ y_diag72[:, :r72].ravel()
    f_out[c72] += y_diag72[:, r72:n72_p].sum(axis=1) + y_diag72[:, n72_p:].sum(axis=1)

    u_pr, u_qr = tb["u72_pr"], tb["u72_qr"]
    rho_out = (u_pr * x_r72[:, None, :]).transpose(1, 0, 2).reshape(RANK, -1) @ tb["u72_pr_c_flat"]
    rho_out += (u_qr * x_r72[:, None, :]).transpose(1, 0, 2).reshape(RANK, -1) @ tb["u72_qr_c_flat"]
    for u_blk, u_blk_ct, scale, rho in (
        (tb["u72_pp"], tb["u72_pp_ct"], f2c, rho1),
        (tb["u72_qp"], tb["u72_qp_ct"], f2c, rho1),
        (tb["u72_pq"], tb["u72_pq_ct"], f1c, rho2),
        (tb["u72_qq"], tb["u72_qq_ct"], f1c, rho2),
    ):
        rho_out += ((scale[:, None, None] * (u_blk @ rho)) @ u_blk_ct).sum(axis=0)

    # d = 304 (240 opposite root pairs + 64 (H, H) pairs)
    rp304, rq304 = wm["rp304"], wm["rq304"]
    x_r304 = f1[rp304] * f2[rq304]
    x_c304 = np.kron(rho1, rho2)
    u304_rc, u304_cr, u304_cc = tb["u304_rc"], tb["u304_cr"], tb["u304_cc"]
    y_diag304 = tb["prob304_rr"] @ x_r304 + ((u304_rc @ x_c304) * tb["u304_rc_c"]).sum(axis=1)
    f_out[rp304] += y_diag304
    f_out[rq304] += y_diag304
    y_cc = (u304_cr * x_r304[None, :]) @ tb["u304_cr_ct"] + u304_cc @ x_c304 @ tb["u304_cc_ct"]
    y_cc4 = y_cc.reshape(RANK, RANK, RANK, RANK)
    rho_out += np.trace(y_cc4, axis1=1, axis2=3) + np.trace(y_cc4, axis1=0, axis2=2)
    return f_out, rho_out


def _bilinear_weight_diag(
    f1: NDArray[Any], rho1: NDArray[Any], f2: NDArray[Any], rho2: NDArray[Any], theta: float,
) -> NDArray[np.complex128]:
    """Matrix form (248 x 248) of _bilinear_weight_diag_parts."""
    f_out, rho_out = _bilinear_weight_diag_parts(f1, rho1, f2, rho2, theta)
    out = np.zeros((DIM, DIM), dtype=complex)
    out[np.arange(ROOT_COUNT), np.arange(ROOT_COUNT)] = f_out
    out[ROOT_COUNT:, ROOT_COUNT:] = rho_out
    return out


def _bilinear_general(s1: NDArray[np.complex128], s2: NDArray[np.complex128], theta: float,
                      only: dict[int, NDArray[np.int64]] | None = None) -> NDArray[np.complex128]:
    """General (248 x 248) block contraction of (T1 + T2) U (s1 x s2) U^+ using static marginal scatter maps."""
    out_flat = np.zeros(DIM * DIM, dtype=complex)
    for d, u in _unitaries(float(theta)).items():
        idx = _blocks()[d][0]
        if only is not None:
            sel = only[d]
            idx, u = idx[sel], u[sel]
            if len(idx) == 0:
                continue
        else:
            sel = np.arange(len(idx), dtype=np.int64)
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
        _marginals(d, sel[live], y, out_flat)
    return out_flat.reshape(DIM, DIM)


def _bilinear(s1: NDArray[np.complex128], s2: NDArray[np.complex128], theta: float,
              only: dict[int, NDArray[np.int64]] | None = None) -> NDArray[np.complex128]:
    """(T1 + T2) U (s1 (x) s2) U^+, read by weight (248 x 248); `only` restricts each size class to some blocks."""
    if only is None and _is_weight_diagonal(s1) and _is_weight_diagonal(s2):
        return _bilinear_weight_diag(
            np.diag(s1)[:ROOT_COUNT], s1[ROOT_COUNT:, ROOT_COUNT:],
            np.diag(s2)[:ROOT_COUNT], s2[ROOT_COUNT:, ROOT_COUNT:],
            theta,
        )
    return _bilinear_general(s1, s2, theta, only)


def collide(s: State, theta: float) -> State:
    """Phi: every chronon meets one partner drawn from sigma (Boltzmann's count), read by weight after."""
    f_out, rho_out = _bilinear_weight_diag_parts(s.f, s.rho, s.f, s.rho, theta)
    den = 2 * count(s)
    return State(np.real(f_out) / den, rho_out / den)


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
    """d(a) = k(w a) a: the hop of a chronon on root a this tick (Holons's rules)."""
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
    raise NotImplementedError("eta and s in units with hbar = 1 and s in bits are not built")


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
    """(T1 + T2) D U (E_a (x) 1) U^+ / 248 - sigma_eq for the 240 root inputs at once."""
    wm = _weight_maps()
    tb = _theta_blocks(float(theta))
    out = np.zeros((NCOORD, ROOT_COUNT), dtype=complex)

    # d = 1, 2, 14: pure root pairs
    rr = out[:ROOT_COUNT, :ROOT_COUNT]
    rr += 2.0 * np.eye(ROOT_COUNT)
    rr += np.diag(wm["d2_deg"]) + wm["a2"]
    rr += tb["k14_diag"] * (np.diag(wm["d14_deg"]) + wm["a14"]) + tb["k14_sum"] * (wm["m14_t"] @ wm["m14_t"].T)

    # d = 72: root inputs (x_R) and E_c (x) I_8 (x_Q)
    c72 = wm["c72"]
    r72 = wm["r72"]
    n72_p = r72 + RANK
    prob72_all_r = tb["prob72_all_r"]
    prob72_rr_w = prob72_all_r[:, :r72, :].ravel()
    rr_flat = (
        np.bincount(wm["flat72_pp"], weights=prob72_rr_w, minlength=ROOT_COUNT * ROOT_COUNT)
        + np.bincount(wm["flat72_qp"], weights=prob72_rr_w, minlength=ROOT_COUNT * ROOT_COUNT)
        + np.bincount(wm["flat72_cp"], weights=prob72_all_r[:, r72:, :].sum(axis=1).ravel(), minlength=ROOT_COUNT * ROOT_COUNT)
    )
    prob_q_sum = (np.abs(tb["u72_all_q"]) ** 2).sum(axis=2)
    prob_q_r_w = prob_q_sum[:, :r72].ravel()
    rr_flat += (
        np.bincount(wm["flat72_pc"], weights=prob_q_r_w, minlength=ROOT_COUNT * ROOT_COUNT)
        + np.bincount(wm["flat72_qc"], weights=prob_q_r_w, minlength=ROOT_COUNT * ROOT_COUNT)
    )
    rr += rr_flat.reshape(ROOT_COUNT, ROOT_COUNT)
    rr[c72, c72] += prob_q_sum[:, r72:].sum(axis=1)

    u_pr, u_qr = tb["u72_pr"], tb["u72_qr"]
    cart72_r = (
        np.einsum("bmr,bnr->brmn", u_pr, u_pr.conj()) + np.einsum("bmr,bnr->brmn", u_qr, u_qr.conj())
    ).reshape(len(c72) * r72, RANK * RANK)
    out[ROOT_COUNT:, :] += (wm["r72_in"].T @ cart72_r).T
    u_pq, u_qq = tb["u72_pq"], tb["u72_qq"]
    out[ROOT_COUNT:, c72] += (
        (u_pq @ u_pq.conj().transpose(0, 2, 1) + u_qq @ u_qq.conj().transpose(0, 2, 1))
        .reshape(len(c72), RANK * RANK).T
    )

    # d = 304: root inputs (x_R)
    rp304, rq304 = wm["rp304"], wm["rq304"]
    prob304_rr = tb["prob304_rr"]
    rr[np.ix_(rp304, rp304)] += prob304_rr
    rr[np.ix_(rq304, rp304)] += prob304_rr
    v_cr = tb["u304_cr"].reshape(RANK, RANK, ROOT_COUNT)
    out[ROOT_COUNT:, rp304] += (
        np.einsum("mqr,nqr->mnr", v_cr, v_cr.conj()) + np.einsum("pmr,pnr->mnr", v_cr, v_cr.conj())
    ).reshape(RANK * RANK, ROOT_COUNT)

    return out / DIM - _equilibrium_vector()[:, None]


def _cartan_columns(theta: float) -> NDArray[np.complex128]:
    """(T1 + T2) D U (E_ij (x) 1) U^+ / 248 - delta_ij sigma_eq for all 64 Cartan basis inputs at once."""
    wm = _weight_maps()
    tb = _theta_blocks(float(theta))
    out = np.zeros((NCOORD, RANK * RANK), dtype=complex)

    # d = 72: only x_P = E_ij (for (H_i, c)) is nonzero
    r72 = wm["r72"]
    n72_p = r72 + RANK
    u72_all_p = tb["u72_all_p"]                                                 # (240, 72, 8)
    y72_diag = np.einsum("bki,bkj->bkij", u72_all_p, u72_all_p.conj())          # (240, 72, 8, 8)
    out[:ROOT_COUNT, :] += wm["s72_r"] @ y72_diag[:, :r72, :, :].reshape(len(wm["c72"]) * r72, RANK * RANK)
    out[wm["c72"], :] += (y72_diag[:, r72:n72_p, :, :].sum(axis=1) + y72_diag[:, n72_p:, :, :].sum(axis=1)).reshape(len(wm["c72"]), RANK * RANK)
    u72_pp, u72_qp = tb["u72_pp"], tb["u72_qp"]
    out[ROOT_COUNT:, :] += (
        np.einsum("bmi,bnj->mnij", u72_pp, u72_pp.conj()) + np.einsum("bmi,bnj->mnij", u72_qp, u72_qp.conj())
    ).reshape(RANK * RANK, RANK * RANK)

    # d = 304: only x_C = E_ij (x) I_8 is nonzero
    v_r = tb["u304_rc"].reshape(ROOT_COUNT, RANK, RANK)
    y304_r = np.einsum("rik,rjk->rij", v_r, v_r.conj()).reshape(ROOT_COUNT, RANK * RANK)
    out[wm["rp304"], :] += y304_r
    out[wm["rq304"], :] += y304_r
    v_c = tb["u304_cc"].reshape(RANK, RANK, RANK, RANK)
    out[ROOT_COUNT:, :] += (
        np.einsum("mqik,nqjk->mnij", v_c, v_c.conj()) + np.einsum("pmik,pnjk->mnij", v_c, v_c.conj())
    ).reshape(RANK * RANK, RANK * RANK)

    out /= DIM
    out[:, ::RANK + 1] -= _equilibrium_vector()[:, None]
    return out


@lru_cache(maxsize=8)
def linear_meeting(theta: float) -> NDArray[np.complex128]:
    """Phi'(sigma_eq) on the 304 coordinates: eps -> (T1 + T2) D U (eps (x) 1) U^+ / 248 - Tr(eps) sigma_eq."""
    return freeze(np.concatenate([_root_columns(theta), _cartan_columns(theta)], axis=1))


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


@lru_cache(maxsize=8)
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
    p1 = np.array(day_sums.day_vector(), dtype=float)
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
