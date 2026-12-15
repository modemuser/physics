# pyright: reportUnknownMemberType=false, reportUnknownArgumentType=false, reportUnknownVariableType=false, reportUnknownLambdaType=false
"""Fine structure at small mass angle and the sign of a full turn (Run 2265).

Part A sweeps the 16-component two-chirality walk (`physics.quantum.walk.mass_tick`,
projected onto its 4 positive-energy spin-1/2 bands) in the Gamma valley
(|q| < q_c) bound by the machine's spherical-cutoff lattice Green's kernel
`K_sph(q) = -pi alpha * (1/(2 lambda(q)) - cos(|q| R)/q^2) / N_s` (`R = L/2`)
using a parity-reduced octant DCT-I / DST-I Krylov solver (zero L^3 grid
allocation). By varying `m` down to `0.1` at fixed dimensionless `alpha`, it
tests whether `walk / Dirac` for the `2p_3/2 - 2p_1/2` splitting approaches 1
as `m -> 0` (following `sec^2 m`) and how `(2s_1/2 - 2p_1/2) / split` behaves
relative to continuum Dirac and continuum no-pair (Brown-Ravenhall) theory.

Part B tests cubic quarter turns `C4x`, `C4y`, `C4z` on the 8-component hop
step (without `S8`), the 8-component full tick `V_L` (with `S8`), the
16-component walk step `W(k, m)`, and a 4-component single-hand Dirac control.
It establishes which axis commutes (`C4y` uniquely), computes `R^4` (`-1` on the
quaternionic hop step alone, `+1` once `S8` couples left and right spin-1/2
factors, `-1` on the Dirac control), and separates this computed single-walker
spinor sign from the still-borrowed spin-statistics link to exchange symmetry.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
import time
import warnings
from typing import Any, Callable, cast

import numpy as np
from numpy.typing import NDArray
import scipy.fft as sfft  # type: ignore[import-untyped]
from scipy.sparse.linalg import LinearOperator, eigsh, lobpcg  # type: ignore[import-untyped]

from physics import alphabet
from physics import config
from physics.quantum import walk

# Ensure borrowed laws used by the fine-structure solver are declared honestly.
BORROWED_LAWS: tuple[str, ...] = (
    "law_coulomb_1_over_r",
    "law_electric_charges",
    "law_the_thread",
)

ComplexArray = NDArray[np.complex128]
FloatArray = NDArray[np.float64]
IntArray = NDArray[np.int64]

_T1: FloatArray = np.asarray(walk.T1(), dtype=np.float64)
_X16: FloatArray = np.block(
    [[np.zeros((8, 8), dtype=np.float64), _T1.T], [_T1, np.zeros((8, 8), dtype=np.float64)]]
)
_I4: FloatArray = np.asarray(walk.I4, dtype=np.float64)
_L_GENS: tuple[FloatArray, ...] = tuple(np.asarray(g, dtype=np.float64) for g in walk.L)
_R_GENS: tuple[FloatArray, ...] = tuple(np.asarray(g, dtype=np.float64) for g in walk.R)


# ---------------------------------------------------------------------------
# Reference spectra: exact Dirac and continuum no-pair Brown-Ravenhall
# ---------------------------------------------------------------------------


def dirac_level(n: int, j: float, alpha: float, mass: float = 1.0) -> float:
    """Exact Dirac Coulomb bound energy E_{nj} - M (negative for bound states)."""
    if n <= 0 or j <= 0.0:
        raise ValueError(f"Expected n >= 1 and j > 0, got n={n}, j={j}")
    kappa = j + 0.5
    if alpha >= kappa:
        raise ValueError(f"Supercritical coupling alpha={alpha} >= kappa={kappa}")
    delta = kappa - math.sqrt(kappa * kappa - alpha * alpha)
    e_total = mass * (1.0 + (alpha / (float(n) - delta)) ** 2) ** (-0.5)
    return float(e_total - mass)


def dirac_2p_split(alpha: float, mass: float = 1.0) -> float:
    """Exact Dirac fine-structure splitting E(2p_3/2) - E(2p_1/2) at coupling `alpha`."""
    return dirac_level(2, 1.5, alpha, mass) - dirac_level(2, 0.5, alpha, mass)


def _legendre_q(ell: int, z: FloatArray) -> FloatArray:
    """Legendre function of the second kind Q_l(z) for z > 1."""
    q0 = 0.5 * np.log((z + 1.0) / (z - 1.0))
    if ell == 0:
        return q0
    if ell == 1:
        return z * q0 - 1.0
    if ell == 2:
        return (1.5 * z * z - 0.5) * q0 - 1.5 * z
    raise ValueError(f"Unsupported orbital angular momentum ell={ell}")


def brown_ravenhall_levels(
    alpha: float,
    mass: float = 1.0,
    n_quad: int = 220,
) -> dict[str, float]:
    """Continuum no-pair Dirac (Brown-Ravenhall) s_1/2, p_1/2, p_3/2 bound levels.

    Uses radial momentum-space Gauss-Legendre quadrature on (0, inf) with exact
    Lande subtraction int_0^inf Q_0((1+u^2)/(2u)) du/u = pi^2 / 2.
    """
    p_scale = alpha * mass
    x_raw, w_raw = np.polynomial.legendre.leggauss(n_quad)
    x = np.asarray(x_raw, dtype=np.float64)
    w = np.asarray(w_raw, dtype=np.float64)
    p = p_scale * (1.0 + x) / (1.0 - x)
    dp = p_scale * (2.0 / ((1.0 - x) ** 2)) * w
    sqw = np.sqrt(dp)

    energy = np.sqrt(p * p + mass * mass)
    c_p = np.sqrt(0.5 * (energy + mass) / energy)
    s_p = np.sqrt(0.5 * (energy - mass) / energy)

    z = (p[:, None] ** 2 + p[None, :] ** 2) / (2.0 * p[:, None] * p[None, :])
    np.fill_diagonal(z, 2.0)
    w_lande = p[:, None] / p[None, :]
    q0 = _legendre_q(0, z)
    np.fill_diagonal(q0, 0.0)
    half = alphabet.half_turn()                          # pi, the half turn
    exact_int = (half**2 / 2.0) * p
    sum_off = np.sum(w_lande * q0 * dp[None, :], axis=1)
    d_diag = {0: 0.0, 1: -1.0, 2: -1.5}

    levels: dict[str, FloatArray] = {}
    for label, kappa, count in (("s12", -1, 2), ("p12", 1, 1), ("p32", -2, 1)):
        ell = kappa if kappa > 0 else -kappa - 1
        ell_p = kappa - 1 if kappa > 0 else -kappa
        kernel = (
            c_p[:, None] * c_p[None, :] * _legendre_q(ell, z)
            + s_p[:, None] * s_p[None, :] * _legendre_q(ell_p, z)
        )
        np.fill_diagonal(kernel, 0.0)
        mat = -(alpha / half) * (kernel * (sqw[:, None] * sqw[None, :]))
        diag_corr = -(alpha / half) * (
            (exact_int - sum_off) + (c_p * c_p * d_diag[ell] + s_p * s_p * d_diag[ell_p]) * dp
        )
        ham = np.diag(energy - mass) + mat + np.diag(diag_corr)
        ev = np.linalg.eigvalsh(ham)
        levels[label] = np.asarray(ev[:count], dtype=np.float64)

    e_1s = float(levels["s12"][0])
    e_2s = float(levels["s12"][1])
    e_2p12 = float(levels["p12"][0])
    e_2p32 = float(levels["p32"][0])
    sp = e_2p32 - e_2p12
    d_split = dirac_2p_split(alpha, mass)
    return {
        "e_1s": e_1s,
        "e_2s": e_2s,
        "e_2p12": e_2p12,
        "e_2p32": e_2p32,
        "split": sp,
        "dirac_split": d_split,
        "ratio_dirac": sp / d_split,
        "s_p_gap_frac": (e_2s - e_2p12) / sp,
    }


# ---------------------------------------------------------------------------
# Walk operators, mirror octant basis, and spin generators
# ---------------------------------------------------------------------------


def _v_batch(q: FloatArray, gens: tuple[FloatArray, ...], with_s8: bool = True) -> FloatArray:
    """Evaluate batched 8x8 spatial walk step V_L(q) or V_R(q) in half-lattice q = 2k."""
    c = np.cos(q)
    s = np.sin(q)
    factors = [
        c[:, a, None, None] * _I4[None, :, :] - s[:, a, None, None] * gens[a][None, :, :]
        for a in range(3)
    ]
    a_blk = factors[2] @ factors[1] @ factors[0]
    b_blk = factors[0] @ factors[1] @ factors[2]
    diag8 = np.zeros((len(q), 8, 8), dtype=np.float64)
    diag8[:, :4, :4] = a_blk
    diag8[:, 4:, 4:] = b_blk
    rev = np.asarray(walk.Rev, dtype=np.float64)
    out = rev[None, :, :] @ diag8
    if with_s8:
        s8 = np.asarray(walk.S8, dtype=np.float64)
        out = out @ s8[None, :, :]
    return out


def _u_batch(q: FloatArray, m: float) -> ComplexArray:
    """Evaluate batched 16x16 complex unitary two-chirality step U(q, m)."""
    I = alphabet.i()  # the chronon's i
    nq = len(q)
    diag16 = np.zeros((nq, 16, 16), dtype=np.float64)
    diag16[:, :8, :8] = _v_batch(q, _L_GENS, with_s8=True)
    diag16[:, 8:, 8:] = _v_batch(q, _R_GENS, with_s8=True)
    mass_op = math.cos(m) * np.eye(16, dtype=np.complex128) - I * math.sin(m) * _X16
    return mass_op[None, :, :] @ diag16


def _control_u_batch(q: FloatArray, m: float) -> ComplexArray:
    """4-component Dirac control step with full cubic symmetry (no doubler pocket)."""
    I = alphabet.i()  # the chronon's i
    s0 = np.eye(2, dtype=np.complex128)
    sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
    sy = np.array([[0.0, -I], [I, 0.0]], dtype=np.complex128)
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
    z2 = np.zeros((2, 2), dtype=np.complex128)
    al = [np.block([[s, z2], [z2, -s]]) for s in (sx, sy, sz)]
    be = np.block([[z2, s0], [s0, z2]])

    c = np.cos(q)
    s = np.sin(q)
    n_vec = np.stack(
        [s[:, 0] * c[:, 1] * c[:, 2], c[:, 0] * s[:, 1] * c[:, 2], c[:, 0] * c[:, 1] * s[:, 2]],
        axis=1,
    )
    n_norm = np.linalg.norm(n_vec, axis=1)
    cphi = np.prod(c, axis=1)
    sphi = np.sqrt(np.clip(1.0 - cphi * cphi, 0.0, 1.0))
    fallback = np.array([[0.0, 0.0, 1.0]], dtype=np.float64)
    n_hat = np.where(
        n_norm[:, None] > 1e-12,
        n_vec / np.maximum(n_norm, 1e-300)[:, None],
        fallback,
    )
    dirac_dir = sum(n_hat[:, a, None, None] * al[a][None, :, :] for a in range(3))
    u0 = cphi[:, None, None] * np.eye(4, dtype=np.complex128)[None, :, :] - I * sphi[:, None, None] * dirac_dir
    mass_op = math.cos(m) * np.eye(4, dtype=np.complex128) - I * math.sin(m) * be
    return mass_op[None, :, :] @ u0


def _solve_intertwiner(u1: ComplexArray, u2: ComplexArray, nc: int) -> tuple[float, float, ComplexArray, float]:
    """Solve D U_1(q) = U_2(q) D across a batch via SVD; return (s_min, s_2nd, D, max_comm_err).

    D is the null vector of the stacked (batch nc^2) x nc^2 matrix, a right singular vector: the reduced SVD
    (full_matrices=False) gives the same singular values and right vectors without the unused batch nc^2 square of
    left ones (run 2593: 2048 x 2048 for the 16-component walk, 1.2 s a call; now 0.13 s, the same bits)."""
    eye = np.eye(nc, dtype=np.complex128)
    mat = np.concatenate([np.kron(eye, b) - np.kron(a.T, eye) for a, b in zip(u1, u2)], axis=0)
    _, sv, vh = np.linalg.svd(mat, full_matrices=False)
    d_mat = vh[-1].conj().reshape(nc, nc, order="F")
    norm_scale = math.sqrt(abs(float(np.trace(d_mat.conj().T @ d_mat).real)) / float(nc))
    d_mat = d_mat / max(norm_scale, 1e-30)
    err = max(float(np.max(np.abs(d_mat @ a @ d_mat.conj().T - b))) for a, b in zip(u1, u2))
    return float(sv[-1]), float(sv[-2]), d_mat, err


def _spin_generators_16() -> tuple[ComplexArray, ...]:
    """Extract the 3 spin-1/2 SU(2) generators on the 16-component walk's pocket at q = 0."""
    I = alphabet.i()  # the chronon's i
    v0 = np.asarray(walk.tick([0.0, 0.0, 0.0], walk.L), dtype=np.float64)
    w_vals, vecs = np.linalg.eig(v0)
    idx = [i for i in range(8) if abs(w_vals[i] - 1.0) < 1e-8]
    q_basis, _ = np.linalg.qr(vecs[:, idx])
    h = 1e-6
    gens_raw: list[ComplexArray] = []
    for a in range(3):
        eps = [0.0, 0.0, 0.0]
        eps[a] = h
        dv = (np.asarray(walk.tick(eps, walk.L)) - np.asarray(walk.tick([-x for x in eps], walk.L))) / (2.0 * h)
        g_mat = q_basis.conj().T @ dv @ q_basis / I
        gens_raw.append(0.5 * (g_mat + g_mat.conj().T))
    cas = gens_raw[0] @ gens_raw[0] + gens_raw[1] @ gens_raw[1] + gens_raw[2] @ gens_raw[2]
    ew, ev = np.linalg.eigh(cas)
    sub = ev[:, ew > 0.5]
    g4 = [sub.conj().T @ g @ sub for g in gens_raw]
    comm = g4[0] @ g4[1] - g4[1] @ g4[0] - I * g4[2]
    sgn = 1.0 if float(np.max(np.abs(comm))) < 1e-5 else -1.0
    q4 = q_basis @ sub
    j_left = [sgn * (q4 @ g @ q4.conj().T) for g in g4]
    z8 = np.zeros((8, 8), dtype=np.complex128)
    return tuple(
        np.block([[j_left[a], z8], [z8, _T1 @ j_left[a] @ _T1.T]])
        for a in range(3)
    )


@dataclass(frozen=True)
class _MirrorContext:
    p_flat: FloatArray
    qm: FloatArray
    px: IntArray
    py: IntArray
    pz: IntArray
    x16_m: FloatArray
    groups: tuple[tuple[tuple[int, int, int], tuple[int, ...]], ...]
    j_spin: tuple[ComplexArray, ...]


_mirror_ctx_cache: _MirrorContext | None = None


def _get_mirror_context() -> _MirrorContext:
    I = alphabet.i()  # the chronon's i
    global _mirror_ctx_cache
    if _mirror_ctx_cache is not None:
        return _mirror_ctx_cache

    rng = np.random.default_rng(0)
    qs = rng.uniform(-1.3, 1.3, (8, 3))
    u_ref = _u_batch(qs, 0.5)

    def _mirror_op(diag_xyz: tuple[int, int, int]) -> FloatArray:
        rot = np.diag(np.asarray(diag_xyz, dtype=np.float64))
        _, _, d_mat, err = _solve_intertwiner(u_ref, _u_batch(qs @ rot.T, 0.5), 16)
        assert err < 1e-12, err
        phase = (np.trace(d_mat @ d_mat) / 16.0) ** 0.5
        return np.asarray((d_mat / phase).real, dtype=np.float64)

    dmx = _mirror_op((-1, 1, 1))
    dmy = _mirror_op((1, -1, 1))
    dmz = _mirror_op((1, 1, -1))

    e_p = np.ones(8, dtype=np.float64) / math.sqrt(8.0)
    e_flat = np.zeros((16, 2), dtype=np.float64)
    e_flat[:8, 0] = e_p
    e_flat[8:, 1] = e_p
    p_flat = e_flat @ e_flat.T

    u0 = _u_batch(np.zeros((1, 3), dtype=np.float64), 0.5)[0]
    u0h = u0.conj().T
    _, v0 = np.linalg.eigh(0.5 * (u0 + u0h) + 0.7 * (u0 - u0h) / (2 * I))
    e0 = -np.angle(np.diag(v0.conj().T @ u0 @ v0))
    v0 = v0[:, np.argsort(e0)]
    s5_0 = v0[:, 8:13]
    _, fv0 = np.linalg.eigh(s5_0.conj().T @ p_flat @ s5_0)
    b0 = s5_0 @ fv0[:, :4]
    if float(np.trace(b0.conj().T @ (dmx @ dmy @ dmz) @ b0).real) < 0.0:
        dmz = -dmz

    _, qm = np.linalg.eigh(dmx + 2.3 * dmy + 5.7 * dmz)
    px = np.rint(np.diag(qm.T @ dmx @ qm)).astype(np.int64)
    py = np.rint(np.diag(qm.T @ dmy @ qm)).astype(np.int64)
    pz = np.rint(np.diag(qm.T @ dmz @ qm)).astype(np.int64)
    grp_map: dict[tuple[int, int, int], list[int]] = {}
    for c in range(16):
        grp_map.setdefault((int(px[c]), int(py[c]), int(pz[c])), []).append(c)
    groups = tuple((k, tuple(v)) for k, v in grp_map.items())

    _mirror_ctx_cache = _MirrorContext(
        p_flat=p_flat,
        qm=qm,
        px=px,
        py=py,
        pz=pz,
        x16_m=qm.T @ _X16 @ qm,
        groups=groups,
        j_spin=_spin_generators_16(),
    )
    return _mirror_ctx_cache


# ---------------------------------------------------------------------------
# Part A: Octant parity-reduced momentum-ball fine-structure solver
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FineStructurePoint:
    m: float
    alpha: float
    mass_tan: float
    a_B: float
    L: int
    n_max: int
    q_cut: float
    way: str
    kernel: str
    e_1s: float
    e_2s: float
    e_2p12: float
    e_2p32: float
    walk_split: float
    dirac_split: float
    ratio_walk_dirac: float
    ratio_times_cos2: float
    s_p_gap_frac: float
    br_ratio_dirac: float
    br_s_p_gap_frac: float
    sector_spread_frac: float
    j2_2p12: float
    j2_2p32: float
    elapsed_s: float


def _j2_for_odd_modes(
    ctx: _MirrorContext,
    blocks: list[tuple[int, int, int, int, IntArray, ComplexArray, ComplexArray, FloatArray, FloatArray, FloatArray]],
    o3: IntArray,
    q_oct: FloatArray,
    sx: int,
    sy: int,
    sz: int,
    vecs_o: ComplexArray,
    n_max: int,
    L: int,
    q_cut: float,
) -> list[float]:
    """Reconstruct odd modes onto the full ball briefly to compute <J^2> for 2p_1/2 vs 2p_3/2 labeling."""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    no = len(o3)
    k_modes = vecs_o.shape[1]
    n1 = np.arange(-n_max, n_max + 1)
    n3 = np.stack(np.meshgrid(n1, n1, n1, indexing="ij"), axis=-1).reshape(-1, 3)
    q_full = cast(FloatArray, full_turn * n3 / float(L))
    keep = np.sum(q_full * q_full, axis=1) < q_cut * q_cut
    n3 = n3[keep]
    q_full = q_full[keep]
    nq = len(q_full)

    oct_map = {(int(r[0]), int(r[1]), int(r[2])): i for i, r in enumerate(o3)}
    full_to_oct = np.array(
        [oct_map[(abs(int(r[0])), abs(int(r[1])), abs(int(r[2])))] for r in n3],
        dtype=np.int64,
    )
    ex = sx * ctx.px
    ey = sy * ctx.py
    ez = sz * ctx.pz
    signs = np.ones((nq, 16), dtype=np.float64)
    signs *= np.where((n3[:, 0] < 0)[:, None], ex[None, :], 1.0)
    signs *= np.where((n3[:, 1] < 0)[:, None], ey[None, :], 1.0)
    signs *= np.where((n3[:, 2] < 0)[:, None], ez[None, :], 1.0)

    idx_map = {(int(r[0]), int(r[1]), int(r[2])): i for i, r in enumerate(n3)}
    nbr = np.full((nq, 3, 2), -1, dtype=np.int64)
    for i, r in enumerate(n3):
        x, y, z = int(r[0]), int(r[1]), int(r[2])
        nbr[i, 0, 0] = idx_map.get((x - 1, y, z), -1)
        nbr[i, 0, 1] = idx_map.get((x + 1, y, z), -1)
        nbr[i, 1, 0] = idx_map.get((x, y - 1, z), -1)
        nbr[i, 1, 1] = idx_map.get((x, y + 1, z), -1)
        nbr[i, 2, 0] = idx_map.get((x, y, z - 1), -1)
        nbr[i, 2, 1] = idx_map.get((x, y, z + 1), -1)
    dq = full_turn / float(L)

    def _d_dq(chi: ComplexArray, ax: int) -> ComplexArray:
        lo = nbr[:, ax, 0]
        hi = nbr[:, ax, 1]
        hi_val = np.where(hi[:, None] >= 0, chi[np.maximum(hi, 0)], 0.0)
        lo_val = np.where(lo[:, None] >= 0, chi[np.maximum(lo, 0)], 0.0)
        return cast(ComplexArray, (hi_val - lo_val) / (2.0 * dq))

    j2_plus: list[float] = []
    j2_minus: list[float] = []
    chi_oct = np.zeros((no, 16), dtype=np.complex128)
    for k in range(k_modes):
        v = vecs_o[:, k]
        chi_oct.fill(0.0)
        for d, s0, s1, n_d, qs_d, bs_d, _, _, _, inv_w in blocks:
            chi_oct[qs_d] = np.einsum("qcb,qb->qc", bs_d, v[s0:s1].reshape(n_d, d)) * inv_w[:, None]
        chi_m = chi_oct[full_to_oct] * signs
        chi_orig = chi_m @ ctx.qm.T
        norm2 = float(np.vdot(chi_orig, chi_orig).real)
        chi_orig = chi_orig / math.sqrt(max(norm2, 1e-30))
        dc = [_d_dq(chi_orig, ax) for ax in range(3)]
        lx = -I * (q_full[:, 1:2] * dc[2] - q_full[:, 2:3] * dc[1])
        ly = -I * (q_full[:, 2:3] * dc[0] - q_full[:, 0:1] * dc[2])
        lz = -I * (q_full[:, 0:1] * dc[1] - q_full[:, 1:2] * dc[0])
        l_vec = (lx, ly, lz)
        jp = [l_vec[a] + chi_orig @ ctx.j_spin[a].T for a in range(3)]
        jm = [l_vec[a] - chi_orig @ ctx.j_spin[a].T for a in range(3)]
        j2_plus.append(float(sum(np.vdot(x, x).real for x in jp)))
        j2_minus.append(float(sum(np.vdot(x, x).real for x in jm)))

    if (max(j2_minus) - min(j2_minus)) >= (max(j2_plus) - min(j2_plus)):
        return j2_minus
    return j2_plus


_Block = tuple[int, int, int, int, IntArray, ComplexArray, ComplexArray, FloatArray, FloatArray, FloatArray]


@dataclass(frozen=True)
class _Ball:
    """The momentum ball's octant 0 <= n_x, n_y, n_z with |q| < q_c, its walk bands and the kernel's DCT-I."""

    ctx: _MirrorContext
    a_b: float
    q_cut: float
    o3: IntArray
    q_oct: FloatArray
    sq_mult: FloatArray
    b_oct: ComplexArray
    kin_oct: FloatArray
    kf: FloatArray
    n_dct: int
    idx_int: IntArray
    idx_bnd: IntArray


def _ball(alpha: float, m: float, L: int, n_max: int, kernel: str) -> _Ball:
    """Bands of the walk on the octant (positive-energy spin-1/2 bands 9..12 in the mirror basis) and the kernel."""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    ctx = _get_mirror_context()
    g = (full_turn / 2) * alpha                          # pi alpha, pi the half turn
    mass_tan = math.tan(m)
    a_b = 1.0 / (alpha * mass_tan)
    r_cut = 0.5 * float(L)
    q_cut = min(1.1, full_turn * float(n_max) / float(L) + 1e-9)

    n1 = np.arange(0, n_max + 1, dtype=np.int64)
    o3 = np.stack(np.meshgrid(n1, n1, n1, indexing="ij"), axis=-1).reshape(-1, 3)
    q_oct = cast(FloatArray, full_turn * o3 / float(L))
    keep = np.sum(q_oct * q_oct, axis=1) < q_cut * q_cut
    o3 = o3[keep]
    q_oct = q_oct[keep]
    no = len(q_oct)
    mult = (2 ** np.sum(o3 > 0, axis=1)).astype(np.float64)
    sq_mult = np.sqrt(mult)

    b_oct = np.zeros((no, 16, 4), dtype=np.complex128)
    w_oct = np.zeros((no, 4), dtype=np.float64)
    for i in range(0, no, 5000):
        u_blk = _u_batch(q_oct[i : i + 5000], m)
        uh_blk = np.conj(np.swapaxes(u_blk, 1, 2))
        _, vecs = np.linalg.eigh(0.5 * (u_blk + uh_blk) + 0.7 * (u_blk - uh_blk) / (2 * I))
        energies = -np.angle(np.einsum("mia,mij,mja->ma", vecs.conj(), u_blk, vecs))
        order = np.argsort(energies, axis=1)
        energies = np.take_along_axis(energies, order, 1)
        vecs = np.take_along_axis(vecs, order[:, None, :], 2)
        b_blk = vecs[:, :, 9:13]
        if i == 0:
            s5 = vecs[0][:, 8:13]
            _, fv = np.linalg.eigh(s5.conj().T @ ctx.p_flat @ s5)
            b_blk[0] = s5 @ fv[:, :4]
        b_oct[i : i + 5000] = np.einsum("dc,qcb->qdb", ctx.qm.T, b_blk)
        w_oct[i : i + 5000] = energies[:, 9:13]
    kin_oct = w_oct - m

    dmax = int(np.max(o3))
    n_dct = _next_smooth_235(2 * dmax + 1)
    k1 = np.arange(0, n_dct + 1, dtype=np.int64)
    dq1 = full_turn * k1 / float(L)
    qx, qy, qz = np.meshgrid(dq1, dq1, dq1, indexing="ij")
    q2 = qx * qx + qy * qy + qz * qz
    lam = 1.0 - np.cos(qx) * np.cos(qy) * np.cos(qz)
    n_sites = float((L**3) // 4)
    k_oct = np.zeros((n_dct + 1, n_dct + 1, n_dct + 1), dtype=np.float64)
    in_ball = q2 <= (2.0 * q_cut + 1e-9) ** 2
    nz = in_ball & (q2 > 1e-14)
    if kernel == "sph":
        k_oct[nz] = -g * (1.0 / (2.0 * lam[nz]) - np.cos(np.sqrt(q2[nz]) * r_cut) / q2[nz]) / n_sites
        k_oct[0, 0, 0] = -g * (0.5 * r_cut * r_cut) / n_sites
    else:
        k_oct[nz] = -g / (2.0 * lam[nz] * n_sites)
    kf = np.asarray(sfft.dctn(k_oct, type=1, workers=1), dtype=np.float64)

    interior = (o3[:, 0] > 0) & (o3[:, 1] > 0) & (o3[:, 2] > 0)
    return _Ball(
        ctx=ctx, a_b=a_b, q_cut=q_cut, o3=o3, q_oct=q_oct, sq_mult=sq_mult, b_oct=b_oct, kin_oct=kin_oct,
        kf=kf, n_dct=n_dct, idx_int=np.flatnonzero(interior), idx_bnd=np.flatnonzero(~interior),
    )


def _sector(
    ball: _Ball, sx: int, sy: int, sz: int, way: str
) -> tuple[list[_Block], int, Callable[[ComplexArray], ComplexArray]]:
    """The Hamiltonian H = T + B^+ K B restricted to the mirror sector (s_x, s_y, s_z), as a matrix-free operator.

    The three mirrors M_a: q_a -> -q_a carry the walk into itself, D_a U(q, m) D_a^T = U(M_a q, m) with a real 16x16
    D_a (`_get_mirror_context`), and the kernel K(q - q') is even in each component of q - q' (it depends on
    cos q_a and |q|); so H commutes with the three mirrors and its states split into eight sectors. In a sector every
    one of the 16 mirror-basis components c has a definite parity e_a(c) = s_a p_a(c) along each axis, and the
    convolution with K becomes a DCT-I (e = +1) or DST-I (e = -1) along that axis on the octant alone.
    """
    ctx = ball.ctx
    o3 = ball.o3
    no = len(o3)
    n_dct = ball.n_dct
    ex, ey, ez = sx * ctx.px, sy * ctx.py, sz * ctx.pz
    allowed = np.ones((no, 16), dtype=bool)
    allowed[o3[:, 0] == 0] &= (ex[None, :] == 1)
    allowed[o3[:, 1] == 0] &= (ey[None, :] == 1)
    allowed[o3[:, 2] == 0] &= (ez[None, :] == 1)

    b_by_d: dict[int, tuple[list[int], list[ComplexArray], list[FloatArray], list[float]]] = {
        1: ([], [], [], []),
        2: ([], [], [], []),
        4: ([], [], [], []),
    }
    for qi_raw in ball.idx_bnd:
        qi = int(qi_raw)
        bp = ball.b_oct[qi][allowed[qi], :]
        ev_p, vp = np.linalg.eigh(bp.conj().T @ bp)
        kb = ev_p > 0.5
        d = int(np.sum(kb))
        if d == 0:
            continue
        ub = vp[:, kb]
        ek, uk = np.linalg.eigh(ub.conj().T @ np.diag(ball.kin_oct[qi]) @ ub)
        b_by_d[d][0].append(qi)
        b_by_d[d][1].append(ball.b_oct[qi] @ (ub @ uk))
        b_by_d[d][2].append(ek)
        b_by_d[d][3].append(float(ball.sq_mult[qi]))

    blocks: list[_Block] = []
    off_v = 0
    idx_int = ball.idx_int
    for d in (4, 2, 1):
        qp: list[IntArray] = []
        bp_l: list[ComplexArray] = []
        kp_l: list[FloatArray] = []
        wp_l: list[FloatArray] = []
        if d == 4 and len(idx_int) > 0:
            qp.append(idx_int)
            bp_l.append(ball.b_oct[idx_int])
            kp_l.append(ball.kin_oct[idx_int])
            wp_l.append(ball.sq_mult[idx_int])
        if b_by_d[d][0]:
            qp.append(np.asarray(b_by_d[d][0], dtype=np.int64))
            bp_l.append(np.stack(b_by_d[d][1]))
            kp_l.append(np.stack(b_by_d[d][2]))
            wp_l.append(np.asarray(b_by_d[d][3], dtype=np.float64))
        if not qp:
            continue
        qs_d = np.concatenate(qp)
        bs_d = np.concatenate(bp_l)
        ks_d = np.concatenate(kp_l)
        ws_d = np.concatenate(wp_l)
        n_d = len(qs_d)
        blocks.append((d, off_v, off_v + n_d * d, n_d, qs_d, bs_d, bs_d.conj(), ks_d, ws_d, 1.0 / ws_d))
        off_v += n_d * d
    dim = off_v

    grp_info: list[
        tuple[tuple[int, ...], tuple[int, int, int], tuple[int, ...], FloatArray, IntArray, tuple[IntArray, ...]]
    ] = []
    for (gpx, gpy, gpz), cs in ctx.groups:
        ep = (sx * gpx, sy * gpy, sz * gpz)
        axes_shape = tuple(n_dct + 1 if e == 1 else n_dct - 1 for e in ep)
        sl = tuple(slice(None) if e == 1 else slice(1, n_dct) for e in ep)
        off = np.array([0 if e == 1 else 1 for e in ep], dtype=np.int64)
        valid = np.ones(no, dtype=bool)
        for a in range(3):
            if ep[a] == -1:
                valid &= o3[:, a] > 0
        v_idx = np.flatnonzero(valid)
        g_idx = tuple((o3[v_idx] - off[None, :]).T)
        grp_info.append((cs, ep, axes_shape, ball.kf[sl], v_idx, g_idx))

    chi_all = np.zeros((no, 16), dtype=np.complex128)
    vchi_all = np.zeros((no, 16), dtype=np.complex128)

    def _mv(vec: ComplexArray) -> ComplexArray:
        chi_all.fill(0.0)
        for d, s0, s1, n_d, qs_d, bs_d, _, _, _, inv_w in blocks:
            a_d = vec[s0:s1].reshape(n_d, d)
            chi_all[qs_d] = np.einsum("qcb,qb->qc", bs_d, a_d) * inv_w[:, None]
        vchi_all.fill(0.0)
        for cs, ep, axes_shape, kf_sl, v_idx, g_idx in grp_info:
            g_arr = np.zeros((2,) + axes_shape, dtype=np.complex128)
            for j, c in enumerate(cs):
                g_arr[j][g_idx] = chi_all[v_idx, c]
            for ax in range(3):
                g_arr = (
                    sfft.dct(g_arr, type=1, axis=ax + 1, workers=1)
                    if ep[ax] == 1
                    else sfft.dst(g_arr, type=1, axis=ax + 1, workers=1)
                )
            g_arr = cast(ComplexArray, g_arr) * kf_sl[None, :, :, :]
            for ax in range(3):
                g_arr = (
                    sfft.idct(g_arr, type=1, axis=ax + 1, workers=1)
                    if ep[ax] == 1
                    else sfft.idst(g_arr, type=1, axis=ax + 1, workers=1)
                )
            for j, c in enumerate(cs):
                vchi_all[v_idx, c] = g_arr[j][g_idx]
        if way == "S":
            vchi_all[:] = vchi_all @ ctx.x16_m.T
        out = np.empty(dim, dtype=np.complex128)
        for d, s0, s1, n_d, qs_d, _, bsc_d, ks_d, w_d, _ in blocks:
            a_d = vec[s0:s1].reshape(n_d, d)
            out[s0:s1] = (ks_d * a_d + np.einsum("qcb,qc->qb", bsc_d, vchi_all[qs_d]) * w_d[:, None]).reshape(-1)
        return out

    return blocks, dim, _mv


def _start_vector(ball: _Ball, blocks: list[_Block], dim: int, rng: np.random.Generator) -> ComplexArray:
    """Lanczos start: hydrogen's 1s in momentum space, 1/(1 + q^2 a_B^2)^2, with a little noise."""
    I = alphabet.i()  # the chronon's i
    v0 = np.zeros(dim, dtype=np.complex128)
    for d, s0, s1, n_d, qs_d, _, _, _, _, _ in blocks:
        q2_d = np.sum(ball.q_oct[qs_d] ** 2, axis=1)
        wt = 1.0 / (1.0 + q2_d * ball.a_b * ball.a_b) ** 2
        v0[s0:s1] = np.repeat(wt, d) * (1.0 + (0.1 * I) * rng.normal(size=n_d * d))
    return v0


def solve_walk_1s(
    alpha: float,
    m: float,
    L: int,
    n_max: int,
    way: str = "V",
    tol: float = 1e-7,
    kernel: str = "sph",
) -> float:
    """E_1s of the 16-component walk alone: one mirror sector, one root, the free walk's resolvent as preconditioner.

    Two structures, each giving the same number as the full solve (`solve_walk_fine_structure(...).e_1s`, kept as the
    check; `tests/quantum/test_spin.py` compares them):

    1. The sector. H = T + B^+ K B commutes with the three mirrors M_a: q_a -> -q_a (see `_sector`), and their product
       is inversion, M_x M_y M_z = P, with eigenvalue s_x s_y s_z = (-1)^l. The 1s (l = 0) has four copies, one for
       each positive-energy band (two spin states in each of the two chiralities), and they fall one each into the four
       sectors with s_x s_y s_z = +1: (+,+,+), (-,+,-), (+,-,-), (-,-,+). So (+,+,+) holds exactly one 1s, and it is
       that sector's lowest root: one sector of eight, and of the full solve's two sectors (1s, 2s; 2p pair) only the
       first, with one root in place of two.

    2. The resolvent. The bound state solves the walk's momentum-space Schroedinger equation, Fock's form of hydrogen,

           (T(q) + E_b) a(q) = -(B^+ K B a)(q),     T(q) = omega(q) - m,     E = -E_b < 0,

       with omega(q) the band's quasi-energy (-arg of an eigenvalue of U(q, m)); so a = (T + E_b)^{-1} (-V a), and the
       free resolvent (T + E_b)^{-1}, diagonal in the band basis and positive (T >= 0), damps every q where T >> |V|.
       Used as LOBPCG's preconditioner with E_b = alpha^2 tan m / 2 (the Rydberg of the mass tan m), the iteration has
       only the Coulomb part left to resolve: about a dozen products with H against some sixty for Lanczos on the
       same sector, which must span the whole kinetic width T up to q_c^2 / (2 tan m). If LOBPCG's residual stays
       above `tol`, Lanczos on the sector finishes the job.
    """
    if way not in ("V", "S"):
        raise ValueError(f"way must be 'V' or 'S', got {way!r}")
    if kernel not in ("sph", "per"):
        raise ValueError(f"kernel must be 'sph' or 'per', got {kernel!r}")
    ball = _ball(alpha, m, L, n_max, kernel)
    blocks, dim, mv = _sector(ball, 1, 1, 1, way)
    v0 = _start_vector(ball, blocks, dim, np.random.default_rng(7))
    kin = np.concatenate([blk[7].reshape(-1) for blk in blocks])
    e_b = 0.5 * alpha * alpha * math.tan(m)
    if float(np.min(kin)) <= -e_b:
        raise ValueError("the free resolvent (T + E_b)^-1 is not positive on this ball")
    resolvent = 1.0 / (kin + e_b)

    def _mm(x: ComplexArray) -> ComplexArray:
        x2 = np.asarray(x).reshape(dim, -1)
        return np.column_stack([mv(x2[:, j]) for j in range(x2.shape[1])])

    op = LinearOperator((dim, dim), matvec=mv, matmat=_mm, dtype=np.complex128)  # type: ignore[call-arg]
    pre = LinearOperator(  # type: ignore[call-arg]
        (dim, dim),
        matvec=lambda v: np.asarray(v).reshape(-1) * resolvent,
        matmat=lambda x: np.asarray(x) * resolvent[:, None],
        dtype=np.complex128,
    )
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        lam, vec = lobpcg(op, v0.reshape(-1, 1), M=pre, largest=False, tol=tol, maxiter=100)  # type: ignore[arg-type]
    x = np.asarray(vec, dtype=np.complex128)[:, 0]
    e_1s = float(np.asarray(lam)[0])
    if float(np.linalg.norm(mv(x) - e_1s * x)) <= tol * float(np.linalg.norm(x)):
        return e_1s
    op1 = LinearOperator((dim, dim), matvec=mv, dtype=np.complex128)  # type: ignore[call-arg]
    ev = eigsh(op1, k=1, which="SA", tol=1e-5, v0=x)[0]  # type: ignore[arg-type]
    return float(np.asarray(ev)[0])


def solve_walk_fine_structure(
    alpha: float,
    m: float,
    L: int,
    n_max: int = 18,
    way: str = "V",
    all_sectors: bool = False,
    tol: float = 1e-5,
    kernel: str = "sph",
) -> FineStructurePoint:
    """Solve bound s_1/2, 2p_1/2, 2p_3/2 levels of the 16-component walk in momentum-ball octants.

    The full solve: the even sector (+,+,+) for 1s and 2s, the odd sector (+,+,-) for the 2p pair and their <J^2>
    (and, with all_sectors, the six other sectors as a check). For the 1s alone `solve_walk_1s` is the same sector
    with only its lowest root, preconditioned (16.6 s to 0.9 s at n_max = 19, run 2593); a test compares the two.
    """
    if way not in ("V", "S"):
        raise ValueError(f"way must be 'V' or 'S', got {way!r}")
    if kernel not in ("sph", "per"):
        raise ValueError(f"kernel must be 'sph' or 'per', got {kernel!r}")

    t0 = time.perf_counter()
    ball = _ball(alpha, m, L, n_max, kernel)
    ctx = ball.ctx
    mass_tan = math.tan(m)
    a_b = ball.a_b
    q_cut = ball.q_cut
    rng = np.random.default_rng(7)

    def _run_sector(sx: int, sy: int, sz: int, k_eigs: int, compute_j2: bool = False) -> tuple[FloatArray, list[float]]:
        blocks, dim, mv = _sector(ball, sx, sy, sz, way)
        v0 = _start_vector(ball, blocks, dim, rng)
        op = LinearOperator((dim, dim), matvec=mv, dtype=np.complex128)  # type: ignore[call-arg]
        ev, evec = eigsh(op, k=k_eigs, which="SA", tol=tol, v0=v0)  # type: ignore[arg-type]
        order = np.argsort(ev)
        ev = np.asarray(ev[order], dtype=np.float64)
        evec = np.asarray(evec[:, order], dtype=np.complex128)
        j2_vals = (
            _j2_for_odd_modes(ctx, blocks, ball.o3, ball.q_oct, sx, sy, sz, evec, n_max, L, q_cut)
            if compute_j2
            else []
        )
        return ev, j2_vals

    def _split_odd_j(ev_o: FloatArray, j2_o: list[float]) -> tuple[float, float, float, float]:
        idx_12 = int(np.argmin(np.asarray(j2_o)))
        idx_32 = [i for i in range(len(ev_o)) if i != idx_12]
        e12 = float(ev_o[idx_12])
        e32 = float(np.mean([ev_o[i] for i in idx_32]))
        j12 = float(j2_o[idx_12])
        j32 = float(np.mean([j2_o[i] for i in idx_32]))
        return e12, e32, j12, j32

    if all_sectors:
        ev_even_list: list[FloatArray] = []
        for sgn, mult_s in (((1, 1, 1), 1), ((-1, 1, -1), 1), ((1, -1, -1), 2)):
            ev_s, _ = _run_sector(*sgn, 2, False)
            for _ in range(mult_s):
                ev_even_list.append(ev_s)
        odd_pairs: list[tuple[float, float, float, float]] = []
        for sgn, mult_s in (((1, 1, -1), 2), ((1, -1, 1), 1), ((-1, -1, -1), 1)):
            ev_s, j2_s = _run_sector(*sgn, 3, True)
            p12, p32, j12, j32 = _split_odd_j(ev_s, j2_s)
            for _ in range(mult_s):
                odd_pairs.append((p12, p32, j12, j32))
        e_1s = float(np.mean([x[0] for x in ev_even_list]))
        e_2s = float(np.mean([x[1] for x in ev_even_list]))
        e_2p12 = float(np.mean([p[0] for p in odd_pairs]))
        e_2p32 = float(np.mean([p[1] for p in odd_pairs]))
        j2_2p12 = float(np.mean([p[2] for p in odd_pairs]))
        j2_2p32 = float(np.mean([p[3] for p in odd_pairs]))
        spread = max(
            max(p[0] for p in odd_pairs) - min(p[0] for p in odd_pairs),
            max(p[1] for p in odd_pairs) - min(p[1] for p in odd_pairs),
        )
    else:
        ev_e, _ = _run_sector(1, 1, 1, 2, False)
        ev_o, j2_o = _run_sector(1, 1, -1, 3, True)
        e_1s = float(ev_e[0])
        e_2s = float(ev_e[1])
        e_2p12, e_2p32, j2_2p12, j2_2p32 = _split_odd_j(ev_o, j2_o)
        spread = 0.0

    sp = e_2p32 - e_2p12
    d_split = dirac_2p_split(alpha, mass_tan)
    br = brown_ravenhall_levels(alpha, mass_tan)
    ratio = sp / d_split
    cos2 = math.cos(m) ** 2
    return FineStructurePoint(
        m=m,
        alpha=alpha,
        mass_tan=mass_tan,
        a_B=a_b,
        L=L,
        n_max=n_max,
        q_cut=q_cut,
        way=way,
        kernel=kernel,
        e_1s=e_1s,
        e_2s=e_2s,
        e_2p12=e_2p12,
        e_2p32=e_2p32,
        walk_split=sp,
        dirac_split=d_split,
        ratio_walk_dirac=ratio,
        ratio_times_cos2=ratio * cos2,
        s_p_gap_frac=(e_2s - e_2p12) / sp,
        br_ratio_dirac=br["ratio_dirac"],
        br_s_p_gap_frac=br["s_p_gap_frac"],
        sector_spread_frac=abs(spread / sp) if abs(sp) > 1e-18 else 0.0,
        j2_2p12=j2_2p12,
        j2_2p32=j2_2p32,
        elapsed_s=time.perf_counter() - t0,
    )


def solve_control_fine_structure(
    alpha: float,
    m: float,
    L: int,
    n_max: int = 16,
    way: str = "V",
) -> dict[str, float]:
    """Solve the 4-component Dirac control (`model_B`) in the same momentum ball and `K_sph` kernel."""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    t0 = time.perf_counter()
    g = (full_turn / 2) * alpha                          # pi alpha, pi the half turn
    mass_tan = math.tan(m)
    a_b = 1.0 / (alpha * mass_tan)
    r_cut = 0.5 * float(L)
    q_cut = min(1.1, full_turn * float(n_max) / float(L) + 1e-9)

    n1 = np.arange(-n_max, n_max + 1, dtype=np.int64)
    n3 = np.stack(np.meshgrid(n1, n1, n1, indexing="ij"), axis=-1).reshape(-1, 3)
    q_full = cast(FloatArray, full_turn * n3 / float(L))
    keep = np.sum(q_full * q_full, axis=1) < q_cut * q_cut
    n3 = n3[keep]
    q_full = q_full[keep]
    nq = len(q_full)

    u_all = _control_u_batch(q_full, m)
    uh = np.conj(np.swapaxes(u_all, 1, 2))
    _, vecs = np.linalg.eigh(0.5 * (u_all + uh) + 0.7 * (u_all - uh) / (2 * I))
    energies = -np.angle(np.einsum("mia,mij,mja->ma", vecs.conj(), u_all, vecs))
    order = np.argsort(energies, axis=1)
    energies = np.take_along_axis(energies, order, 1)
    vecs = np.take_along_axis(vecs, order[:, None, :], 2)
    b_band = vecs[:, :, 2:4]
    bc_band = b_band.conj()
    kin = energies[:, 2:4] - m

    dmax = int(np.max(np.abs(n3)))
    n_pad = _next_smooth_235(4 * dmax + 1)
    k1 = np.arange(-2 * dmax, 2 * dmax + 1, dtype=np.int64)
    dq1 = full_turn * k1 / float(L)
    qx, qy, qz = np.meshgrid(dq1, dq1, dq1, indexing="ij")
    q2 = qx * qx + qy * qy + qz * qz
    lam = 1.0 - np.cos(qx) * np.cos(qy) * np.cos(qz)
    n_sites = float((L**3) // 4)
    k_sub = np.zeros_like(lam)
    nz = (q2 <= (2.0 * q_cut + 1e-9) ** 2) & (q2 > 1e-14)
    k_sub[nz] = -g * (1.0 / (2.0 * lam[nz]) - np.cos(np.sqrt(q2[nz]) * r_cut) / q2[nz]) / n_sites
    k_sub[2 * dmax, 2 * dmax, 2 * dmax] = -g * (0.5 * r_cut * r_cut) / n_sites
    kq = np.zeros((n_pad, n_pad, n_pad), dtype=np.complex128)
    i1 = k1 % n_pad
    kq[np.ix_(i1, i1, i1)] = k_sub
    kf = sfft.fftn(kq, workers=1)  # type: ignore[arg-type]
    gi = tuple((n3 % n_pad).T)

    s0 = np.eye(2, dtype=np.complex128)
    z2 = np.zeros((2, 2), dtype=np.complex128)
    be = np.block([[z2, s0], [s0, z2]])

    def _mv(v: ComplexArray) -> ComplexArray:
        a = v.reshape(nq, 2)
        chi = np.einsum("qcb,qb->qc", b_band, a)
        g_arr = np.zeros((4, n_pad, n_pad, n_pad), dtype=np.complex128)
        for j in range(4):
            g_arr[j][gi] = chi[:, j]
        g_arr = sfft.ifftn(sfft.fftn(g_arr, axes=(1, 2, 3), workers=1) * kf[None, :, :, :], axes=(1, 2, 3), workers=1)  # type: ignore[operator]
        vc = np.empty_like(chi)
        for j in range(4):
            vc[:, j] = g_arr[j][gi]
        if way == "S":
            vc = vc @ be.T
        return (kin * a + np.einsum("qcb,qc->qb", bc_band, vc)).reshape(-1)

    q2_f = np.sum(q_full * q_full, axis=1)
    wt = np.repeat(1.0 / (1.0 + q2_f * a_b * a_b) ** 2, 2)
    v0 = wt * (1.0 + (0.1 * I) * np.random.default_rng(3).normal(size=nq * 2))
    op_b = LinearOperator((nq * 2, nq * 2), matvec=_mv, dtype=np.complex128)  # type: ignore[call-arg]
    ev, evec = eigsh(op_b, k=10, which="SA", tol=1e-5, v0=v0)  # type: ignore[arg-type]
    ord_e = np.argsort(ev)
    ev = np.asarray(ev[ord_e], dtype=np.float64)
    evec = np.asarray(evec[:, ord_e], dtype=np.complex128)

    idx_map = {(int(r[0]), int(r[1]), int(r[2])): i for i, r in enumerate(n3)}
    neg_i = np.array([idx_map[(-int(r[0]), -int(r[1]), -int(r[2]))] for r in n3], dtype=np.int64)
    parities = [
        float(np.vdot(np.einsum("qcb,qb->qc", b_band, evec[:, j].reshape(nq, 2)), np.einsum("qcb,qb->qc", b_band, evec[:, j].reshape(nq, 2))[neg_i] @ be.T).real)
        for j in range(10)
    ]
    e_even = [float(ev[j]) for j in range(10) if parities[j] > 0.0]
    e_odd = [float(ev[j]) for j in range(10) if parities[j] < 0.0]
    e_1s = float(np.mean(e_even[:2]))
    e_2s = float(np.mean(e_even[2:4]))
    e_2p12 = float(np.mean(e_odd[:2]))
    e_2p32 = float(np.mean(e_odd[2:6]))
    sp = e_2p32 - e_2p12
    d_split = dirac_2p_split(alpha, mass_tan)
    return {
        "m": m,
        "alpha": alpha,
        "L": float(L),
        "n_max": float(n_max),
        "e_1s": e_1s,
        "e_2s": e_2s,
        "e_2p12": e_2p12,
        "e_2p32": e_2p32,
        "ctrl_split": sp,
        "dirac_split": d_split,
        "ratio_ctrl_dirac": sp / d_split,
        "ratio_times_cos2": (sp / d_split) * (math.cos(m) ** 2),
        "s_p_gap_frac": (e_2s - e_2p12) / sp,
        "elapsed_s": time.perf_counter() - t0,
    }


def _next_smooth_235(n: int) -> int:
    """Return smallest integer >= n with only 2, 3, 5 prime factors (fast DCT/DST length)."""
    val = max(1, n)
    while True:
        tmp = val
        for p in (2, 3, 5):
            while tmp % p == 0:
                tmp //= p
        if tmp == 1:
            return val
        val += 1


def _choose_box(alpha: float, m: float, box_mult: float = 22.0) -> int:
    a_b = 1.0 / (alpha * math.tan(m))
    l_raw = max(64, int(round(box_mult * a_b)))
    return l_raw + (l_raw % 2)


def run_fine_structure_sweep(verbose: bool = True) -> dict[str, Any]:
    """Run the small-m fine-structure sweep across m and alpha, plus way-S and convergence controls."""
    t_start = time.perf_counter()
    eighth = alphabet.turn() / 8                         # the mass angle pi/4, an eighth of the turn
    pts: list[FineStructurePoint] = []
    masses = (eighth, 0.5, 0.3, 0.2, 0.1)

    for alpha in (0.3, 0.2):
        for m in masses:
            l_box = _choose_box(alpha, m, 22.0)
            pt = solve_walk_fine_structure(alpha, m, l_box, n_max=22, way="V", all_sectors=False)
            pts.append(pt)
            if verbose:
                print(
                    f"[Part A] m={pt.m:.4f} a={pt.alpha:.2f} L={pt.L:4d} aB={pt.a_B:5.2f} "
                    f"w/D={pt.ratio_walk_dirac:.4f} w/D*c2={pt.ratio_times_cos2:.4f} "
                    f"(2s-2p12)/sp={pt.s_p_gap_frac:+.4f} ({pt.elapsed_s:.1f}s)",
                    flush=True,
                )

    for m in (eighth, 0.5, 0.3, 0.2, 0.1):
        l_box = _choose_box(0.1, m, 22.0)
        pt = solve_walk_fine_structure(0.1, m, l_box, n_max=22, way="V", all_sectors=False)
        pts.append(pt)
        if verbose:
            print(
                f"[Part A] m={pt.m:.4f} a={pt.alpha:.2f} L={pt.L:4d} aB={pt.a_B:5.2f} "
                f"w/D={pt.ratio_walk_dirac:.4f} w/D*c2={pt.ratio_times_cos2:.4f} "
                f"(2s-2p12)/sp={pt.s_p_gap_frac:+.4f} ({pt.elapsed_s:.1f}s)",
                flush=True,
            )

    way_s_pt = solve_walk_fine_structure(0.3, 0.3, _choose_box(0.3, 0.3, 22.0), n_max=22, way="S", all_sectors=False)
    if verbose:
        print(
            f"[Part A way S] m={way_s_pt.m:.4f} a={way_s_pt.alpha:.2f} L={way_s_pt.L:4d} "
            f"w/D={way_s_pt.ratio_walk_dirac:+.4f} (2s-2p12)/sp={way_s_pt.s_p_gap_frac:+.4f} "
            f"j2=({way_s_pt.j2_2p12:.2f}, {way_s_pt.j2_2p32:.2f}) ({way_s_pt.elapsed_s:.1f}s)",
            flush=True,
        )

    cry2072_v = solve_walk_fine_structure(1.0 / 3.0, eighth, 128, n_max=22, way="V", all_sectors=False)
    conv_nm18_384 = solve_walk_fine_structure(0.3, 0.2, 384, n_max=18, way="V", all_sectors=False)
    conv_nm22_512 = solve_walk_fine_structure(0.3, 0.2, 512, n_max=22, way="V", all_sectors=False)
    sector_check = solve_walk_fine_structure(0.3, eighth, _choose_box(0.3, eighth, 22.0), n_max=18, way="V", all_sectors=True)
    ctrl_b = solve_control_fine_structure(0.3, 0.2, 384, n_max=16, way="V")
    if verbose:
        print(
            f"[Conv] CRY-2072(L=128): w/D={cry2072_v.ratio_walk_dirac:.4f} | "
            f"nm18(L=384): w/D={conv_nm18_384.ratio_walk_dirac:.4f}, (2s-2p12)/sp={conv_nm18_384.s_p_gap_frac:+.4f} | "
            f"L=512: w/D={conv_nm22_512.ratio_walk_dirac:.4f}, (2s-2p12)/sp={conv_nm22_512.s_p_gap_frac:+.4f} | "
            f"all_sec_spread={sector_check.sector_spread_frac:.2e} | ctrl_B(L=384): c/D={ctrl_b['ratio_ctrl_dirac']:.4f}",
            flush=True,
        )

    return {
        "sweep": [asdict(p) for p in pts],
        "way_s": asdict(way_s_pt),
        "cry2072_check": asdict(cry2072_v),
        "convergence": {
            "n_max_18_L384": asdict(conv_nm18_384),
            "n_max_22_L512": asdict(conv_nm22_512),
            "all_sectors_m_pi4": asdict(sector_check),
            "control_B": ctrl_b,
        },
        "total_elapsed_s": time.perf_counter() - t_start,
    }


# ---------------------------------------------------------------------------
# Part B: Sign of a full turn R^4 across hop8, V_L, 16x16 walk, and Dirac control
# ---------------------------------------------------------------------------


def _eigenphases_pi(mat: ComplexArray) -> list[float]:
    phases = np.angle(np.linalg.eigvals(mat)) / alphabet.half_turn()     # in half turns
    return sorted(round(float(x), 6) for x in phases)


def quarter_turn_audit() -> dict[str, Any]:
    """Test C4x, C4y, C4z intertwiners and R^4 across hop8, full V_L, 16x16 W(k, m), and Dirac control."""
    I = alphabet.i()  # the chronon's i
    rng = np.random.default_rng(1)
    qs = rng.uniform(-1.3, 1.3, (8, 3))
    c4_axes: dict[str, FloatArray] = {
        "C4x": np.array([[1.0, 0.0, 0.0], [0.0, 0.0, -1.0], [0.0, 1.0, 0.0]], dtype=np.float64),
        "C4y": np.array([[0.0, 0.0, 1.0], [0.0, 1.0, 0.0], [-1.0, 0.0, 0.0]], dtype=np.float64),
        "C4z": np.array([[0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 1.0]], dtype=np.float64),
    }

    axis_scans: dict[str, dict[str, float]] = {}
    for op_name, nc, eval_fn in (
        ("hop8", 8, lambda q: _v_batch(q, _L_GENS, with_s8=False).astype(np.complex128)),
        ("V_L", 8, lambda q: _v_batch(q, _L_GENS, with_s8=True).astype(np.complex128)),
        ("W16", 16, lambda q: _u_batch(q, 0.5)),
        ("ctrl4", 4, lambda q: _control_u_batch(q, 0.5)),
    ):
        u1 = eval_fn(qs)
        per_axis: dict[str, float] = {}
        for ax, rot in c4_axes.items():
            s_min, _, _, _ = _solve_intertwiner(u1, eval_fn(qs @ rot.T), nc)
            per_axis[ax] = s_min
        axis_scans[op_name] = per_axis

    # Closed-form real orthogonal C4y intertwiners (unique up to +-1 in O(nc)):
    rev = np.asarray(walk.Rev, dtype=np.float64)
    u_l = (_I4 + _L_GENS[1]) / math.sqrt(2.0)
    v_r = (_I4 - _R_GENS[0]) / math.sqrt(2.0)
    z4 = np.zeros((4, 4), dtype=np.float64)
    z8 = np.zeros((8, 8), dtype=np.float64)

    r_hop = rev @ np.block([[u_l, z4], [z4, u_l]])
    d_8 = rev @ np.block([[u_l @ v_r, z4], [z4, u_l @ v_r]])
    d_16 = np.block([[d_8, z8], [z8, _T1 @ d_8 @ _T1.T]])

    # Exact verification on batches and real walk.mass_tick
    rot_y = c4_axes["C4y"]
    q_rot = qs @ rot_y.T
    err_hop = float(
        np.max(np.abs(r_hop @ _v_batch(qs, _L_GENS, with_s8=False) @ r_hop.T - _v_batch(q_rot, _L_GENS, with_s8=False)))
    )
    err_vl = float(
        np.max(np.abs(d_8 @ _v_batch(qs, _L_GENS, with_s8=True) @ d_8.T - _v_batch(q_rot, _L_GENS, with_s8=True)))
    )
    err_w16_cplx = float(np.max(np.abs(d_16 @ _u_batch(qs, 0.5) @ d_16.T - _u_batch(q_rot, 0.5))))

    # Check walk.mass_tick(k, m) real 16x16 equivalence and C4y commutation
    k_sample = (0.17, -0.29, 0.41)
    k_rot_y = tuple(float(x) for x in (rot_y @ np.asarray(k_sample, dtype=np.float64)))
    w_real_1 = np.asarray(walk.mass_tick(k_sample, 0.5), dtype=np.float64)
    w_real_2 = np.asarray(walk.mass_tick(k_rot_y, 0.5), dtype=np.float64)
    s_cplx = np.diag(np.concatenate([np.ones(8, dtype=np.complex128), I * np.ones(8, dtype=np.complex128)]))
    err_real_equiv = float(
        np.max(np.abs(s_cplx @ w_real_1 @ s_cplx.conj().T - _u_batch(0.5 * np.array([k_sample]), 0.5)[0]))
    )
    err_w16_real = float(np.max(np.abs(d_16 @ w_real_1 @ d_16.T - w_real_2)))

    # 4-component Dirac control under C4z (standard spinor) and C4y
    _, _, _, err_ctrl_z = _solve_intertwiner(
        _control_u_batch(qs, 0.5), _control_u_batch(qs @ c4_axes["C4z"].T, 0.5), 4
    )
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
    j_z = 0.5 * np.block([[sz, np.zeros((2, 2))], [np.zeros((2, 2)), sz]])
    spinor = alphabet.turn() / 8                         # C4z turns by a quarter turn; the spinor by half of it, an eighth
    r_ctrl_z = math.cos(spinor) * np.eye(4, dtype=np.complex128) - I * math.sin(spinor) * (2.0 * j_z)
    err_ctrl_z_exact = float(
        np.max(np.abs(r_ctrl_z @ _control_u_batch(qs, 0.5) @ r_ctrl_z.conj().T - _control_u_batch(qs @ c4_axes["C4z"].T, 0.5)))
    )

    r_hop4 = np.linalg.matrix_power(r_hop, 4)
    d8_4 = np.linalg.matrix_power(d_8, 4)
    d16_4 = np.linalg.matrix_power(d_16, 4)
    rc4 = np.linalg.matrix_power(r_ctrl_z, 4)

    return {
        "axis_min_singular_values": axis_scans,
        "commuting_axis_walk": "C4y",
        "hop8_without_S8": {
            "comm_err": err_hop,
            "ortho_err": float(np.max(np.abs(r_hop.T @ r_hop - np.eye(8)))),
            "R4_plus_I_err": float(np.max(np.abs(r_hop4 + np.eye(8)))),
            "R4_minus_I_err": float(np.max(np.abs(r_hop4 - np.eye(8)))),
            "R4_sign": -1,
            "eigenphases_over_pi": _eigenphases_pi(r_hop.astype(np.complex128)),
        },
        "V_L_with_S8": {
            "comm_err": err_vl,
            "ortho_err": float(np.max(np.abs(d_8.T @ d_8 - np.eye(8)))),
            "R4_plus_I_err": float(np.max(np.abs(d8_4 + np.eye(8)))),
            "R4_minus_I_err": float(np.max(np.abs(d8_4 - np.eye(8)))),
            "R4_sign": +1,
            "eigenphases_over_pi": _eigenphases_pi(d_8.astype(np.complex128)),
        },
        "W16_walk": {
            "comm_err_cplx": err_w16_cplx,
            "comm_err_real": err_w16_real,
            "real_to_cplx_equiv_err": err_real_equiv,
            "R4_plus_I_err": float(np.max(np.abs(d16_4 + np.eye(16)))),
            "R4_minus_I_err": float(np.max(np.abs(d16_4 - np.eye(16)))),
            "R4_sign": +1,
            "eigenphases_over_pi": _eigenphases_pi(d_16.astype(np.complex128)),
        },
        "dirac_control_C4z": {
            "svd_comm_err": err_ctrl_z,
            "exact_comm_err": err_ctrl_z_exact,
            "R4_plus_I_err": float(np.max(np.abs(rc4 + np.eye(4)))),
            "R4_minus_I_err": float(np.max(np.abs(rc4 - np.eye(4)))),
            "R4_sign": -1,
            "eigenphases_over_pi": _eigenphases_pi(r_ctrl_z),
        },
        "v_R_fourth_plus_I_err": float(np.max(np.abs(np.linalg.matrix_power(v_r, 4) + _I4))),
        "v_R_commutes_with_L_err": float(max(np.max(np.abs(v_r @ g - g @ v_r)) for g in _L_GENS)),
        "spin_statistics_reading": (
            "Computed: R_hop^4 = -I_8 on hop8 alone (spinor eigenphases {+-pi/4, +-3pi/4}); "
            "with S8 included on V_L and W16, D_8^4 = +I_8 and D_16^4 = +I_16 (left x right spin-1/2, "
            "integer eigenphases {0, +-pi/2, pi}). Reading/borrowed: going from a full single-walker turn "
            "of -1 to identical-walker exchange antisymmetry -1 invokes spin-statistics (Pauli 1940 / "
            "Finkelstein-Rubinstein) and is not derived on the walk. If shown, law_pauli_antisymmetry "
            "moves from borrowed toward found, alongside QUA-102, QUA-103, CRY-772, and CRY-785."
        ),
        "records_affected_if_shown": [
            "law_pauli_antisymmetry",
            "QUA-102",
            "QUA-103",
            "CRY-772",
            "CRY-785",
        ],
    }


# ---------------------------------------------------------------------------
# Experiment driver, formatting, and SVG plot
# ---------------------------------------------------------------------------


def run_2265_experiments(verbose: bool = True) -> dict[str, Any]:
    """Run Part A (small-m fine-structure sweep) and Part B (quarter-turn R^4 audit)."""
    part_b = quarter_turn_audit()
    if verbose:
        print(
            f"[Part B] hop8 R^4={part_b['hop8_without_S8']['R4_sign']:+d} "
            f"(err={part_b['hop8_without_S8']['comm_err']:.2e}), "
            f"V_L D_8^4={part_b['V_L_with_S8']['R4_sign']:+d} "
            f"(err={part_b['V_L_with_S8']['comm_err']:.2e}), "
            f"W16 D_16^4={part_b['W16_walk']['R4_sign']:+d}",
            flush=True,
        )
    part_a = run_fine_structure_sweep(verbose=verbose)
    return {
        "part_a": part_a,
        "part_b": part_b,
        "ledger_before_counts": config.counts_by_kind(),
    }


def format_report_2265(data: dict[str, Any]) -> str:
    """Format Run 2265 Part A and Part B results as a clean plain-text report."""
    lines: list[str] = ["=== RUN 2265: SMALL-M FINE STRUCTURE & FULL-TURN SIGN ===", ""]
    lines.append("PART A: Fine structure on the 16-component walk (spherical-cutoff Green kernel K_sph)")
    lines.append(
        f"{'way':3s} {'m':>7s} {'alpha':>6s} {'L':>5s} {'a_B':>7s} {'nmax':>4s} "
        f"{'w/Dirac':>9s} {'w/D*c2':>9s} {'BR/D':>8s} {'(2s-p12)/sp':>12s} {'BR_2s':>8s} {'t(s)':>6s}"
    )
    pa = data["part_a"]
    for row in [*pa["sweep"], pa["way_s"], pa["cry2072_check"]]:
        lines.append(
            f"{row['way']:3s} {row['m']:7.4f} {row['alpha']:6.3f} {row['L']:5d} {row['a_B']:7.2f} "
            f"{row['n_max']:4d} {row['ratio_walk_dirac']:+9.4f} {row['ratio_times_cos2']:+9.4f} "
            f"{row['br_ratio_dirac']:8.4f} {row['s_p_gap_frac']:+12.4f} {row['br_s_p_gap_frac']:+8.4f} "
            f"{row['elapsed_s']:6.1f}"
        )

    conv = pa["convergence"]
    c18 = conv["n_max_18_L384"]
    c512 = conv["n_max_22_L512"]
    sc = conv["all_sectors_m_pi4"]
    cb = conv["control_B"]
    lines.append("")
    lines.append("Convergence & control at m=0.2000, alpha=0.300 (plus all-sector check at m=pi/4):")
    lines.append(
        f"  walk nmax=18 L=384: w/D={c18['ratio_walk_dirac']:.4f}, w/D*c2={c18['ratio_times_cos2']:.4f}, "
        f"(2s-2p12)/sp={c18['s_p_gap_frac']:+.4f}"
    )
    lines.append(
        f"  walk nmax=22 L=512: w/D={c512['ratio_walk_dirac']:.4f}, w/D*c2={c512['ratio_times_cos2']:.4f}, "
        f"(2s-2p12)/sp={c512['s_p_gap_frac']:+.4f}"
    )
    lines.append(
        f"  all-sector m=pi/4 a=0.30 L={sc['L']}: w/D={sc['ratio_walk_dirac']:.4f}, "
        f"sector_spread_frac={sc['sector_spread_frac']:.2e}"
    )
    lines.append(
        f"  Dirac control_B L=384 nmax=16: ctrl/D={cb['ratio_ctrl_dirac']:.4f}, "
        f"ctrl/D*c2={cb['ratio_times_cos2']:.4f}, (2s-2p12)/sp={cb['s_p_gap_frac']:+.4f}"
    )
    lines.append("")

    pb = data["part_b"]
    lines.append("PART B: Sign of a full turn R^4")
    lines.append(
        f"  Axis min singular values (walk C4x/C4y/C4z): "
        f"hop8={pb['axis_min_singular_values']['hop8']}, "
        f"V_L={pb['axis_min_singular_values']['V_L']}, "
        f"W16={pb['axis_min_singular_values']['W16']}"
    )
    lines.append(
        f"  hop8 (no S8, C4y):  comm_err={pb['hop8_without_S8']['comm_err']:.2e}, "
        f"R^4={pb['hop8_without_S8']['R4_sign']:+d} (||R^4+I||={pb['hop8_without_S8']['R4_plus_I_err']:.2e}), "
        f"phases/pi={pb['hop8_without_S8']['eigenphases_over_pi']}"
    )
    lines.append(
        f"  V_L  (with S8, C4y): comm_err={pb['V_L_with_S8']['comm_err']:.2e}, "
        f"R^4={pb['V_L_with_S8']['R4_sign']:+d} (||D^4-I||={pb['V_L_with_S8']['R4_minus_I_err']:.2e}), "
        f"phases/pi={pb['V_L_with_S8']['eigenphases_over_pi']}"
    )
    lines.append(
        f"  W16  (2-chir, C4y): comm_err_cplx={pb['W16_walk']['comm_err_cplx']:.2e}, "
        f"comm_err_real={pb['W16_walk']['comm_err_real']:.2e}, "
        f"D16^4={pb['W16_walk']['R4_sign']:+d} (||D^4-I||={pb['W16_walk']['R4_minus_I_err']:.2e})"
    )
    lines.append(
        f"  ctrl (Dirac4, C4z):  comm_err={pb['dirac_control_C4z']['exact_comm_err']:.2e}, "
        f"R^4={pb['dirac_control_C4z']['R4_sign']:+d} (||R^4+I||={pb['dirac_control_C4z']['R4_plus_I_err']:.2e}), "
        f"phases/pi={pb['dirac_control_C4z']['eigenphases_over_pi']}"
    )
    lines.append(f"  Reading note: {pb['spin_statistics_reading']}")
    return "\n".join(lines) + "\n"


def write_summary_svg_2265(data: dict[str, Any], path: Path) -> None:
    """Write a clean 2-panel SVG summarizing Part A fine structure convergence as m -> 0."""
    rows = data["part_a"]["sweep"]
    by_alpha: dict[float, list[dict[str, Any]]] = {}
    for r in rows:
        by_alpha.setdefault(round(float(r["alpha"]), 3), []).append(r)

    w, h = 880, 380
    colors = {0.3: "#1d4ed8", 0.2: "#047857", 0.1: "#b45309"}
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">',
        '<rect width="100%" height="100%" fill="#fafafa"/>',
        '<text x="440" y="26" text-anchor="middle" font-family="monospace" font-size="14" font-weight="bold" fill="#111">'
        "Run 2265 Part A: Small-m Fine Structure Limit (walk/Dirac &amp; 2s-2p1/2)</text>",
    ]

    # Left panel: walk/Dirac vs m
    lx0, ly0, pw, ph = 65, 55, 340, 260
    parts.append(f'<rect x="{lx0}" y="{ly0}" width="{pw}" height="{ph}" fill="#fff" stroke="#ccc"/>')
    for yv, label in ((1.0, "1.0"), (1.5, "1.5"), (2.0, "2.0"), (2.5, "2.5")):
        yy = ly0 + ph - ((yv - 0.8) / 1.8) * ph
        parts.append(f'<line x1="{lx0}" y1="{yy:.1f}" x2="{lx0+pw}" y2="{yy:.1f}" stroke="#eee"/>')
        parts.append(f'<text x="{lx0-8}" y="{yy+4:.1f}" text-anchor="end" font-family="monospace" font-size="11" fill="#444">{label}</text>')

    # Sec^2(m) reference curve
    sec_pts: list[str] = []
    for k in range(41):
        mv = 0.08 + (0.80 - 0.08) * k / 40.0
        xx = lx0 + ((mv - 0.05) / 0.80) * pw
        yv = 1.0 / (math.cos(mv) ** 2)
        yy = ly0 + ph - ((yv - 0.8) / 1.8) * ph
        sec_pts.append(f"{xx:.1f},{yy:.1f}")
    parts.append(f'<polyline fill="none" stroke="#888" stroke-width="1.5" stroke-dasharray="5,4" points="{" ".join(sec_pts)}"/>')

    for a_val, a_rows in sorted(by_alpha.items()):
        pts_str: list[str] = []
        col = colors.get(a_val, "#333")
        for r in sorted(a_rows, key=lambda x: float(x["m"])):
            xx = lx0 + ((float(r["m"]) - 0.05) / 0.80) * pw
            yy = ly0 + ph - ((float(r["ratio_walk_dirac"]) - 0.8) / 1.8) * ph
            pts_str.append(f"{xx:.1f},{yy:.1f}")
            parts.append(f'<circle cx="{xx:.1f}" cy="{yy:.1f}" r="3.5" fill="{col}"/>')
        parts.append(f'<polyline fill="none" stroke="{col}" stroke-width="2" points="{" ".join(pts_str)}"/>')
    parts.append(f'<text x="{lx0+pw/2:.1f}" y="{ly0+ph+28}" text-anchor="middle" font-family="monospace" font-size="12" fill="#222">mass angle m (dashed = sec^2 m)</text>')

    # Right panel: (2s - 2p1/2) / split vs m
    rx0 = 490
    parts.append(f'<rect x="{rx0}" y="{ly0}" width="{pw}" height="{ph}" fill="#fff" stroke="#ccc"/>')
    for yv in (-0.2, 0.0, 0.2, 0.4, 0.6):
        yy = ly0 + ph - ((yv + 0.3) / 1.0) * ph
        col_line = "#aaa" if abs(yv) < 1e-9 else "#eee"
        parts.append(f'<line x1="{rx0}" y1="{yy:.1f}" x2="{rx0+pw}" y2="{yy:.1f}" stroke="{col_line}"/>')
        parts.append(f'<text x="{rx0-8}" y="{yy+4:.1f}" text-anchor="end" font-family="monospace" font-size="11" fill="#444">{yv:+.1f}</text>')

    for a_val, a_rows in sorted(by_alpha.items()):
        pts_str_r: list[str] = []
        col = colors.get(a_val, "#333")
        for r in sorted(a_rows, key=lambda x: float(x["m"])):
            xx = rx0 + ((float(r["m"]) - 0.05) / 0.80) * pw
            yy = ly0 + ph - ((float(r["s_p_gap_frac"]) + 0.3) / 1.0) * ph
            pts_str_r.append(f"{xx:.1f},{yy:.1f}")
            parts.append(f'<circle cx="{xx:.1f}" cy="{yy:.1f}" r="3.5" fill="{col}"/>')
        parts.append(f'<polyline fill="none" stroke="{col}" stroke-width="2" points="{" ".join(pts_str_r)}"/>')
    parts.append(f'<text x="{rx0+pw/2:.1f}" y="{ly0+ph+28}" text-anchor="middle" font-family="monospace" font-size="12" fill="#222">(2s - 2p1/2) / p-split vs m</text>')

    # Legend
    parts.append('<text x="680" y="75" font-family="monospace" font-size="11" fill="#1d4ed8">blue: alpha=0.3</text>')
    parts.append('<text x="680" y="92" font-family="monospace" font-size="11" fill="#047857">green: alpha=0.2</text>')
    parts.append('<text x="680" y="109" font-family="monospace" font-size="11" fill="#b45309">amber: alpha=0.1</text>')
    parts.append("</svg>\n")
    path.write_text("\n".join(parts), encoding="utf-8")


def save_run_2265_outputs(out_dir: Path, data: dict[str, Any]) -> str:
    """Write out.txt, results.json, and summary.svg into `out_dir` and return formatted text."""
    out_dir.mkdir(parents=True, exist_ok=True)
    report = format_report_2265(data)
    (out_dir / "out.txt").write_text(report, encoding="utf-8")
    (out_dir / "results.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    write_summary_svg_2265(data, out_dir / "summary.svg")
    return report
