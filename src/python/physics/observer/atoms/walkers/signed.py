"""Many-electron signed walkers on the BCC four-link lattice.

Implements Run 2264 (`CRY-NEW-29`, `CRY-NEW-30`, `CRY-NEW-31`):
  - Two-walker Helium (`1s^2`, `1s2s ^1S_0 / ^3S_1`, `1s2p ^1P_1 / ^3P`) using
    zero-time-step-error continuous-time lattice Green's Function Monte Carlo
    (CT-GFMC) on the discrete BCC links with small-box `L=12` exact-grid check
    and multi-alpha / multi-box continuum extrapolation (`alpha -> 0`) vs NIST He I.
  - Three-walker Lithium (`Z = 3`: bosonic `[3]`, `^2S (1s^2 2s)`, `^2P (1s^2 2p)`,
    `^4S (1s 2s 3s)`, plus two-walker `Li II` and one-walker `Li III`) vs NIST
    `Li I/II/III`, plus a commutator audit showing swap antisymmetry is imposed
    by hand (`law_pauli_antisymmetry`) rather than derived from `{a, -a}`; since run 2323 the guide takes its sign
    from the sixteen's fermion modes (`physics.observer.quantum.fermions`).

No multi-electron 3D/6D/9D grid wavefunction is ever allocated in production runs;
only the 1-electron small-box (`L_core=32`) nuclear cusp table uses `physics.observer.quantum.thread.step`
to tame the `r=0` lattice core variance, and `L=12` serves as the exact-grid check.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
import math
from typing import Any, cast

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.cache import disk_cache, freeze, TICK_SETTINGS, setting_cache, tick_cache
from physics import config
from physics.data import nist as atom
from physics.observer.atoms.walkers import feynman_kac
from physics.observer.light import exchange
from physics.observer.quantum import fermions, thread
from physics.observer.quantum.fermions import DOWN, UP

BORROWED_LAWS: tuple[str, ...] = (
    "law_coulomb_1_over_r",
    "law_electric_charges",
    "law_the_thread",
    "law_pauli_antisymmetry",
)

# h c / e x 100 [eV cm], exact in SI (CODATA 2022), from the named units
from physics.observer import si as _si
CM_INV_TO_EV: float = _si.convert(1, "cm^-1", "eV")

# 8 symmetric (+-1, +-1, +-1) hops of the BCC lattice
_BCC_STEPS: NDArray[np.int64] = np.array(
    [[sx, sy, sz] for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)],
    dtype=np.int64,
)


# ---------------------------------------------------------------------------
# Typed NumPy / RNG shims for strict pyright
# ---------------------------------------------------------------------------


def _as_f64(arr: Any) -> NDArray[np.float64]:
    return np.asarray(arr, dtype=np.float64)


def _as_i64(arr: Any) -> NDArray[np.int64]:
    return np.asarray(arr, dtype=np.int64)


def _as_bool(arr: Any) -> NDArray[np.bool_]:
    return np.asarray(arr, dtype=np.bool_)


def _np_where(cond: Any, a: Any, b: Any) -> NDArray[np.float64]:
    fn = cast(Callable[[Any, Any, Any], Any], getattr(np, "where"))
    return _as_f64(fn(cond, a, b))


def _np_sum_axis(arr: NDArray[Any], axis: int) -> NDArray[np.float64]:
    fn = cast(Callable[..., Any], getattr(np, "sum"))
    return _as_f64(fn(arr, axis=axis))


def _np_any(cond: NDArray[np.bool_]) -> bool:
    fn = cast(Callable[[Any], Any], getattr(np, "any"))
    return bool(fn(cond))


def _np_column_stack(cols: list[NDArray[np.float64]]) -> NDArray[np.float64]:
    fn = cast(Callable[[list[NDArray[np.float64]]], Any], getattr(np, "column_stack"))
    return _as_f64(fn(cols))


def _np_min_i(arr: NDArray[np.int64], b: int) -> NDArray[np.int64]:
    fn = cast(Callable[[Any, Any], Any], getattr(np, "minimum"))
    return _as_i64(fn(arr, b))


def _np_max_f(arr: NDArray[np.float64], b: float) -> NDArray[np.float64]:
    fn = cast(Callable[[Any, Any], Any], getattr(np, "maximum"))
    return _as_f64(fn(arr, b))


def _np_cumsum(arr: NDArray[np.float64], axis: int | None = None) -> NDArray[np.float64]:
    fn = cast(Callable[..., Any], getattr(np, "cumsum"))
    if axis is None:
        return _as_f64(fn(arr))
    return _as_f64(fn(arr, axis=axis))


def _np_searchsorted(arr: NDArray[np.float64], vals: NDArray[np.float64]) -> NDArray[np.int64]:
    fn = cast(Callable[[Any, Any], Any], getattr(np, "searchsorted"))
    return _as_i64(fn(arr, vals))


def _np_flatnonzero(cond: NDArray[np.bool_]) -> NDArray[np.int64]:
    fn = cast(Callable[[Any], Any], getattr(np, "flatnonzero"))
    return _as_i64(fn(cond))


def _np_broadcast(arr: NDArray[np.int64], shape: tuple[int, ...]) -> NDArray[np.int64]:
    fn = cast(Callable[[Any, tuple[int, ...]], Any], getattr(np, "broadcast_to"))
    return _as_i64(fn(arr, shape))


def _np_concat_axis1(parts: list[NDArray[np.float64]]) -> NDArray[np.float64]:
    fn = cast(Callable[..., Any], getattr(np, "concatenate"))
    return _as_f64(fn(parts, axis=1))


def _np_sort_axis1(arr: NDArray[np.float64]) -> NDArray[np.float64]:
    fn = cast(Callable[..., Any], getattr(np, "sort"))
    return _as_f64(fn(arr, axis=1))


def _np_array_split(arr: NDArray[np.float64], n: int) -> list[NDArray[np.float64]]:
    fn = cast(Callable[[Any, int], list[Any]], getattr(np, "array_split"))
    return [_as_f64(b) for b in fn(arr, n)]


def _np_diag(vec: NDArray[np.float64]) -> NDArray[np.float64]:
    fn = cast(Callable[[Any], Any], getattr(np, "diag"))
    return _as_f64(fn(vec))


def _np_polyfit(x: NDArray[np.float64], y: NDArray[np.float64], deg: int) -> NDArray[np.float64]:
    fn = cast(Callable[[Any, Any, int], Any], getattr(np, "polyfit"))
    return _as_f64(fn(x, y, deg))


def _rng_random(rng: np.random.Generator, size: int) -> NDArray[np.float64]:
    fn = cast(Callable[[int], Any], getattr(rng, "random"))
    return _as_f64(fn(size))


def _rng_integers(
    rng: np.random.Generator, low: int, high: int, size: tuple[int, ...]
) -> NDArray[np.int64]:
    fn = cast(Callable[..., Any], getattr(rng, "integers"))
    return _as_i64(fn(low, high, size=size))


# ---------------------------------------------------------------------------
# NIST reference data (He I, Li I, Li II, Li III)
# ---------------------------------------------------------------------------


def _find_level(
    rows: list[dict[str, Any]], config_str: str, term: str, j_str: str
) -> atom.Value:
    for row in rows:
        if row["config"] == config_str and row["term"] == term and row["J"] == j_str:
            return cast(atom.Value, row["level"])
    raise KeyError(f"Level not found: {config_str} {term} J={j_str}")


def nist_helium_splittings() -> dict[str, Any]:
    """Read NIST He I 1s2s and 1s2p exchange splittings in cm^-1 and R_H units."""
    rows_he = atom.nist_levels("He_I")
    r_h = atom.limit("H_I")
    s1 = _find_level(rows_he, "1s.2s", "1S", "0")
    s3 = _find_level(rows_he, "1s.2s", "3S", "1")
    d_1s2s_cm = s1.x - s3.x
    sig_1s2s_cm = math.hypot(s1.s, s3.s)

    p1 = _find_level(rows_he, "1s.2p", "1P*", "1")
    p3_0 = _find_level(rows_he, "1s.2p", "3P*", "0")
    p3_1 = _find_level(rows_he, "1s.2p", "3P*", "1")
    p3_2 = _find_level(rows_he, "1s.2p", "3P*", "2")
    p3_cent = (1.0 * p3_0.x + 3.0 * p3_1.x + 5.0 * p3_2.x) / 9.0
    p3_sig = math.sqrt((p3_0.s ** 2 + (3.0 * p3_1.s) ** 2 + (5.0 * p3_2.s) ** 2) / 81.0)
    d_1s2p_cm = p1.x - p3_cent
    sig_1s2p_cm = math.hypot(p1.s, p3_sig)

    d_1s2s_rh = d_1s2s_cm / r_h.x
    sig_1s2s_rh = d_1s2s_rh * math.hypot(sig_1s2s_cm / d_1s2s_cm, r_h.s / r_h.x)
    d_1s2p_rh = d_1s2p_cm / r_h.x
    sig_1s2p_rh = d_1s2p_rh * math.hypot(sig_1s2p_cm / d_1s2p_cm, r_h.s / r_h.x)

    ratio = d_1s2s_cm / d_1s2p_cm
    sig_ratio = ratio * math.hypot(sig_1s2s_cm / d_1s2s_cm, sig_1s2p_cm / d_1s2p_cm)

    return {
        "R_H_cm": r_h.x,
        "R_H_sigma_cm": r_h.s,
        "d1s2s_cm": d_1s2s_cm,
        "d1s2s_sigma_cm": sig_1s2s_cm,
        "d1s2s_R_H": d_1s2s_rh,
        "d1s2s_sigma_R_H": sig_1s2s_rh,
        "d1s2p_cm": d_1s2p_cm,
        "d1s2p_sigma_cm": sig_1s2p_cm,
        "d1s2p_R_H": d_1s2p_rh,
        "d1s2p_sigma_R_H": sig_1s2p_rh,
        "ratio": ratio,
        "ratio_sigma": sig_ratio,
        "d1s2p_3P_centroid_cm": p3_cent,
    }


def nist_lithium_reference() -> dict[str, Any]:
    """Read NIST Li I, Li II, Li III ionization limits and 2s->2p excitation."""
    r_h = atom.limit("H_I")
    lim1 = atom.limit("Li_I")
    lim2 = atom.limit("Li_II")
    lim3 = atom.limit("Li_III")
    rows1 = atom.nist_levels("Li_I")
    p_half = _find_level(rows1, "1s2.2p", "2P*", "1/2")
    p_three_half = _find_level(rows1, "1s2.2p", "2P*", "3/2")
    p_cent_cm = (2.0 * p_half.x + 4.0 * p_three_half.x) / 6.0
    return {
        "R_H_cm": r_h.x,
        "R_H_eV": r_h.x * CM_INV_TO_EV,
        "IE_Li_I_cm": lim1.x,
        "IE_Li_I_sigma_cm": lim1.s,
        "IE_Li_I_eV": lim1.x * CM_INV_TO_EV,
        "IE_Li_I_R_H": lim1.x / r_h.x,
        "IE_Li_II_cm": lim2.x,
        "IE_Li_II_eV": lim2.x * CM_INV_TO_EV,
        "IE_Li_II_R_H": lim2.x / r_h.x,
        "IE_Li_III_cm": lim3.x,
        "IE_Li_III_eV": lim3.x * CM_INV_TO_EV,
        "IE_Li_III_R_H": lim3.x / r_h.x,
        "Li_I_2P_2S_cm": p_cent_cm,
        "Li_I_2P_2S_eV": p_cent_cm * CM_INV_TO_EV,
        "Li_I_2P_2S_R_H": p_cent_cm / r_h.x,
    }


# ---------------------------------------------------------------------------
# O(1) BCC lattice Green's function lookup & physics.observer.quantum.thread nuclear cusp table
# ---------------------------------------------------------------------------


def _wrap_coords(coords: NDArray[np.int64], L: int) -> NDArray[np.int64]:
    half = L // 2
    return ((coords + half - 1) % L) - (half - 1)


def _eval_green(disp: NDArray[np.int64], L: int) -> NDArray[np.float64]:
    """Evaluate exact 4-link lattice Green's function G(x) on arbitrary periodic box L."""
    gtab, n_tab = feynman_kac.lattice_green_table()
    w = _wrap_coords(disp, L)
    a = _as_i64(np.abs(w))
    inside = _as_bool((a[..., 0] < n_tab) & (a[..., 1] < n_tab) & (a[..., 2] < n_tab))
    r = _as_f64(np.sqrt(_np_sum_axis(_as_f64(w * w), -1)))
    out = 1.0 / _np_max_f(r, 1.0)
    if _np_any(inside):
        out[inside] = _as_f64(gtab[a[..., 0][inside], a[..., 1][inside], a[..., 2][inside]])
    return out


@setting_cache(*TICK_SETTINGS, "turn", maxsize=32)
def core_cusp_table(
    Z: int, alpha: float, L_core: int = 32, r2_max: int = 64
) -> tuple[float, NDArray[np.float64]]:
    """Extract 1s nuclear cusp table near r=0 from small-box physics.observer.quantum.thread.step."""
    lat = feynman_kac.bcc_lattice(L_core)
    pot = feynman_kac.coulomb_potential(L_core, Z=Z, alpha=alpha)
    net = feynman_kac.fk_hamiltonian(L_core, pot["V"])
    psi: thread.Vec = np.exp(-float(Z) * alpha * lat.r).astype(np.complex128)
    psi = psi / thread.norm(psi)
    ry_1e = 0.5 * (float(Z) * alpha) ** 2
    half = alphabet.half_turn()                          # the taper's half turn
    dt = 2.0 / max(ry_1e, 1e-4)
    for _ in range(10):
        psi = thread.step(net, complex(dt, 0.0), psi, krylov=int(config.get("thread_krylov")))
    phi = _as_f64(np.abs(psi.real))
    r2_int = _as_i64(lat.sx * lat.sx + lat.sy * lat.sy + lat.sz * lat.sz)
    s_lo, s_hi = (19, 36) if L_core >= 24 else (4, 12)
    m_lo = float(np.mean(phi[r2_int == s_lo]))
    m_hi = float(np.mean(phi[r2_int == s_hi]))
    z_eff = math.log(m_lo / m_hi) / (math.sqrt(float(s_hi)) - math.sqrt(float(s_lo)))
    amp = m_hi * math.exp(z_eff * math.sqrt(float(s_hi)))
    taper_start = 36 if L_core >= 24 else 12
    tbl = np.ones(r2_max + 1, dtype=np.float64)
    for k in range(r2_max + 1):
        mask = r2_int == k
        if _np_any(mask):
            val = float(np.mean(phi[mask]))
            ratio = val / (amp * math.exp(-z_eff * math.sqrt(float(k))))
            if k > taper_start and r2_max > taper_start:
                t = float(k - taper_start) / float(r2_max - taper_start)
                w_tap = 0.5 * (1.0 + math.cos(half * t))
                ratio = 1.0 + w_tap * (ratio - 1.0)
            tbl[k] = ratio
    return freeze((z_eff, tbl))


def _eval_phi_cusp(
    r2_int: NDArray[np.int64],
    r_flt: NDArray[np.float64],
    z_decay: float,
    tbl: NDArray[np.float64],
) -> NDArray[np.float64]:
    out = _as_f64(np.exp(-z_decay * r_flt))
    inside = _as_bool(r2_int < len(tbl))
    if _np_any(inside):
        out[inside] = out[inside] * tbl[r2_int[inside]]
    return out


# ---------------------------------------------------------------------------
# Trial wavefunctions (signed configurations on BCC sites)
# ---------------------------------------------------------------------------
# The swap sign comes from physics.observer.quantum.fermions (run 2323): electrons put in by the sixteen's fermion modes, places
# in one order, have the Slater determinant as amplitude.


def _slater(orbs: list[list[NDArray[np.float64]]], spins: tuple[int, ...],
            electron_spins: tuple[int, ...]) -> NDArray[np.float64]:
    """orbs[k][j] = phi_k at electron j's place; the amplitude the modes give (fermions.amplitude)."""
    vals = np.stack([np.stack(o, axis=-1) for o in orbs], axis=-1)  # [..., j, k]
    return fermions.amplitude(vals, spins, electron_spins)


def _pair(f_a: NDArray[np.float64], f_b: NDArray[np.float64], g_a: NDArray[np.float64], g_b: NDArray[np.float64],
          spin: str) -> NDArray[np.float64]:
    """Two electrons in orbitals f and g: the triplet (both up) or the singlet (f up g down minus f down g up), read with
    electrons (up, down), from the modes' amplitude."""
    if spin == "triplet":
        return _slater([[f_a, f_b], [g_a, g_b]], (UP, UP), (UP, UP))
    return (_slater([[f_a, f_b], [g_a, g_b]], (UP, DOWN), (UP, DOWN))
            - _slater([[f_a, f_b], [g_a, g_b]], (DOWN, UP), (UP, DOWN)))


def _psi_t_1e_he_li(
    pts: tuple[NDArray[np.int64], ...],
    L: int,
    Z: int,
    alpha: float,
    state: str,
    z1_eff: float,
    tbl1: NDArray[np.float64],
) -> NDArray[np.float64]:
    """Evaluate signed trial weight psi_T at discrete BCC sites for 1, 2, or 3 electrons."""
    n_e = len(pts)
    ws = [_wrap_coords(p, L) for p in pts]
    r2s = [_as_i64(_np_sum_axis(_as_f64(w * w), -1)) for w in ws]
    rs = [_as_f64(np.sqrt(_as_f64(r2))) for r2 in r2s]
    rs_soft = [_as_f64(np.sqrt(_as_f64(r2) + 0.35)) for r2 in r2s]

    if n_e == 1:
        return _eval_phi_cusp(r2s[0], rs[0], z1_eff, tbl1)

    # Electron-electron Jastrow cusp factor over all pairs
    jas_arg = np.zeros(r2s[0].shape, dtype=np.float64)
    for i in range(n_e):
        for j in range(i + 1, n_e):
            dij = _wrap_coords(pts[i] - pts[j], L)
            r12 = _as_f64(np.sqrt(_np_sum_axis(_as_f64(dij * dij), -1)))
            jas_arg = jas_arg + (0.5 * alpha * r12 / (1.0 + 0.5 * alpha * r12))
    jas = _as_f64(np.exp(jas_arg))

    if n_e == 2:
        f1_a = _eval_phi_cusp(r2s[0], rs[0], z1_eff, tbl1)
        f1_b = _eval_phi_cusp(r2s[1], rs[1], z1_eff, tbl1)
        if state == "1s2":
            z_var = (float(Z) - 0.3125) / float(Z) * z1_eff
            return _eval_phi_cusp(r2s[0], rs[0], z_var, tbl1) * _eval_phi_cusp(r2s[1], rs[1], z_var, tbl1) * jas
        z2 = 0.50 * alpha
        if state == "1s2s_3S":
            f2_a = _eval_phi_cusp(r2s[0], rs[0], z2, tbl1)
            f2_b = _eval_phi_cusp(r2s[1], rs[1], z2, tbl1)
            return _pair(f1_a, f1_b, f2_a, f2_b, "triplet") * jas
        if state == "1s2s_1S":
            c_node = (1.6875 + 0.50) / 3.0 * alpha
            f2_a = _eval_phi_cusp(r2s[0], rs[0], z2, tbl1) * (1.0 - c_node * rs[0])
            f2_b = _eval_phi_cusp(r2s[1], rs[1], z2, tbl1) * (1.0 - c_node * rs[1])
            return _pair(f1_a, f1_b, f2_a, f2_b, "singlet") * jas
        p_a = _as_f64(ws[0][..., 0]) * _as_f64(np.exp(-z2 * rs_soft[0]))
        p_b = _as_f64(ws[1][..., 0]) * _as_f64(np.exp(-z2 * rs_soft[1]))
        if state == "1s2p_3P":
            return _pair(f1_a, f1_b, p_a, p_b, "triplet") * jas
        if state == "1s2p_1P":
            return _pair(f1_a, f1_b, p_a, p_b, "singlet") * jas
        raise ValueError(f"Unknown 2e state: {state!r}")

    # Three-electron Lithium states (Z = 3)
    f1 = [_eval_phi_cusp(r2s[k], rs[k], z1_eff, tbl1) for k in range(3)]
    if state == "boson":
        zb = 2.30 / 3.0 * z1_eff
        fb = [_eval_phi_cusp(r2s[k], rs[k], zb, tbl1) for k in range(3)]
        return fb[0] * fb[1] * fb[2] * jas
    z2s = 0.65 * alpha
    if state == "2S":
        # Same-spin (0, 1) antisymmetric 1s*2s - 2s*1s; opposite-spin electron 2 in 1s
        f2_0 = _eval_phi_cusp(r2s[0], rs[0], z2s, tbl1)
        f2_1 = _eval_phi_cusp(r2s[1], rs[1], z2s, tbl1)
        f2_2 = _eval_phi_cusp(r2s[2], rs[2], z2s, tbl1)
        return _slater([f1, [f2_0, f2_1, f2_2], f1], (UP, UP, DOWN), (UP, UP, DOWN)) * jas
    if state == "2P":
        zp = 0.55 * alpha
        p = [_as_f64(ws[k][..., 0]) * _as_f64(np.exp(-zp * rs_soft[k])) for k in range(3)]
        return _slater([f1, p, f1], (UP, UP, DOWN), (UP, UP, DOWN)) * jas
    if state == "4S":
        # All 3 same-spin: 3x3 Slater determinant in (1s, 2s, 3s)
        z3s = 0.35 * alpha
        f2 = [_eval_phi_cusp(r2s[k], rs[k], z2s, tbl1) for k in range(3)]
        f3 = [_eval_phi_cusp(r2s[k], rs[k], z3s, tbl1) for k in range(3)]
        return _slater([f1, f2, f3], (UP, UP, UP), (UP, UP, UP)) * jas
    raise ValueError(f"Unknown 3e state: {state!r}")


def _potential_atom(pos: NDArray[np.int64], L: int, Z: int, alpha: float) -> NDArray[np.float64]:
    """Total Coulomb lattice potential for N_e walkers on box L."""
    n_e = int(pos.shape[1])
    q_e, q_n = _charges(Z)
    v = np.zeros(int(pos.shape[0]), dtype=np.float64)
    for i in range(n_e):
        v = v + exchange.interaction(q_e, q_n) * _eval_green(pos[:, i, :], L)
    for i in range(n_e):
        for j in range(i + 1, n_e):
            v = v + exchange.interaction(q_e, q_e) * _eval_green(pos[:, i, :] - pos[:, j, :], L)
    return alpha * v


@tick_cache()
def _charges(Z: int) -> tuple[float, float]:
    """The electron's and the nucleus's charges from the roots (feynman_kac.bitstream_charges, run 2260): q_e and Z q_p;
    the sign of their meeting comes from observer.light.exchange (run 2324), not typed in."""
    ch = feynman_kac.bitstream_charges()
    return float(ch["q_e"]), float(Z) * float(ch["q_p"])


# ---------------------------------------------------------------------------
# Continuous-time fixed-node lattice GFMC engine (zero multi-electron grid)
# ---------------------------------------------------------------------------


@disk_cache
def _run_ct_gfmc_walkers_cached(
    L: int,
    Z: int,
    alpha: float,
    state: str,
    n_e: int,
    init_sign: float | None,
    n_walkers: int,
    t_burn_ry: float,
    t_meas_ry: float,
    n_blocks: int,
    substeps_per_block: int,
    seed: int,
) -> Mapping[str, Any]:
    return freeze(_run_ct_gfmc_walkers_uncached(
        L=L, Z=Z, alpha=alpha, state=state, n_e=n_e, init_sign=init_sign, n_walkers=n_walkers,
        t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, n_blocks=n_blocks,
        substeps_per_block=substeps_per_block, seed=seed, recorder=None,
    ))


def run_ct_gfmc_walkers(
    L: int,
    Z: int,
    alpha: float,
    state: str,
    n_e: int = 2,
    init_sign: float | None = None,
    n_walkers: int = 1600,
    t_burn_ry: float = 2.5,
    t_meas_ry: float = 5.0,
    n_blocks: int = 16,
    substeps_per_block: int = 4,
    seed: int = 7,
    recorder: Callable[[int, int, int, NDArray[np.int64], NDArray[np.int64]], None] | None = None,
) -> dict[str, Any]:
    """Propagate N_e signed BCC walkers via exact zero-dtau continuous-time lattice GFMC.

    `recorder(step, n_burn, n_steps, pos, sel)`, if given, is called after each resampling with the walkers'
    positions and the parent index of each new walker (used by `physics.observer.atoms.walkers.cloud` for forward walking)."""
    if recorder is None:
        return dict(_run_ct_gfmc_walkers_cached(
            int(L), int(Z), float(alpha), str(state), int(n_e),
            None if init_sign is None else float(init_sign),
            int(n_walkers), float(t_burn_ry), float(t_meas_ry),
            int(n_blocks), int(substeps_per_block), int(seed),
        ))
    return _run_ct_gfmc_walkers_uncached(
        L=L, Z=Z, alpha=alpha, state=state, n_e=n_e, init_sign=init_sign, n_walkers=n_walkers,
        t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, n_blocks=n_blocks,
        substeps_per_block=substeps_per_block, seed=seed, recorder=recorder,
    )


def _run_ct_gfmc_walkers_uncached(
    L: int,
    Z: int,
    alpha: float,
    state: str,
    n_e: int = 2,
    init_sign: float | None = None,
    n_walkers: int = 1600,
    t_burn_ry: float = 2.5,
    t_meas_ry: float = 5.0,
    n_blocks: int = 16,
    substeps_per_block: int = 4,
    seed: int = 7,
    recorder: Callable[[int, int, int, NDArray[np.int64], NDArray[np.int64]], None] | None = None,
) -> dict[str, Any]:
    rng = np.random.default_rng(seed)
    l_core = min(32, L)
    r2_m = 64 if l_core >= 24 else 16
    z1_eff, tbl1 = core_cusp_table(Z, alpha, L_core=l_core, r2_max=r2_m)

    def eval_psi(*pts: NDArray[np.int64]) -> NDArray[np.float64]:
        return _psi_t_1e_he_li(pts, L, Z, alpha, state, z1_eff, tbl1)

    ry = 0.5 * alpha * alpha
    n_meas = n_blocks * substeps_per_block
    t_step = (t_meas_ry / float(n_meas)) / ry
    n_burn = max(6, int(round((t_burn_ry / ry) / t_step)))

    rad = max(2, min(L // 4, int(round(3.0 / alpha))))
    pos = np.zeros((n_walkers, n_e, 3), dtype=np.int64)
    for e in range(n_e):
        pos[:, e, :] = (2 * _rng_integers(rng, -rad, rad + 1, size=(n_walkers, 3))) % L

    pt = eval_psi(*[pos[:, e, :] for e in range(n_e)])
    bad = _as_bool(np.abs(pt) < 1e-12) if init_sign is None else _as_bool((pt * init_sign) <= 1e-12)
    tries = 0
    while _np_any(bad) and tries < 300:
        nb = int(np.sum(bad))
        for e in range(n_e):
            pos[bad, e, :] = (2 * _rng_integers(rng, -rad, rad + 1, size=(nb, 3))) % L
        pt = eval_psi(*[pos[:, e, :] for e in range(n_e)])
        bad = _as_bool(np.abs(pt) < 1e-12) if init_sign is None else _as_bool((pt * init_sign) <= 1e-12)
        tries += 1
    if _np_any(bad):
        good = _np_flatnonzero(~bad)
        pos[bad] = pos[good[np.arange(int(np.sum(bad))) % len(good)]]

    w_pop = n_walkers
    samples: list[float] = []
    n_hops_total = 0

    for step_idx in range(n_burn + n_meas):
        t_rem = np.full(w_pop, t_step, dtype=np.float64)
        log_w = np.zeros(w_pop, dtype=np.float64)
        active = np.ones(w_pop, dtype=np.bool_)

        while _np_any(active):
            idx = _np_flatnonzero(active)
            n_act = len(idx)
            pts_act = [pos[idx, e, :] for e in range(n_e)]
            p0 = eval_psi(*pts_act)

            ratio_blocks: list[NDArray[np.float64]] = []
            for e in range(n_e):
                pe_hops = (pts_act[e][:, None, :] + _BCC_STEPS[None, :, :]) % L
                args_e: list[NDArray[np.int64]] = []
                for k in range(n_e):
                    if k == e:
                        args_e.append(pe_hops)
                    else:
                        args_e.append(_np_broadcast(pts_act[k][:, None, :], (n_act, 8, 3)))
                ratio_blocks.append(eval_psi(*args_e) / p0[:, None])

            ratios = _np_concat_axis1(ratio_blocks)
            v_val = _potential_atom(pos[idx], L, Z, alpha)
            e_loc = (float(n_e) - 0.125 * _np_sum_axis(ratios, 1)) + v_val
            pos_r = _np_max_f(ratios, 0.0) * 0.125
            r_esc = _np_sum_axis(pos_r, 1)

            dt_hop = -_as_f64(np.log(_np_max_f(_rng_random(rng, n_act), 1e-15))) / _np_max_f(r_esc, 1e-15)
            do_hop = _as_bool(dt_hop < t_rem[idx])
            dt = _np_where(do_hop, dt_hop, t_rem[idx])
            log_w[idx] = log_w[idx] - dt * e_loc
            t_rem[idx] = t_rem[idx] - dt
            active[idx] = do_hop

            if _np_any(do_hop):
                h_loc = _np_flatnonzero(do_hop)
                h_idx = idx[h_loc]
                n_hops_total += len(h_idx)
                probs = pos_r[h_loc] / r_esc[h_loc, None]
                cdf = _np_cumsum(probs, axis=1)
                mv = _np_min_i(
                    _as_i64(_np_sum_axis(_as_f64(_rng_random(rng, len(h_loc))[:, None] > cdf), 1)),
                    8 * n_e - 1,
                )
                e_mv = mv // 8
                k_mv = mv % 8
                pos[h_idx, e_mv, :] = (pos[h_idx, e_mv, :] + _BCC_STEPS[k_mv]) % L

        max_lw = float(np.max(log_w))
        w = _as_f64(np.exp(log_w - max_lw))
        w_sum = float(np.sum(w))
        if step_idx >= n_burn:
            e_growth = -(max_lw + math.log(max(w_sum / float(w_pop), 1e-300))) / t_step
            samples.append(e_growth)

        cdf_w = _np_cumsum(w) / w_sum
        u0 = (_rng_random(rng, 1)[0] + np.arange(w_pop, dtype=np.float64)) / float(w_pop)
        sel = _np_min_i(_np_searchsorted(cdf_w, u0), w_pop - 1)
        pos = pos[sel]
        if recorder is not None:
            recorder(step_idx, n_burn, n_burn + n_meas, pos, sel)

    arr = _as_f64(samples) / ry
    blocks = _np_array_split(arr, n_blocks)
    b_means = [float(np.mean(b)) for b in blocks]
    e_mean = float(np.mean(_as_f64(b_means)))
    e_se = float(np.std(_as_f64(b_means), ddof=1)) / math.sqrt(float(n_blocks))

    # Measure settled walker radial shells in lattice & Bohr units
    radii_mat = np.zeros((w_pop, n_e), dtype=np.float64)
    for e in range(n_e):
        we = _wrap_coords(pos[:, e, :], L)
        radii_mat[:, e] = _as_f64(np.sqrt(_np_sum_axis(_as_f64(we * we), -1)))
    r_sorted = _np_sort_axis1(radii_mat)
    mean_radii = [float(np.mean(r_sorted[:, e])) for e in range(n_e)]

    return {
        "L": L,
        "Z": Z,
        "alpha": alpha,
        "state": state,
        "E_Ry": e_mean,
        "se_Ry": e_se,
        "E_raw": e_mean * ry,
        "se_raw": e_se * ry,
        "mean_sorted_radii": mean_radii,
        "n_hops_total": n_hops_total,
    }


# ---------------------------------------------------------------------------
# Continuum extrapolations (weighted alpha -> 0)
# ---------------------------------------------------------------------------


def _wls_extrapolate(
    alphas: list[float],
    values: list[float],
    errors: list[float],
) -> dict[str, Any]:
    """Weighted least-squares alpha->0 extrapolations with propagated Monte Carlo errors."""
    ax = _as_f64(alphas)
    yv = _as_f64(values)
    sv = _np_max_f(_as_f64(errors), 1e-12)
    w = 1.0 / (sv * sv)

    def _fit_design(cols: list[NDArray[np.float64]]) -> tuple[float, float]:
        # Solve weighted normal equations (X^T W X) beta = X^T W y
        x_mat = _np_column_stack(cols)
        wx = w[:, None] * x_mat
        xtwx = x_mat.T @ wx
        xtwy = wx.T @ yv
        cov = _as_f64(np.linalg.inv(xtwx))
        beta = cov @ xtwy
        return float(beta[0]), math.sqrt(max(float(cov[0, 0]), 0.0))

    a2 = ax * ax
    c0_a2, se_a2 = _fit_design([np.ones_like(ax), a2])
    c0_lin, se_lin = _fit_design([np.ones_like(ax), ax])
    if len(alphas) >= 4:
        c0_a2_quad, se_a2_quad = _fit_design([np.ones_like(ax), a2, a2 * a2])
    else:
        c0_a2_quad, se_a2_quad = c0_a2, se_a2

    # Unweighted small-3 check
    c_small3 = _np_polyfit(a2[-3:], yv[-3:], 1)
    return {
        "even_a2": c0_a2,
        "even_a2_se": se_a2,
        "even_a2_quad": c0_a2_quad,
        "even_a2_quad_se": se_a2_quad,
        "linear_alpha": c0_lin,
        "linear_alpha_se": se_lin,
        "small3_a2": float(c_small3[1]),
    }


# ---------------------------------------------------------------------------
# Helium 1s2s and 1s2p exchange splittings with discrete walkers
# ---------------------------------------------------------------------------


def helium_walkers_at_point(
    L: int,
    alpha: float,
    n_walkers: int = 1600,
    t_burn_ry: float = 2.5,
    t_meas_ry: float = 5.0,
    seed: int = 7,
) -> dict[str, Any]:
    """Run two signed BCC walkers on box L for He 1s2s (1S, 3S) and 1s2p (1P, 3P)."""
    r_1s2s_1s = run_ct_gfmc_walkers(
        L, 2, alpha, "1s2s_1S", n_e=2, init_sign=-1.0,
        n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed,
    )
    r_1s2s_3s = run_ct_gfmc_walkers(
        L, 2, alpha, "1s2s_3S", n_e=2, init_sign=None,
        n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed + 1,
    )
    r_1s2p_1p = run_ct_gfmc_walkers(
        L, 2, alpha, "1s2p_1P", n_e=2, init_sign=None,
        n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed + 2,
    )
    r_1s2p_3p = run_ct_gfmc_walkers(
        L, 2, alpha, "1s2p_3P", n_e=2, init_sign=None,
        n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed + 3,
    )

    d2s = float(r_1s2s_1s["E_Ry"]) - float(r_1s2s_3s["E_Ry"])
    s2s = math.hypot(float(r_1s2s_1s["se_Ry"]), float(r_1s2s_3s["se_Ry"]))
    d2p = float(r_1s2p_1p["E_Ry"]) - float(r_1s2p_3p["E_Ry"])
    s2p = math.hypot(float(r_1s2p_1p["se_Ry"]), float(r_1s2p_3p["se_Ry"]))
    ratio = d2s / d2p if abs(d2p) > 1e-12 else float("nan")
    sig_ratio = abs(ratio) * math.hypot(s2s / max(abs(d2s), 1e-12), s2p / max(abs(d2p), 1e-12))

    return {
        "L": L,
        "alpha": alpha,
        "L_alpha": L * alpha,
        "E_1s2s_1S_Ry": float(r_1s2s_1s["E_Ry"]),
        "se_1s2s_1S_Ry": float(r_1s2s_1s["se_Ry"]),
        "E_1s2s_3S_Ry": float(r_1s2s_3s["E_Ry"]),
        "se_1s2s_3S_Ry": float(r_1s2s_3s["se_Ry"]),
        "E_1s2p_1P_Ry": float(r_1s2p_1p["E_Ry"]),
        "se_1s2p_1P_Ry": float(r_1s2p_1p["se_Ry"]),
        "E_1s2p_3P_Ry": float(r_1s2p_3p["E_Ry"]),
        "se_1s2p_3P_Ry": float(r_1s2p_3p["se_Ry"]),
        "d1s2s_Ry": d2s,
        "se_d1s2s_Ry": s2s,
        "d1s2p_Ry": d2p,
        "se_d1s2p_Ry": s2p,
        "ratio": ratio,
        "se_ratio": sig_ratio,
    }


@disk_cache
def _helium_exchange_splittings_cached(
    points: tuple[tuple[int, float], ...],
    n_walkers: int,
    t_burn_ry: float,
    t_meas_ry: float,
    seed: int,
) -> Mapping[str, Any]:
    return freeze(_helium_exchange_splittings_uncached(
        points=points, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed,
    ))


def helium_exchange_splittings(
    points: tuple[tuple[int, float], ...],
    n_walkers: int,
    t_burn_ry: float,
    t_meas_ry: float,
    seed: int = 200,
) -> dict[str, Any]:
    """The alpha -> 0 sweep of run 2264 (CRY-NEW-30): He I's 1s2s and 1s2p singlet-triplet splits from two signed
    walkers at each (box L, coupling alpha) of `points`, extrapolated to alpha -> 0 by weighted least squares and set
    beside NIST He I. The run's own grid (L alpha about 24: (128, 0.20), (160, 0.15), (208, 0.12), (256, 0.10),
    (320, 0.08), 1600 walkers) and its box check are in sims/run2264/lab_notes.md."""
    pts = tuple((int(L_v), float(a_v)) for L_v, a_v in points)
    return dict(_helium_exchange_splittings_cached(
        pts, int(n_walkers), float(t_burn_ry), float(t_meas_ry), int(seed),
    ))


def _helium_exchange_splittings_uncached(
    points: tuple[tuple[int, float], ...],
    n_walkers: int,
    t_burn_ry: float,
    t_meas_ry: float,
    seed: int = 200,
) -> dict[str, Any]:
    nist = nist_helium_splittings()
    sweep = [
        helium_walkers_at_point(L_val, a_val, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry,
                                seed=seed + 10 * idx)
        for idx, (L_val, a_val) in enumerate(points)
    ]

    alphas = [float(r["alpha"]) for r in sweep]
    d2s_vals = [float(r["d1s2s_Ry"]) for r in sweep]
    d2s_errs = [float(r["se_d1s2s_Ry"]) for r in sweep]
    d2p_vals = [float(r["d1s2p_Ry"]) for r in sweep]
    d2p_errs = [float(r["se_d1s2p_Ry"]) for r in sweep]

    ext_2s = _wls_extrapolate(alphas, d2s_vals, d2s_errs)
    ext_2p = _wls_extrapolate(alphas, d2p_vals, d2p_errs)

    r_even = float(ext_2s["even_a2"]) / float(ext_2p["even_a2"])
    r_even_se = abs(r_even) * math.hypot(
        float(ext_2s["even_a2_se"]) / float(ext_2s["even_a2"]),
        float(ext_2p["even_a2_se"]) / float(ext_2p["even_a2"]),
    )
    r_quad = float(ext_2s["even_a2_quad"]) / float(ext_2p["even_a2_quad"])
    r_quad_se = abs(r_quad) * math.hypot(
        float(ext_2s["even_a2_quad_se"]) / max(abs(float(ext_2s["even_a2_quad"])), 1e-9),
        float(ext_2p["even_a2_quad_se"]) / max(abs(float(ext_2p["even_a2_quad"])), 1e-9),
    )

    sig_2s_mc = abs(float(ext_2s["even_a2"]) - float(nist["d1s2s_R_H"])) / float(ext_2s["even_a2_se"])
    sig_2p_mc = abs(float(ext_2p["even_a2"]) - float(nist["d1s2p_R_H"])) / float(ext_2p["even_a2_se"])
    sig_2s_nist = abs(float(ext_2s["even_a2"]) - float(nist["d1s2s_R_H"])) / float(nist["d1s2s_sigma_R_H"])
    sig_2p_nist = abs(float(ext_2p["even_a2"]) - float(nist["d1s2p_R_H"])) / float(nist["d1s2p_sigma_R_H"])

    return {
        "nist": nist,
        "sweep": sweep,
        "extrapolations": {
            "d1s2s_Ry": ext_2s,
            "d1s2p_Ry": ext_2p,
            "ratio_even_a2": r_even,
            "ratio_even_a2_se": r_even_se,
            "ratio_even_a2_quad": r_quad,
            "ratio_even_a2_quad_se": r_quad_se,
            "mc_z_d1s2s_even": sig_2s_mc,
            "mc_z_d1s2p_even": sig_2p_mc,
            "nist_sigma_d1s2s": sig_2s_nist,
            "nist_sigma_d1s2p": sig_2p_nist,
        },
    }


# ---------------------------------------------------------------------------
# Lithium swap-antisymmetry audit and three signed walkers
# ---------------------------------------------------------------------------


@disk_cache
def _swap_sign_audit_cached(L: int, alpha: float) -> Mapping[str, Any]:
    return freeze(_swap_sign_audit_uncached(L=L, alpha=alpha))


def swap_sign_audit(L: int = 12, alpha: float = 0.25) -> dict[str, Any]:
    """Check whether {a, -a} inversion commutes with G_12 or implies Pauli swap symmetry."""
    return dict(_swap_sign_audit_cached(int(L), float(alpha)))


def _swap_sign_audit_uncached(L: int, alpha: float) -> dict[str, Any]:
    lat = feynman_kac.bcc_lattice(L)
    n = lat.n
    v_2e = feynman_kac.two_body_potential(L, alpha)
    g1 = feynman_kac.lattice_green_function(L)
    g_12 = v_2e - alpha * (-2.0 * g1[:, None] - 2.0 * g1[None, :])
    inv = _as_i64(lat.mirror)

    g_p1 = g_12[inv, :]
    comm_p1_g12 = float(np.max(np.abs(g_p1 - g_12))) / float(np.max(np.abs(g_12)))
    g_p12 = g_12[inv, :][:, inv]
    comm_p12_g12 = float(np.max(np.abs(g_p12 - g_12)))

    p_sp = _as_f64(lat.hop.toarray())
    h_1 = np.eye(n) - p_sp + _np_diag(feynman_kac.coulomb_potential(L, Z=2, alpha=alpha)["V"])
    comm_p1_h1 = float(np.max(np.abs(h_1[inv, :][:, inv] - h_1)))
    comm_swap_v2e = float(np.max(np.abs(v_2e.T - v_2e)))

    pot = feynman_kac.coulomb_potential(L, Z=2, alpha=alpha)
    _, evec = feynman_kac.solve_fk_hamiltonian(L, pot["V"], k=2)
    psi_1s = _as_f64(evec[:, 0])
    p_1s_sign = float(np.sum(psi_1s * psi_1s[inv]))
    prod_1s2 = np.outer(psi_1s, psi_1s)
    inv_both_on_1s2 = float(np.sum(prod_1s2 * prod_1s2[inv, :][:, inv]))
    swap_minus_on_1s2 = math.sqrt(float(np.sum((0.5 * (prod_1s2 - prod_1s2.T)) ** 2)))

    return {
        "L": L,
        "alpha": alpha,
        "comm_single_inversion_G12_rel": comm_p1_g12,
        "comm_both_inversion_G12": comm_p12_g12,
        "comm_single_inversion_H1": comm_p1_h1,
        "comm_swap_V2e": comm_swap_v2e,
        "inversion_parity_of_1s": p_1s_sign,
        "both_inversion_on_1s2": inv_both_on_1s2,
        "antisymmetrized_1s2_norm": swap_minus_on_1s2,
        "derived_from_chronon_pair": False,
        "verdict": "not derived from {a, -a}; the swap sign comes from the sixteen's fermion modes (observer.quantum.fermions, run 2323)",
    }


def lithium_walkers_at_point(
    L: int,
    alpha: float,
    n_walkers: int = 1200,
    t_burn_ry: float = 2.0,
    t_meas_ry: float = 4.0,
    seed: int = 300,
) -> dict[str, Any]:
    """Run 3-walker Li I (boson, 2S, 2P, 4S), 2-walker Li II (1s^2), and 1-walker Li III (1s)."""
    r_bos = run_ct_gfmc_walkers(
        L, 3, alpha, "boson", n_e=3, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed
    )
    r_2s = run_ct_gfmc_walkers(
        L, 3, alpha, "2S", n_e=3, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed + 1
    )
    r_2p = run_ct_gfmc_walkers(
        L, 3, alpha, "2P", n_e=3, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed + 2
    )
    r_4s = run_ct_gfmc_walkers(
        L, 3, alpha, "4S", n_e=3, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed + 3
    )
    r_li2 = run_ct_gfmc_walkers(
        L, 3, alpha, "1s2", n_e=2, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed + 4
    )
    r_li3 = run_ct_gfmc_walkers(
        L, 3, alpha, "1s", n_e=1, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed + 5
    )

    r_h_ev = atom.limit("H_I").x * CM_INV_TO_EV
    e_bos, se_bos = float(r_bos["E_Ry"]), float(r_bos["se_Ry"])
    e_2s, se_2s = float(r_2s["E_Ry"]), float(r_2s["se_Ry"])
    e_2p, se_2p = float(r_2p["E_Ry"]), float(r_2p["se_Ry"])
    e_4s, se_4s = float(r_4s["E_Ry"]), float(r_4s["se_Ry"])
    e_li2, se_li2 = float(r_li2["E_Ry"]), float(r_li2["se_Ry"])
    e_li3, se_li3 = float(r_li3["E_Ry"]), float(r_li3["se_Ry"])

    ie1_ry = e_li2 - e_2s
    se_ie1_ry = math.hypot(se_li2, se_2s)
    ie2_ry = e_li3 - e_li2
    se_ie2_ry = math.hypot(se_li3, se_li2)
    ie3_ry = -e_li3
    se_ie3_ry = se_li3
    gap_ry = e_2p - e_2s
    se_gap_ry = math.hypot(se_2p, se_2s)

    radii_bos = cast(list[float], r_bos["mean_sorted_radii"])
    radii_2s = cast(list[float], r_2s["mean_sorted_radii"])

    return {
        "L": L,
        "alpha": alpha,
        "E_boson_Ry": e_bos,
        "se_boson_Ry": se_bos,
        "E_2S_Ry": e_2s,
        "se_2S_Ry": se_2s,
        "E_2P_Ry": e_2p,
        "se_2P_Ry": se_2p,
        "E_4S_Ry": e_4s,
        "se_4S_Ry": se_4s,
        "E_Li_II_Ry": e_li2,
        "se_Li_II_Ry": se_li2,
        "E_Li_III_Ry": e_li3,
        "se_Li_III_Ry": se_li3,
        "IE_Li_I_eV": ie1_ry * r_h_ev,
        "se_IE_Li_I_eV": se_ie1_ry * r_h_ev,
        "IE_Li_II_eV": ie2_ry * r_h_ev,
        "se_IE_Li_II_eV": se_ie2_ry * r_h_ev,
        "IE_Li_III_eV": ie3_ry * r_h_ev,
        "se_IE_Li_III_eV": se_ie3_ry * r_h_ev,
        "gap_2P_2S_eV": gap_ry * r_h_ev,
        "se_gap_2P_2S_eV": se_gap_ry * r_h_ev,
        "radii_boson_bohr": [r * alpha for r in radii_bos],
        "radii_2S_bohr": [r * alpha for r in radii_2s],
        "third_electron_in_2s": e_2s < e_2p and e_2s < e_4s and radii_2s[2] > radii_bos[2],
        "boson_collapsed_below_2S": e_bos < e_2s,
    }


@disk_cache
def _lithium_three_walker_cached(
    points: tuple[tuple[int, float], ...],
    n_walkers: int,
    t_burn_ry: float,
    t_meas_ry: float,
    seed: int,
) -> Mapping[str, Any]:
    return freeze(_lithium_three_walker_uncached(
        points=points, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry, seed=seed,
    ))


def lithium_three_walker(
    points: tuple[tuple[int, float], ...],
    n_walkers: int,
    t_burn_ry: float,
    t_meas_ry: float,
    seed: int = 300,
) -> dict[str, Any]:
    """The alpha -> 0 sweep of run 2264 (CRY-NEW-31): three signed walkers for Li I (boson, 2S, 2P, 4S), two for Li II
    and one for Li III at each (box L, coupling alpha) of `points`, the ionization energies and the 2P - 2S gap
    extrapolated to alpha -> 0 beside NIST. The run's own grid ((96, 0.20), (128, 0.15), (192, 0.10), (256, 0.08),
    900 walkers) is in sims/run2264/lab_notes.md; the swap-sign audit is `swap_sign_audit`."""
    pts = tuple((int(L_v), float(a_v)) for L_v, a_v in points)
    return dict(_lithium_three_walker_cached(
        pts, int(n_walkers), float(t_burn_ry), float(t_meas_ry), int(seed),
    ))


def _lithium_three_walker_uncached(
    points: tuple[tuple[int, float], ...],
    n_walkers: int,
    t_burn_ry: float,
    t_meas_ry: float,
    seed: int = 300,
) -> dict[str, Any]:
    nist = nist_lithium_reference()
    sweep = [
        lithium_walkers_at_point(L_val, a_val, n_walkers=n_walkers, t_burn_ry=t_burn_ry, t_meas_ry=t_meas_ry,
                                 seed=seed + 20 * idx)
        for idx, (L_val, a_val) in enumerate(points)
    ]

    alphas = [float(r["alpha"]) for r in sweep]
    ext_ie1 = _wls_extrapolate(alphas, [float(r["IE_Li_I_eV"]) for r in sweep], [float(r["se_IE_Li_I_eV"]) for r in sweep])
    ext_ie2 = _wls_extrapolate(alphas, [float(r["IE_Li_II_eV"]) for r in sweep], [float(r["se_IE_Li_II_eV"]) for r in sweep])
    ext_ie3 = _wls_extrapolate(alphas, [float(r["IE_Li_III_eV"]) for r in sweep], [float(r["se_IE_Li_III_eV"]) for r in sweep])
    ext_gap = _wls_extrapolate(alphas, [float(r["gap_2P_2S_eV"]) for r in sweep], [float(r["se_gap_2P_2S_eV"]) for r in sweep])

    return {
        "nist": nist,
        "sweep": sweep,
        "extrapolations": {
            "IE_Li_I_eV": ext_ie1,
            "IE_Li_II_eV": ext_ie2,
            "IE_Li_III_eV": ext_ie3,
            "gap_2P_2S_eV": ext_gap,
            "mc_z_IE_Li_I": abs(float(ext_ie1["even_a2"]) - float(nist["IE_Li_I_eV"])) / float(ext_ie1["even_a2_se"]),
            "mc_z_IE_Li_II": abs(float(ext_ie2["even_a2"]) - float(nist["IE_Li_II_eV"])) / float(ext_ie2["even_a2_se"]),
            "mc_z_IE_Li_III": abs(float(ext_ie3["even_a2"]) - float(nist["IE_Li_III_eV"])) / float(ext_ie3["even_a2_se"]),
            "mc_z_gap_2P_2S": abs(float(ext_gap["even_a2"]) - float(nist["Li_I_2P_2S_eV"])) / float(ext_gap["even_a2_se"]),
        },
    }
