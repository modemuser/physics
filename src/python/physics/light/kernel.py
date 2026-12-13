"""Free-walk zero-frequency Green kernel and hydrogen from physics.light charges (run 2276).

Connects three objects exactly on the four-link BCC net:
1. Diffusive free 8-link random walk P (hat P(q) = cos qx cos qy cos qz = 1 - lambda(q)):
   zero-frequency summed spread S_diff(q) = sum_{n>=0} P^n(q) = 1 / lambda(q) = 2 K_atom(q),
   with S_diff(0) = G0 = Gamma(1/4)^4 / (4 pi^3) and K_atom(0) = G0 / 2.
2. Massless unitary walk V_L(2q) = walk.tick(2q, walk.L) on the +-omega(q) branch
   (cos omega = 1 - lambda(q)): |(1 - e^{i omega(q)})^-1|^2 = 1 / (2 lambda(q)) = K_atom(q)
   with exact factor 1 (two-sided chronon/anti-chronon zero-frequency Born Green function).
3. Large-r asymptotic from the 4 BCC Brillouin-zone poles (0,0,0), (pi,pi,0), (pi,0,pi), (0,pi,pi):
   K_walk(r) -> 4 * (1 / (4 pi r)) = 1 / (pi r), so pi * K_walk(r) -> 1 / r.

Evaluates physics.light.light_charge on electron roots and CRY-1873 nucleon roots (10 proton-like,
10 neutron-like), then solves parity-reduced hydrogen with V(r) = q_e q_p (pi alpha) K_walk(r),
keeping the dimensionless coupling alpha put in.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import math
from typing import Any, Callable

import numpy as np
from numpy.typing import NDArray
import scipy.fft as sfft  # type: ignore[import-untyped]
import scipy.sparse.linalg as spla  # type: ignore[import-untyped]

from physics.atoms import on_the_net
from physics import e8
from physics import light
from physics.modem import screen
from physics.machine import tick
from physics.quantum import walk

FloatArray = NDArray[np.float64]
IntArray = NDArray[np.intp]

_np_meshgrid: Any = getattr(np, "meshgrid")
_np_stack: Any = getattr(np, "stack")
_np_lstsq: Any = getattr(np.linalg, "lstsq")
_np_where: Any = getattr(np, "where")
_np_flatnonzero: Any = getattr(np, "flatnonzero")
_np_clip: Any = getattr(np, "clip")
_sfft_dct: Any = getattr(sfft, "dct")
_sfft_idct: Any = getattr(sfft, "idct")
_sfft_dst: Any = getattr(sfft, "dst")
_sfft_idst: Any = getattr(sfft, "idst")

G0: float = math.gamma(0.25) ** 4 / (4.0 * math.pi ** 3)


def _eo_bits(r: e8.Root) -> tuple[int, int]:
    """Even- and odd-tick bit sums over one 30-tick day (as in CRY-1873)."""
    wt = np.asarray(tick.tick_matrix(), dtype=np.int64)
    th = np.asarray(e8.THETA, dtype=np.int64)
    c8 = np.asarray(e8.CARTAN, dtype=np.int64)
    cur = np.asarray(r, dtype=np.int64)
    ev = 0
    od = 0
    for t in range(30):
        cur = wt @ cur
        bit = int(cur @ c8 @ th)
        if t % 2 == 0:
            ev += bit
        else:
            od += bit
    return (ev, od)


def light_charges_audit() -> dict[str, Any]:
    """Evaluate physics.light.light_charge on electron roots and CRY-1873 nucleon roots."""
    chis = screen.five_chi()
    e_right = e8.neg(chis[0])
    q_e_right = light.light_charge(e_right)

    # Left electron roots in tick's frame (10 roots of kind L with charge -1)
    from physics import particles
    e_left_roots = [
        r for r in e8.ROOTS
        if particles.particle(r).name == "L" and particles.particle(r).charge == -1
    ]
    q_e_left = sorted({light.light_charge(r) for r in e_left_roots})

    # Reconstruct CRY-1873's 20 nucleon roots on the five places h_i = screen.five_chi()
    nucleons = [
        r for r in e8.ROOTS
        if sorted(e8.inner(r, h) for h in chis) == [0, 0, 1, 1, 1]
    ]
    # CRY-1873 EO bit sums split the 20 into two rings of 10: (-9, 6) and (6, -9)
    eo_groups: dict[tuple[int, int], list[e8.Root]] = {}
    for r in nucleons:
        eo_groups.setdefault(_eo_bits(r), []).append(r)

    group_summary: dict[str, Any] = {}
    proton_like_roots: list[e8.Root] = []
    neutron_like_roots: list[e8.Root] = []
    for eo, rs in sorted(eo_groups.items()):
        ys = sorted({light.hypercharge_from_chronons(r) for r in rs})
        t3s = sorted({light.t3_from_w(r) for r in rs})
        qs = sorted({light.light_charge(r) for r in rs})
        tf_kinds = sorted({particles.particle(r).name for r in rs})
        group_summary[str(eo)] = {
            "count": len(rs),
            "Y": [str(v) for v in ys],
            "T3": [str(v) for v in t3s],
            "Q": [str(v) for v in qs],
            "tick_frame_kinds": tf_kinds,
        }
        if qs == [Fraction(1, 1)]:
            proton_like_roots.extend(rs)
        elif qs == [Fraction(0, 1)]:
            neutron_like_roots.extend(rs)

    # Check single changer c = p - n across slots (two nucleons sharing the same 3 places)
    changers: set[e8.Root] = set()
    for p in proton_like_roots:
        p_places = tuple(i for i, h in enumerate(chis) if e8.inner(p, h) == 1)
        for n in neutron_like_roots:
            n_places = tuple(i for i, h in enumerate(chis) if e8.inner(n, h) == 1)
            if p_places == n_places:
                diff = tuple(p[k] - n[k] for k in range(8))
                if diff in e8.INDEX:
                    changers.add(diff)

    q_p = light.light_charge(proton_like_roots[0])
    q_n = light.light_charge(neutron_like_roots[0])
    return {
        "q_e_right": str(q_e_right),
        "q_e_left": [str(v) for v in q_e_left],
        "nucleon_total": len(nucleons),
        "eo_groups": group_summary,
        "proton_like_count": len(proton_like_roots),
        "neutron_like_count": len(neutron_like_roots),
        "q_p": str(q_p),
        "q_n": str(q_n),
        "q_e_times_q_p": int(q_e_right * q_p),
        "changer_is_U2": changers == {screen.U2},
        "changer_is_neg_U2": changers == {e8.neg(screen.U2)},
        "changer_count": len(changers),
    }


def free_walk_kernel_audit(L: int = 64) -> dict[str, Any]:
    """Compare zero-frequency diffusive walk sum, unitary walk |(1 - U)^-1|^2, and on_the_net.kernel_table."""
    q = 2.0 * math.pi * np.fft.fftfreq(L)
    qx, qy, qz = _np_meshgrid(q, q, q, indexing="ij")
    cphi = np.asarray(np.cos(qx) * np.cos(qy) * np.cos(qz), dtype=np.float64)
    lam = np.asarray(1.0 - cphi, dtype=np.float64)

    # 1. Diffusive 8-link walk P: P_hat(q) = cphi = 1 - lam(q); S_diff(q) = 1 / lam(q) for lam > 0
    s_diff_k = np.zeros_like(lam, dtype=np.float64)
    k_atom_k = np.zeros_like(lam, dtype=np.float64)
    nz = lam > 1e-12
    s_diff_k[nz] = 1.0 / lam[nz]
    k_atom_k[nz] = 1.0 / (2.0 * lam[nz])
    # Zero modes (lam == 0) occur at the 4 BCC Brillouin-zone poles:
    # (0,0,0), (pi,pi,0), (pi,0,pi), (0,pi,pi)
    poles = int(np.sum(lam <= 1e-12))

    s_diff_real = np.fft.ifftn(s_diff_k).real
    k_atom_real = np.fft.ifftn(k_atom_k).real

    ii = np.indices((L, L, L)).reshape(3, -1)
    bcc = (ii[0] % 2 == ii[1] % 2) & (ii[1] % 2 == ii[2] % 2)
    xs, ys, zs = ii[0][bcc], ii[1][bcc], ii[2][bcc]

    max_diff_2k = float(np.max(np.abs(s_diff_real[xs, ys, zs] - 2.0 * k_atom_real[xs, ys, zs])))

    # Literal time-step convergence of sum_{n=0}^N (P^n - 1/N_s) vs S_diff on L=32
    L_small = 32
    ii_s = np.indices((L_small, L_small, L_small)).reshape(3, -1)
    bcc_s = (ii_s[0] % 2 == ii_s[1] % 2) & (ii_s[1] % 2 == ii_s[2] % 2)
    xs_s, ys_s, zs_s = ii_s[0][bcc_s], ii_s[1][bcc_s], ii_s[2][bcc_s]
    n_sites_s = len(xs_s)
    site_map = np.full((L_small, L_small, L_small), -1, dtype=np.intp)
    site_map[xs_s, ys_s, zs_s] = np.arange(n_sites_s, dtype=np.intp)
    steps_8 = tuple((dx, dy, dz) for dx in (-1, 1) for dy in (-1, 1) for dz in (-1, 1))
    cur = np.zeros(n_sites_s, dtype=np.float64)
    cur[int(site_map[0, 0, 0])] = 1.0
    acc = np.zeros(n_sites_s, dtype=np.float64)
    inv_ns = 1.0 / float(n_sites_s)
    n_steps = 400
    for _ in range(n_steps):
        acc += cur - inv_ns
        nxt = np.zeros(n_sites_s, dtype=np.float64)
        for dx, dy, dz in steps_8:
            nxt += cur[site_map[(xs_s + dx) % L_small, (ys_s + dy) % L_small, (zs_s + dz) % L_small]]
        cur = nxt / 8.0
    acc += 0.5 * (cur - inv_ns)

    qs_small = 2.0 * math.pi * np.fft.fftfreq(L_small)
    qx_s, qy_s, qz_s = _np_meshgrid(qs_small, qs_small, qs_small, indexing="ij")
    lam_s = 1.0 - np.cos(qx_s) * np.cos(qy_s) * np.cos(qz_s)
    s_exact_k = np.zeros_like(lam_s)
    nz_s = lam_s > 1e-12
    s_exact_k[nz_s] = 1.0 / lam_s[nz_s]
    s_exact_real = np.fft.ifftn(s_exact_k).real[xs_s, ys_s, zs_s]
    time_sum_err = float(np.max(np.abs(acc - s_exact_real)))

    # 2. Massless unitary walk V_L(2q) = walk.tick(2q, walk.L)
    rng = np.random.default_rng(7)
    q_samples = rng.uniform(-1.2, 1.2, (24, 3))
    max_omega_err = 0.0
    max_res_re_err = 0.0
    theta_ratios: list[float] = []
    small_theta_ratios: list[float] = []
    for q_vec in q_samples:
        u_mat = walk.tick(2.0 * q_vec, walk.L)
        evs = np.linalg.eigvals(u_mat)
        c_omega = float(np.cos(q_vec[0]) * np.cos(q_vec[1]) * np.cos(q_vec[2]))
        lam_q = 1.0 - c_omega
        omega_q = math.acos(max(-1.0, min(1.0, c_omega)))
        # Pick the eigenvalue matching e^{+i omega_q}
        ev_omega = min(evs, key=lambda z: abs(z - np.exp(1j * omega_q)))
        born_green = float(abs(1.0 / (1.0 - ev_omega)) ** 2)
        target_k = 1.0 / (2.0 * lam_q)
        max_omega_err = max(max_omega_err, abs(born_green - target_k))
        res_re = float((1.0 / (1.0 - ev_omega)).real)
        max_res_re_err = max(max_res_re_err, abs(res_re - 0.5))

        # Compare theta branch
        theta_q = 0.5 * math.acos(max(-1.0, min(1.0, float(np.cos(2.0 * q_vec[0]) * np.cos(2.0 * q_vec[1]) * np.cos(2.0 * q_vec[2])))))
        k_theta = 1.0 / (2.0 * (1.0 - math.cos(theta_q)))
        theta_ratios.append(k_theta / target_k)

    for q_small in (0.01, 0.05, 0.1, 0.2):
        qv = (q_small, 0.5 * q_small, 0.25 * q_small)
        lam_q = 1.0 - math.cos(qv[0]) * math.cos(qv[1]) * math.cos(qv[2])
        theta_q = 0.5 * math.acos(math.cos(2.0 * qv[0]) * math.cos(2.0 * qv[1]) * math.cos(2.0 * qv[2]))
        small_theta_ratios.append((1.0 / (2.0 * (1.0 - math.cos(theta_q)))) / (1.0 / (2.0 * lam_q)))

    # 3. Infinite-lattice table comparison with on_the_net.kernel_table
    kinf_walk, n_tab = walk_green_table()
    kinf_atom, n_atom = on_the_net.kernel_table()
    n_chk = min(n_tab, n_atom)
    xi, yi, zi = np.indices((n_chk, n_chk, n_chk))
    sub = (xi % 2 == yi % 2) & (yi % 2 == zi % 2)
    max_atom_diff = float(np.max(np.abs(kinf_walk[:n_chk, :n_chk, :n_chk][sub] - kinf_atom[:n_chk, :n_chk, :n_chk][sub])))
    k0_err = abs(float(kinf_walk[0, 0, 0]) - 0.5 * G0)

    # Check large-r asymptotic pi * r * K_walk(r) -> 1
    r_test = np.sqrt(xi ** 2 + yi ** 2 + zi ** 2)
    far_sel = sub & (r_test >= 30.0) & (r_test <= 50.0)
    pi_r_k = math.pi * r_test[far_sel] * kinf_walk[:n_chk, :n_chk, :n_chk][far_sel]

    return {
        "L": L,
        "bz_poles": poles,
        "diffusive_vs_2K_max_err": max_diff_2k,
        "time_step_sum_400_vs_exact_err_L32": time_sum_err,
        "unitary_omega_born_green_vs_K_max_err": max_omega_err,
        "unitary_first_order_real_part_max_err_from_half": max_res_re_err,
        "theta_vs_omega_ratio_small_q": small_theta_ratios,
        "theta_vs_omega_ratio_range_random_q": [min(theta_ratios), max(theta_ratios)],
        "K_walk_0": float(kinf_walk[0, 0, 0]),
        "G0_half": 0.5 * G0,
        "K_walk_0_err": k0_err,
        "K_walk_vs_atom_kernel_table_max_err": max_atom_diff,
        "pi_r_K_walk_r30_50_min_max": [float(np.min(pi_r_k)), float(np.max(pi_r_k))],
        "normalisation_factors": {
            "unitary_born_omega_to_K": "1",
            "diffusive_sum_to_K": "1/2",
            "K_to_1_over_r": "pi",
            "diffusive_sum_to_1_over_r": "pi/2",
            "bz_pole_count": poles,
        },
    }


@lru_cache(maxsize=2)
def walk_green_table(L_ref: int = 256) -> tuple[FloatArray, int]:
    """Infinite-net zero-frequency walk kernel K_walk(dx, dy, dz) from 1/(2 lambda(q)) on L_ref=256."""
    q = 2.0 * math.pi * np.fft.fftfreq(L_ref)
    qh = 2.0 * math.pi * np.fft.rfftfreq(L_ref)
    lam = 1.0 - np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(qh)[None, None, :]
    inv = np.zeros_like(lam, dtype=np.float64)
    nz = lam > 1e-12
    inv[nz] = 1.0 / (2.0 * lam[nz])
    k_grid = np.asarray(np.fft.irfftn(inv, s=(L_ref, L_ref, L_ref), axes=(0, 1, 2)), dtype=np.float64)
    n_tab = 64
    ks = k_grid[:n_tab, :n_tab, :n_tab].copy()
    xi, yi, zi = np.indices((n_tab, n_tab, n_tab), dtype=np.float64)
    sub = ((xi % 2) == (yi % 2)) & ((yi % 2) == (zi % 2))
    r_grid = np.sqrt(xi ** 2 + yi ** 2 + zi ** 2)
    c4 = xi ** 4 + yi ** 4 + zi ** 4 - 0.6 * (r_grid ** 4)
    fit = sub & (r_grid >= 12.0) & (r_grid <= 52.0)
    a_mat = np.asarray(_np_stack([r_grid[fit] ** 2, np.ones(int(fit.sum())), c4[fit]], axis=1), dtype=np.float64)
    y_tgt = 1.0 / (math.pi * r_grid[fit]) - ks[fit]
    coef_raw = _np_lstsq(a_mat, y_tgt, rcond=None)[0]
    coef = np.asarray(coef_raw, dtype=np.float64)
    k_inf = ks + float(coef[1]) + float(coef[0]) * (r_grid ** 2) + float(coef[2]) * c4
    return k_inf, n_tab


def walk_kernel_at(dx: FloatArray, dy: FloatArray, dz: FloatArray) -> FloatArray:
    """Evaluate derived K_walk(dx, dy, dz) (~ 1/(pi r) far out) on non-negative integer BCC offsets."""
    k_inf, n_tab = walk_green_table()
    ix = dx.astype(np.intp)
    iy = dy.astype(np.intp)
    iz = dz.astype(np.intp)
    r = np.sqrt(dx * dx + dy * dy + dz * dz)
    inside = (ix < n_tab) & (iy < n_tab) & (iz < n_tab) & (r < float(n_tab - 1))
    out = 1.0 / (math.pi * np.maximum(r, 1e-9))
    out[inside] = k_inf[ix[inside], iy[inside], iz[inside]]
    return out


@dataclass(frozen=True)
class ParitySector:
    """Parity sector (px, py, pz) in {'e', 'o'}^3 on periodic BCC box L (L % 4 == 0)."""

    L: int
    par: str
    shape: tuple[int, int, int]
    idx: IntArray
    sw: FloatArray
    inv_sw: FloatArray
    r: FloatArray
    t_kin: FloatArray
    v_pot: FloatArray
    n: int

    def _transform(self, arr: FloatArray, inverse: bool = False) -> FloatArray:
        out = arr
        for ax_i, p in enumerate(self.par):
            if p == "e":
                fn: Callable[..., FloatArray] = _sfft_idct if inverse else _sfft_dct
            else:
                fn = _sfft_idst if inverse else _sfft_dst
            out = np.asarray(fn(out, type=1, axis=ax_i), dtype=np.float64)
        return out

    def matvec(self, vec: FloatArray) -> FloatArray:
        grid = np.zeros(self.shape, dtype=np.float64)
        grid.ravel()[self.idx] = vec * self.inv_sw
        out = self._transform(self.t_kin * self._transform(grid, inverse=False), inverse=True)
        return out.ravel()[self.idx] * self.sw + self.v_pot * vec


def _build_sector(L: int, alpha: float, m: float, par: str, q_product: int) -> ParitySector:
    if L % 4 != 0:
        raise ValueError(f"L must be divisible by 4, got {L}")
    half = L // 2
    axes: list[tuple[FloatArray, FloatArray, FloatArray]] = []
    for p in par:
        if p == "e":
            x = np.arange(0, half + 1, dtype=np.float64)
            w = np.asarray(_np_where((x == 0) | (x == half), 1.0, 2.0), dtype=np.float64)
            k = np.arange(0, half + 1, dtype=np.float64)
        else:
            x = np.arange(1, half, dtype=np.float64)
            w = np.full(half - 1, 2.0, dtype=np.float64)
            k = np.arange(1, half, dtype=np.float64)
        axes.append((x, w, 2.0 * math.pi * k / float(L)))

    shp = (len(axes[0][0]), len(axes[1][0]), len(axes[2][0]))
    gx = axes[0][0][:, None, None].astype(np.int64)
    gy = axes[1][0][None, :, None].astype(np.int64)
    gz = axes[2][0][None, None, :].astype(np.int64)
    sel = ((gx % 2) == (gy % 2)) & ((gy % 2) == (gz % 2))
    idx = np.asarray(_np_flatnonzero(sel.ravel()), dtype=np.intp)
    ix, iy, iz = np.unravel_index(idx, shp)
    vx = axes[0][0][ix]
    vy = axes[1][0][iy]
    vz = axes[2][0][iz]
    w_arr = axes[0][1][ix] * axes[1][1][iy] * axes[2][1][iz]
    sw = np.sqrt(w_arr)
    r = np.sqrt(vx * vx + vy * vy + vz * vz)
    v_pot = float(q_product) * (math.pi * alpha) * walk_kernel_at(vx, vy, vz)
    c0, c1, c2 = np.cos(axes[0][2]), np.cos(axes[1][2]), np.cos(axes[2][2])
    cphi = c0[:, None, None] * c1[None, :, None] * c2[None, None, :]
    t_kin = np.asarray(np.arccos(_np_clip(math.cos(m) * cphi, -1.0, 1.0)) - m, dtype=np.float64)
    return ParitySector(
        L=L,
        par=par,
        shape=shp,
        idx=idx,
        sw=sw,
        inv_sw=1.0 / sw,
        r=r,
        t_kin=t_kin,
        v_pot=v_pot,
        n=len(idx),
    )


def _solve_sector(sec: ParitySector, k_eigs: int) -> list[float]:
    lin_op_cls: Any = getattr(spla, "LinearOperator")
    eigsh_fn: Any = getattr(spla, "eigsh")
    op: Any = lin_op_cls((sec.n, sec.n), matvec=sec.matvec, dtype=np.float64)
    v0 = np.random.default_rng(1).normal(size=sec.n)
    ncv = max(2 * k_eigs + 8, 20)
    ev_raw = eigsh_fn(op, k=k_eigs, which="SA", tol=1e-9, ncv=ncv, maxiter=100000, v0=v0, return_eigenvectors=False)
    return sorted(float(x) for x in ev_raw)


def run_hydrogen_from_light(
    cases: tuple[tuple[float, int], ...] = ((3.0, 192), (4.0, 256), (5.0, 320)),
    m: float = math.pi / 4.0,
) -> dict[str, Any]:
    """Solve hydrogen using derived K_walk and physics.light charges (coupling alpha = 1/(M a_B) put in)."""
    charge_info = light_charges_audit()
    q_prod = int(charge_info["q_e_times_q_p"])
    m_mass = math.tan(m)
    rows: list[dict[str, Any]] = []
    for a_b, l_box in cases:
        alpha = 1.0 / (m_mass * a_b)
        e1_c = -m_mass * (alpha ** 2) / 2.0
        ev_eee = _solve_sector(_build_sector(l_box, alpha, m, "eee", q_prod), 3)
        ev_eeo = _solve_sector(_build_sector(l_box, alpha, m, "eeo", q_prod), 2)
        ev_ooe = _solve_sector(_build_sector(l_box, alpha, m, "ooe", q_prod), 1)

        e_1s, e_2s = ev_eee[0], ev_eee[1]
        e_2p, e_3p = ev_eeo[0], ev_eeo[1]
        e_3d = ev_ooe[0]
        lyman = (e_2p - e_1s) / (-e_1s)
        balmer = (e_3d - e_2p) / (-e_2p)
        rows.append(
            {
                "a_B": a_b,
                "L": l_box,
                "alpha_put_in": alpha,
                "E1_continuum": e1_c,
                "E_1s_over_E1": e_1s / e1_c,
                "E_2s_over_E1": e_2s / e1_c,
                "E_2p_over_E1": e_2p / e1_c,
                "E_3p_over_E1": e_3p / e1_c,
                "E_3d_over_E1": e_3d / e1_c,
                "lyman_alpha_over_limit": lyman,
                "balmer_alpha_over_limit": balmer,
            }
        )

    # 1/a_B^2 Richardson extrapolation from last two points
    r1, r2 = rows[-2], rows[-1]
    inv2_a, inv2_b = 1.0 / (float(r1["a_B"]) ** 2), 1.0 / (float(r2["a_B"]) ** 2)

    def _extrap(key: str) -> float:
        y1, y2 = float(r1[key]), float(r2[key])
        return y2 + (y2 - y1) * inv2_b / (inv2_a - inv2_b)

    extrap = {
        "E_1s_over_E1": _extrap("E_1s_over_E1"),
        "E_2p_over_E1": _extrap("E_2p_over_E1"),
        "E_3p_over_E1": _extrap("E_3p_over_E1"),
        "E_3d_over_E1": _extrap("E_3d_over_E1"),
        "lyman_alpha_over_limit": _extrap("lyman_alpha_over_limit"),
        "balmer_alpha_over_limit": _extrap("balmer_alpha_over_limit"),
    }
    return {
        "charges": charge_info,
        "coupling_note": "alpha = 1/(tan(m) * a_B) is put in; kernel shape and charges are derived",
        "rows": rows,
        "extrapolated_1_over_aB2": extrap,
    }
