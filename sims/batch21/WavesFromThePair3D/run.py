#!/usr/bin/env python3
"""
Batch 21 — X3: WavesFromThePair3D
3D discrete wave evolution (Box Psi_{mu nu} = 4 pi T_{mu nu}) of the 10-component
symmetric pair Psi with 19-point isotropic Laplacian, leapfrog integrator, and
spherical characteristic Sommerfeld outgoing boundary conditions.

Tests:
  1. Conserved circular binary across 5 orbital frequencies (Omega = 0.06..0.12)
     comparing P_FP, P_raw, P_traceless4 (-1/2 Tr^2), and P_no00 against
     P_GR = (32/5) mu^2 d^4 Omega^6 = (1/5) A:A, plus Omega^6 power-law fit.
  2. Box-size convergence across N = 33, 45, 57 and extraction radii.
  3. TT polarisations (h_+ and h_x) at face-on (+z) and edge-on (+x) detectors.
  4. Conserved radial breathing shell (A_{ij} = (T/3) delta_{ij}) demonstrating
     monopole cancellation P_FP ~ 0 vs P_raw != 0.
  5. Null control: static binary (Omega = 0).
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


class SommerfeldBox:
    """3D grid on [-L, L]^3 with 19-pt isotropic Laplacian & spherical Sommerfeld BC."""

    def __init__(self, half_len: int, dt: float):
        self.L = half_len
        self.N = 2 * half_len + 1
        self.dt = dt
        L = self.L
        N = self.N
        coords = np.arange(-L, L + 1, dtype=np.float64)
        self.X, self.Y, self.Z = np.meshgrid(coords, coords, coords, indexing="ij")

        # Identify boundary shell: max(|x|,|y|,|z|) == L
        bmask = (np.abs(self.X) == L) | (np.abs(self.Y) == L) | (np.abs(self.Z) == L)
        bi, bj, bk = np.nonzero(bmask)
        self.bi = bi
        self.bj = bj
        self.bk = bk
        bx = coords[bi]
        by = coords[bj]
        bz = coords[bk]
        rb = np.sqrt(bx * bx + by * by + bz * bz)
        self.b_decay = (rb - dt) / rb

        # Backward characteristic x_ret = x_b - dt * r_hat_b -> index coords in [0, N-1]
        rx = (bx - dt * bx / rb) + L
        ry = (by - dt * by / rb) + L
        rz = (bz - dt * bz / rb) + L
        # Clamp slightly inside [0, N - 1 - 1e-9]
        eps = 1e-9
        rx = np.clip(rx, 0.0, N - 1.0 - eps)
        ry = np.clip(ry, 0.0, N - 1.0 - eps)
        rz = np.clip(rz, 0.0, N - 1.0 - eps)
        ix = np.floor(rx).astype(np.int32)
        iy = np.floor(ry).astype(np.int32)
        iz = np.floor(rz).astype(np.int32)
        fx = rx - ix
        fy = ry - iy
        fz = rz - iz
        # 8 trilinear corners + weights
        self.corners = []
        for dx, wx in ((0, 1.0 - fx), (1, fx)):
            for dy, wy in ((0, 1.0 - fy), (1, fy)):
                for dz, wz in ((0, 1.0 - fz), (1, fz)):
                    self.corners.append((ix + dx, iy + dy, iz + dz, (wx * wy * wz)[None, :]))

    def laplacian19_interior(self, u: np.ndarray) -> np.ndarray:
        """O(h^4)-isotropic 19-point Laplacian on interior [1:-1, 1:-1, 1:-1]."""
        c = u[:, 1:-1, 1:-1, 1:-1]
        nn6 = (
            u[:, 2:, 1:-1, 1:-1] + u[:, :-2, 1:-1, 1:-1]
            + u[:, 1:-1, 2:, 1:-1] + u[:, 1:-1, :-2, 1:-1]
            + u[:, 1:-1, 1:-1, 2:] + u[:, 1:-1, 1:-1, :-2]
        )
        nnn12 = (
            u[:, 2:, 2:, 1:-1] + u[:, 2:, :-2, 1:-1] + u[:, :-2, 2:, 1:-1] + u[:, :-2, :-2, 1:-1]
            + u[:, 2:, 1:-1, 2:] + u[:, 2:, 1:-1, :-2] + u[:, :-2, 1:-1, 2:] + u[:, :-2, 1:-1, :-2]
            + u[:, 1:-1, 2:, 2:] + u[:, 1:-1, 2:, :-2] + u[:, 1:-1, :-2, 2:] + u[:, 1:-1, :-2, :-2]
        )
        return (2.0 * nn6 + nnn12 - 24.0 * c) / 6.0

    def apply_sommerfeld(self, u_next: np.ndarray, u_cur: np.ndarray) -> None:
        val = np.zeros((u_cur.shape[0], self.bi.shape[0]), dtype=np.float64)
        for cx, cy, cz, w in self.corners:
            val += w * u_cur[:, cx, cy, cz]
        u_next[:, self.bi, self.bj, self.bk] = self.b_decay[None, :] * val


# Gauss-Legendre 9-pt on [-1, 1]
_GL9_X = np.array([
    -0.9681602395076261, -0.8360311073266358, -0.6133714327005904,
    -0.3242534234038089, 0.0, 0.3242534234038089,
    0.6133714327005904, 0.8360311073266358, 0.9681602395076261
])
_GL9_W = np.array([
    0.0812743883615744, 0.1806481606948574, 0.2606106964029354,
    0.3123470770400029, 0.3302393550012598, 0.3123470770400029,
    0.2606106964029354, 0.1806481606948574, 0.0812743883615744
])


def binary_source_10(
    box: SommerfeldBox,
    t: float,
    m: float,
    R0: float,
    Omega: float,
    sigma: float,
    ramp_steps_t: float,
) -> np.ndarray:
    """
    Exact conserved stress-energy tensor T_{mu nu} for equal-mass circular binary:
    components: [00, 01, 02, 03, 11, 12, 13, 22, 23, 33]
    evaluated inside compact support |x|,|y| <= S, |z| <= Sz.
    Note: T_{00} is constant static monopole + smooth quadrupole orbital piece;
    to avoid initial static Coulomb transient in finite-time wave evolution while
    preserving conserved oscillations, we subtract the time-independent static avg M/r?
    Even better: ramp the entire source smoothly via C^2 switch s(t) or keep
    d/dt T_{mu nu} clean by ramping amplitude after equilibration! Wait: for fixed
    m, ramping m -> m * smooth(t) slightly violates conservation during the ramp
    only, after ramp_steps_t it is 100% conserved!
    """
    S = np.zeros((10, box.N, box.N, box.N), dtype=np.float64)
    # Smooth C^3 turn-on over t in [0, ramp_steps_t]
    if ramp_steps_t > 0 and t < ramp_steps_t:
        u = t / ramp_steps_t
        amp = u * u * u * (10.0 - 15.0 * u + 6.0 * u * u)
    else:
        amp = 1.0

    # Compact sub-grid slice
    L = box.L
    hw_xy = min(L - 1, int(math.ceil(R0 + 5.0 * sigma)))
    hw_z = min(L - 1, int(math.ceil(5.0 * sigma)))
    slx = slice(L - hw_xy, L + hw_xy + 1)
    sly = slice(L - hw_xy, L + hw_xy + 1)
    slz = slice(L - hw_z, L + hw_z + 1)
    xs = box.X[slx, sly, slz]
    ys = box.Y[slx, sly, slz]
    zs = box.Z[slx, sly, slz]

    inv2s2 = 1.0 / (2.0 * sigma * sigma)
    cphi = math.cos(Omega * t)
    sphi = math.sin(Omega * t)
    x1, y1 = R0 * cphi, R0 * sphi
    vx1, vy1 = -R0 * Omega * sphi, R0 * Omega * cphi

    g1 = np.exp(-((xs - x1) ** 2 + (ys - y1) ** 2 + zs ** 2) * inv2s2)
    g2 = np.exp(-((xs + x1) ** 2 + (ys + y1) ** 2 + zs ** 2) * inv2s2)
    g1 /= g1.sum()
    g2 /= g2.sum()

    # Strut integral: int_{-R0}^{R0} g_sigma(x - s r_hat) ds
    strut = np.zeros_like(xs)
    for sx, sw in zip(_GL9_X, _GL9_W):
        s_pos = R0 * sx
        gs = np.exp(-((xs - s_pos * cphi) ** 2 + (ys - s_pos * sphi) ** 2 + zs ** 2) * inv2s2)
        gs /= gs.sum()
        strut += (R0 * sw) * gs  # int_{-R0}^{R0} = R0 * sum w_k * g_k, sum = 2*R0

    m_eff = amp * m
    # Fill components [00, 01, 02, 03, 11, 12, 13, 22, 23, 33]
    S[0, slx, sly, slz] = m_eff * (g1 + g2)
    S[1, slx, sly, slz] = m_eff * vx1 * (g1 - g2)
    S[2, slx, sly, slz] = m_eff * vy1 * (g1 - g2)
    # velocity tensor + strut tension (-m R0 Omega^2 r_hat r_hat * strut)
    gp = g1 + g2
    coeff_s = -m_eff * R0 * (Omega * Omega) * strut
    S[4, slx, sly, slz] = m_eff * (vx1 * vx1) * gp + coeff_s * (cphi * cphi)
    S[5, slx, sly, slz] = m_eff * (vx1 * vy1) * gp + coeff_s * (cphi * sphi)
    S[7, slx, sly, slz] = m_eff * (vy1 * vy1) * gp + coeff_s * (sphi * sphi)
    return S


def breathing_source_10(
    box: SommerfeldBox,
    t: float,
    A_b: float,
    Omega: float,
    sigma: float,
    ramp_steps_t: float,
) -> np.ndarray:
    """
    Exact conserved pure-trace radial breathing shell:
      T_{00} = (nabla^2 f) sin(Omega t)
      T_{0i} = -Omega cos(Omega t) d_i f
      T_{ij} = -Omega^2 sin(Omega t) f(r) delta_{ij}
    where f(r) = A_b * exp(-r^2/(2 sigma^2)).
    int T_{ij} d^3x = -Omega^2 sin(Omega t) (2 pi)^(3/2) sigma^3 A_b delta_{ij} != 0,
    so A_{ij} = (T/3) delta_{ij} -> Fierz-Pauli cancels to 0 while pairRaw != 0!
    """
    S = np.zeros((10, box.N, box.N, box.N), dtype=np.float64)
    if ramp_steps_t > 0 and t < ramp_steps_t:
        u = t / ramp_steps_t
        amp = u * u * u * (10.0 - 15.0 * u + 6.0 * u * u)
    else:
        amp = 1.0

    L = box.L
    hw = min(L - 1, int(math.ceil(5.5 * sigma)))
    sl = slice(L - hw, L + hw + 1)
    xs = box.X[sl, sl, sl]
    ys = box.Y[sl, sl, sl]
    zs = box.Z[sl, sl, sl]
    r2 = xs * xs + ys * ys + zs * zs
    s2 = sigma * sigma
    f = amp * A_b * np.exp(-r2 / (2.0 * s2))
    # Analytic nabla^2 f = ((r^2/s^4) - 3/s^2) f, d_i f = -(x_i / s^2) f
    lap_f = (r2 / (s2 * s2) - 3.0 / s2) * f
    dfx = -(xs / s2) * f
    dfy = -(ys / s2) * f
    dfz = -(zs / s2) * f

    st = math.sin(Omega * t)
    ct = math.cos(Omega * t)
    S[0, sl, sl, sl] = lap_f * st
    S[1, sl, sl, sl] = -Omega * ct * dfx
    S[2, sl, sl, sl] = -Omega * ct * dfy
    S[3, sl, sl, sl] = -Omega * ct * dfz
    t_diag = -(Omega * Omega) * st * f
    S[4, sl, sl, sl] = t_diag
    S[7, sl, sl, sl] = t_diag
    S[9, sl, sl, sl] = t_diag
    return S


# BCC 14-ray quadrature (identical to X1)
_BCC_DIRS = []
_BCC_W = []
for ax in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
    _BCC_DIRS.append(np.array(ax, dtype=np.float64))
    _BCC_W.append(1.0 / 15.0)
for sx in (-1.0, 1.0):
    for sy in (-1.0, 1.0):
        for sz in (-1.0, 1.0):
            _BCC_DIRS.append(np.array([sx, sy, sz], dtype=np.float64) / math.sqrt(3.0))
            _BCC_W.append(3.0 / 40.0)
_BCC_DIRS = np.stack(_BCC_DIRS, axis=0)  # (14, 3)
_BCC_W = np.array(_BCC_W, dtype=np.float64)


def trilin_sample_10(u: np.ndarray, L: int, pts: np.ndarray) -> np.ndarray:
    """pts: (M, 3) physical coords inside [-L, L]^3 -> returns (10, M)."""
    rx = pts[:, 0] + L
    ry = pts[:, 1] + L
    rz = pts[:, 2] + L
    N = 2 * L + 1
    eps = 1e-9
    rx = np.clip(rx, 0.0, N - 1.0 - eps)
    ry = np.clip(ry, 0.0, N - 1.0 - eps)
    rz = np.clip(rz, 0.0, N - 1.0 - eps)
    ix = np.floor(rx).astype(np.int32)
    iy = np.floor(ry).astype(np.int32)
    iz = np.floor(rz).astype(np.int32)
    fx = rx - ix
    fy = ry - iy
    fz = rz - iz
    out = np.zeros((10, pts.shape[0]), dtype=np.float64)
    for dx, wx in ((0, 1.0 - fx), (1, fx)):
        for dy, wy in ((0, 1.0 - fy), (1, fy)):
            for dz, wz in ((0, 1.0 - fz), (1, fz)):
                out += (wx * wy * wz)[None, :] * u[:, ix + dx, iy + dy, iz + dz]
    return out


def compute_quad_forms(dpsi_dt: np.ndarray, r_ext: float):
    """
    Given dpsi_dt of shape (10, 14) on BCC shell at radius r_ext,
    compute r^2 * bccMean for:
      - P_FP:   2 Tr(eta d eta d) - (Tr(eta d))^2
      - P_raw:  2 Tr(eta d eta d)
      - P_tr4:  2 Tr(eta d eta d) - 0.5 (Tr(eta d))^2   (X2 4D traceless)
      - P_no00: P_raw evaluated with d_{00} = 0          (X2 Euclidean drop)
    Components: [00, 01, 02, 03, 11, 12, 13, 22, 23, 33]
    """
    d = dpsi_dt * r_ext  # scale r * dPsi/dt
    d00 = d[0]
    d01, d02, d03 = d[1], d[2], d[3]
    d11, d12, d13 = d[4], d[5], d[6]
    d22, d23, d33 = d[7], d[8], d[9]
    frob_sp = d11**2 + d22**2 + d33**2 + 2.0 * (d12**2 + d13**2 + d23**2)
    norm_0 = d01**2 + d02**2 + d03**2
    raw = 2.0 * d00**2 - 4.0 * norm_0 + 2.0 * frob_sp
    no00 = -4.0 * norm_0 + 2.0 * frob_sp
    tr_eta = d00 - (d11 + d22 + d33)
    fp = raw - tr_eta**2
    tr4 = raw - 0.5 * tr_eta**2
    return (
        float(np.dot(_BCC_W, fp)),
        float(np.dot(_BCC_W, raw)),
        float(np.dot(_BCC_W, tr4)),
        float(np.dot(_BCC_W, no00)),
    )


def run_wave_sim(
    half_len: int,
    Omega: float,
    mode: str = "binary",
    m: float = 0.25,
    R0: float = 2.0,
    sigma: float = 1.6,
    A_b: float = 0.05,
    r_exts=(14.0, 18.0, 22.0),
    dt: float = 0.4,
    n_periods_warmup: float = 2.5,
    n_periods_measure: float = 1.0,
):
    box = SommerfeldBox(half_len, dt)
    u_prev = np.zeros((10, box.N, box.N, box.N), dtype=np.float64)
    u_cur = np.zeros((10, box.N, box.N, box.N), dtype=np.float64)
    u_next = np.zeros((10, box.N, box.N, box.N), dtype=np.float64)

    # For static Omega = 0, use fixed warmup steps
    if Omega <= 0.0:
        T_gw = 40.0
    else:
        # GW period for binary is pi/Omega; for breathing is 2*pi/Omega
        T_gw = (math.pi / Omega) if mode == "binary" else (2.0 * math.pi / Omega)

    ramp_t = max(25.0, min(60.0, 1.0 * T_gw))
    t_warm = max(ramp_t + 1.5 * box.L + 20.0, n_periods_warmup * T_gw)
    steps_warm = int(round(t_warm / dt))
    steps_meas = max(40, int(round((n_periods_measure * T_gw) / dt)))
    total_steps = steps_warm + steps_meas

    dt2 = dt * dt
    src_pref = 4.0 * math.pi  # Box u = 4 pi T  <=>  d_t^2 u = nabla^2 u - 4 pi T (Wait! CHECK SIGN!)
    # Check static sign: (d_t^2 - nabla^2) u = +4 pi T  =>  d_t^2 u = nabla^2 u + 4 pi T -> -nabla^2 u = +4 pi T => u = +int T/r!
    src_pref = 4.0 * math.pi

    r_exts = [r for r in r_exts if r <= half_len - 2.0]
    shells = {r: r * _BCC_DIRS for r in r_exts}

    # Detector points for TT polarisations along +z and +x at r_det
    r_det = max(r_exts)
    det_pts = np.array([[0.0, 0.0, r_det], [r_det, 0.0, 0.0]], dtype=np.float64)

    records = {r: [] for r in r_exts}
    hp_z, hx_z, hp_x, hx_x = [], [], [], []
    times_meas = []

    for n in range(total_steps):
        t = n * dt
        if mode == "binary":
            S = binary_source_10(box, t, m, R0, Omega, sigma, ramp_t)
        elif mode == "breathing":
            S = breathing_source_10(box, t, A_b, Omega, sigma, ramp_t)
        else:
            raise ValueError(mode)

        lap = box.laplacian19_interior(u_cur)
        u_next[:, 1:-1, 1:-1, 1:-1] = (
            2.0 * u_cur[:, 1:-1, 1:-1, 1:-1]
            - u_prev[:, 1:-1, 1:-1, 1:-1]
            + dt2 * (lap + src_pref * S[:, 1:-1, 1:-1, 1:-1])
        )
        box.apply_sommerfeld(u_next, u_cur)

        if n >= steps_warm:
            # Central time derivative at t
            dpsi_dt_grid = (u_next - u_prev) / (2.0 * dt)
            for r in r_exts:
                samp = trilin_sample_10(dpsi_dt_grid, half_len, shells[r])
                records[r].append(compute_quad_forms(samp, r))
            det_d = trilin_sample_10(dpsi_dt_grid, half_len, det_pts) * r_det
            # along +z: + = d11 - d22, x = 2 d12
            hp_z.append(float(det_d[4, 0] - det_d[7, 0]))
            hx_z.append(float(2.0 * det_d[5, 0]))
            # along +x: + = d22 - d33, x = 2 d23
            hp_x.append(float(det_d[7, 1] - det_d[9, 1]))
            hx_x.append(float(2.0 * det_d[8, 1]))
            times_meas.append(t)

        u_prev, u_cur, u_next = u_cur, u_next, u_prev

    out_radii = {}
    for r in r_exts:
        arr = np.array(records[r])  # (T, 4) -> [fp, raw, tr4, no00]
        means = arr.mean(axis=0)
        # Estimate oscillation / discretization ripple std over cycles (or std/sqrt(N) for smooth wave? Use half-spread or std across r + wave cycle? Here arr is instantaneous power, NOT zero-mean! Its mean is total radiated power; standard error via block means over 4 blocks!)
        blocks = np.array_split(arr, 4, axis=0)
        bmeans = np.array([b.mean(axis=0) for b in blocks])
        sems = bmeans.std(axis=0, ddof=1) / math.sqrt(len(blocks))
        out_radii[str(r)] = {
            "P_FP": float(means[0]),
            "P_FP_err": float(sems[0]),
            "P_raw": float(means[1]),
            "P_raw_err": float(sems[1]),
            "P_tr4": float(means[2]),
            "P_no00": float(means[3]),
        }

    hpz = np.array(hp_z)
    hxz = np.array(hx_z)
    hpx = np.array(hp_x)
    hxx = np.array(hx_x)
    rms_hpz = float(np.sqrt(np.mean(hpz**2)))
    rms_hxz = float(np.sqrt(np.mean(hxz**2)))
    rms_hpx = float(np.sqrt(np.mean(hpx**2)))
    rms_hxx = float(np.sqrt(np.mean(hxx**2)))
    # Cosine phase between h_+ and h_x along +z (should be ~ 0 for 90 deg lag)
    corr_zx = float(np.mean(hpz * hxz) / (rms_hpz * rms_hxz)) if (rms_hpz > 1e-15 and rms_hxz > 1e-15) else 0.0

    # Mean & cross-radius std across extracted shells
    fp_vals = [out_radii[str(r)]["P_FP"] for r in r_exts]
    raw_vals = [out_radii[str(r)]["P_raw"] for r in r_exts]
    tr4_vals = [out_radii[str(r)]["P_tr4"] for r in r_exts]
    no00_vals = [out_radii[str(r)]["P_no00"] for r in r_exts]

    return {
        "N": box.N,
        "Omega": Omega,
        "r_exts": list(r_exts),
        "radii": out_radii,
        "P_FP_mean": float(np.mean(fp_vals)),
        "P_FP_rad_std": float(np.std(fp_vals, ddof=1)) if len(fp_vals) > 1 else 0.0,
        "P_raw_mean": float(np.mean(raw_vals)),
        "P_tr4_mean": float(np.mean(tr4_vals)),
        "P_no00_mean": float(np.mean(no00_vals)),
        "pol": {
            "r_det": r_det,
            "rms_hp_z": rms_hpz,
            "rms_hx_z": rms_hxz,
            "ratio_hx_hp_z": rms_hxz / rms_hpz if rms_hpz > 1e-15 else 0.0,
            "cos_phase_z": corr_zx,
            "rms_hp_x": rms_hpx,
            "rms_hx_x": rms_hxx,
            "ratio_hpx_hpz": rms_hpx / rms_hpz if rms_hpz > 1e-15 else 0.0,
        },
    }


def main():
    t0 = time.time()
    lines = []
    def log(s=""):
        print(s, flush=True)
        lines.append(s)

    m = 0.25
    R0 = 2.0
    sigma = 1.6
    # Reduced mass mu = m/2, separation d = 2 R0 => (32/5) mu^2 d^4 Omega^6 = (128/5) m^2 R0^4 Omega^6
    mu = m / 2.0
    d_sep = 2.0 * R0
    pref_GR = (32.0 / 5.0) * (mu**2) * (d_sep**4)

    log("=== X3: WavesFromThePair3D (Box Psi_{mu nu} = 4 pi T_{mu nu}, 19-pt isotropic + Sommerfeld) ===")
    log(f"Binary parameters: m={m}, R0={R0}, mu={mu}, d={d_sep}, sigma={sigma}, (32/5) mu^2 d^4 = {pref_GR:.6f}")

    # 1. Five frequencies at L = 28 (N = 57), r_exts = (16, 20, 24)
    omegas = [0.06, 0.075, 0.09, 0.105, 0.12]
    freq_results = []
    log("\n--- 1. Five-frequency scan (N=57, r_ext = 16, 20, 24) ---")
    log("Omega    omega_gw   P_GR         P_FP +- rad_std             P_FP/P_GR   P_raw/P_FP  P_tr4/P_FP  P_no00/P_FP")
    for Om in omegas:
        p_gr = pref_GR * (Om ** 6)
        res = run_wave_sim(28, Om, mode="binary", m=m, R0=R0, sigma=sigma, r_exts=(16.0, 20.0, 24.0))
        res["P_GR"] = p_gr
        res["ratio_FP_GR"] = res["P_FP_mean"] / p_gr
        res["ratio_raw_FP"] = res["P_raw_mean"] / res["P_FP_mean"]
        res["ratio_tr4_FP"] = res["P_tr4_mean"] / res["P_FP_mean"]
        res["ratio_no00_FP"] = res["P_no00_mean"] / res["P_FP_mean"]
        freq_results.append(res)
        log(f"{Om:6.3f}   {2*Om:6.3f}     {p_gr:10.4e}   {res['P_FP_mean']:10.4e} +- {res['P_FP_rad_std']:8.2e}   "
            f"{res['ratio_FP_GR']:8.4f}    {res['ratio_raw_FP']:8.4f}    {res['ratio_tr4_FP']:8.4f}    {res['ratio_no00_FP']:8.4f}")

    # Fit log(P_FP) = a + p * log(Omega)
    log_om = np.log(omegas)
    log_pfp = np.log([r["P_FP_mean"] for r in freq_results])
    slope, intercept = np.polyfit(log_om, log_pfp, 1)
    pred_exp = math.exp(intercept)
    log(f"\nPower-law fit P_FP ~ {pred_exp:.5f} * Omega^{slope:.4f}  (theory: {pref_GR:.5f} * Omega^6.0000)")

    # Print polarisation summary for Omega = 0.09
    pol_mid = freq_results[2]["pol"]
    log(f"\nPolarisations at Omega=0.09 (r_det={pol_mid['r_det']}):")
    log(f"  Face-on +z: |h_x|/|h_+| = {pol_mid['ratio_hx_hp_z']:.4f} (theory 1.0000), cos(phase) = {pol_mid['cos_phase_z']:+.4f} (theory 0.0000)")
    log(f"  Edge-on +x: |h_+(x)|/|h_+(z)| = {pol_mid['ratio_hpx_hpz']:.4f} (theory 0.5000), |h_x(x)|/|h_+(z)| = {pol_mid['rms_hx_x']/pol_mid['rms_hp_z']:.4f} (theory 0.0000)")

    # 2. Box-size convergence at Omega = 0.105 (N = 33, 45, 57)
    log("\n--- 2. Box-size convergence at Omega=0.105 ---")
    Om_conv = 0.105
    p_gr_conv = pref_GR * (Om_conv ** 6)
    box_results = []
    for L_box, r_list in ((16, (10.0, 12.0, 14.0)), (22, (14.0, 17.0, 20.0)), (28, (16.0, 20.0, 24.0))):
        res = run_wave_sim(L_box, Om_conv, mode="binary", m=m, R0=R0, sigma=sigma, r_exts=r_list)
        res["P_GR"] = p_gr_conv
        res["ratio_FP_GR"] = res["P_FP_mean"] / p_gr_conv
        box_results.append(res)
        log(f"  N={res['N']} (L={L_box}): P_FP={res['P_FP_mean']:.4e} +- {res['P_FP_rad_std']:.2e}, P_FP/P_GR={res['ratio_FP_GR']:.4f}")

    # 3. Monopole trace breathing test (N = 57, Omega = 0.20)
    log("\n--- 3. Conserved breathing sphere (A_{ij} = (T/3) delta_{ij}: monopole cancellation check) ---")
    br = run_wave_sim(28, 0.20, mode="breathing", A_b=0.08, sigma=2.2, r_exts=(16.0, 20.0, 24.0))
    ratio_br = abs(br["P_FP_mean"]) / br["P_raw_mean"] if abs(br["P_raw_mean"]) > 1e-30 else 0.0
    log(f"  P_raw={br['P_raw_mean']:.4e}, P_tr4={br['P_tr4_mean']:.4e}, P_FP={br['P_FP_mean']:.4e}, |P_FP|/P_raw={ratio_br:.4e}")

    # 4. Null control: static binary (Omega = 0)
    log("\n--- 4. Null control: static binary (Omega = 0, N = 45) ---")
    null_res = run_wave_sim(22, 0.0, mode="binary", m=m, R0=R0, sigma=sigma, r_exts=(14.0, 17.0, 20.0))
    log(f"  Static binary P_FP={null_res['P_FP_mean']:.4e}, P_raw={null_res['P_raw_mean']:.4e}")

    elapsed = time.time() - t0
    log(f"\nElapsed: {elapsed:.2f}s")

    OUT_DIR.joinpath("out.txt").write_text("\n".join(lines) + "\n")
    summary = {
        "binary_params": {"m": m, "R0": R0, "mu": mu, "d_sep": d_sep, "sigma": sigma, "pref_GR": pref_GR},
        "freq_results": freq_results,
        "power_law_fit": {"pref": pred_exp, "slope": float(slope), "theory_pref": pref_GR, "theory_slope": 6.0},
        "box_results": box_results,
        "breathing_test": {"P_FP": br["P_FP_mean"], "P_raw": br["P_raw_mean"], "P_tr4": br["P_tr4_mean"], "abs_FP_over_raw": ratio_br},
        "null_static": {"P_FP": null_res["P_FP_mean"], "P_raw": null_res["P_raw_mean"]},
        "elapsed_s": elapsed,
    }
    OUT_DIR.joinpath("results.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
