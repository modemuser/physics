#!/usr/bin/env python3
"""
Batch 21 — D4: Pressure and Gas Law checks on 3D BCC / tetrahedral walks.
Checks:
  1. P/rho on 4 tetrahedral null directions (m=0) vs massive 3D BCC walk dispersion.
  2. P V / (N_w T) across temperature T and density N_w / V for lattice Fermi-Dirac vs dilute Boltzmann.
"""
import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def check_radiation_pressure():
    # 1) 4 tetrahedral null directions n_j = (±1,±1,±1)/sqrt(3)
    tet = np.array([
        [1, 1, 1],
        [1, -1, -1],
        [-1, 1, -1],
        [-1, -1, 1],
    ], dtype=np.float64) / math.sqrt(3.0)
    # Isotropic flux across 4 links: P_xx = P_yy = P_zz = <v_a^2> rho
    p_over_rho_tet = float(np.mean(tet[:, 0] ** 2))
    # 2) Massive 3D BCC walk dispersion:
    # cos w(k) = cos(m) * cos(kx) * cos(ky) * cos(kz)  (from BCC 8 neighbors (±1,±1,±1))
    # Group velocity v_x = d w / d k_x = cos(m) sin(kx) cos(ky) cos(kz) / sin(w)
    # Kinetic stress tensor / energy density in mode k:
    # Check both relativistic/kinetic T_xx / rho = (kx * vx / w) vs continuum (kx^2 / w^2)
    N = 32
    ks = np.linspace(-math.pi / 2 + 0.05, math.pi / 2 - 0.05, N)
    KX, KY, KZ = np.meshgrid(ks, ks, ks, indexing="ij")
    results_m = []
    for m in (0.0, 0.05, 0.2, 0.5, 1.0):
        cw = math.cos(m) * np.cos(KX) * np.cos(KY) * np.cos(KZ)
        cw = np.clip(cw, -0.999999, 0.999999)
        w = np.arccos(cw)
        sw = np.sqrt(np.maximum(1e-14, 1.0 - cw * cw))
        vx = math.cos(m) * np.sin(KX) * np.cos(KY) * np.cos(KZ) / sw
        vy = math.cos(m) * np.cos(KX) * np.sin(KY) * np.cos(KZ) / sw
        vz = math.cos(m) * np.cos(KX) * np.cos(KY) * np.sin(KZ) / sw
        # Restrict to sphere |k| < k_cut (isotropic low-k sub-Brillouin shell)
        kmag = np.sqrt(KX**2 + KY**2 + KZ**2)
        for kcut in (0.4, 1.0):
            mask = (kmag > 0.05) & (kmag < kcut)
            # Uniform shell average weighted by (kx*vx)/w vs v_mag^2
            # Virial stress per mode: P_xx = (1/V) sum n_k * (kx * vx), E = sum n_k * w => P/rho = <kx vx> / <3 w> (or <k.v / (3 w)>)
            # Also check relativistic v_a^2/3? Actually P = (1/3) sum (p.v)/V while rho = sum E/V!
            p_over_rho = float(np.mean(KX[mask] * vx[mask] + KY[mask] * vy[mask] + KZ[mask] * vz[mask]) / (3.0 * np.mean(w[mask])))
            if abs(m) < 1e-12 and abs(kcut - 0.4) < 1e-9:
                # At k_mag -> 0, k.v / (3 w) -> |v|/3 -> 1/3? Wait: for BCC cos w = cos kx cos ky cos kz, w ~ sqrt(kx^2+ky^2+kz^2) * 1!
                pass
            results_m.append({"m": m, "kcut": kcut, "P_over_rho": p_over_rho})
    return p_over_rho_tet, results_m


def check_gas_law():
    # Discrete 3D BCC box L=24 with V = 24^3 = 13824 places
    L = 24
    V = L ** 3
    q = 2.0 * math.pi * np.fft.fftfreq(L)
    QX, QY, QZ = np.meshgrid(q, q, q, indexing="ij")
    m = 0.25
    cw = math.cos(m) * np.cos(QX) * np.cos(QY) * np.cos(QZ)
    w = np.arccos(np.clip(cw, -1.0, 1.0))
    sw = np.sqrt(np.maximum(1e-12, 1.0 - cw * cw))
    # Pressure per mode on periodic lattice: dE/dV = -(1/(3V)) sum k_a d w / d k_a? Wait: scaling L -> alpha L sends k -> k/alpha, so -L/3 (dE/dL) = +(1/(3V)) sum k . grad_k w !
    # Avoid zone boundary branch cut: use smooth lattice momentum sin(k_a) or exact k_a * d w/d k_a inside 1st BZ!
    # Check small-k zone vs full BZ with sin(k_a)*...; Wait exact periodic momentum in (-pi, pi] is Q:
    vx = math.cos(m) * np.sin(QX) * np.cos(QY) * np.cos(QZ) / sw
    vy = math.cos(m) * np.cos(QX) * np.sin(QY) * np.cos(QZ) / sw
    vz = math.cos(m) * np.cos(QX) * np.cos(QY) * np.sin(QZ) / sw
    kv = QX * vx + QY * vy + QZ * vz  # k . v_group per mode

    #Wait! Notice at BZ edges QX = pi/2, cos(QX)=0 -> cw=0 -> w=pi/2; at Q=(pi,0,0), cw = -cos m -> pi - m! At low T << 1 only low-k modes are excited!
    rows = []
    for target_density in (0.005, 0.2):
        N_target = target_density * V
        for T in (0.02, 0.08, 0.30, 1.00):
            # Solve chemical potential mu for Fermi-Dirac n_FD = 1/(exp((w - mu)/T) + 1)
            lo, hi = -20.0 * T - 2.0, 4.0
            for _ in range(80):
                mid = 0.5 * (lo + hi)
                occ = 1.0 / (np.exp(np.clip((w - mid) / T, -100, 100)) + 1.0)
                if occ.sum() < N_target:
                    lo = mid
                else:
                    hi = mid
            mu = 0.5 * (lo + hi)
            occ = 1.0 / (np.exp(np.clip((w - mu) / T, -100, 100)) + 1.0)
            N_w = float(occ.sum())
            # Exact pressure from thermodynamics P = (T/V) sum ln(1 + exp(-(w-mu)/T))? Check both continuum virial P_vir = (1/(3V)) sum occ * (k.v) vs thermodynamic Grand Potential P_gp!
            ln_term = np.log1p(np.exp(np.clip(-(w - mu) / T, -100, 50)))
            P_gp = float((T / V) * ln_term.sum())
            P_vir = float((occ * kv).sum() / (3.0 * V))
            rows.append({
                "density": target_density,
                "T": T,
                "N_w": N_w,
                "PV_vir_over_NT": (P_vir * V) / (N_w * T),
                "PV_gp_over_NT": (P_gp * V) / (N_w * T),
            })
    return rows


def main():
    p_tet, rad = check_radiation_pressure()
    gas = check_gas_law()
    lines = ["=== D4 DictionaryChecks ==="]
    lines.append(f"Tetrahedral null directions (m=0): P/rho = {p_tet:.12f} (exact 1/3 = {1/3:.12f})")
    lines.append("\nMassive BCC walk P/rho = <k.v>/(3 <w>):")
    for r in rad:
        lines.append(f"  m={r['m']:.2f}, kcut={r['kcut']:.1f}: P/rho = {r['P_over_rho']:.6f}")
    lines.append("\nFermi-Dirac lattice box (L=24, V=13824, m=0.25) P V / (N_w T):")
    for r in gas:
        lines.append(f"  n={r['density']:.3f}, T={r['T']:.2f}: PV_vir/(NT) = {r['PV_vir_over_NT']:.5f}, PV_gp/(NT) = {r['PV_gp_over_NT']:.5f}")
    OUT_DIR.joinpath("out.txt").write_text("\n".join(lines) + "\n")
    OUT_DIR.joinpath("results.json").write_text(json.dumps({"p_tet": p_tet, "rad": rad, "gas": gas}, indent=2) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
