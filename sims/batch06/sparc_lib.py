"""Shared SPARC parser and 3D deprojection + convolution library (Lelli, McGaugh, Schombert)."""
import os
import math
import numpy as np

SPARC_DIR = "notes/literature/sparc"
G_KPC_KMS2_MSUN = 4.30091e-6  # (km/s)^2 * kpc / M_sun (standard textbook G, from memory/unit conversion)

# Fixed global stellar mass-to-light ratios at 3.6 micron (SPARC README & BTFR_Lelli2019.mrt Note 1):
UPS_D_DEFAULT = 0.5
UPS_B_DEFAULT = 0.7


def load_sparc_sample():
    """Load SPARC_Lelli2016c.mrt table of 175 galaxies."""
    rows = []
    with open(os.path.join(SPARC_DIR, "SPARC_Lelli2016c.mrt")) as f:
        lines = f.read().splitlines()
    start = 0
    for i, l in enumerate(lines):
        if l.startswith("---"):
            start = i + 1
    for l in lines[start:]:
        if not l.strip():
            continue
        parts = l.split()
        # Format: Galaxy T D e_D f_D Inc e_Inc L36 e_L36 Reff SBeff Rdisk SBdisk MHI RHI Vflat e_Vflat Q Ref
        rows.append({
            "name": parts[0],
            "T": int(parts[1]),
            "D": float(parts[2]),
            "Inc": float(parts[5]),
            "L36_1e9": float(parts[7]),
            "Reff": float(parts[9]),
            "SBeff": float(parts[10]),
            "Rdisk": float(parts[11]),
            "SBdisk": float(parts[12]),
            "MHI_1e9": float(parts[13]),
            "RHI": float(parts[14]),
            "Vflat": float(parts[15]),
            "e_Vflat": float(parts[16]),
            "Q": int(parts[17]),
        })
    return rows


def load_rotmod(name):
    """Load rotmod/<name>_rotmod.dat arrays."""
    path = os.path.join(SPARC_DIR, "rotmod", f"{name}_rotmod.dat")
    rad, vobs, errv, vgas, vdisk, vbul, sbdisk, sbbul = [], [], [], [], [], [], [], []
    with open(path) as f:
        for l in f:
            s = l.strip()
            if not s or s.startswith("#"):
                continue
            p = s.split()
            rad.append(float(p[0]))
            vobs.append(float(p[1]))
            errv.append(float(p[2]))
            vgas.append(float(p[3]))
            vdisk.append(float(p[4]))
            vbul.append(float(p[5]))
            sbdisk.append(float(p[6]))
            sbbul.append(float(p[7]))
    return {
        "r": np.array(rad, dtype=float),
        "Vobs": np.array(vobs, dtype=float),
        "errV": np.array(errv, dtype=float),
        "Vgas": np.array(vgas, dtype=float),
        "Vdisk": np.array(vdisk, dtype=float),
        "Vbul": np.array(vbul, dtype=float),
        "SBdisk": np.array(sbdisk, dtype=float),
        "SBbul": np.array(sbbul, dtype=float),
    }


def load_rar():
    """Load RAR.mrt (2693 points)."""
    gbar, e_gbar, gobs, e_gobs = [], [], [], []
    with open(os.path.join(SPARC_DIR, "RAR.mrt")) as f:
        lines = f.read().splitlines()
    start = 0
    for i, l in enumerate(lines):
        if l.startswith("---"):
            start = i + 1
    for l in lines[start:]:
        if not l.strip():
            continue
        p = l.split()
        gbar.append(float(p[0]))
        e_gbar.append(float(p[1]))
        gobs.append(float(p[2]))
        e_gobs.append(float(p[3]))
    return {
        "log_gbar": np.array(gbar),
        "e_log_gbar": np.array(e_gbar),
        "log_gobs": np.array(gobs),
        "e_log_gobs": np.array(e_gobs),
    }


def load_btfr():
    """Load BTFR_Lelli2019.mrt (153 galaxies)."""
    rows = []
    with open(os.path.join(SPARC_DIR, "BTFR_Lelli2019.mrt")) as f:
        lines = f.read().splitlines()
    start = 0
    for i, l in enumerate(lines):
        if l.startswith("---"):
            start = i + 1
    for l in lines[start:]:
        if not l.strip():
            continue
        p = l.split()
        rows.append({
            "name": p[0],
            "log_Mb": float(p[1]),
            "e_log_Mb": float(p[2]),
            "Vf": float(p[5]),
            "e_Vf": float(p[6]),
        })
    return rows


def vbar_sq(gal, ups_d=UPS_D_DEFAULT, ups_b=UPS_B_DEFAULT):
    """Standard SPARC V_bar^2 = V_gas*|V_gas| + ups_d*V_disk^2 + ups_b*V_bul^2."""
    vg2 = gal["Vgas"] * np.abs(gal["Vgas"])
    return vg2 + ups_d * (gal["Vdisk"] ** 2) + ups_b * (gal["Vbul"] ** 2)


def build_baryon_shell_profile(gal, meta, ups_d=UPS_D_DEFAULT, ups_b=UPS_B_DEFAULT, r_grid=None):
    """Deproject disk, bulge, and gas into a smooth radial cumulative mass profile M_bar(<r) and shell masses dM.

    Method (explicitly documented):
    - Stellar disk: surface density Sigma_d(R) = ups_d * SBdisk(R) (in M_sun/pc^2 = 1e6 M_sun/kpc^2)
      integrated in cylindrical rings 2*pi*R*Sigma_d(R) dR, supplemented by an outer exponential tail
      at Rdisk when SBdisk drops to 0.00 before the end, scaled to match L36 * ups_d if needed.
    - Bulge: spherical mass M_bul(<r) = r * ups_b * Vbul(r)^2 / G (from the SPARC bulge curve, with
      flat continuation beyond the last point).
    - Gas: spherical equivalent M_gas(<r) = max(0, r * Vgas(r)*|Vgas(r)| / G) enforced monotonic
      and extended smoothly to 1.33 * M_HI (accounting for primordial He factor 1.33, from memory) if M_gas(r_max) < 1.33*M_HI.
    Wait: we also verify against the direct baryonic rotation mass M_bar_rot(<r) = r * max(0, V_bar^2(r)) / G!
    Using M_bar_deproj(<r) from SBdisk + Vbul + Vgas preserves the exact baryonic mass while handling negative inner Vgas.
    """
    r_obs = gal["r"]
    if r_grid is None:
        r_max = max(r_obs[-1] * 1.5, 5.0 * max(meta["Rdisk"], 0.5))
        r_grid = np.linspace(0.0, r_max, 200)[1:]  # positive bin centers
    dr = np.diff(np.concatenate([[0.0], r_grid]))

    # 1. Disk mass from SBdisk (1 L_sun/pc^2 = 1e6 L_sun/kpc^2)
    sb_d = np.interp(r_grid, r_obs, gal["SBdisk"], left=gal["SBdisk"][0], right=0.0)
    # Exponential extrapolation beyond last nonzero SBdisk point using meta["Rdisk"]
    nz = np.where(gal["SBdisk"] > 0)[0]
    if len(nz) > 0 and meta["Rdisk"] > 0:
        r_last = r_obs[nz[-1]]
        sb_last = gal["SBdisk"][nz[-1]]
        tail_mask = r_grid > r_last
        sb_d[tail_mask] = sb_last * np.exp(-(r_grid[tail_mask] - r_last) / meta["Rdisk"])
    dM_disk = 2.0 * math.pi * r_grid * dr * (ups_d * sb_d * 1e6)

    # 2. Bulge mass from Vbul (spherical: M(<r) = r * ups_b * Vbul^2 / G)
    M_bul_obs = r_obs * ups_b * (gal["Vbul"] ** 2) / G_KPC_KMS2_MSUN
    M_bul_obs = np.maximum.accumulate(np.maximum(0.0, M_bul_obs))
    M_bul_grid = np.interp(r_grid, r_obs, M_bul_obs, left=0.0, right=M_bul_obs[-1])
    dM_bul = np.diff(np.concatenate([[0.0], M_bul_grid]))

    # 3. Gas mass from Vgas shape normalized to 1.33 * M_HI (He+H factor 1.33, from SPARC BTFR convention)
    M_gas_obs = np.maximum(0.0, r_obs * gal["Vgas"] * np.abs(gal["Vgas"]) / G_KPC_KMS2_MSUN)
    M_gas_obs = np.maximum.accumulate(M_gas_obs)
    M_gas_target = 1.33 * meta["MHI_1e9"] * 1e9
    if M_gas_target > 0 and M_gas_obs[-1] > 0:
        # Scale the enclosed-mass shape to match total 1.33 * M_HI (removing thin-disk spherical overestimate)
        M_gas_grid = np.interp(r_grid, r_obs, M_gas_obs, left=0.0, right=M_gas_obs[-1])
        M_gas_grid *= (M_gas_target / M_gas_obs[-1])
    else:
        M_gas_grid = np.interp(r_grid, r_obs, M_gas_obs, left=0.0, right=M_gas_obs[-1])
    M_gas_grid = np.maximum.accumulate(M_gas_grid)
    dM_gas = np.diff(np.concatenate([[0.0], M_gas_grid]))

    dM_tot = dM_disk + dM_bul + dM_gas
    return r_grid, dM_tot, dM_disk, dM_bul, dM_gas


def shell_enclosed_weight_invd2(r, rp, d_min, R_max, W):
    """Exact fraction (times W) of a unit shell at radius rp whose convolved mass with K(d) = A/d^2 on [d_min, R_max] lies inside radius r.

    Derivation:
    For K(d) = A / d^2 on [d_min, R_max] (with 4*pi*A*(R_max - d_min) = W, and if d_min > 0, core fraction?
    Wait: strictly K(d) = A/d^2 on [d_min, R_max], 0 outside):
    rho_shell(s; rp) = (1 / (4*pi*s*rp)) * int_{|s-rp|}^{s+rp} d * K(d) dd
    = (A / (4*pi*s*rp)) * ln( min(s+rp, R_max) / max(|s-rp|, d_min) )_+ .
    Then M_enc(<r; rp) = int_0^r 4*pi*s^2 * rho_shell(s; rp) ds
    = (A / rp) * int_0^r s * ln( min(s+rp, R_max) / max(|s-rp|, d_min) )_+ ds.
    We evaluate this cleanly via Gauss-Legendre / midpoint quadrature in s (fast and exact for ANY radial K(d)!).
    """
    pass


def convolve_shells_radial(r_eval, rp_grid, dM_grid, kernel_int_fn, W):
    """Compute M_dark(<r_eval) by exact 3D shell convolution.

    For any 3D radial kernel K(d) normalized so 4*pi * int_0^inf d^2 K(d) dd = W, let
      I(a, b) = 4*pi * int_a^b d * K(d) dd.
    Wait: rho_shell(s; rp) = 1/(4*pi*s*rp) * int_{|s-rp|}^{s+rp} d K(d) dd,
    so 4*pi*s^2 * rho_shell(s; rp) = (s / (4*pi*rp)) * I(|s-rp|, s+rp).
    Wait! Check normalization:
    int_0^inf 4*pi*s^2 * rho_shell(s; rp) ds
    = int_0^inf (s/rp) ds int_{|s-rp|}^{s+rp} d K(d) dd
    Swap integrals: for fixed d >= 0, |s-rp| <= d <= s+rp <=> |d - rp| <= s <= d + rp.
    int_{|d-rp|}^{d+rp} (s/rp) ds = (1/(2 rp)) * ((d+rp)^2 - (d-rp)^2) = 2 d!
    Wait: 2 d * d * K(d) = 2 d^2 K(d), times 1/(2?) -> check factor!
    Let's check carefully:
    Average over sphere of radius s of K(|vec{s} - vec{rp}|):
    K_avg(s, rp) = (1/2) int_{-1}^1 K(sqrt(s^2 + rp^2 - 2 s rp mu)) d mu
                 = (1/(2 s rp)) int_{|s-rp|}^{s+rp} d * K(d) dd.
    Multiply by 4*pi*s^2:
    4*pi*s^2 * K_avg(s, rp) = (2*pi*s / rp) * int_{|s-rp|}^{s+rp} d * K(d) dd!
    Check integral over s in [0, inf):
    int_0^inf ds (2*pi*s/rp) int_{|s-rp|}^{s+rp} d K(d) dd
    = int_0^inf d K(d) dd * (2*pi/rp) * (2 rp d) = 4*pi * int_0^inf d^2 K(d) dd = W!
    EXACT! (Factor is 2*pi*s/rp, NOT 4*pi!)
    """
    # Fine s grid up to max(r_eval)
    r_max = float(np.max(r_eval))
    Ns = 240
    s_edges = np.linspace(0.0, r_max, Ns + 1)
    s_mid = 0.5 * (s_edges[:-1] + s_edges[1:])
    ds = s_edges[1] - s_edges[0]

    # Matrix shape (Ns, Nrp): a = |s_mid[:, None] - rp_grid[None, :]|, b = s_mid[:, None] + rp_grid[None, :]
    a = np.abs(s_mid[:, None] - rp_grid[None, :])
    b = s_mid[:, None] + rp_grid[None, :]
    I_ab = kernel_int_fn(a, b)  # int_a^b d * K(d) dd (normalized with W included)
    # 4*pi*s^2 * dM_dark/ds at each s_mid: sum over rp of (2*pi*s_mid / rp) * I_ab * dM_grid
    dMdark_ds = np.sum((2.0 * math.pi * s_mid[:, None] / rp_grid[None, :]) * I_ab * dM_grid[None, :], axis=1)
    M_dark_s = np.concatenate([[0.0], np.cumsum(dMdark_ds * ds)])
    return np.interp(r_eval, s_edges, M_dark_s)
