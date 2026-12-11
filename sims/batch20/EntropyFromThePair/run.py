import sys
sys.dont_write_bytecode = True
import math
import json
import numpy as np

def binary_entropy_arr(w):
    w = np.clip(w, 1e-15, 1.0 - 1e-15)
    return -(w * np.log(w) + (1.0 - w) * np.log(1.0 - w))

def build_W_1d(N_sites, m, r_w=0.0):
    W = np.zeros((2 * N_sites, 2 * N_sites), dtype=complex)
    for x in range(N_sites):
        W[2*x, 2*x + 1] = -(m + r_w)
        W[2*x + 1, 2*x] = -(m + r_w)
        if x + 1 < N_sites:
            W[2*x, 2*(x+1)] = -0.5j
            W[2*(x+1), 2*x] = +0.5j
            W[2*x + 1, 2*(x+1) + 1] = +0.5j
            W[2*(x+1) + 1, 2*x + 1] = -0.5j
            if r_w != 0.0:
                W[2*x, 2*(x+1) + 1] = +0.5 * r_w
                W[2*(x+1) + 1, 2*x] = +0.5 * r_w
                W[2*x + 1, 2*(x+1)] = +0.5 * r_w
                W[2*(x+1), 2*x + 1] = +0.5 * r_w
    return W

def S_1d_interval(L_tot, L_sub, m=0.0, r_w=0.5):
    # Periodic chain in k-space -> exact Peschel correlation matrix C_{ij}
    ks = 2.0 * math.pi * np.arange(L_tot) / L_tot
    # H(k) = sin(k) sigma_z - (m + r_w*(1-cos k)) sigma_x
    # Wait: for massive 2-band fermion with off-diag m_eff, in 3D we also have transverse k_perp!
    dz = np.sin(ks)
    dx = -(m + r_w * (1.0 - np.cos(ks)))
    E = np.sqrt(dz**2 + dx**2)
    # P_-^W(k) = 0.5 * (I - (dz sigma_z + dx sigma_x)/E)
    nz = np.where(E > 1e-12, dz / E, 0.0)
    nx = np.where(E > 1e-12, dx / E, -1.0)
    # Real-space C_A(r) for r = x - x' in [0, L_sub-1]
    C = np.zeros((2 * L_sub, 2 * L_sub), dtype=complex)
    for d in range(-(L_sub - 1), L_sub):
        ph = np.exp(1j * ks * d)
        c00 = 0.5 * np.mean(ph * (1.0 - nz))
        c11 = 0.5 * np.mean(ph * (1.0 + nz))
        c01 = 0.5 * np.mean(ph * (-nx))
        for x in range(L_sub):
            xp = x - d
            if 0 <= xp < L_sub:
                C[2*x, 2*xp] = c00
                C[2*x + 1, 2*xp + 1] = c11
                C[2*x, 2*xp + 1] = c01
                C[2*x + 1, 2*xp] = c01
    evals = np.linalg.eigvalsh(0.5 * (C + C.conj().T))
    evals = evals[(evals > 1e-12) & (evals < 1.0 - 1e-12)]
    return float(np.sum(binary_entropy_arr(evals)))

# 1. 1D central charge check (interval of length L_sub inside L_tot = 400)
s_1d_wilson = [(l, S_1d_interval(400, l, m=0.0, r_w=0.5)) for l in [10, 20, 40, 80]]
s_1d_local = [(l, S_1d_interval(400, l, m=0.0, r_w=0.0)) for l in [10, 20, 40, 80]]
# For periodic interval of length l in L, S ~ (c/3) ln((L/pi) sin(pi l / L)) + const
def fit_c(pairs, L=400):
    xs = [math.log((L / math.pi) * math.sin(math.pi * l / L)) for l, _ in pairs]
    ys = [s for _, s in pairs]
    slope = np.polyfit(xs, ys, 1)[0]
    return float(3.0 * slope)

c_wilson = fit_c(s_1d_wilson)
c_local = fit_c(s_1d_local)

# 2. 3D area-law coefficient c_0 via transverse 2D BZ sum over (kx, ky)
# For a 3D Dirac fermion on a cubic lattice with slab cut z in [0, L_z/2) in periodic L_z = 80:
# Each transverse (kx, ky) contributes S_1D(m_eff(kx, ky)) across 2 boundaries (so divide by 2 for 1 wall!).
def S_3d_per_area(N_t=24, L_z=80, L_sub=40, r_w=0.5):
    k_t = 2.0 * math.pi * np.arange(N_t) / N_t
    ks_z = 2.0 * math.pi * np.arange(L_z) / L_z
    total_S = 0.0
    for kx in k_t:
        for ky in k_t:
            # 3D Dirac: H(k) = sin(kx) alpha_1 + sin(ky) alpha_2 + sin(kz) alpha_3 + M_W beta
            # Since alpha_1^2 = alpha_2^2 = alpha_3^2 = beta^2 = 1 and all anticommute,
            # for fixed (kx, ky), H^2 = sin^2(kx) + sin^2(ky) + sin^2(kz) + M_W^2 -> 2 decoupled copies of 2x2
            # 1D Dirac with m_sq(kz) = sin^2(kx) + sin^2(ky) + (r_w*(3 - cos kx - cos ky - cos kz))^2 !
            # Wait: for a 4-component 3D Dirac spinor (2 Weyl/chirality pairs):
            # Per 2-component slice (2x factor for 4-component Dirac): let's compute per 2-component pair first, then note 4-comp = 2x!
            m_perp_sq = math.sin(kx)**2 + math.sin(ky)**2
            m_w0 = r_w * (2.0 - math.cos(kx) - math.cos(ky))
            dz = np.sin(ks_z)
            dx = -(m_w0 + r_w * (1.0 - np.cos(ks_z)))
            E = np.sqrt(dz**2 + dx**2 + m_perp_sq)
            nz = np.where(E > 1e-12, dz / E, 0.0)
            C = np.zeros((2 * L_sub, 2 * L_sub), dtype=complex)
            # Only need real-space decay; since E >= m_eff, for small (kx, ky) take full L_sub
            d_arr = np.arange(-(L_sub - 1), L_sub)
            # Vectorized Toeplitz construction
            ph = np.exp(1j * ks_z[:, None] * d_arr[None, :])
            c00_d = 0.5 * np.mean(ph * (1.0 - nz)[:, None], axis=0)
            c11_d = 0.5 * np.mean(ph * (1.0 + nz)[:, None], axis=0)
            # off-diagonal norm: sqrt(dx^2 + m_perp_sq)/E (rotationally invariant in 2x2 block!)
            m_tot = np.sqrt(dx**2 + m_perp_sq)
            nx = np.where(E > 1e-12, m_tot / E, 1.0)
            c01_d = 0.5 * np.mean(ph * (-nx)[:, None], axis=0)
            idx = np.arange(L_sub)
            diff_idx = idx[:, None] - idx[None, :] + (L_sub - 1)
            C[0::2, 0::2] = c00_d[diff_idx]
            C[1::2, 1::2] = c11_d[diff_idx]
            C[0::2, 1::2] = c01_d[diff_idx]
            C[1::2, 0::2] = c01_d[diff_idx]
            evals = np.linalg.eigvalsh(0.5 * (C + C.conj().T))
            evals = evals[(evals > 1e-12) & (evals < 1.0 - 1e-12)]
            total_S += float(np.sum(binary_entropy_arr(evals)))
    # Divide by N_t^2 (area in a^2) AND by 2 (slab has 2 walls: z=0 and z=L_sub)
    c0_per_2comp = total_S / (2.0 * (N_t ** 2))
    return c0_per_2comp

c0_wilson_05 = S_3d_per_area(N_t=16, L_z=60, L_sub=30, r_w=0.5)
c0_wilson_10 = S_3d_per_area(N_t=16, L_z=60, L_sub=30, r_w=1.0)
c0_local_00  = S_3d_per_area(N_t=16, L_z=60, L_sub=30, r_w=0.0)

# Compare implied lattice spacing a / l_P for S_ent = A / (4 l_P^2) -> a/l_P = sqrt(4 * N_species * c0)
# Batch 19 U1: a_eq = 1.316 l_P (for B = 4M/a, S = A/4); CRY-582: 2.287 l_P (cube side 1.1435 l_P * 2).
lines = [
    "=== S6: EntropyFromThePair (Area Law from Paired Modes) ===",
    f"1D interval central charge fit (L=400, l=10..80):",
    f"  W_wilson (r=0.5): {s_1d_wilson}  -> c = {c_wilson:.4f} (expected 1.0 for 1 Dirac mode)",
    f"  W_local  (r=0.0): {s_1d_local}   -> c = {c_local:.4f} (expected 2.0 due to fermion doubling)",
    "",
    "3D planar wall area-law coefficient c_0 in S_ent = c_0 * (A / a^2) per 2-component mode (N_t=16, L_z=60):",
    f"  W_wilson (r=0.5): c_0 = {c0_wilson_05:.6f}  | 1 Dirac (2x): {2*c0_wilson_05:.6f} -> a/l_P = {math.sqrt(8*c0_wilson_05):.4f}",
    f"  W_wilson (r=1.0): c_0 = {c0_wilson_10:.6f}  | 1 Dirac (2x): {2*c0_wilson_10:.6f} -> a/l_P = {math.sqrt(8*c0_wilson_10):.4f}",
    f"  W_local  (r=0.0): c_0 = {c0_local_00:.6f}  | 1 Dirac (2x): {2*c0_local_00:.6f} -> a/l_P = {math.sqrt(8*c0_local_00):.4f}",
    f"  If 4 copies / 16 Weyl modes (16x of 2-comp): W_wilson(0.5) gives a/l_P = {math.sqrt(4*16*c0_wilson_05):.4f} (vs CRY-582: 2.287, Batch 19 U1: 1.316 l_P)",
]

out = "\n".join(lines) + "\n"
with open("sims/batch20/EntropyFromThePair/out.txt", "w") as f:
    f.write(out)
with open("sims/batch20/EntropyFromThePair/results.json", "w") as f:
    json.dump({
        "c_wilson": c_wilson, "c_local": c_local,
        "c0_wilson_05": c0_wilson_05, "c0_wilson_10": c0_wilson_10, "c0_local_00": c0_local_00
    }, f, indent=2)
print(out)
