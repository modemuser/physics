"""B6 WhatStopsWhere: turn-back proper distance, full elastic bounce, light packet echo delay."""
import sys
sys.dont_write_bytecode = True

import json
import math
from math import pi, sqrt, log
import numpy as np
from scipy.special import jv

OUT = {}

# ---- Copied self-contained 1D chain + Field from sims/run1889 (no cross-folder exec/import) ----
def Wk(k, m):
    cw = np.cos(m) * np.cos(k)
    w = np.arccos(np.clip(cw, -1.0, 1.0))
    b = np.stack([np.sin(m) * np.cos(k), np.sin(m) * np.sin(k), -np.cos(m) * np.sin(k)], -1)
    sw = np.sin(w)
    fac = np.where(sw > 1e-14, w / np.where(sw > 1e-14, sw, 1.0), 1.0)
    bs = b * fac[:, None]
    sx = np.array([[0, 1], [1, 0]], complex)
    sy = np.array([[0, -1j], [1j, 0]], complex)
    sz = np.array([[1, 0], [0, -1]], complex)
    W = -(bs[:, 0, None, None] * sx + bs[:, 1, None, None] * sy + bs[:, 2, None, None] * sz)
    return W, w, b

class Chain:
    def __init__(self, n, m, Narr):
        self.n = n
        self.m = m
        self.y = np.arange(n, dtype=float)
        self.k = 2.0 * np.pi * np.fft.fftfreq(n)
        self.Wm, self.w, _ = Wk(self.k, m)
        self.N = Narr.copy()

    def Wapply(self, psi):
        pk = np.fft.fft(psi, axis=1)
        out = np.einsum("kab,bk->ak", self.Wm, pk)
        return np.fft.ifft(out, axis=1)

    def H(self, psi):
        return 0.5 * (self.N * self.Wapply(psi) + self.Wapply(self.N * psi))

    def packet(self, y0_idx, sig, q0=0.0, band=+1):
        g = np.exp(-((self.y - y0_idx) ** 2) / (4.0 * sig ** 2)) * np.exp(1j * q0 * self.y)
        gk = np.fft.fft(g)
        W, _, _ = Wk(self.k, self.m)
        _, V = np.linalg.eigh(W)
        v = V[:, :, 1 if band > 0 else 0]
        if self.m > 0:
            ph = np.angle(v[:, 0] + 1e-300)
            v = v * np.exp(-1j * ph)[:, None]
        psik = gk[None, :] * v.T
        psi = np.fft.ifft(psik, axis=1)
        return psi / np.sqrt(np.sum(np.abs(psi) ** 2))

def cheb_step(ch, psi, dt):
    b = np.pi * np.max(np.abs(ch.N)) * 1.0001
    x = dt * b
    nmax = int(x + 30 + 3 * x ** (1.0 / 3.0))
    Ht = lambda p: ch.H(p) / b
    T0 = psi
    T1 = Ht(psi)
    out = jv(0, x) * T0 + 2.0 * (-1j) * jv(1, x) * T1
    for n in range(2, nmax):
        T2 = 2.0 * Ht(T1) - T0
        out = out + 2.0 * ((-1j) ** n) * jv(n, x) * T2
        T0, T1 = T1, T2
    return out

class Field:
    def __init__(self, M):
        self.M = M
        xs = np.linspace(M / 2.0 * 1.00001, 20000.0, 400001)
        self.xs = xs
        self.ys = xs + M * np.log(2.0 * xs / M) - M * M / (4.0 * xs) + M / 2.0
    def u(self, x): return self.M / (2.0 * x)
    def N_x(self, x): u = self.u(x); return (1.0 - u) / (1.0 + u)
    def y_of_x(self, x): return x + self.M * np.log(2.0 * x / self.M) - self.M**2 / (4.0 * x) + self.M / 2.0
    def x_of_y(self, y): return np.interp(y, self.ys, self.xs)
    def N_y(self, y): return self.N_x(self.x_of_y(y))

# ---- (a) Turn-back proper distance s_turn(M, m) vs one BCC link ell = sqrt(3)/2 a ----
def s_proper(M, rho):
    return (rho - M/2.0) + M * math.log(2.0 * rho / M) - M**2 / (4.0 * rho) + M / 2.0

ell = sqrt(3.0) / 2.0  # in cube sides a = 1
print("=== (a) Turn-back depth and proper distance s_turn(M, m) ===")
part_a = []
for m_val in (1.2, 1.0, 0.6, 0.3, 0.1, 1e-3, 1e-6):
    N_turn = m_val / (pi - m_val)
    u_turn = (pi - 2.0 * m_val) / pi
    rho_over_M2 = pi / (pi - 2.0 * m_val)
    s_over_M = s_proper(1.0, 0.5 * rho_over_M2)
    M_thresh_1place = ell / s_over_M  # M/a above which s_turn > ell
    part_a.append({
        'm': m_val, 'N_turn': N_turn, 'u_turn': u_turn,
        'rho_turn_over_M2': rho_over_M2, 's_turn_over_M': s_over_M,
        'M_over_a_for_1_place': M_thresh_1place
    })
    print(f"  m={m_val:8.1e} | u_turn={u_turn:.6f} | s_turn/M={s_over_M:.6e} (approx 4m/pi={4*m_val/pi:.6e}) | 1-place threshold M/a={M_thresh_1place:.3e}")

# Threshold m* for M/a = 1, 100, 1e38:
m_star_M100 = (pi * ell) / (4.0 * 100.0)
m_star_astro = (pi * ell) / (4.0 * 1e38)
m_e_over_MPl = 0.51099895069 / 1.22089e22  # m_e from cached S003M.json, M_Pl from memory
s_turn_e_astro = (4.0 * 1e38 * m_e_over_MPl / pi) / ell
print(f"  Electron m_e/M_Pl = {m_e_over_MPl:.4e}: at M/a=1e38, s_turn = {s_turn_e_astro:.3e} places (threshold m* = {m_star_astro:.3e})")
OUT['part_a'] = part_a
OUT['m_star_M100'] = m_star_M100
OUT['m_star_astro_1e38'] = m_star_astro
OUT['s_turn_electron_astro_places'] = s_turn_e_astro

# ---- (b) Full round-trip bounce of 1D massive packet (m = 0.8 and m = 1.0) ----
print("\n=== (b) Full round-trip bounce of 1D massive packet ===")
def run_full_bounce(M_mass, x0, m, sig, T, n=2048, left=1200, tick=5.0):
    F = Field(M_mass)
    y0 = F.y_of_x(x0)
    N0 = F.N_x(x0)
    N_turn = N0 * m / (pi - m)
    u_turn = (1.0 - N_turn) / (1.0 + N_turn)
    x_turn = M_mass / (2.0 * u_turn)
    y_turn = F.y_of_x(x_turn)

    ylo = y0 - left
    yy = ylo + np.arange(n, dtype=float)
    Narr = F.N_y(np.maximum(yy, 0.001))
    # Smooth periodic seam on outer 40 sites
    P = 40
    nl, nr = Narr[0], Narr[-1]
    t_s = np.linspace(0, 1, 2 * P)
    seam = nr + (nl - nr) * (3 * t_s**2 - 2 * t_s**3)
    Narr[-P:] = seam[:P]; Narr[:P] = seam[P:]

    ch = Chain(n, m, Narr)
    psi = ch.packet(left, sig, q0=0.0, band=+1)
    y_hist, t_hist = [y0], [0.0]
    nsteps = int(round(T / tick))
    for i in range(nsteps):
        psi = cheb_step(ch, psi, tick)
        if (i + 1) % 4 == 0:
            Prob = np.sum(np.abs(psi)**2, axis=0)
            yc = float(np.sum((ylo + np.arange(n)) * Prob))
            y_hist.append(yc)
            t_hist.append((i + 1) * tick)
    norm_end = float(np.sum(np.abs(psi)**2))
    idx_min = int(np.argmin(y_hist))
    t_turn = t_hist[idx_min]
    y_min = y_hist[idx_min]
    # Peak after bounce
    idx_ret = idx_min + int(np.argmax(y_hist[idx_min:]))
    t_ret = t_hist[idx_ret]
    y_ret = y_hist[idx_ret]
    return {
        'M': M_mass, 'x0': x0, 'y0': y0, 'm': m, 'y_turn': y_turn,
        'y_min': y_min, 't_turn': t_turn, 'y_return_peak': y_ret, 't_return_peak': t_ret,
        'return_ratio': (y_ret - y_min) / (y0 - y_min), 'norm_end': norm_end
    }

b1 = run_full_bounce(120.0, 300.0, 0.8, 30.0, 5600.0)
b2 = run_full_bounce(120.0, 300.0, 1.0, 30.0, 4200.0)
for b in (b1, b2):
    print(f"  m={b['m']}: y0={b['y0']:.1f} -> y_min={b['y_min']:.1f} (y_turn={b['y_turn']:.1f}) at t={b['t_turn']:.0f} -> "
          f"y_ret={b['y_return_peak']:.1f} at t={b['t_return_peak']:.0f} (recov={b['return_ratio']*100:.2f}%, norm={b['norm_end']:.12f})")
OUT['part_b_bounces'] = [b1, b2]

# ---- (c) Light (m = 0) infall & reflection at innermost non-full place rho_1 (N = 1/(B-1)) ----
def t_light_exact(M, rho_a, rho_b):
    """Exact integral of psi^2/N from rho_a to rho_b (rho_b > rho_a > M/2)."""
    def anti(r):
        gap = max(1e-300, 2.0 * r - M)
        return r - 2.0 * M * math.log(r) + 4.0 * M * math.log(gap) + M**2 / (4.0 * r)
    return anti(rho_b) - anti(rho_a)

def t_light_from_B(M, Bv, rho_b):
    """Exact integral of psi^2/N from rho_1(B) = (M/2)*B/(B-2) to rho_b, avoiding B/(B-2) underflow."""
    r1 = 0.5 * M * Bv / (Bv - 2.0)
    gap1 = 2.0 * M / (Bv - 2.0)  # exact 2*r1 - M
    anti_b = rho_b - 2.0 * M * math.log(rho_b) + 4.0 * M * math.log(2.0 * rho_b - M) + M**2 / (4.0 * rho_b)
    anti_1 = r1 - 2.0 * M * math.log(r1) + 4.0 * M * math.log(gap1) + M**2 / (4.0 * r1)
    return anti_b - anti_1

print("\n=== (c) Light (m = 0) packet infall & echo at rho_1 ===")
M_l = 60.0
B_l = 30.0
F_l = Field(M_l)
rho_0_l = 120.0
y0_l = F_l.y_of_x(rho_0_l)
rho_1_l = 0.5 * M_l * B_l / (B_l - 2.0)
y1_l = s_proper(M_l, rho_1_l)
t_in_analytic = t_light_from_B(M_l, B_l, rho_0_l)

n_l = 2048
# Unfolded half-line around y1_l: y_tilde in [y1_l - 1024, y1_l + 1024]
# For (i) smooth N -> 0 (no wall): y = y_tilde, with N(y) -> 0 smoothly at y <= 0 and wide padding so nothing wraps.
# For (ii) hard reflective cap at rho_1: reflect N symmetrically N_sym(y) = N(y1_l + |y - y1_l|) -> exact unitary bounce at y1_l!
yy_sym = y1_l + np.abs(np.arange(n_l, dtype=float) - n_l // 2)
Narr_sym = F_l.N_y(np.minimum(yy_sym, F_l.ys[-1] - 1.0))
# Smooth periodic seam on outer 40 sites of Narr_sym
P_l = 40
t_sl = np.linspace(0, 1, 2 * P_l)
nl_s, nr_s = Narr_sym[0], Narr_sym[-1]
seam_s = nr_s + (nl_s - nr_s) * (3 * t_sl**2 - 2 * t_sl**3)
Narr_sym[-P_l:] = seam_s[:P_l]; Narr_sym[:P_l] = seam_s[P_l:]

# Smooth no-wall chain: N(y) for y >= 0, smooth taper to 0 for y <= 0, wide left pad
ylo_nw = y1_l - 1024.0
yy_nw = ylo_nw + np.arange(n_l, dtype=float)
Narr_nw = np.where(yy_nw > 1e-3, F_l.N_y(np.maximum(yy_nw, 1e-3)), 0.0)
Narr_nw[:P_l] = 0.0
Narr_nw[-P_l:] = 0.0

def run_light_smooth_nowall(T=900.0, tick=2.0):
    ch_l = Chain(n_l, 0.0, Narr_nw)
    idx_start = int(round(y0_l - ylo_nw))
    g = np.exp(-((np.arange(n_l) - idx_start)**2) / (4.0 * 15.0**2)) * np.exp(1j * 0.4 * np.arange(n_l))
    psi = np.zeros((2, n_l), dtype=complex)
    psi[1] = g / np.sqrt(np.sum(np.abs(g)**2))
    nsteps = int(round(T / tick))
    for _ in range(nsteps):
        psi = cheb_step(ch_l, psi, tick)
    P_tot = np.abs(psi[0])**2 + np.abs(psi[1])**2
    yc = float(np.sum(yy_nw * P_tot))
    p_out = float(np.sum(np.abs(psi[0])**2))
    return {'y_start': y0_l, 'y_end': yc, 'p_reflected_out': p_out, 'norm_end': float(np.sum(P_tot))}

def run_light_mirror_1d(T=1700.0, tick=2.0):
    """Exact unitary hard mirror at y1_l via folded half-line N_sym(y1 + |y - y1|)."""
    ch_l = Chain(n_l, 0.0, Narr_sym)
    idx_wall = n_l // 2
    idx_start = idx_wall + int(round(y0_l - y1_l))
    g = np.exp(-((np.arange(n_l) - idx_start)**2) / (4.0 * 15.0**2)) * np.exp(1j * 0.4 * np.arange(n_l))
    psi = np.zeros((2, n_l), dtype=complex)
    psi[1] = g / np.sqrt(np.sum(np.abs(g)**2))
    y_folded_hist, t_hist = [], []
    y_phys = y1_l + np.abs(np.arange(n_l, dtype=float) - idx_wall)
    nsteps = int(round(T / tick))
    for i in range(nsteps + 1):
        P_tot = np.abs(psi[0])**2 + np.abs(psi[1])**2
        yc_phys = float(np.sum(y_phys * P_tot))
        if i % 10 == 0:
            y_folded_hist.append(yc_phys)
            t_hist.append(i * tick)
        if i == nsteps:
            break
        psi = cheb_step(ch_l, psi, tick)
    P_tot = np.abs(psi[0])**2 + np.abs(psi[1])**2
    p_reflected = float(np.sum(P_tot[:idx_wall]))  # crossed y1_l into outgoing reflected branch
    idx_min = int(np.argmin(y_folded_hist))
    return {
        'y_start': y_folded_hist[0], 'y_min': y_folded_hist[idx_min], 'y_end': y_folded_hist[-1],
        't_turn': t_hist[idx_min], 'p_reflected_out': p_reflected,
        'norm_end': float(np.sum(P_tot)),
        'return_ratio': (y_folded_hist[-1] - y_folded_hist[idx_min]) / (y_folded_hist[0] - y_folded_hist[idx_min])
    }

l_nowall = run_light_smooth_nowall(T=900.0)
l_wall = run_light_mirror_1d(T=1620.0)
print(f"  Analytic light infall t_in(rho0={rho_0_l} -> rho1={rho_1_l:.2f}) = {t_in_analytic:.2f} (2*t_in = {2*t_in_analytic:.2f})")
print(f"  Smooth N->0 (no wall): y_start={l_nowall['y_start']:.2f} -> y_end={l_nowall['y_end']:.2f}, reflected={l_nowall['p_reflected_out']:.3e}, norm={l_nowall['norm_end']:.12f} (stalls near y1={y1_l:.2f}!)")
print(f"  Hard mirror at rho_1:  y_min={l_wall['y_min']:.2f} at t={l_wall['t_turn']:.0f} -> y_end={l_wall['y_end']:.2f} (recov={l_wall['return_ratio']*100:.2f}%), reflected={l_wall['p_reflected_out']:.6f}, norm={l_wall['norm_end']:.12f}")
OUT['part_c_light'] = {
    'M': M_l, 'B': B_l, 'rho_1': rho_1_l, 'y1': y1_l, 't_in_analytic': t_in_analytic,
    'smooth_no_wall': l_nowall, 'wall_at_rho1': l_wall
}

# ---- (d) Echo delay in units of M for B = 30, 120, and B = beta * M/a ----
rho_ph_over_M = (2.0 + sqrt(3.0)) / 2.0
print("\n=== (d) Echo delay Delta t_echo / M from photon sphere R = 3M to rho_1 ===")
part_d = []
beta_val = 8.0 / sqrt(3.0)
for label, Bv in [
    ('B=30 (fixed)', 30.0),
    ('B=120 (fixed)', 120.0),
    ('B=beta*M/a, M/a=1e4', beta_val * 1e4),
    ('B=beta*M/a, M/a=1e20', beta_val * 1e20),
    ('B=beta*M/a, M/a=1e38 (astro)', beta_val * 1e38),
]:
    dt_exact = 2.0 * t_light_from_B(1.0, Bv, rho_ph_over_M)
    dt_approx = 8.0 * log(Bv)
    part_d.append({'case': label, 'B': Bv, 'dt_echo_over_M': dt_exact, '8_ln_B': dt_approx})
    print(f"  {label:32s} | B={Bv:10.3e} | Delta t_echo / M = {dt_exact:8.3f} (8 ln B = {dt_approx:8.3f})")
OUT['part_d_echoes'] = part_d

with open('<local-path>', 'w') as f:
    json.dump(OUT, f, indent=2)
print("Saved results.json successfully.")
