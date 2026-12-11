import os, sys, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import mpmath as mp
import sympy as sp
from scipy.special import jv
from math import gcd
R = reps()
TWOPI = 2 * math.pi

# ---------------- B4: angle reading ---------------------------------------
print("B4. Angle reading psi(t) = exp(i kappa' n(t)) = carrier exp(-i kappa' f t/30) x exp(i kappa' nbar) x prod_j exp(i kappa' B_j cos(w_j t + psi_j)).")
print("   Jacobi-Anger: exp(i z cos x) = sum_n i^n J_n(z) e^{i n x}; lines m = 15 n2 + 10 n3 + 6 n51 + 12 n52 about the carrier.")
def sidebands(r, kp, Nmax=12):
    f, comps, g = components(r); nbar, rp = ripple_params(f, comps)
    mult = [15, 10, 6, 12]; ns = np.arange(-Nmax, Nmax + 1)
    W = [(1j) ** ns * jv(ns, kp * rp[j][1]) * np.exp(1j * ns * rp[j][3]) for j in range(4)]
    grid = np.einsum('a,b,c,d->abcd', *W) * np.exp(1j * kp * nbar)
    M = (mult[0] * ns[:, None, None, None] + mult[1] * ns[None, :, None, None] + mult[2] * ns[None, None, :, None] + mult[3] * ns[None, None, None, :])
    folded = np.array([grid[(M % 30) == m].sum() for m in range(30)])
    t = np.arange(30)
    carrierfree = np.exp(1j * kp * (nbar + sum(B * np.cos(w * t + psi) for _, B, w, psi, A, c in rp)))
    D = np.array([(carrierfree * np.exp(-2j * np.pi * m * t / 30)).sum() / 30 for m in range(30)])
    return grid, M, folded, D
for kp in (TWOPI / 30, TWOPI / 9, 0.5, 1.0):
    worst = max(np.abs(sidebands(r, kp)[2] - sidebands(r, kp)[3]).max() for _, r in R)
    print("   kappa'=%.5f: max |folded J-comb - direct DFT| (9 types, 30 lines) = %.2e" % (kp, worst))
print("   sideband strengths |S(m)|, m=-8..8 about the carrier (folded, aliasing of m and m+-30 not separated), kappa' = 2 pi/30 and 1.0")
for kp in (TWOPI / 30, 1.0):
    print("   kappa' =", round(kp, 5))
    for key, r in R:
        grid, M, folded, D = sidebands(r, kp)
        s = [abs(grid[M == m].sum()) for m in range(-8, 9)]
        print("     type %-12s" % (key,), " ".join("%.3g" % x for x in s))

# exact finite spectra
print("\n   Exactly periodic cases: psi(t) = exp(2 pi i n(t)/M0) with n(t) an integer: a root of unity of order M0 each tick.")
print("   The day multiplies psi by exp(-2 pi i f/M0): psi is periodic after D = M0/gcd(f,M0) days (T = 30 D ticks); spectrum = DFT over Z_T, each line a sum of roots of unity of order L = lcm(M0, T): EXACT.")
def cyclo_rem_zero(counts, L, phi):
    p = np.array(counts, dtype=np.int64).copy()
    d = len(phi) - 1
    q = np.array(phi, dtype=np.int64)
    for i in range(len(p) - 1, d - 1, -1):
        c = p[i]
        if c: p[i - d:i + 1] -= c * q
    return not p[:d].any()
def exact_spectrum(r, M0, maxT=1800):
    f = tick.day_sum(r)
    D = M0 // gcd(abs(f), M0) if f else 1
    T = 30 * D
    n = np.array(level_path(r, T)[:T])
    L = M0 * T // gcd(M0, T)
    phi = [int(c) for c in sp.Poly(sp.cyclotomic_poly(L, sp.Symbol('x')), sp.Symbol('x')).all_coeffs()[::-1]][::-1]
    # all_coeffs is highest first; make highest first for my division
    phi = [int(c) for c in sp.Poly(sp.cyclotomic_poly(L, sp.Symbol('x')), sp.Symbol('x')).all_coeffs()]
    t = np.arange(T)
    val = np.exp(2j * np.pi * n / M0)
    c = np.array([(val * np.exp(-2j * np.pi * m * t / T)).sum() / T for m in range(T)])
    nz = 0; exact_zero_ok = True
    for m in range(T):
        if abs(c[m]) > 1e-9: nz += 1
        else:
            e = ((n * (L // M0)) - m * t * (L // T)) % L
            cnt = np.bincount(e, minlength=L)
            if not cyclo_rem_zero(cnt, L, phi): exact_zero_ok = False
    return f, D, T, L, nz, exact_zero_ok, float((abs(c) ** 2).sum()), float(abs(c).max())
for M0 in (30, 60, 9):
    print("   kappa' = 2 pi/%d:" % M0)
    for key, r in R:
        f, D, T, L, nz, ez, par, mx = exact_spectrum(r, M0)
        print("     type %-12s f=%d  period D=%d days, T=%d ticks, L=%d: nonzero lines %d of %d (numerically-zero lines checked exactly zero mod Phi_L: %s); sum|c|^2=%.12f, max|c|=%.4f" % (key, f, D, T, L, nz, T, ez, par, mx))
