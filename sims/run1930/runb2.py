import os, sys, itertools, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import mpmath as mp
import sympy as sp
from scipy.special import iv, jv
mp.mp.dps = 40
LEH = mp.findroot(lambda x: x**10 + x**9 - x**7 - x**6 - x**5 - x**4 - x**3 + x + 1, 1.17)
print("Lehmer's number", mp.nstr(LEH, 12), " ln =", mp.nstr(mp.log(LEH), 10))
R = reps()

# ---------------- B3: identities --------------------------------------
print("\nB3. Height reading phi(t) = kappa n(t).")
# (i) symbolic: tanh(sum) via Einstein composition of four velocities, with N = (1-u)/(1+u) multiplicative
N1, N2, N3, N4 = sp.symbols('N1:5', positive=True)
uu = lambda N: (1 - N) / (1 + N)
ein = lambda a, b: (a + b) / (1 + a * b)
u_comp = ein(ein(ein(uu(N1), uu(N2)), uu(N3)), uu(N4))
print("   symbolic: Einstein sum of four velocities u_i=(1-N_i)/(1+N_i) minus (1-N1N2N3N4)/(1+N1N2N3N4) simplifies to",
      sp.simplify(u_comp - uu(N1 * N2 * N3 * N4)))
# (ii) exact Fractions on a real root's pieces: rational u_i
import random
random.seed(1)
okexact = True
for _ in range(2000):
    us = [Fr(random.randint(-19, 19), 20) for _ in range(4)]
    Ns = [(1 - u) / (1 + u) for u in us]
    P = Ns[0] * Ns[1] * Ns[2] * Ns[3]
    uc = us[0]
    for u in us[1:]: uc = (uc + u) / (1 + uc * u)
    okexact &= (uc == (1 - P) / (1 + P))
print("   exact Fractions, 2000 random rational four-velocity sets: composition == (1-prod N)/(1+prod N):", okexact)
# (iii) on the actual level of each type: u(t)=tanh(kappa n(t)) == Einstein sum of tanh of the four heights
kap = mp.mpf('0.16236')
worst = 0
for key, r in R:
    f, comps, g = components(r)
    nbar, rp = ripple_params(f, comps)
    for t in range(30):
        ph = [kap * (mp.mpf(-f) / 30 * t + nbar)] + [kap * B * mp.cos(w * t + psi) for _, B, w, psi, A, c in rp[:1] + rp[1:2] + [None] * 0][:0]
        # four velocities: steady, ring2, ring3, ring5 (both k together)
        ph = [kap * (-(mp.mpf(f)) / 30 * t + nbar),
              kap * rp[0][1] * mp.cos(rp[0][2] * t + rp[0][3]),
              kap * rp[1][1] * mp.cos(rp[1][2] * t + rp[1][3]),
              kap * (rp[2][1] * mp.cos(rp[2][2] * t + rp[2][3]) + rp[3][1] * mp.cos(rp[3][2] * t + rp[3][3]))]
        us = [mp.tanh(x) for x in ph]
        uc = us[0]
        for u in us[1:]: uc = (uc + u) / (1 + uc * u)
        n = level_path(r, 30)[t]
        # compare with tanh(kappa n(t)) (n(t) integer, from the exact level)
        worst = max(worst, abs(uc - mp.tanh(kap * n)))
print("   on the 9 representative roots, 30 ticks: |Einstein sum of (steady, ring2, ring3, ring5) - tanh(kappa n(t))| max = %s" % mp.nstr(worst, 3))
# (iv) logistic steady part
print("   steady part alone: omega_s(t) = 1/(1+exp(-c t - 2 kappa nbar)), c = -2 kappa f/30; d omega/dt = c alpha omega (checked numerically):")
for key, r in R[:3]:
    f, comps, g = components(r)
    c = -2 * float(kap) * f / 30
    om = lambda t: 1 / (1 + math.exp(-c * t))
    t0 = 7.0; h = 1e-6
    d = (om(t0 + h) - om(t0 - h)) / (2 * h)
    print("     type", key, "f=%d c=%+.6f  d omega/dt=%.10f  c alpha omega=%.10f" % (f, c, d, c * (1 - om(t0)) * om(t0)))

# ---------------- comb: Jacobi-Anger -----------------------------------------
def comb_height(r, kappa, Nmax=14, maxline=19):
    f, comps, g = components(r)
    nbar, rp = ripple_params(f, comps)
    # N(t) steady-removed: exp(-2 kappa (nbar + sum rho_j))  ; lines 15 n2 + 10 n3 + 6 n51 + 12 n52
    mult = [15, 10, 6, 12]
    z = [-2 * kappa * x[1] for x in rp]
    psi = [x[3] for x in rp]
    ns = np.arange(-Nmax, Nmax + 1)
    # per ring arrays of complex weights I_n(z) e^{i n psi}
    W = [iv(ns, z[j]) * np.exp(1j * ns * psi[j]) for j in range(4)]
    pref = math.exp(-2 * kappa * nbar)
    lines = {}
    grid = np.einsum('a,b,c,d->abcd', W[0], W[1], W[2], W[3]) * pref
    M = (mult[0] * ns[:, None, None, None] + mult[1] * ns[None, :, None, None] + mult[2] * ns[None, None, :, None] + mult[3] * ns[None, None, None, :])
    return grid, M

def fold_vs_dft(r, kappa):
    grid, M = comb_height(r, kappa)
    folded = np.zeros(30, dtype=complex)
    for m in range(30):
        folded[m] = grid[(M % 30) == m].sum()
    f, comps, g = components(r)
    nbar, rp = ripple_params(f, comps)
    t = np.arange(30)
    Nper = np.exp(-2 * kappa * (nbar + sum(B * np.cos(w * t + psi) for _, B, w, psi, A, c in rp)))
    D = np.array([(Nper * np.exp(-2j * np.pi * m * t / 30)).sum() / 30 for m in range(30)])
    return grid, M, folded, D

print("\n   Jacobi-Anger comb of N(t) (steady factor removed): sum over (n2,n3,n51,n52) of prod I_n(-2 kappa B_j) e^{i n psi_j}, line m = 15 n2 + 10 n3 + 6 n51 + 12 n52 (units of 1/30 per tick)")
for kappa in (0.0812, 0.16236, 0.5):
    worst = 0
    for key, r in R:
        grid, M, folded, D = fold_vs_dft(r, kappa)
        worst = max(worst, np.abs(folded - D).max())
    print("   kappa=%.5f: max |folded Bessel comb - direct DFT| over 9 types and 30 lines = %.2e" % (kappa, worst))
print("   first twenty unfolded lines |C(m)|, m=0..19 (weights; m>=30 alias onto m-30):")
for kappa in (0.16236, 0.5):
    print("   kappa =", kappa)
    for key, r in R:
        grid, M, folded, D = fold_vs_dft(r, kappa)
        C = [abs(grid[M == m].sum()) for m in range(20)]
        print("     type %-12s" % (key,), " ".join("%.3g" % c for c in C))
# CRT factorisation of the sampled spectrum
print("   CRT factorisation: sampled line D(m) = F2(m mod 2) F3(m mod 3) F5(m mod 5) (t = 15a+10b+6c mod 30):")
worst = 0
for key, r in R:
    f, comps, g = components(r); nbar, rp = ripple_params(f, comps)
    h2 = lambda a: np.exp(-2 * 0.16236 * rp[0][1] * np.cos(rp[0][2] * a + rp[0][3]))
    h3 = lambda b: np.exp(-2 * 0.16236 * rp[1][1] * np.cos(rp[1][2] * b + rp[1][3]))
    h5 = lambda c: np.exp(-2 * 0.16236 * (rp[2][1] * np.cos(rp[2][2] * c + rp[2][3]) + rp[3][1] * np.cos(rp[3][2] * c + rp[3][3])))
    F2 = lambda m: sum(h2(a) * np.exp(-2j * np.pi * m * a / 2) for a in range(2)) / 2
    F3 = lambda m: sum(h3(b) * np.exp(-2j * np.pi * m * b / 3) for b in range(3)) / 3
    F5 = lambda m: sum(h5(c) * np.exp(-2j * np.pi * m * c / 5) for c in range(5)) / 5
    grid, M, folded, D = fold_vs_dft(r, 0.16236)
    pref = math.exp(-2 * 0.16236 * nbar)
    for m in range(30):
        worst = max(worst, abs(pref * F2(m) * F3(m) * F5(m) - D[m]))
print("   max error of the CRT product against the DFT (kappa=0.16236, 9 types):  %.2e" % worst)
