"""Run 1792: one crowd, one temperature. Exact where possible (sympy), digits where not (mpmath)."""
import json
import sympy as sp
import mpmath as mp

mp.mp.dps = 30
out = {}

w, a, B, Q, k, n, nu, M, rho, x, beta, phi = sp.symbols('omega alpha B Q k n nu M rho x beta phi', positive=True)

# ---------- A(i). ticks at one place ----------
# entropy per tick, slope
h = -(1 - w) * sp.log(1 - w) - w * sp.log(w)
slope = sp.simplify(sp.diff(h, w))
out['A_slope_dh_domega'] = str(slope)                       # log((1-w)/w) = ln(alpha/omega)
# finite step (WAL-212): ln C(T, eta+1) - ln C(T, eta) = ln((T-eta)/(eta+1))
Tt, eta = sp.symbols('T eta', positive=True, integer=True)
step = sp.simplify(sp.combsimp(sp.binomial(Tt, eta + 1) / sp.binomial(Tt, eta)))
out['A_finite_step_ratio'] = str(step)

# Fermi-Dirac: with beta = ln(alpha/omega) and alpha = 1 - omega
fd = 1 / (sp.exp(sp.log((1 - w) / w)) + 1)
out['A_fermi_dirac_check'] = str(sp.simplify(fd - w))       # 0
# u = omega - alpha = -tanh(beta/2); u = tanh(phi) -> beta = -2 phi
u_of_beta = sp.simplify((sp.exp(-beta) - 1) / (sp.exp(-beta) + 1))   # omega - alpha with omega = 1/(e^beta+1)
out['A_u_of_beta'] = str(sp.simplify(u_of_beta + sp.tanh(beta / 2)).rewrite(sp.exp).simplify())  # 0
# check ln(alpha/omega) = -2 artanh(u) numerically on a few u
chk = []
for uu in [sp.Rational(1, 3), sp.Rational(-1, 5), sp.Rational(9, 10)]:
    al, om = (1 - uu) / 2, (1 + uu) / 2
    chk.append(float(sp.log(al / om) + 2 * sp.atanh(uu)))
out['A_beta_equals_minus_two_phi_residuals'] = chk

# the 2/9 point: omega = 1/3 -> Boltzmann factor 1/2, T = 1/ln 2, T ln2 = 1
om = sp.Rational(1, 3)
bf = om / (1 - om)
out['A_two_ninths_boltzmann_factor'] = str(bf)
out['A_two_ninths_T'] = str(1 / sp.log(1 / bf))
out['A_two_ninths_T_ln2'] = str(sp.simplify(sp.log(2) / sp.log(1 / bf)))

# ---------- C(2). Boltzmann's distribution, exact finite form ----------
# bath of B ticks with Q bits; small part takes k bits from it. bath ways ratio:
def bath_ratio(Bv, Qv, kv):
    return sp.binomial(Bv, Qv - kv) / sp.binomial(Bv, Qv)
# exact product form
prod_form = sp.Mul(*[(Q - j) / (B - Q + 1 + j) for j in range(3)])
out['C2_ratio_k3_matches_product'] = str(sp.simplify(sp.combsimp(sp.binomial(B, Q - 3) / sp.binomial(B, Q)) - prod_form) == 0)
# limit with Q = omega B
lim = sp.limit(prod_form.subs(Q, w * B), B, sp.oo)
out['C2_limit_k3'] = str(sp.simplify(lim))                  # (omega/(1-omega))^3
# numerical: relative deviation and the bound 1 - k(k-1)/(2Q) - k(k+1)/(2(B-Q)) <= r/(w/a)^k <= 1 (for w<=1/2-ish)
rows = []
for Bv, Qv in [(300, 100), (3000, 1000), (30000, 10000), (1000, 100)]:
    for kv in [1, 3, 10]:
        r = sp.Rational(sp.binomial(Bv, Qv - kv), sp.binomial(Bv, Qv))
        ref = sp.Rational(Qv, Bv - Qv) ** kv
        q = r / ref
        lo = 1 - sp.Rational(kv * (kv - 1), 2 * Qv) - sp.Rational(kv * (kv + 1), 2 * (Bv - Qv))
        rows.append(dict(B=Bv, Q=Qv, k=kv, ratio_over_limit=float(q), lower_bound=float(lo), ok=bool(lo <= q <= 1)))
out['C2_finite_rows'] = rows
# small part of n ticks: hypergeometric -> binomial, Z = alpha^-n
nv, Bv, Qv = 4, 3000, 1000
hyp = [sp.Rational(sp.binomial(nv, kk) * sp.binomial(Bv - nv, Qv - kk), sp.binomial(Bv, Qv)) for kk in range(nv + 1)]
binom = [sp.binomial(nv, kk) * sp.Rational(1, 3) ** kk * sp.Rational(2, 3) ** (nv - kk) for kk in range(nv + 1)]
out['C2_small_part_hyper_vs_binom'] = [[float(p), float(q)] for p, q in zip(hyp, binom)]
Z = sp.simplify(sum(sp.binomial(n, j) * (w / (1 - w)) ** j for j in range(5)).subs(n, 4))
out['C2_Z_n4_times_alpha4'] = str(sp.simplify(Z * (1 - w) ** 4))  # 1

# ---------- C(3). Planck: geometric distribution of a whole count ----------
y = sp.symbols('y', positive=True)   # y = e^{-nu/T} = (omega/alpha)^nu
nb = sp.symbols('N', integer=True, nonnegative=True)
Zb = sp.summation(y ** nb, (nb, 0, sp.oo))
mean = sp.simplify(y * sp.diff(sp.log(sp.Piecewise((1 / (1 - y), True))), y))
out['C3_Z_bose'] = str(Zb)
out['C3_mean_occupation'] = str(sp.simplify(mean))            # y/(1-y) = 1/(e^{nu/T}-1)
# in the shares: y = (omega/alpha)^nu -> mean = omega^nu/(alpha^nu - omega^nu)
out['C3_mean_in_shares'] = 'omega^nu/(alpha^nu - omega^nu)'
# Fermi vs Bose at nu=1: ticks give omega (FD); a whole count gives omega/(alpha-omega)
out['C3_bose_nu1_at_third'] = str(sp.Rational(1, 3) / (sp.Rational(2, 3) - sp.Rational(1, 3)))  # 1

# ---------- B. the counts' own temperature in the field ----------
u = M / (2 * rho)
N = (1 - u) / (1 + u)
betac = sp.log(N)            # 1/T_count with energy = bit-carrying ticks: ln(alpha/omega) = ln N
out['B_beta_count'] = str(sp.simplify(betac))
out['B_beta_count_far_series'] = str(sp.series(betac.subs(rho, 1 / x), x, 0, 4))   # -M x - M^3 x^3/12...
out['B_beta_count_near'] = str(sp.limit(betac, rho, M / 2, '+'))   # -oo
# Tolman for walkers: beta_loc = beta_inf * N -> T_loc = T_inf/N
out['B_tolman_walkers_near'] = 'T_loc = T_inf (2 rho + M)/(2 rho - M) -> +oo at rho -> M/2'

# ---------- C(5). Hawking from Euclidean regularity, in the paper's variables ----------
xs = sp.symbols('xs', positive=True)   # rho = M/2 + xs
Nn = sp.simplify(N.subs(rho, M / 2 + xs))
psi2 = (1 + M / (2 * (M / 2 + xs))) ** 2
ell = sp.integrate(sp.series(psi2, xs, 0, 3).removeO(), (xs, 0, xs))   # proper distance from the sphere
out['C5_N_series'] = str(sp.series(Nn, xs, 0, 3))
out['C5_ell_series'] = str(sp.expand(ell))
kappa = sp.limit(Nn / ell, xs, 0)
out['C5_kappa_N_over_ell'] = str(kappa)                    # 1/(4M)
beta_H = 2 * sp.pi / kappa
out['C5_beta_H'] = str(beta_H)                              # 8 pi M
# first law dM = T dS -> S' = beta_H(M) -> S = 4 pi M^2
Ms = sp.symbols('Ms', positive=True)
S = sp.integrate(beta_H.subs(M, Ms), (Ms, 0, M))
R_areal = sp.simplify((rho * (1 + M / (2 * rho)) ** 2).subs(rho, M / 2))
A = 4 * sp.pi * R_areal ** 2
out['C5_S'] = str(S)
out['C5_A_over_4'] = str(sp.simplify(A / 4))
out['C5_S_minus_A4'] = str(sp.simplify(S - A / 4))
# Unruh near the sphere: T_loc = T_H / N ~ 1/(2 pi ell): local accel of a static body ~ 1/ell
a_loc = M / (R_areal ** 2 * Nn)   # a = M/(R^2 N) at leading order near sphere (R -> 2M)
out['C5_T_loc_times_2pi_ell_limit'] = str(sp.limit((1 / beta_H) / Nn * 2 * sp.pi * ell, xs, 0))  # 1
out['C5_a_loc_times_ell_limit'] = str(sp.limit(a_loc * ell, xs, 0))                              # 1

# ---------- C(6). evaporation ----------
sigma = sp.pi ** 2 / 60   # photons, two polarisations, hbar=c=k=1
T_H = 1 / (8 * sp.pi * M)
P = sigma * A * T_H ** 4
out['C6_power'] = str(sp.simplify(P))                       # 1/(15360 pi M^2)
t = sp.symbols('t', positive=True)
M0 = sp.symbols('M0', positive=True)
tev = sp.integrate(M ** 2 / sp.simplify(P * M ** 2), (M, 0, M0))
out['C6_t_evap'] = str(sp.simplify(tev))                   # 5120 pi M0^3
# Landauer: bath at shares (alpha, omega) must take Delta E >= T ln2 bits
out['C6_landauer_bits_per_erased_bit'] = 'ln 2 / ln(alpha/omega)'
lan = []
for omv in [sp.Rational(1, 3), sp.Rational(1, 4), sp.Rational(9, 20), sp.Rational(1, 10)]:
    lan.append([str(omv), float(sp.log(2) / sp.log((1 - omv) / omv))])
out['C6_landauer_table'] = lan
# finite bath: smallest k with ln C(B,Q+k) - ln C(B,Q) >= ln 2, at omega = 1/3
fin = []
for m in [10, 100, 1000]:
    Bv, Qv = 3 * m, m
    kk = 0
    while True:
        kk += 1
        if sp.Rational(sp.binomial(Bv, Qv + kk), sp.binomial(Bv, Qv)) >= 2:
            break
    fin.append(dict(B=Bv, Q=Qv, smallest_k=kk, gain_k1=float(sp.log(sp.Rational(Bv - Qv, Qv + 1)))))
out['C6_landauer_finite_at_third'] = fin

# ---------- A(ii). the frame: shares on 240 roots, energy = frames a day f ----------
mult = {0: 28, 1: 30, 2: 30, 3: 20, 4: 15, 5: 6, 6: 5}
Zf = mult[0] + sum(2 * m * sp.cosh(beta * f) for f, m in mult.items() if f)
out['Aii_Z_frame'] = str(Zf)
out['Aii_Z0'] = str(Zf.subs(beta, 0))
def frame_stats(bv):
    bv = mp.mpf(bv)
    ws = {f: m * mp.e ** (-bv * f) for f, m in mult.items()}
    ws.update({-f: m * mp.e ** (bv * f) for f, m in mult.items() if f})
    Zv = sum(ws.values())
    p = {f: ws[f] / Zv for f in ws}
    E = sum(f * p[f] for f in p)
    # entropy over roots: each root of class f has share p[f]/mult
    S = -sum(p[f] * mp.log(p[f] / mult[abs(f)]) for f in p)
    E2 = sum(f * f * p[f] for f in p)
    C = bv ** 2 * (E2 - E ** 2)
    return float(E), float(S), float(C)
out['Aii_frame_table'] = [[b, *frame_stats(b)] for b in [0, 0.1, 0.5, 1, 2, 5]]
out['Aii_ln240'] = float(mp.log(240))
# second moment at beta=0: <f^2> = 1800/240
out['Aii_f2_at_infinite_T'] = str(sp.Rational(1800, 240))

json.dump(out, open('<local-path>', 'w'), indent=1)
for kk, v in out.items():
    print(kk, ':', v)
