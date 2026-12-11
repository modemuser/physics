"""Part H1: Exact closed forms, Taylor expansions, and exact-function scoring
for all 19 pre-registered H1 candidates + 3 baseline references from runs 1785-1786."""
import math
import cmath
import json
import numpy as np
import sympy as sp

from scorer import score_both_methods, score_polished_scaled, F_U, F_D, electron_checks

out = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    out.append(s)

F = sp.Symbol('F', real=True)
u = sp.Symbol('u', real=True)
n = sp.Symbol('n', integer=True)
tau = 2 * sp.pi / 30
sig = 1 / sp.sqrt(12)
EM_tau = sp.I * tau / (1 - sp.exp(-sp.I * tau))
m1 = sp.integrate(sp.exp(-sp.I * tau * u), (u, 0, 1))
ca = (1 - sp.exp(-sp.I * tau)) / (tau * sp.sqrt(12))
c0 = sp.I / sp.sqrt(12) * sp.exp(-sp.I * sp.pi / 30)
cb = sp.I / sp.sqrt(12) * sp.conjugate(EM_tau)

# Verify exact algebraic identities
say("=== Exact algebraic identities ===")
say("ca - (i/sqrt12)/EM_tau =", sp.simplify(sp.expand_complex(ca - sp.I / sp.sqrt(12) / EM_tau)))
say("ca - (i/sqrt12)<e^{-i tau u}> =", sp.simplify(sp.expand_complex(ca - sp.I / sp.sqrt(12) * m1)))
say("ca numerical =", complex(sp.N(ca, 20)))
say("c0 numerical =", complex(sp.N(c0, 20)))

# Build exact symbolic expressions for all 19 pre-registered H1 candidates
# Closed forms of the 30-term geometric sums (exact, fast for sympy series)
sum30_left_1 = sp.Rational(1, 30) * (1 - sp.exp(-sp.I * tau)) / (1 - sp.exp(-sp.I * tau / 30))
sum30_mid_1 = sp.Rational(1, 30) * sp.exp(-sp.I * tau / 60) * (1 - sp.exp(-sp.I * tau)) / (1 - sp.exp(-sp.I * tau / 30))
sum30_left_F = sp.Rational(1, 30) * (1 - sp.exp(-sp.I * tau * F)) / (1 - sp.exp(-sp.I * tau * F / 30))
sum30_mid_F = sp.Rational(1, 30) * sp.exp(-sp.I * tau * F / 60) * (1 - sp.exp(-sp.I * tau * F)) / (1 - sp.exp(-sp.I * tau * F / 30))

# Covariance reference from run 1786
cov_K = sp.integrate((u - sp.Rational(1, 2)) * sp.sin(tau * u), (u, 0, 1))
# Note: -Cov(u, e^{-i tau u}) = i e^{-i pi/30} K_sym
v = sp.Symbol('v', real=True)
K_sym = sp.integrate(v * sp.sin(tau * v), (v, -sp.Rational(1, 2), sp.Rational(1, 2)))
sig_A = sp.sqrt(1 - sp.Abs(m1)**2)
c_cov = sp.I * sp.exp(-sp.I * sp.pi / 30) * K_sym / sig_A

# Closed form for H1_19: int_0^1 exp((i F / sqrt12) e^{-i tau u}) du
# Exact Taylor series around F = 0: sum_{m=0}^inf (i F / sqrt12)^m / m! * (1 - e^{-i m tau}) / (i m tau)
# For exact numerical evaluation at F = -1, 0, 1, 2, 3, we use high-precision mpmath / sympy Nintegrate or series to 25 terms (error < 10^-35).
import mpmath as mp
mp.dps = 50
tau_mp = 2 * mp.pi / 30

def eval_H1_19(Fv):
    if Fv == 0:
        return 1.0 + 0j
    z_mp = mp.j * mp.mpf(Fv) / mp.sqrt(12)
    val = mp.quad(lambda uu: mp.exp(z_mp * mp.exp(-mp.j * tau_mp * uu)), [0, 1])
    return complex(val)

H1_19_series_8 = sum(
    ((sp.I * F / sp.sqrt(12))**m / sp.factorial(m)) * (1 if m == 0 else (1 - sp.exp(-sp.I * m * tau)) / (sp.I * m * tau))
    for m in range(8)
)

candidates = [
    ("H1_01_mean_smooth", (1 - sp.exp(-sp.I * tau * F)) / (sp.I * tau * F), None),
    ("H1_02_mean_smooth_conj", (sp.exp(sp.I * tau * F) - 1) / (sp.I * tau * F), None),
    ("H1_03_indep_smooth", m1**F, None),
    ("H1_04_sum30_left", sum30_left_F, None),
    ("H1_05_sum30_mid", sum30_mid_F, None),
    ("H1_06_sum30_indep", sum30_left_1**F, None),
    ("H1_07_sum30_fulltick", None, lambda Fv: 1.0 + 0j if Fv == 0 else 0.0 + 0j),
    ("H1_08_EM_ratio", (sp.I * tau * F) / (1 - sp.exp(-sp.I * tau * F)), None),
    ("H1_09_EM_diff_ticks", 1 + (1 - sp.exp(-sp.I * tau * F)) * (1 / (1 - sp.exp(-sp.I * tau)) - 1 / (sp.I * tau)), None),
    ("H1_10_EM_diff_scaled", 1 + ((1 - sp.exp(-sp.I * tau * F)) / (tau * sp.sqrt(12))) * (1 / (1 - sp.exp(-sp.I * tau)) - 1 / (sp.I * tau)), None),
    ("H1_11_EM_diff_divF", 1 + ((1 - sp.exp(-sp.I * tau * F)) / (F * sp.sqrt(12))) * (1 / (1 - sp.exp(-sp.I * tau)) - 1 / (sp.I * tau)), None),
    ("H1_12_EM_30_diff", 1 + sum30_left_F - (1 - sp.exp(-sp.I * tau * F)) / (sp.I * tau * F), None),
    ("H1_13_EM_30_diff_scaled", 1 + (30 / (tau * sp.sqrt(12))) * (sum30_left_F - (1 - sp.exp(-sp.I * tau * F)) / (sp.I * tau * F)), None),
    ("H1_14_chord_lin", 1 + ca * F, None),
    ("H1_15_chord_disc30_left", 1 + sp.I * F * sum30_left_1 / sp.sqrt(12), None),
    ("H1_16_chord_disc30_mid", 1 + sp.I * F * sum30_mid_1 / sp.sqrt(12), None),
    ("H1_17_chord_osc_F", 1 + (1 - sp.exp(-sp.I * tau * F)) / (tau * sp.sqrt(12)), None),
    ("H1_18_chord_exp", sp.exp(ca * F), None),
    ("H1_19_chord_exp_int", H1_19_series_8, eval_H1_19),
    # References from runs 1785-1786
    ("REF_c0_lead", 1 + c0 * F, None),
    ("REF_cb_EMconj", 1 + cb * F, None),
    ("REF_cov", 1 + c_cov * F, None),
]

def eval_expr(expr, custom_fn, Fv):
    if custom_fn is not None:
        return custom_fn(Fv)
    if Fv == 0:
        return complex(sp.N(sp.limit(expr, F, 0), 30))
    return complex(sp.N(expr.subs(F, Fv), 30))

ca_num = complex(sp.N(ca, 25))
chord_arc = (1 - cmath.exp(-1j * float(sp.N(tau, 25)))) / float(sp.N(tau, 25))

results = []
say("\n=== H1 Closed forms, series expansions (in F), and dual scoring ===")
for nm, expr, custom_fn in candidates:
    say(f"\n--- {nm} ---")
    if expr is not None:
        ser = sp.series(expr, F, 0, 4).removeO()
        a0 = complex(sp.N(ser.coeff(F, 0), 20))
        a1 = complex(sp.N(ser.coeff(F, 1), 20))
        a2 = complex(sp.N(ser.coeff(F, 2), 20))
        a3 = complex(sp.N(ser.coeff(F, 3), 20))
        c1_norm = a1 / a0
        say(f"  h(0) = {a0.real:.6f}{a0.imag:+.6f}i")
        say(f"  c1/h(0) = {c1_norm.real:+.6f}{c1_norm.imag:+.6f}i (|c1|={abs(c1_norm):.6f}, arg={cmath.phase(c1_norm):+.6f})")
        say(f"  |c1/h(0) - ca| = {abs(c1_norm - ca_num):.3e}; |c1*sqrt12/h(0) - (1-e^(-itau))/tau| = {abs(c1_norm*math.sqrt(12) - chord_arc):.3e}")
        say(f"  c2/h(0) = {a2/a0:.6f}, c3/h(0) = {a3/a0:.6f}")
    else:
        a0, c1_norm, a2, a3 = 1+0j, 0+0j, 0+0j, 0+0j
        say("  degenerate: h(0)=1, h(F)=0 for F in {-1,1,2,3}")

    vals = {Fv: eval_expr(expr, custom_fn, Fv) for Fv in (-1, 0, 1, 2, 3)}
    phu = np.array([vals[int(Fv)] for Fv in F_U], complex)
    phd = np.array([vals[int(Fv)] for Fv in F_D], complex)

    if nm == "H1_07_sum30_fulltick":
        say("  EXACT-MASS: degenerate M = I (all mass ratios 1), cannot fit quarks")
        say("  LIB84-P: degenerate M = I")
        results.append(dict(name=nm, c1=[0, 0], exact_chi2=None, exact_max=None, exact_hit=False, p_chi2=None, p_max=None, p_hit=False))
        continue

    ex, p1 = score_both_methods(phu, phd)
    ec = electron_checks(phd, vals[0])
    say(f"  EXACT-MASS: feasible={ex['exact']} chi2={ex['chi2']:.4f} max={ex['maxres']:.4f} hit={ex['hit']} br=({ex['bu']},{ex['bd']})"
        f" |V|=({ex['Vus']:.5f},{ex['Vcb']:.5f},{ex['Vub']:.6f}) |J|={abs(ex['J']):.3e} delta={ex['delta']:.4f}"
        f" res={np.round(ex['res'], 3)}")
    say(f"  LIB84-P:    chi2={p1['chi2']:.4f} max={p1['maxres']:.4f} hit={p1['hit']} br=({p1['bu']},{p1['bd']})"
        f" |V|=({p1['Vus']:.5f},{p1['Vcb']:.5f},{p1['Vub']:.6f}) |J|={abs(p1['J']):.3e} delta={p1['delta']:.4f}"
        f" res={np.round(p1['res'], 3)}")
    say(f"  Electron (sqrt2, 2/9) size=h(0): dS={ec['dS']:+.4f}, dR={ec['dR']:+.4f}, p_koide={ec['p_koide']:.4f}")

    # For passing or near-passing candidates, check polishing sensitivity
    if p1['chi2'] < 50:
        for qs in (0.1, 0.01):
            ps = score_polished_scaled(phu, phd, q_scale=qs)
            say(f"    LIB84-P (SIGQ*{qs}): chi2={ps['chi2']:.4f} max={ps['maxres']:.4f} hit={ps['hit']} res={np.round(ps['res'], 3)}")

    results.append(dict(
        name=nm,
        c1=[c1_norm.real, c1_norm.imag],
        exact_feasible=ex['exact'],
        exact_chi2=ex['chi2'], exact_max=ex['maxres'], exact_hit=ex['hit'],
        p_chi2=p1['chi2'], p_max=p1['maxres'], p_hit=p1['hit'],
        dS=float(ec['dS']), dR=float(ec['dR'])
    ))

with open('<local-path>', 'w') as f:
    json.dump(results, f, indent=2)
with open('<local-path>', 'w') as f:
    f.write("\n".join(out) + "\n")
