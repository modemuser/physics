"""Run 1786, readings 3 and 6 (and the scoring of every full function): an even spread over one unit; Euler-Maclaurin.
Closed forms and series with sympy (exact); scores with run 1784's scorer (numeric)."""
import sys, math, cmath, json
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
import numpy as np
import sympy as sp
from lib84 import both, electron_checks, F_U, F_D, SR_E
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); out.append(s)

F, u, x = sp.symbols('F u x', real=True)
tau = 2*sp.pi/30; sig = 1/sp.sqrt(12)
c0 = sp.I/sp.sqrt(12)*sp.exp(-sp.I*sp.pi/30)
cfit = 0.03022 + 0.28733j; c0n = complex(sp.N(c0, 20))
say("c0 =", sp.N(c0, 12), "; c0^2 =", sp.simplify(c0**2), "= -(1/12) e^{-i tau}:", sp.simplify(c0**2 + sp.exp(-sp.I*tau)/12) == 0)

m1 = sp.integrate(sp.exp(-sp.I*tau*u), (u, 0, 1))            # <e^{-i tau u}>
m1s = sp.simplify(m1)
say("<e^{-i tau u}> =", m1s, "=", sp.N(m1, 12), "; = e^{-i pi/30} sinc(pi/30):", sp.N(m1 - sp.exp(-sp.I*sp.pi/30)*sp.sin(sp.pi/30)/(sp.pi/30), 5))
mean_u = sp.integrate(u, (u, 0, 1)); var_u = sp.integrate((u - mean_u)**2, (u, 0, 1))
say("uniform on [0,1]: mean", mean_u, "variance", var_u, "std", sp.sqrt(var_u))
say("discrete thirty: mean", sp.Rational(29, 2), "ticks, variance", sp.Rational(30**2 - 1, 12), "ticks^2; std over range:", sp.sqrt(sp.Rational(899, 900))/sp.sqrt(12), "=", sp.N(sp.sqrt(sp.Rational(899, 900))/sp.sqrt(12), 8))
# rms of A = e^{-i tau u}
varA = 1 - sp.Abs(m1)**2
say("A = e^{-i tau u}: |<A>| =", sp.N(sp.Abs(m1), 10), "; std(A) =", sp.N(sp.sqrt(varA), 10), "; std(A)/tau =", sp.N(sp.sqrt(varA)/tau, 10), "(1/sqrt12 =", sp.N(sig, 10), ")")
covA = sp.integrate((u - sp.Rational(1, 2))*sp.exp(-sp.I*tau*u), (u, 0, 1))
say("Cov(u, A) =", sp.N(covA, 10), "; /(tau/12) =", sp.N(covA/(tau/12), 8))
# position in one frame, Fourier basis e^{2 pi i m x}: <m|x|m'>
mm = sp.symbols('m', integer=True, nonzero=True)
xel = sp.integrate(x*sp.exp(2*sp.pi*sp.I*mm*x), (x, 0, 1))
say("<m|x|m+k> (k != 0) =", sp.simplify(xel.subs(mm, sp.Symbol('k', integer=True, nonzero=True))), "; diagonal 1/2; sum over k != 0 of |.|^2 =",
    sp.summation(2/(4*sp.pi**2*sp.Symbol('k', positive=True, integer=True)**2), (sp.Symbol('k', positive=True, integer=True), 1, sp.oo)), "= the variance 1/12")

# ---------- the candidate functions (exact closed forms), with their series in F
cands = {}
cands['3a  <e^{-i tau F u}> (one instant for all frames)'] = (1 - sp.exp(-sp.I*tau*F))/(sp.I*tau*F)
cands['3a* <e^{+i tau F u}>'] = (sp.exp(sp.I*tau*F) - 1)/(sp.I*tau*F)
cands['3b  <e^{-i tau u}>^F (independent instants)'] = m1**F
k = sp.symbols('k', integer=True)
cands['3c  discrete: (1/30) sum_k e^{-i tau F k/30}'] = sp.Sum(sp.exp(-sp.I*tau*F*k/30), (k, 0, 29)).doit()/30
cands['3c2 discrete independent: [(1/30) sum_k e^{-i tau k/30}]^F'] = (sp.Sum(sp.exp(-sp.I*tau*k/30), (k, 0, 29)).doit()/30)**F
cands['3d  1 + i sigma F <e^{-i tau u}> (deviation as coupling)'] = 1 + sp.I*sig*F*m1
cands['3d* 1 - i sigma F <e^{+i tau u}> (same, other sense)'] = 1 - sp.I*sig*F*sp.conjugate(m1)
cands['6b  1 + i sigma F / <e^{+i tau u}> (sum/integral ratio)'] = 1 + sp.I*sig*F/sp.conjugate(m1)
cands['3dd 1 + i sigma_30 F e^{-i pi/30} (discrete std)'] = 1 + sp.I*sp.sqrt(sp.Rational(899, 900))*sig*F*sp.exp(-sp.I*sp.pi/30)
s_ = sp.exp(-sp.I*sp.pi/30)
cands['3e  sinh(sF/2)/(sF/2), s = e^{-i pi/30} (uniform cumulants, centred)'] = sp.sinh(s_*F/2)/(s_*F/2)
cands['3e2 sinh(sF/2)/(sF/2), s = e^{+i pi/30}'] = sp.sinh(sp.conjugate(s_)*F/2)/(sp.conjugate(s_)*F/2)
cands['3e3 (e^{sF}-1)/(sF), s = e^{-i pi/30} (uncentred)'] = (sp.exp(s_*F) - 1)/(s_*F)
cands['3h  e^{c0 F} (the slope as an exponent)'] = sp.exp(c0*F)
cands['6a  i tau F/(1 - e^{-i tau F}) (whole ticks against smooth)'] = sp.I*tau*F/(1 - sp.exp(-sp.I*tau*F))
cands['L0  1 + c0 F (the lead itself)'] = 1 + c0*F

def val(expr, Fv):
    if Fv == 0:
        return complex(sp.N(sp.limit(expr, F, 0), 20))
    return complex(sp.N(expr.subs(F, Fv), 20))

rows = []
for nm, ex in cands.items():
    say("\n---", nm)
    try:
        ser = sp.series(ex, F, 0, 4).removeO()
        c1 = complex(sp.N(ser.coeff(F, 1), 15)); c2 = complex(sp.N(ser.coeff(F, 2), 15)); c3 = complex(sp.N(ser.coeff(F, 3), 15)); a0 = complex(sp.N(ser.coeff(F, 0), 15))
        c1n = c1/a0
        say(f"   h(0) = {a0:.6f}; linear coefficient (h/h(0)) c = {c1n.real:+.6f}{c1n.imag:+.6f}i (|c| = {abs(c1n):.6f}, arg = {cmath.phase(c1n):+.6f});"
            f" |c - c0| = {abs(c1n - c0n):.6f}; |c - fit| = {abs(c1n - cfit):.6f}; |conj c - c0| = {abs(c1n.conjugate() - c0n):.6f}")
        say(f"   second order {c2/a0:.6f}; third order {c3/a0:.6f}")
    except Exception as e:
        say("   series failed:", e); c1n = None
    hv = {Fv: val(ex, Fv) for Fv in (-1, 0, 1, 2, 3)}
    say("   h(F)/h(0), F = -1..3:", [f"{abs(hv[Fv]/hv[0]):.5f} e^{cmath.phase(hv[Fv]/hv[0]):+.5f}i" for Fv in (-1, 0, 1, 2, 3)])
    phu = np.array([hv[int(Fv)] for Fv in F_U]); phd = np.array([hv[int(Fv)] for Fv in F_D])
    W, P = both(phu, phd)
    ec = electron_checks(phd, hv[0])
    say(f"   W: chi2 {W['chi2']:.2f} max {W['maxres']:.2f} | P: chi2 {P['chi2']:.2f} max {P['maxres']:.2f} hit {P['hit']};"
        f" |V| {P['Vus']:.5f} {P['Vcb']:.5f} {P['Vub']:.6f} |J| {abs(P['J']):.3e} delta {P['delta']:.4f}")
    say(f"   electron (size from h(0)): dS {ec['dS']:+.4f} dR {ec['dR']:+.4f}; with Koide p = {ec['p_koide']:.4f}: ln errors {np.round(ec['err_koide'], 4)}, lowest eigenvalue {ec['evmin']:+.4f}")
    rows.append(dict(name=nm, c=None if c1n is None else [c1n.real, c1n.imag], W=W['chi2'], P=P['chi2'], Pmax=P['maxres'], delta=P['delta'],
                     dS=float(ec['dS']), dR=float(ec['dR'])))

say("\n=== Euler-Maclaurin ratio (exact) ===")
r = sp.I*tau/(1 - sp.exp(-sp.I*tau))
say("sum_{n<F} e^{-i tau n} / int_0^F e^{-i tau x} dx = i tau/(1 - e^{-i tau}) =", sp.simplify(r), "=", sp.N(r, 12),
    "; arg =", sp.N(sp.arg(r), 12), "= pi/30:", sp.N(sp.arg(r) - sp.pi/30, 5) , "; modulus (pi/30)/sin(pi/30) =", sp.N(sp.Abs(r), 12))
say("Bernoulli: x/(e^x - 1) =", sp.series(x/(sp.exp(x) - 1), x, 0, 5))
json.dump(rows, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(out) + "\n")
