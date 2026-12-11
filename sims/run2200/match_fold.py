"""run2200, test 2 helper: the folded Yukawa (mu, R_s) whose best logistic fit (flat, r in [0, 60]) is R_h = 24, a = 2.4"""
import math, numpy as np
from scipy import optimize
def fy(rv, m, RR):
    inn = 1 - (1 + m * RR) * np.exp(-m * RR) * np.sinh(m * rv) / (m * rv)
    out = (m * RR * np.cosh(m * RR) - np.sinh(m * RR)) * np.exp(-m * rv) / (m * rv)
    return np.where(rv < RR, inn, out) / (1 - (1 + m * RR) * math.exp(-m * RR))
rg = np.linspace(1e-3, 60, 30001)
def fit(m, RR):
    fv = fy(rg, m, RR)
    res = lambda p: np.trapezoid((fv - 1 / (1 + np.exp(np.clip((rg - p[0]) / p[1], -700, 700)))) ** 2, rg)
    return optimize.minimize(res, [RR, 0.7 / m], method="Nelder-Mead", options=dict(xatol=1e-8, fatol=1e-15)).x
sol = optimize.fsolve(lambda p: np.array(fit(p[0], p[1])) - [24.0, 2.4], [0.3, 24.6], xtol=1e-10)
print("mu = %.6f (range %.4f), R_s = %.6f -> logistic fit R_h, a =" % (sol[0], 1 / sol[0], sol[1]), fit(*sol))
fv = fy(rg, *sol); d = fv - 1 / (1 + np.exp((rg - 24) / 2.4))
print("max |fold - alpha((r-24)/4.8)| = %.4f at r = %.2f; at r = 0: fold %.5f, share %.5f" % (abs(d).max(), rg[abs(d).argmax()], fv[0], 1 / (1 + math.exp(-10))))
