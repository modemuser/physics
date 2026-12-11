# Step 2 bound chain (what the Lean proof will carry), uniform for s >= s0, r = s^3, T1 = kappa/s^2.
from math import exp, sqrt, pi
def C2(kappa, s):
    r = s**3; rho = kappa*s**4/(kappa*s**4 - 1); beta = rho/(kappa*s)
    q = rho**3*(1+1/r**2)/(2*(1-beta))
    XT1 = (2*rho/(kappa*s**4) + (rho + rho**2/2)/(kappa**2*s**2) + q/kappa**3)   # X(T1)*... in r^-2 units folded
    integ = (2*rho*0.5 + (rho + rho**2/2)*0.75 + q*15/8)/pi
    small = s**7/sqrt(kappa)*exp(-s**2/(2*kappa))
    return exp(XT1)*integ + small, exp(XT1), integ, small
best = []
for kappa in [1.5, 2, 2.5, 3, 4]:
    for s0 in range(4, 16):
        if kappa/s0**2 > 1/3 or rho_bad(kappa, s0) if False else False: continue
        c, e, i, sm = C2(kappa, s0)
        if sm < 0.1:
            print(f"kappa={kappa} s0={s0} R0={s0**3}  C={c:.4f}  (e^X={e:.4f} integral={i:.4f} small={sm:.2e})"); break
print("ideal (rho=1, no small):", (1 + 1.125 + 0.9375)/pi)
