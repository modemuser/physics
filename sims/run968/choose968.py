# Step 1: early window t <= T1 = kappa/s^2 (s = r^(1/3)); r^2 * T1*hdom(T1) = s^6 * (s/sqrt(kappa)) * exp(-s^2/(2 kappa))
from math import exp, sqrt, pi
for kappa in [3.2, 3.5, 4, 5]:
    for s0 in range(6, 20):
        Dc = 4/(kappa*s0**4) + 4/(kappa**2*s0**2) + 32/kappa**3
        small = s0**7/sqrt(kappa)*exp(-s0**2/(2*kappa))
        ok = Dc <= 1 and kappa*s0**4 - 1 >= 2*s0**3 and kappa/s0**2 <= 1/3
        if ok and small < 1:
            print(f"kappa={kappa} s0={s0} R0=s0^3={s0**3}  Dcrude={Dc:.3f}  small*r^2={small:.3g}  C1={130/pi+small:.3f}")
            break
