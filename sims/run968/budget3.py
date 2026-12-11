# Step 3 error budget, Gz units, times r^4 (so it is the constant C3 in |r Gz - 1/pi - L/r^2| <= C3/r^3).
# n1 = ceil(s^4), beta = 1/10, s = r^(1/3).
from math import gamma, pi, exp, sqrt, ceil
def C3(s):
    r = s**3; c = r*r; beta = 0.1; n1 = ceil(s**4)
    K = exp(c/((n1-1)*n1))
    w = {2: 35/32, 3: r**2/6, 4: 1.5*r**4 + 3/8 + 2*r**5/(1-beta), 6: (r**8 + r**4)/6, 8: 24*r**10/(1-beta)**2}
    cmp_ = K*pi**-1.5*sum(wj*gamma(0.5+j)*c**(-0.5-j) for j, wj in w.items())
    # quadrature: components (coef, a)
    comps = [(1, 1.5), (3/8, 2.5), (c/2, 3.5), (r**4/6, 4.5)]
    Kz = lambda q: (1 + 2/n1)**q
    quad = 0
    for coef, a in comps:
        z = a*(a+1)*Kz(a+2)*gamma(a+1)*c**(-a-1) + 2*(a+1)*c*Kz(a+3)*gamma(a+2)*c**(-a-2) + c*c*Kz(a+4)*gamma(a+3)*c**(-a-3)
        quad += coef*z/12
    quad *= pi**-1.5
    T = 2/s**2
    early = n1 * r**-3 * T**-1.5*exp(-1/(2*T))
    tiny = sum(coef*(n1**(-a))*exp(-c/n1) for coef, a in comps)*pi**-1.5*(n1 + 0.5)   # int_0^n1 |m| + m(n1)/2
    tot = (cmp_ + quad + early + tiny)*r**4
    return tot, cmp_*r**4, quad*r**4, early*r**4, tiny*r**4
for s in [9, 10, 11, 12, 13]:
    t = C3(s)
    print(f"s={s} r={s**3}: C3={t[0]:.4f}  cmp={t[1]:.4f} quad={t[2]:.5f} early={t[3]:.3g} tiny={t[4]:.3g}")
