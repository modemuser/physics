"""Run 226a theory checks (sympy). Time each block."""
import time, sympy as sp
t0 = time.time()
t, r, th, ph, M, J, eps = sp.symbols('t r theta phi M J epsilon', positive=True)
H = 1 + M/(2*r); T = 1 - M/(2*r)
F = sp.Function('F')(r)
# isotropic Schwarzschild + O(J) shift term g_tphi = -2 J sin^2 F(r) / r  (F=1: linear readout)
x = [t, r, th, ph]
g = sp.zeros(4)
g[0,0] = -(T/H)**2; g[1,1] = H**4; g[2,2] = H**4*r**2; g[3,3] = H**4*r**2*sp.sin(th)**2
g[0,3] = g[3,0] = -eps*2*J*sp.sin(th)**2*F/r
def ricci_first_order(g):
    n = 4
    g0 = g.subs(eps, 0); g1 = sp.diff(g, eps)
    ginv0 = g0.inv(); ginv = ginv0 - eps*ginv0*g1*ginv0
    Gam = [[[sp.expand(sum(ginv[a,d]*(sp.diff(g[d,b],x[c])+sp.diff(g[d,c],x[b])-sp.diff(g[b,c],x[d])) for d in range(n))/2)
             for c in range(n)] for b in range(n)] for a in range(n)]
    def Ric(b,c):
        e = sum(sp.diff(Gam[a][b][c],x[a]) - sp.diff(Gam[a][b][a],x[c]) for a in range(n))
        e += sum(Gam[a][a][d]*Gam[d][b][c] - Gam[a][c][d]*Gam[d][b][a] for a in range(n) for d in range(n))
        return e
    return Ric
Ric = ricci_first_order(g)
Rtp = sp.simplify(sp.diff(Ric(0,3), eps).subs(eps, 0))
print('R_tphi at O(J):', sp.factor(Rtp))
for name, Fv in [('F=1 (linear readout)', 1), ('F=1/H^2 (labels per node)', 1/H**2)]:
    val = sp.simplify(Rtp.subs(F, Fv).doit())
    print(name, '->', sp.factor(val))
# general solution: ODE in r for F
ode = sp.simplify(Rtp/ (J*sp.sin(th)**2))
print('ODE for F:', sp.factor(ode))
print('t =', round(time.time()-t0,1),'s'); t1=time.time()
# Hartle exterior: omega = 2J/R^3, R = r H^2; check omega = -g_tphi/g_phiphi with F=1/H^2
R = r*H**2
om = sp.simplify((2*J*sp.sin(th)**2/(r*H**2))/(H**4*r**2*sp.sin(th)**2))
print('omega - 2J/R^3 =', sp.simplify(om - 2*J/R**3))
# Appell potential (Kerr-Schild phi/2M) and its disk source sign
rho_, z, a = sp.symbols('rho z a', real=True)
Phi = sp.re(1/sp.sqrt(rho_**2 + (z - sp.I*a)**2))
import mpmath as mp
def Phi_n(rr, zz, aa=1.0):
    return float(mp.re(1/mp.sqrt(rr**2 + (zz-1j*aa)**2)))
# jump of -dPhi/dz across z=0 on the disk rho<a gives 4*pi*sigma (sigma = source density for nabla^2 Phi = -4 pi sigma)
for rr in [0.0, 0.3, 0.6, 0.9, 1.2]:
    h = 1e-6
    dzp = (Phi_n(rr, 2*h) - Phi_n(rr, h))/h
    dzm = (Phi_n(rr, -h) - Phi_n(rr, -2*h))/h
    sigma = -(dzp - dzm)/(4*mp.pi)
    print(f'rho={rr}: disk surface density sigma = {float(sigma):+.5f}  (a=1, total mass 1)')
# KS phi vs Appell: phi = 2M r^3/(r^4+a^2 z^2), r from (x^2+y^2)/(r^2+a^2) + z^2/r^2 = 1
import random
for _ in range(3):
    X, Y, Z = [random.uniform(-3,3) for _ in range(3)]; A = 0.7
    rs = sp.symbols('rs', positive=True)
    rr = max(sp.nsolve(((X**2+Y**2)/(rs**2+A**2) + Z**2/rs**2 - 1), rs, 2.0), 0)
    phiKS = 2*rr**3/(rr**4 + A**2*Z**2)
    print('KS phi/2 =', float(phiKS/2), ' Re Appell =', Phi_n((X**2+Y**2)**0.5, Z, A))
print('t =', round(time.time()-t1,1),'s')
