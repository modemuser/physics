import sympy as sp
M,r,rho,U,b,x,x1,x2,r1,r2=sp.symbols('M r rho U b x x1 x2 r1 r2',positive=True)
N=lambda U:(2-U)/(2+U)
# 1 Newton
n=N(M/rho)
print('dN',sp.simplify(sp.diff(n,rho)), sp.simplify(sp.diff(n,rho)-4*M/(2*rho+M)**2))
print('dlnN',sp.simplify(sp.diff(sp.log(n),rho)), sp.simplify(sp.diff(sp.log(n),rho)-4*M/(4*rho**2-M**2)))
print('rest',sp.factor(4*M/(4*rho**2-M**2)-M/rho**2))
f=1/r; print('laplace',sp.simplify(sp.diff(f,r,2)+2/r*sp.diff(f,r)))
# 2 redshift
a,c=sp.symbols('a c',positive=True)
R=N(a)/N(c)-(1-(a-c)); print('redshift rem',sp.factor(sp.together(R)))
# 3 index
n_=(2+U)**3/(4*(2-U)); print('n-(1+2U)',sp.factor(sp.together(n_-(1+2*U))))
print('tau check',sp.simplify(((1+U/2)**2*(1+U/2)/(1-U/2)/ (1) ) - n_*1))
print('int',sp.integrate(b/(x**2+b**2)**sp.Rational(3,2),(x,-sp.oo,sp.oo)))
print('dF',sp.simplify(sp.diff(x/(b**2*sp.sqrt(x**2+b**2)),x)-1/(x**2+b**2)**sp.Rational(3,2)))
# 4 Shapiro
print('dlog',sp.simplify(sp.diff(sp.log(x+sp.sqrt(x**2+b**2)),x)-1/sp.sqrt(x**2+b**2)))
# numeric: deflection of ray in n=1+2M/r numerically
import numpy as np
Mv,bv=1e-3,1.0
xs=np.linspace(-2000,2000,4_000_001)
g=2*Mv*bv/(xs**2+bv**2)**1.5
print('defl',np.trapezoid(g,xs),4*Mv/bv)
# 5 PPN
print('N^2 series',sp.series(N(U)**2,U,0,4),'psi^4',sp.expand((1+U/2)**4))
print('C series',sp.series(N(U)/(1+U/2)**2,U,0,3))
