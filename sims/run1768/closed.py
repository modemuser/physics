import sympy as sp
s,a,M,d=sp.symbols('s a M d',positive=True)
m=sp.symbols('m',positive=True)
# midplane equal masses: U=2M/s; G_zz=4a^2M^2/(s^4(s^2-M^2)); flux=(1/4)int rho G drho = (1/4) int_a^oo s G ds
Gzz=4*a**2*M**2/(s**4*(s**2-M**2))
psi=1+M/s; N=(1-M/s)/(1+M/s)
out={}
for name,w in [('flat',1),('psi4',psi**4),('Npsi2',N*psi**2),('Npsi4',N*psi**4)]:
    integrand=sp.simplify(s*w*Gzz/4)
    F=sp.integrate(sp.apart(sp.together(integrand),s),(s,a,sp.oo))
    F=sp.simplify(F)
    print(name,'F =',F)
    # series in M with a=d/2
    Fd=F.subs(a,d/2)
    ser=sp.series(Fd,M,0,7).removeO()
    print('   series:',sp.expand(sp.simplify(ser)),flush=True)
