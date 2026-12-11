import sympy as sp, json
U=sp.symbols('U',positive=True); s=sp.symbols('s',positive=True)
N=(2-U)/(2+U); psi=1+U/2
out={}
# (g) one count (bits per tick) used twice: places per link L=1/N, ticks per place 1/N: light speed N^2, rest m N
ser=lambda e,n=3: sp.expand(sp.series(e,U,0,n).removeO())
out['c: speed N/psi^2']=str(ser(N/psi**2)); out['g: speed N^2']=str(ser(N**2)); out['uniform net, clock only: speed N']=str(ser(N))
out['g spatial factor (length^2) 1/N^2 vs psi^4']=[str(ser(1/N**2)),str(ser(psi**4))]
# Gauss law on net with conductance 1/L, general: psi=1+u, solve div(grad psi / L)=0 to 2nd order for L(psi)
u=sp.symbols('u'); 
def beta_for(Lfun):
    # 1/L expanded: Lfun(psi) = 1 + lam*u + ..., equation (psi'/L)' = 0 -> F(psi) harmonic with F' = 1/L(psi)
    psi_=sp.symbols('psi_')
    Fp=sp.series(1/Lfun(psi_),psi_,1,3).removeO()
    F=sp.integrate(Fp,psi_)
    F=sp.expand(F-F.subs(psi_,1))
    # F(psi) = s (harmonic, normalised to F'(1)=1 so psi = 1+s+...) -> invert series
    a1,a2=sp.symbols('a1 a2'); ps=1+a1*s+a2*s**2
    eq=sp.expand(sp.series(F.subs(psi_,ps),s,0,3).removeO())-s
    sol=sp.solve([eq.coeff(s,1),eq.coeff(s,2)],[a1,a2],dict=True)[0]
    ps=ps.subs(sol)
    Nn=(2-ps)/ps
    gtt=sp.expand(sp.series(Nn**2,s,0,3).removeO())
    UN=-sp.expand(sp.series(Nn,s,0,2).removeO()).coeff(s,1)*s   # N = 1 - UN
    b=sp.solve(sp.Eq(gtt.coeff(s,2),2*sp.Symbol('b')*UN.coeff(s,1)**2),sp.Symbol('b'))[0]
    return float(b), str(ps)
out['beta, L=psi^2 (c)']=beta_for(lambda p: p**2)
out['beta, L=1/N (g)']=beta_for(lambda p: p/(2-p))
out['beta, L=1 (uniform net)']=beta_for(lambda p: 1+0*p)
print(json.dumps(out,indent=1))
json.dump(out,open('results_extra.json','w'),indent=1)
