import sympy as sp
# vacuum share a0 (ticks), w0=1-a0; field: a=a0-s, w=w0+s. N=a/w ; ruler L=(w/w0)^2 (places per link rel. vacuum), B=4aw rel? use rel to vacuum
a0,s,x,Phi=sp.symbols('a0 s x Phi',positive=True)
w0=1-a0
N=((a0-s)/(w0+s))/(a0/w0)
L=((w0+s)/w0)**2
# PPN: N=1+n1 s+n2 s^2 ; Phi=-n1 s ; g_tt=N^2
n1=sp.diff(N,s).subs(s,0); n2=sp.diff(N,s,2).subs(s,0)/2
beta=sp.simplify((n1**2+2*n2)/(2*n1**2))
# g_rr = L^2 = 1+ 2 gamma Phi: first order coefficient of L^2
l1=sp.diff(L**2,s).subs(s,0)
gamma=sp.simplify(l1/(2*(-n1)))
print('n1',sp.simplify(n1),'beta',beta,'gamma',gamma)
print('a0=1/2',beta.subs(a0,sp.Rational(1,2)),gamma.subs(a0,sp.Rational(1,2)))
print('a0=1/3',beta.subs(a0,sp.Rational(1,3)),gamma.subs(a0,sp.Rational(1,3)))
# delta=a w. shift s chosen so that clock redshift is Newtonian: N/N0=1-Phi -> s=Phi/(-n1)
sPhi=sp.simplify(Phi/(-n1))
d=sp.simplify(sp.diff((a0-s)*(w0+s),s).subs(s,0)*sPhi/(a0*w0))
print('s per Phi',sPhi,' dln(aw)/dPhi',d, ' at 1/3:',d.subs(a0,sp.Rational(1,3)))
# GR process shift (a0=1/2): s=Phi/4 ; then at a0=1/3 same shift
print('at 1/3 with s=Phi/4:', sp.simplify(sp.diff((a0-s)*(w0+s),s).subs(s,0)*sp.Rational(1,4)/(a0*w0)).subs(a0,sp.Rational(1,3)))
# check at a0=1/2: s=Phi/4, N = 1-Phi?
print('N series a0=1/2', sp.series(N.subs(a0,sp.Rational(1,2)).subs(s,Phi/4),Phi,0,3))
# relative per-link rate B=4aw, per-place N=B/L
u=sp.symbols('u')
a=(1-u)/2;w=(1+u)/2
print(sp.simplify(4*a*w/(2*w)**2 - a/w))
