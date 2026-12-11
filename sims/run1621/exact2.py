import sympy as sp
G,q,l,th=sp.symbols('G q l th')
def poly(name):
    if name=='a':
        c3=-(G*(q+1/q)**2/4+(3*q-1/q)**2/4)
        c2=2*q**2*(q+1/q)**2/4*G*1+sp.Rational(3,2)*(q**2-1)**2
        c1=-q**2*(q**2*(q+1/q)**2/4*G+(q**2-3)**2/4)
        c0=q**4
    else:
        c3=-(G*(q+1/q)**2/4+(-3*q**2+10-3/q**2)/4)
        c2=(16*q**2*(q+1/q)**2/4*G*1/ q**2 *1 + (-12*q**4+24*q**2-12)/q**2)/8
        c1=c3
        c0=1
    return l**4+c3*l**3+c2*l**2+c1*l+c0
import numpy as np
# verify numerically vs matrices
exec(open('<local-path>').read().split('# unitarity')[0])
for name,Wf in (('a',Wa),('b',Wb)):
    k=np.array([0.7,-0.4,1.1]);t=0.6
    g=np.cos(k[0])*np.cos(k[1])+np.cos(k[0])*np.cos(k[2])+np.cos(k[1])*np.cos(k[2])
    P=sp.Poly(poly(name).subs({G:g,q:np.exp(1j*t)}),l)
    co=[complex(cc) for cc in P.all_coeffs()]
    print(name,np.abs(np.array(co)-np.poly(np.linalg.eigvals(Wf(k,t)))).max())
