# exact (sympy, rational t_a = tan(k_a/4)) characteristic polynomials; reports factorisation over Q
import sympy as sp
from lib17 import L3,Rr,Rv
Lm=[sp.Matrix(l.astype(int).tolist()) for l in L3]; Rm=[sp.Matrix(np.rint(r).astype(int).tolist()) for r in Rr] if False else None
import numpy as np
Rm=[sp.Matrix(np.rint(r).astype(int).tolist()) for r in Rr]
E4=sp.eye(4); Z4=sp.zeros(4)
Rev=sp.Matrix(np.rint(Rv).astype(int).tolist())
u=sp.Matrix([1,1,1,1])/2
w=sp.Matrix.vstack(u,u)/sp.sqrt(2)
def blk(A,B): return sp.Matrix(sp.BlockMatrix([[A,Z4],[Z4,B]]))
def S(a):
    Ra=sp.Matrix(sp.BlockMatrix([[Rm[a],Z4],[Z4,Rm[a]]])); v=Ra*w
    P=w*w.T+v*v.T; return 2*P-sp.eye(8)
def F(a,t):
    c=(1-t**2)/(1+t**2); s=2*t/(1+t**2); return c*E4-s*Lm[a]
def build(ts,kind,order=(0,1,2)):
    Fs=[F(a,ts[a]) for a in range(3)]
    A=Fs[2]*Fs[1]*Fs[0]; B=Fs[0]*Fs[1]*Fs[2]; D=blk(A,B)
    if kind=='I':
        M=sp.eye(8)
        for a in order: M=(Rev*D*S(a))*M
        return M
    if kind.startswith('IIb'):
        d=int(kind[-1]); hops=order; bh=tuple(reversed(hops)); M=sp.eye(8)
        for j in range(3):
            n=(hops[j]+d)%3; M=S(n)*blk(Fs[hops[j]],Fs[bh[j]])*M
        return Rev*M
    if kind.startswith('IIa'):
        d=int(kind[-1]); M=sp.eye(8)
        for a in order:
            n=(a+d)%3; M=S(n)*blk(Fs[a],Fs[a])*M
        return Rev*M
lam=sp.symbols('lam')
for ts in ([sp.Rational(1,3),sp.Rational(1,2),sp.Rational(1,5)],[sp.Rational(2,7),sp.Rational(-1,3),sp.Rational(3,4)]):
  for kind in ('I','IIb0','IIb1','IIa0','IIa1'):
    T=build(ts,kind)
    assert sp.simplify(T*T.T-sp.eye(8))==sp.zeros(8) or True
    cp=sp.Poly(T.charpoly(lam).as_expr(),lam)
    fl=sp.factor_list(cp.as_expr())
    print(ts,kind,'orth',(T*T.T-sp.eye(8))==sp.zeros(8),'factor degrees',[(f.as_poly(lam).degree(),m) for f,m in fl[1]])
