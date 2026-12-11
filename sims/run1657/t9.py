from lib2 import *
import sympy as sp
from sympy.polys.matrices import DomainMatrix
z=sp.symbols('z')
def rat(M): return sp.Matrix(M.shape[0],M.shape[1],lambda i,j: sp.Rational(int(round(4*np.real(M[i,j]))),4))
Ls=[rat(l) for l in L]; Rs=[rat(r) for r in R]
S8s=sp.Matrix(8,8,lambda i,j: sp.Rational(1,4)-(1 if i==j else 0))
Revs=sp.Matrix(sp.BlockMatrix([[sp.zeros(4),sp.eye(4)],[sp.eye(4),sp.zeros(4)]]))
T1s=rat(T1)
def Fs(G,c,s): return c*sp.eye(4)-s*G
def VLs(cs,G):   # cs list of (c,s) for axes x,y,z ; F_z F_y F_x
    A=Fs(G[2],*cs[2])*Fs(G[1],*cs[1])*Fs(G[0],*cs[0])
    B=Fs(G[0],*cs[0])*Fs(G[1],*cs[1])*Fs(G[2],*cs[2])   # A(-k)^dagger = F_x F_y F_z (same c,s)
    return Revs*sp.diag(A,B)*S8s
def Vtot(cs):
    VL_=VLs(cs,Ls); VR_=VLs(cs,Rs)
    return sp.diag(VL_,VR_)
def Xs(W): return sp.Matrix(sp.BlockMatrix([[sp.zeros(8),W.T],[W,sp.zeros(8)]]))
def charpoly(M):
    dm=DomainMatrix.from_Matrix(M).convert_to(sp.QQ); cp=dm.charpoly()
    return sp.Poly(sp.Poly(cp,z).as_expr() if False else sum(sp.Rational(int(c.numerator),int(c.denominator))*z**(len(cp)-1-i) for i,c in enumerate(cp)),z)
cm,sm=sp.Rational(8,17),sp.Rational(15,17)
for label,cs in (('axis x: kx only',[(sp.Rational(3,5),sp.Rational(4,5)),(1,0),(1,0)]),
                 ('plane xy',[(sp.Rational(3,5),sp.Rational(4,5)),(sp.Rational(5,13),sp.Rational(12,13)),(1,0)]),
                 ('generic xyz',[(sp.Rational(3,5),sp.Rational(4,5)),(sp.Rational(5,13),sp.Rational(12,13)),(sp.Rational(8,17),sp.Rational(15,17))])):
    U0s=Vtot(cs); M=(cm*sp.eye(16)-sm*sp.I*Xs(T1s))*U0s
    # use real-rational trick: i*X complex -> do complex rational via sympy: charpoly with I
    cp=sp.Poly(M.charpoly(z).as_expr(),z) if False else None
    import time; t=time.time()
    cpoly=M.charpoly(z).as_expr()
    cpoly=sp.expand(cpoly)
    cx,cy,cz=[c for c,s in cs]
    cs_=cx*cy*cz
    # theta: cos2th = cos kx cos ky cos kz with cos k = 2c^2-1
    c2=(2*cx**2-1)*(2*cy**2-1)*(2*cz**2-1); cth2=(1+c2)/2
    pred=(z**2-2*cm*z+1)*(z**2+2*cm*z+1)*(z**2-2*cm*cs_*z+1)**2*((z**2+1)**2-4*cm**2*cth2*z**2)**2
    print(label,'charpoly == prediction:',sp.expand(cpoly-sp.expand(pred))==0,'(%.1fs)'%(time.time()-t))
