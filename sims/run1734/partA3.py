import sys; sys.path.insert(0,"<local-path>")
from common import *
lam=sp.symbols('lam'); out=[]
# --- E8: all fifteen classes: padded charpoly of T_r, evenness
Qs={}
for r in range(0,15):
    if r==0: Q=lam**8
    else:
        T_=Tr(r); cp=sp.Poly(T_.charpoly(lam).as_expr(),lam)
        Q=sp.expand(cp.as_expr()*lam**(8-r)) if r<=8 else sp.cancel(cp.as_expr()/lam**(r-8))
    Q=sp.expand(Q); Qs[r]=Q
    refl=sp.expand(Q.subs(lam,2*r-lam))
    even=sp.simplify(refl-Q)==0
    out.append(f"r={r:2d} mu-poly {sp.factor(Q)}   even in k (mu -> 2r-mu symmetric): {even}")
print("\n".join(out))
# mirror check
for r in range(1,15):
    Q=Qs[r]; Qm=sp.expand(Qs[15-r].subs(lam,15-lam))
    assert sp.expand(Qm-Q)==0, r
out.append("mirror mu->15-mu, r->15-r checked for r=1..14 on the polynomials (all classes)")
# --- structural: shift by 5, twisted blocks, ranks
Pi=Matrix(15,15,lambda i,j:Rational(c30(i-j),15))
S=zeros(15,15)
for j in range(15):
    if j<10: S[j+5,j]=1
    else: S[j-10,j]=-1
assert S*Pi==Pi*S
z=sp.symbols('z')
out.append("S eigen: "+str(sp.factor(S.charpoly(z).as_expr())))
for name,val in (("exp(+i pi/3)",sp.Rational(1,2)+sp.sqrt(3)*sp.I/2),("exp(-i pi/3)",sp.Rational(1,2)-sp.sqrt(3)*sp.I/2),("-1",-1)):
    N=(S-val*eye(15)).nullspace()
    Mm=Matrix.hstack(*N)
    # restrict Pi to eigenspace
    Hh=(Mm.H*Mm).inv()*Mm.H*Pi*Mm
    Hh=sp.simplify(Hh)
    out.append(f"S eigenvalue {name}: eigenspace dim {len(N)}, Pi restricted: rank {Hh.rank(simplify=True)}, trace {sp.simplify(Hh.trace())}")
# X = T5/15 = (P+ + P-)/3 : check
out.append("T_5/5 eigenvalues expected 2,2,2,0.8,1.2 -> from two rank-4 projections in C^5: intersection dim 2*4-5=3 gives the eigenvalue 2 (x3) = 10/5; the generic 2-dim: 1 +- 1/5 -> 4/5*5=4, 6")
print("\n".join(out[-6:]))
open("<local-path>","w").write("\n".join(out))
