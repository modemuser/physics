import sys; sys.path.insert(0,"<local-path>")
from common import *
lam=sp.symbols('lam'); out=[]
def Cn(n,edges):
    return cartan_from_edges(n,edges)
# E8 diagram numbering from tower e8.CARTAN: first n nodes: reuse C8 submatrices
def days(n):
    Csub=[row[:n] for row in C8[:n]]
    return Csub
for name,n in (("A4?/first4",4),("first5",5),("first6",6),("first7",7)):
    Cs=days(n); Tn,orbn,hn=day(Cs); Cn_=Matrix(Cs)
    ls=lines(orbn); p=len(ls)
    R=Matrix.hstack(*ls).T
    Gm=R*Cn_*R.T
    rk=Gm.rank()
    cols=[]; 
    for j in range(p):
        if Matrix.hstack(*(cols+[Gm[:,j]])).rank()>len(cols): cols.append(Gm[:,j])
    F=Matrix.hstack(*cols); Pi=F*(F.T*F).inv()*F.T
    res=[]
    for r in range(0,p):
        if r==0: Q=lam**rk
        else:
            T_=p*Pi[:r,:r]; cp=sp.Poly(T_.charpoly(lam).as_expr(),lam)
            Q=sp.cancel(cp.as_expr()/lam**(r-rk)) if r>rk else sp.expand(cp.as_expr()*lam**(rk-r))
        Q=sp.expand(Q)
        ev=sp.simplify(Q.subs(lam,2*r-lam)-Q)==0 if rk%2==0 else sp.simplify(Q.subs(lam,2*r-lam)+Q)==0
        res.append((r,ev))
    out.append(f"first {n} nodes: h={hn}, p={p} lines, rank {rk}: classes even(k): {[r for r,e in res if e]}  (odd-degree: Q(2r-x) = -Q(x) tested)")
    print(out[-1])
open("<local-path>","w").write("\n".join(out))
