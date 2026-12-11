import sys; sys.path.insert(0,"<local-path>")
from lib import *
import json
n=sp.symbols('n'); z=sp.symbols('z')
def types():
    yield "A2",cartan_from_edges(2,[(1,2)])
    yield "A3",cartan_from_edges(3,[(1,2),(2,3)])
    yield "A4",cartan_from_edges(4,[(1,2),(2,3),(3,4)])
    yield "A5",cartan_from_edges(5,[(1,2),(2,3),(3,4),(4,5)])
    yield "D4",cartan_from_edges(4,[(1,2),(2,3),(2,4)])
    yield "D5",cartan_from_edges(5,[(1,2),(2,3),(3,4),(3,5)])
    yield "D6",cartan_from_edges(6,[(1,2),(2,3),(3,4),(4,5),(4,6)])
    yield "E6",cartan_from_edges(6,[(1,3),(3,4),(4,5),(5,6),(2,4)])
    yield "E7",cartan_from_edges(7,[(1,3),(3,4),(4,5),(5,6),(6,7),(2,4)])
    yield "E8",C8
def pdet_direct(CG,d):
    cp=Poly(CG.charpoly(z).as_expr(),z).all_coeffs()[::-1]
    for i,a in enumerate(cp):
        if a!=0: return a*(-1)**(d-i)
out={}
for name,Cl in types():
    d=len(Cl); Cm=Matrix(Cl)
    T,orb,h=day(Cl,TH8 if name=="E8" else None)
    Ls=lines(orb); p=len(Ls)
    Afull=G(Ls,d); rk=Afull.rank()
    Mrows=Matrix([list(v) for v in Ls])          # p x d
    cols=Mrows.T.columnspace()                   # basis of the span
    Bm=Matrix.hstack(*cols)                      # d x rk
    X=[ (Bm.T*Bm).inv()*Bm.T*v for v in Ls]      # coordinates in the span
    CV=Bm.T*Cm*Bm
    A=G(X,rk); vpA=(CV*A).det(); Ai=A.inv()
    Pi=Matrix(p,p,lambda i,j:(X[i].T*Ai*X[j])[0])
    print(f"== {name}: Cartan rank {d}, h={h}, lines p={p}, span rank {rk}, Vp_p (pdet at one full set of lines)={vpA}")
    laws={}
    for r in range(p):
        if r==0: poly=n**rk
        else:
            cp=Pi[:r,:r].charpoly(z).all_coeffs(); E=[(-1)**j*cp[j] for j in range(r+1)]
            assert all(E[j]==0 for j in range(rk+1,r+1))
            poly=sum(E[j]*n**(rk-j) for j in range(0,min(r,rk)+1))
        laws[r]=sp.expand(vpA*poly)
    bad=[]
    for k in range(rk,4*p+1):
        Gk=G([Ls[j%p] for j in range(k)],d)
        if pdet_direct(Cm*Gk,d)!=laws[k%p].subs(n,k//p): bad.append(k)
    print(f"   pdet(C G_k) direct vs law, k={rk}..{4*p}: mismatches {bad}")
    ns=0
    for r in range(p):
        fl=sp.factor_list(laws[r]); lin=all(sp.degree(f,n)==1 for f,m in fl[1]); ns+=lin
        print(f"   r={r:2d} split={lin!s:5} {sp.factor(laws[r])}")
    print("   split classes:",ns,"of",p)
    out[name]={"rank_span":rk,"p":p,"laws":{r:str(sp.factor(P)) for r,P in laws.items()}}
json.dump(out,open("days_laws.json","w"),indent=1)
