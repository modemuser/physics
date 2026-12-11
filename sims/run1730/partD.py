import sys; sys.path.insert(0,"<local-path>")
from lib import *
import json
n=sp.symbols('n')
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
out={}
for name,Cl in types():
    d=len(Cl); Cm=Matrix(Cl)
    th = TH8 if name=="E8" else None
    T,orb,h=day(Cl,th)
    Ls=lines(orb); p=len(Ls)
    A=G(Ls,d); vpA=(Cm*A).det()
    if vpA==0:
        print(f"== {name}: rank {d}, h={h}, lines p={p}: the orbit of theta spans only rank {A.rank()} < {d}: SKIPPED (Vp = 0 for all k)"); continue
    Ai=A.inv()
    Pi=Matrix(p,p,lambda i,j:(Ls[i].T*Ai*Ls[j])[0])
    lev=set(Pi[i,i] for i in range(p))
    print(f"== {name}: rank {d}, h={h}, lines p={p}, det(C A)=Vp_p={vpA}, leverage {lev}")
    # laws per residue
    z=sp.symbols('z'); laws={}
    for r in range(p):
        if r==0: poly=n**d
        else:
            Pr=Pi[:r,:r]; cp=Pr.charpoly(z).all_coeffs(); E=[(-1)**j*cp[j] for j in range(r+1)]
            assert all(E[j]==0 for j in range(d+1,r+1))
            poly=sum(E[j]*n**(d-j) for j in range(0,min(r,d)+1))
        P=sp.expand(vpA*poly); laws[r]=P
    # verify against direct det for k from d to 4p
    bad=[]
    for k in range(d,4*p+1):
        Gk=G([Ls[j%p] for j in range(k)],d)
        if (Cm*Gk).det()!=laws[k%p].subs(n,k//p): bad.append(k)
    print("   direct-vs-law mismatches k=%d..%d:"%(d,4*p),bad)
    nsplit=0
    for r in range(p):
        fl=sp.factor_list(laws[r])
        lin=all(sp.degree(f,n)==1 for f,m in fl[1]); nsplit+=lin
        # lambdas / dens
        fac=sp.factor(laws[r])
        dens=sorted({sp.Poly(f,n).LC() for f,m in fl[1] if sp.degree(f,n)==1})
        print(f"   r={r:2d} split={lin!s:5} {fac}")
    print("   classes that split over Q:",nsplit,"of",p)
    out[name]={"p":p,"h":h,"laws":{r:str(sp.factor(P)) for r,P in laws.items()}}
json.dump(out,open("days_laws.json","w"),indent=1)
