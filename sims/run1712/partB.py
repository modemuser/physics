import sys; sys.path.insert(0,"<local-path>")
from l12 import *
import pickle
A=json.load(open("<local-path>"))
Cinv=Cm8.inv()
# E38 M and W = C(1+M)
C=cartan_N(8); Fm,Gm,T8=bip(C); T8=sp.Matrix(T8); TH=sp.Matrix(list(e8.THETA))
orb=[TH]
for k in range(1,30): orb.append(T8*orb[-1])
M=sum(((r*(r.T*Cm8)) for r in orb), sp.zeros(8,8))
W=Cm8*(sp.eye(8)+M)           # island norm of graph vector (a, c(a)) in E8 coordinates
S38=sp.Matrix(8,8,lambda i,j: sp.Rational(A["38"]["S"][i][j]))
print("S38 == C (1+M)^-1 ?", S38==Cm8*(sp.eye(8)+M).inv(), " S38 == W^-1-type check: S38*Cinv*W == C?", S38*Cinv*W==Cm8)
forms={}
for N,h in RUNGS:
    S=sp.Matrix(8,8,lambda i,j: sp.Rational(A[str(N)]["S"][i][j]))
    forms[(N,"S")]=S
forms[(38,"W")]=W
forms["E8"]=Cm8
sets={}
for c in range(4):
    R16=[r for r in MATTER if ci(r)==c]
    sets[(c,"all16")]=R16
    sets[(c,"quarks12")]=[r for r in R16 if isq(r)]
    sets[(c,"leptons4")]=[r for r in R16 if not isq(r)]
members={}
for c in range(4):
    for m in ("u","d","u^c","d^c","nu","e","e^c","nu^c"):
        members[(c,m)]=[r for r in MATTER if ci(r)==c and MEMBER(r)==m]
print({k:len(v) for k,v in members.items() if k[0]==0})
res={}
def latvol(rs,F):
    rk,det,Bz=lattice_det([list(r) for r in rs],Cm8)  # basis from HNF (form irrelevant for basis)
    G=Bz*F*Bz.T; Ge=Bz*Cm8*Bz.T
    return rk, G.det(), Ge.det()
def nzprod(rs,F):
    Rm=sp.Matrix([list(r) for r in rs])
    return pdet(F*Cinv*(Rm.T*Rm)*0 + F*Rm.T*Rm*0 + (Rm.T*Rm)*F) if False else pdet((Rm.T*Rm)*Cinv*F) if False else None
out={}
for key,F in forms.items():
    name=key if isinstance(key,str) else "%d%s"%key
    out[name]={}
    for (c,sn),rs in sets.items():
        rk,dS,dE=latvol(rs,F if key!="E8" else Cm8)
        # product of nonzero eigenvalues of the |rs| x |rs| Gram R F R^T equals nonzero eigs of F (R^T R) (8x8)
        Rm=sp.Matrix([list(r) for r in rs]); rkp,pdv=pdet(F*(Rm.T*Rm)) if True else None
        out[name]["%d.%s"%(c,sn)]=dict(rank=rk,detS=str(dS),detE8=str(dE),ratio=str(dS/dE) if dE!=0 else None,pdet=str(pdv),pdrank=rkp)
    for (c,m),rs in members.items():
        Rm=sp.Matrix([list(r) for r in rs]); Fo=(F if key!="E8" else Cm8)
        G=Rm*Fo*Rm.T
        out[name]["%d.m.%s"%(c,m)]=dict(det=str(G.det()), n=len(rs))
    print(name,"done",flush=True)
json.dump(out,open("<local-path>","w"),indent=1)
