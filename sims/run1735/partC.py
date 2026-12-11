from lib35 import *
import math
orb=orbA(); lines=orb[:15]
L=np.array(lines,dtype=np.int64)
SPLITS={11:("Y",11),20:("X",5),28:("Y",13)}
MAT=[r for r in RO if COPY.get(r) in LAB]
copyof=lambda r: LAB.index(COPY[r])+1
def vecs_of(k):
    nm,r=SPLITS[k]; return lines[:r] if nm=="X" else lines[r:]
# bases
import itertools
bases=[]
for sub in itertools.combinations(range(15),8):
    d=round(np.linalg.det(L[list(sub)].astype(float)))
    if d!=0:
        assert abs(d)==1; bases.append(sub)
print("bases:",len(bases))
def mult(k):
    n,r=divmod(k,15); return [n+1 if l<r else n for l in range(15)]
for k in (11,20,28):
    m=mult(k); print("k=%d Vp = sum_B prod m = %d"%(k,sum(math.prod(m[l] for l in b) for b in bases)))
# vectors
def barycentre(a):
    rs=[r for r in MAT if copyof(r)==a]; assert len(rs)==16
    return sp.Matrix([sp.Rational(sum(r[i] for r in rs),16) for i in range(8)])
VEC={}
for a in (1,2,3,4):
    VEC[(a,"t")]=barycentre(a)
    for r in MAT:
        if copyof(r)==a and MEMBER(r) in ("e","e^c"):
            VEC[(a,MEMBER(r))]=sp.Matrix(list(r))
assert len(VEC)==12
Cm=Cs
LL=[sp.Matrix(list(l)) for l in lines]
A=sum((l*l.T for l in LL),sp.zeros(8,8)); GA=Cm*A*Cm
def Dr(r): return sum((LL[l]*LL[l].T for l in range(r)),sp.zeros(8,8))
out={}
pair=lambda l,v: int((sp.Matrix(list(lines[l])).T*Cm*v)[0]) if v.shape==(8,1) else None
for k in (11,20,28):
    n,r=divmod(k,15); m=mult(k)
    Gk=Cm*(n*A+Dr(r))*Cm
    ev=(GA.inv()*Gk).eigenvals()
    ev={sp.Rational(e):mu for e,mu in ev.items()}
    sides=sorted(ev.elements() if hasattr(ev,'elements') else [e for e,mu in ev.items() for _ in range(mu)])
    prod=sp.Integer(1)
    for s in sides: prod*=s
    print("== k=%d sides:"%k,{str(e):mu for e,mu in ev.items()}," 2025*prod=",2025*prod)
    spaces={}
    for e in ev:
        ns=(Gk-e*GA).nullspace(); assert len(ns)==ev[e]; spaces[e]=sp.Matrix.hstack(*ns)
    out[k]={}
    S=vecs_of(k); ins=set(roots_in_span(S)); orth=set(roots_orth(S))
    for a in (1,2,3,4):
        # (i)
        rs=[r for r in MAT if copyof(r)==a]
        ni=sum(r in ins for r in rs); no=sum(r in orth for r in rs)
        row=dict(inS=ni,inPerp=no,mixed=16-ni-no)
        for nm in ("t","e","e^c"):
            v=VEC[(a,nm)]
            pr=[int(((sp.Matrix(list(lines[l])).T*Cm*v)[0])*16) if nm=="t" else int((sp.Matrix(list(lines[l])).T*Cm*v)[0]) for l in range(15)]
            nz=[l for l in range(15) if pr[l]!=0]
            cu=sum(any(pr[l]!=0 for l in b) for b in bases)
            cw=sum(math.prod(m[l] for l in b) for b in bases if any(pr[l]!=0 for l in b))
            # (iii)
            tt=(v.T*GA*v)[0]
            ov={}
            for e,V in spaces.items():
                u=V.T*GA*v; Mx=V.T*GA*V
                ov[e]=(u.T*Mx.inv()*u)[0]/tt
            assert sum(ov.values())==1
            arith=sum(ov[e]*e for e in ov)
            geo=math.exp(sum(float(ov[e])*math.log(float(e)) for e in ov))
            row[nm]=dict(nonzero_lines=len(nz),bases_hit=cu,bases_hit_weighted=cw,overlaps={str(e):str(ov[e]) for e in ov},arith=str(arith),geo=geo)
            # also check arith = <v,v>_{A_k}/<v,v>_A
            assert arith==(v.T*Gk*v)[0]/tt
        out[k][a]=row
        print(" k=%d copy %d: in S %d, in S-perp %d, mixed %d"%(k,a,ni,no,16-ni-no))
        for nm in ("t","e","e^c"):
            d=row[nm]; print("   v=%s: lines paired nonzero %d/15; bases hit %d/2025, weighted %d/%d; overlaps %s; arith %s (%.5f) geo %.5f"%(nm,d["nonzero_lines"],d["bases_hit"],d["bases_hit_weighted"],sum(math.prod(m[l] for l in b) for b in bases),d["overlaps"],d["arith"],float(sp.Rational(d["arith"])),d["geo"]))
json.dump(out,open("partC.json","w"),indent=1)
