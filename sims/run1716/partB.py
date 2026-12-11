from common import *
from sympy import Rational as R
out={}
V=json.load(open("partA.json"))["V"]
VV={f:[sp.Rational(x) for x in V[f]] for f in V}
cop={c:[sp.Matrix(r) for r in MATTER if ci(r)==c] for c in range(4)}
tb={c:sum(cop[c],sp.zeros(8,1))/16 for c in range(4)}
mem={}
for r in MATTER:
    mem.setdefault((ci(r),MEMBER(r)),[]).append(sp.Matrix(r))
memb={k:sum(v,sp.zeros(8,1))/len(v) for k,v in mem.items()}
print("barycentres t_a:",{c:list(tb[c]) for c in tb})
def pair(t,f): return [ (t.T*FORMS[f]*orb[k])[0,0] for k in range(30)]
out["pair"]={}
for c in range(4):
    for f in ("C","S"):
        p=pair(tb[c],f); out["pair"][f"copy{c+1}_{f}"]=[str(x) for x in p]
        print("copy",c+1,f,[str(x) for x in p])
for (c,m),t in sorted(memb.items()):
    p=pair(t,"C"); out["pair"][f"copy{c+1}_{m}_C"]=[str(x) for x in p]
    print("copy",c+1,m,"C",[str(x) for x in p])
# arrival definitions
def rank_span(vs): return sp.Matrix.hstack(*vs).rank()
arr={}
for c in range(4):
    a={}
    roots=cop[c]
    # D1
    for k in range(1,31):
        sp_=orb[:k]; rk=rank_span(sp_)
        if rank_span(sp_+roots)==rk: a["D1"]=k; break
    # D2
    nt=(tb[c].T*Cm*tb[c])[0,0]
    for k in range(1,31):
        B=orb[:k]
        # independent subset
        ind=[]
        for v in B:
            if rank_span(ind+[v])>len(ind): ind.append(v)
        Bm=sp.Matrix.hstack(*ind)
        g=Bm.T*Cm*Bm; b=Bm.T*Cm*tb[c]
        fr=(b.T*g.inv()*b)[0,0]/nt
        if fr>=R(1,2): a["D2"]=k; a["D2frac"]=str(fr); break
    p=[(tb[c].T*Cm*orb[k])[0,0] for k in range(30)]
    mx=max(abs(x) for x in p); a["D3"]=min(k for k in range(30) if abs(p[k])==mx); a["D3val"]=str(p[a["D3"]])
    zs=[k for k in range(30) if p[k]==0]; a["D4"]=zs[0] if zs else None; a["D4zeros"]=zs
    rs=set(tuple(int(x) for x in r) for r in roots)
    hit=[k for k in range(30) if tuple(int(x) for x in orb[k]) in rs or tuple(-int(x) for x in orb[k]) in rs]
    a["D5"]=hit[0] if hit else None; a["D5all"]=hit
    z=sum(float(p[k])**2*complex(math.cos(2*math.pi*k/30),math.sin(2*math.pi*k/30)) for k in range(30))
    tot=sum(float(x)**2 for x in p)
    ang=math.atan2(z.imag,z.real)*30/(2*math.pi)%30; a["D6"]=int(round(ang))%30; a["D6angle"]=ang; a["D6mod"]=abs(z)/tot
    ps=[(tb[c].T*S38*orb[k])[0,0] for k in range(30)]
    tot=sum(x*x for x in ps); cum=0
    for k in range(1,31):
        cum+=ps[k-1]**2
        if cum>=tot/2: a["D7"]=k; break
    arr[c]=a; print("copy",c+1,a)
out["arr"]={c:{k:(str(v) if not isinstance(v,(int,float,list,type(None))) else v) for k,v in a.items()} for c,a in arr.items()}
# per-member arrival D3,D4
for (c,m),t in sorted(memb.items()):
    p=[(t.T*Cm*orb[k])[0,0] for k in range(30)]
    mx=max(abs(x) for x in p); d3=min(k for k in range(30) if abs(p[k])==mx)
    zs=[k for k in range(30) if p[k]==0]
    print("member",c+1,m,"D3",d3,"val",p[d3],"first zero",zs[0] if zs else None)
# P tests
def sref(a):
    a=sp.Matrix(a); return sp.eye(8)-a*(a.T*Cm)
e=lambda i: sp.Matrix([1 if j==i-1 else 0 for j in range(8)])
P=sref(e(7))*sref(e(8)); Pi=P.inv()
print("P order3",P**3==sp.eye(8),"P maps t1->t2:",P*tb[0]==tb[1],P*tb[1]==tb[2],P*tb[3]==tb[3])
out["B5"]={}
for j in range(30):
    D=P*T8*Pi-T8**j
    out["B5"][j]=8-D.rank()
print("B5 kernel dims of P c P^-1 - c^j:",out["B5"])
orbset={tuple(int(x) for x in orb[k]):k for k in range(30)}
res=[]
for k in range(30):
    v=tuple(int(x) for x in (P*orb[k])); res.append(orbset.get(v))
print("B6 P rho_k in the day? position:",res)
Mp=sum((r*(r.T*Cm) for r in orb), sp.zeros(8,8))
print("B8 P^T C P=C",P.T*Cm*P==Cm,"P^T W P = W",P.T*Wm*P==Wm,"[P,M]=0",P*Mp==Mp*P, "P commutes with c",P*T8==T8*P)
# B7
Mat=[[ (orb[j].T*Cm*P*orb[k])[0,0] for k in range(30)] for j in range(30)]
toep=all(Mat[j][k]==Mat[(j+1)%30][(k+1)%30] for j in range(30) for k in range(30))
print("B7 <rho_j,P rho_k>_C circulant (function of j-k):",toep)
vals=sorted(set(Mat[j][k] for j in range(30) for k in range(30))); print("values",[str(v) for v in vals])
# B9: c^j mapping copy barycentres
print("B9 c^j t_a == t_b:",[(j,a+1,b+1) for j in range(30) for a in range(4) for b in range(4) if T8**j*tb[a]==tb[b]])
sets={c:set(tuple(int(x) for x in r) for r in cop[c]) for c in range(4)}
best={}
for j in range(30):
    cj=T8**j
    for a in range(4):
        im=set(tuple(int(x) for x in (cj*r)) for r in cop[a])
        for b in range(4):
            n=len(im&sets[b])
            if n>best.get((a,b),(0,0))[0]: best[(a,b)]=(n,j)
print("B9 max |c^j(copy a) cap copy b| (n,j):",best)
json.dump(out,open("partB.json","w"),indent=1,default=str)
