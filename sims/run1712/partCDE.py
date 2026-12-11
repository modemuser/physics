import sys; sys.path.insert(0,"<local-path>")
from l12 import *
import numpy as np, itertools
A=json.load(open("<local-path>")); B=json.load(open("<local-path>"))
C=cartan_N(8); Fm,Gm,T8=bip(C); T8=sp.Matrix(T8); TH=sp.Matrix(list(e8.THETA))
orb=[TH]
for k in range(1,30): orb.append(T8*orb[-1])
S38=sp.Matrix(8,8,lambda i,j: sp.Rational(A["38"]["S"][i][j]))
Wm=Cm8*(sp.eye(8)+sum(((r*(r.T*Cm8)) for r in orb), sp.zeros(8,8)))
out={}
# C: volumes along the day
print("C: Gram det of k consecutive links rho_0..rho_{k-1}")
rows=[]
for k in range(1,9):
    R=sp.Matrix.hstack(*orb[:k]).T   # k x 8
    dE=(R*Cm8*R.T).det(); dS=(R*S38*R.T).det(); dW=(R*Wm*R.T).det()
    rows.append((k,dE,dS,dW)); print(k,"E8:",dE,"S38:",dS,"W:",dW)
print("successive ratios E8:",[str(rows[i+1][1]/rows[i][1]) for i in range(7)])
print("successive ratios S38:",[str(rows[i+1][2]/rows[i][2]) for i in range(7)])
print("successive ratios W:",[str(rows[i+1][3]/rows[i][3]) for i in range(7)])
out["C"]=[(k,str(a),str(b),str(c)) for k,a,b,c in rows]
# where matter roots of each copy sit on the hub orbit
pos=[]
RO_set={tuple(int(v) for v in r):r for r in RO}
print("positions k on the hub orbit (c^k theta) with matter / mirror roots:")
for k,v in enumerate(orb):
    t=tuple(int(a) for a in v)
    nt=tuple(-a for a in t)
    if t in RO_set and COPY.get(RO_set[t]) in LAB: pos.append((k,"+",ci(RO_set[t]),MEMBER(RO_set[t])))
    elif nt in RO_set and COPY.get(RO_set[nt]) in LAB: pos.append((k,"-(mirror)",ci(RO_set[nt]),MEMBER(RO_set[nt])))
for p in pos: print(p)
print("height of c^k theta (k=0..29), sum of coords:",[int(sum(v)) for v in orb])
out["pos"]=pos
# S38 value of each orbit root (pocket weight) vs position
print("S38(rho_k,rho_k) k=0..29:",[str((orb[k].T*S38*orb[k])[0,0]) for k in range(0,30,1)][:30])
# E: planes
Tn=np.array(T8.tolist(),dtype=float); Cn=np.array(Cm8.tolist(),dtype=float)
lam=[2*math.cos(2*math.pi*m/30) for m in (1,7,11,13)]
I=np.eye(8); X=Tn+np.linalg.inv(Tn)
def proj(j):
    P=I.copy()
    for i in range(4):
        if i!=j: P=P@(X-lam[i]*I)/(lam[j]-lam[i])
    return P
Pj=[proj(j) for j in range(4)]
assert np.allclose(sum(Pj),I,atol=1e-9)
g=[19.47936263644085,4.9236373032060055,2.2288412960585204,3.3681587642946256]  # planes m=1,7,11,13
for j,(m,gj) in enumerate(zip((1,7,11,13),g)):
    th=Pj[j]@np.array([float(a) for a in TH]); print("plane m=%d: |theta_j|^2=%.6f  g=15|theta_j|^2=%.6f"%(m,th@Cn@th,15*(th@Cn@th)))
cop=[]
for c in range(4):
    R16=[r for r in MATTER if ci(r)==c]
    t=np.mean([np.array(r,dtype=float) for r in R16],axis=0); cop.append(t)
W=[]
for c in range(4):
    t=cop[c]; n2=t@Cn@t
    w=[(Pj[j]@t)@Cn@(Pj[j]@t)/n2 for j in range(4)]
    W.append(w); print("copy",c+1,"|t|^2=%.5f"%n2,"weights on planes m=1,7,11,13:",["%.5f"%x for x in w],"sum %.6f"%sum(w))
f=[1+x for x in g]
print("factors 1+g:",f,"prod",np.prod(f))
for c in range(4):
    print("copy",c+1,"geometric-weighted factor prod (1+g)^w = %.4f"%np.exp(sum(W[c][j]*math.log(f[j]) for j in range(4))), " S(t,t)=%.5f"%(sum(W[c][j]*(cop[c]@Cn@cop[c])/f[j] for j in range(4))))
# subset products of factors
G=[("m_mu/m_e",206.768),("m_tau/m_e",3477.2),("m_tau/m_mu",16.817)]
sub={}
for r in range(1,5):
    for s in itertools.combinations(range(4),r): sub[s]=float(np.prod([f[j] for j in s]))
vals=list(sub.items()); nh=0; cmp_=0
for (s1,v1),(s2,v2) in itertools.combinations(vals,2):
    r=max(v1,v2)/min(v1,v2); cmp_+=1
    for gn,gv in G:
        if abs(r/gv-1)<=0.02: print("E-hit",s1,s2,r,gn); nh+=1
for s,v in vals:
    for gn,gv in G:
        if abs(v/gv-1)<=0.02: print("E-hit subset",s,v,gn); nh+=1
print("E: subset products",len(vals),"ratios compared",cmp_,"hits",nh,"expected chance %.2f"%((cmp_+len(vals))*3*0.0047))
json.dump(out,open("partCDE.json","w"),indent=1,default=str)
