"""Run 1630: Coxeter-plane rings of the 240 roots, Perron-Frobenius radii, links. mpmath 40 digits."""
import sys, json, itertools
import numpy as np, sympy as sp
from mpmath import mp, mpf, mpc, matrix, cos, sin, pi, sqrt, exp, eig, pslq, fabs, arg
mp.dps = 40
sys.path.insert(0,'<local-path>')
from run import cartan, turn, refl
OUT = {}
P = lambda *a: print(*a, flush=True)

C8s, T8s = turn(8)
C = np.array(C8s.tolist(), dtype=object); T8 = np.array(T8s.tolist(), dtype=object)
# roots by BFS under reflections
def reflv(v,k):
    v=list(v); p=sum(C[k,j]*v[j] for j in range(8)); v[k]-=p; return tuple(v)
roots={tuple(int(i==k) for i in range(8)) for k in range(8)}; fr=list(roots)
while fr:
    nf=[]
    for r in fr:
        for k in range(8):
            s=reflv(r,k)
            if s not in roots: roots.add(s); nf.append(s)
    fr=nf
roots=sorted(roots); neg={r:tuple(-x for x in r) for r in roots}
P("roots",len(roots))
def app(M,v): return tuple(int(sum(M[i,j]*v[j] for j in range(8))) for i in range(8))
# orbits
seen={}; orbits=[]
for r in roots:
    if r in seen: continue
    o=[r]; s=app(T8,r)
    while s!=r: o.append(s); s=app(T8,s)
    for x in o: seen[x]=len(orbits)
    orbits.append(o)
P("orbit sizes",[len(o) for o in orbits])
# eigenvectors of T8 (mp)
Tm=matrix(8,8)
for i in range(8):
    for j in range(8): Tm[i,j]=mpf(int(T8[i,j]))
E,ER=eig(Tm)
Cm=matrix(8,8)
for i in range(8):
    for j in range(8): Cm[i,j]=mpf(int(C[i,j]))
ms=[1,7,11,13]
U={}
for m in ms:
    tgt=exp(2j*pi*m/30)
    k=min(range(8),key=lambda i:abs(E[i]-tgt)); U[m]=ER[:,k]
def herm(u,v):
    return sum(u[i].conjugate()*sum(Cm[i,j]*v[j] for j in range(8)) for i in range(8))
def vec(v): return matrix([mpf(x) for x in v])
def rad2(m,v):
    u=U[m]; vv=vec(v); return 2*abs(herm(u,vv))**2/herm(u,u).real
# PF of Cartan matrix: eigenvector of smallest eigenvalue
Ce,Cr=eig(Cm)
k0=min(range(8),key=lambda i:Ce[i].real)
pf=[Cr[i,k0].real for i in range(8)]
if pf[0]<0: pf=[-x for x in pf]
P("lowest Cartan eigenvalue",Ce[k0].real, " 2-2cos(pi/30)=",2-2*cos(pi/30))
pfn=[x/min(pf) for x in pf]
P("PF (Bourbaki node 1..8) normalised to min=1:",[mp.nstr(x,8) for x in pfn])
# table
table=[]
for oi,o in enumerate(orbits):
    r=[[sqrt(rad2(m,v)) for v in o] for m in ms]
    # constant on orbit?
    dev=max(max(x)-min(x) for x in r)
    sq=sum(x[0]**2 for x in r)
    table.append({'orbit':oi,'radii':[r[i][0] for i in range(4)],'dev':dev,'sum2':sq})
    P("orbit",oi,"radii m=1,7,11,13:",[mp.nstr(r[i][0],10) for i in range(4)],"dev",mp.nstr(dev,3),"sum r^2",mp.nstr(sq,12))
# which orbit holds which simple root (or its negative)
corr={}
for k in range(8):
    s=tuple(int(i==k) for i in range(8))
    corr[k+1]=(seen[s],seen[neg[s]])
P("node -> (orbit of alpha, orbit of -alpha):",corr)
# sort orbits by m=1 radius, compare with PF
order=sorted(range(8),key=lambda i:table[i]['radii'][0])
r1=[table[i]['radii'][0] for i in order]; r1n=[x/r1[0] for x in r1]
P("sorted m=1 radii normalised:",[mp.nstr(x,12) for x in r1n])
P("sorted PF:",[mp.nstr(x,12) for x in sorted(pfn)])
P("max diff:",mp.nstr(max(abs(a-b) for a,b in zip(r1n,sorted(pfn))),3))
# orbit->node via PF
for i in range(8):
    node=[k+1 for k in range(8) if corr[k+1][0]==i or corr[k+1][1]==i]
    P("orbit",i,"holds simple root of nodes",node,"r1/r1min",mp.nstr(table[i]['radii'][0]/r1[0],12),"PF at node",[mp.nstr(pfn[n-1],12) for n in node])
# Zamolodchikov exact forms
m1=1; c=lambda x: 2*cos(x)
m2=c(pi/5); m3=c(pi/30); m4=2*m2*cos(7*pi/30); m5=2*m2*cos(2*pi/15); m6=2*m2*cos(pi/30)
m7=4*m2*cos(pi/5)*cos(7*pi/30); m8=4*m2*cos(pi/5)*cos(2*pi/15)
zam=[m1,m2,m3,m4,m5,m6,m7,m8]
P("Zamolodchikov:",[mp.nstr(x,12) for x in zam]," diff to sorted PF:",mp.nstr(max(abs(a-b) for a,b in zip(zam,sorted(pfn))),3))
# radii^2 in the other planes vs the same numbers: for each orbit, radii in planes as multiples of m=1 radius of orbit sorted
P("---- other planes: radii (normalised by smallest m=1 radius r0)")
r0=r1[0]
for i in order:
    P("orbit",i,[mp.nstr(x/r0,12) for x in table[i]['radii']])
# identify r^2 in Q(zeta15)^+ : basis 1,c1,c2,c4 (c_k = 2cos(2 pi k/15))
cb=[mpf(1),2*cos(2*pi/15),2*cos(4*pi/15),2*cos(8*pi/15)]
rel={}
for i in order:
    row=[]
    for j in range(4):
        r2=table[i]['radii'][j]**2
        rr=pslq([r2]+cb,maxcoeff=1000,maxsteps=100000)
        row.append(rr)
    rel[i]=row
    P("orbit",i,"r^2 relations [r2,1,c1,c2,c4] per plane:",row)
OUT['orbits']=[{'orbit':i,'m1_rank':order.index(i),'radii':[mp.nstr(x,30) for x in table[i]['radii']],'pslq_r2':rel[i],'nodes':[k+1 for k in range(8) if i in corr[k+1]]} for i in range(8)]
OUT['pf']=[mp.nstr(x,30) for x in pfn]; OUT['zam']=[mp.nstr(x,30) for x in zam]
# --- part 2: bipartite
# T8 = G F ; F nodes 2,3,5,7 ; G nodes 1,4,6,8 (Bourbaki)
Fn=[2,3,5,7]; Gn=[1,4,6,8]
P("F nodes",Fn,"G nodes",Gn)
def refl_mat(k):
    M=np.eye(8,dtype=object)
    for j in range(8): M[k-1,j]-=C[k-1,j]
    return M
Fm=np.eye(8,dtype=object)
for k in Fn: Fm=refl_mat(k).dot(Fm)
Gm=np.eye(8,dtype=object)
for k in Gn: Gm=refl_mat(k).dot(Gm)
assert (Gm.dot(Fm)==T8).all()
P("F,G involutions:",(Fm.dot(Fm)==np.eye(8,dtype=object)).all(),(Gm.dot(Gm)==np.eye(8,dtype=object)).all())
# F, G in the four planes: check each plane is invariant; angle between mirror lines is pi/30*m
def apply_mp(M,v):
    return matrix([sum(mpf(int(M[i,j]))*v[j] for j in range(8)) for i in range(8)])
# in the plane m: basis re/im of u ; F acts as reflection: F u = conj(u)*phase (since F u in span(u,ubar))
for m in ms:
    u=U[m]; Fu=apply_mp(Fm,u); Gu=apply_mp(Gm,u)
    # Fu = a*ubar
    ub=matrix([x.conjugate() for x in u])
    a=herm(ub,Fu)/herm(ub,ub); resid=max(abs(Fu[i]-a*ub[i]) for i in range(8))
    a2=herm(ub,Gu)/herm(ub,ub); resid2=max(abs(Gu[i]-a2*ub[i]) for i in range(8))
    P("plane",m,"F u = a conj(u): |a|=",mp.nstr(abs(a),8),"arg/pi*30=",mp.nstr(arg(a)/pi*30,10),"resid",mp.nstr(resid,3)," G: arg/pi*30=",mp.nstr(arg(a2)/pi*30,10),mp.nstr(resid2,3))
    OUT.setdefault('FG_args',{})[m]=[mp.nstr(arg(a)/pi*30,20),mp.nstr(arg(a2)/pi*30,20)]
# radii by colour class: simple roots of F nodes vs G nodes: radius pattern; orbit of alpha_k
P("orbit index of node k (alpha, -alpha) radius rank (m=1):")
for k in range(1,9):
    a,b=corr[k]; P(k,"F" if k in Fn else "G", "orbit",a,"rank",order.index(a),"neg orbit",b)
# points on ring: angles of the 30 points of an orbit in plane 1 vs T8 steps; which are F-fixed (mirror) i.e. alternate
o=orbits[order[0]]
ang=[mp.nstr(arg(herm(U[1],vec(v)))/pi*30,6) for v in o]
P("smallest ring, angles/(pi/30) (conj-convention) in step order:",ang)
# is the orbit stable under F, G? F maps orbit to which orbit
FG={}
for oi,oo in enumerate(orbits):
    FG[oi]=(sorted({seen[app(Fm,v)] for v in oo}),sorted({seen[app(Gm,v)] for v in oo}))
P("F,G orbit images:",FG)
json.dump(OUT,open('<local-path>','w'),default=str,indent=1)
