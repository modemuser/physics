"""Run 1634: mass of a link carrying a root: PF radii, eigenphases, Toda mass matrix M2 = sum n_i alpha_i alpha_i^T."""
import sys, json
import numpy as np, sympy as sp
from mpmath import mp, mpf, matrix, cos, sin, pi, sqrt, exp, eig, pslq, eigsy, nstr
mp.dps = 40
sys.path.insert(0,'<local-path>')
from run import cartan, turn
OUT={}
P=lambda *a: print(*a,flush=True)
C8s,T8s=turn(8); C=np.array(C8s.tolist(),dtype=object); T8=np.array(T8s.tolist(),dtype=object)
Cn=np.array(C.tolist(),dtype=float)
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
roots=sorted(roots); assert len(roots)==240
def app(M,v): return tuple(int(sum(M[i,j]*v[j] for j in range(8))) for i in range(8))
seen={}; orbits=[]
for r in roots:
    if r in seen: continue
    o=[r]; s=app(T8,r)
    while s!=r: o.append(s); s=app(T8,s)
    for x in o: seen[x]=len(orbits)
    orbits.append(o)
def pair(u,v): return sum(u[i]*sum(int(C[i,j])*v[j] for j in range(8)) for i in range(8))
b=(-1,0,0,-3,0,-2,0,-1)
# node of each orbit
node_of={}
for k in range(8):
    s=tuple(int(i==k) for i in range(8)); node_of[seen[s]]=k+1
# T8 eigen data
Tm=matrix(8,8); Cm=matrix(8,8)
for i in range(8):
    for j in range(8): Tm[i,j]=mpf(int(T8[i,j])); Cm[i,j]=mpf(int(C[i,j]))
E,ER=eig(Tm)
U={}
for m in [1,7,11,13]:
    t=exp(2j*pi*m/30); k=min(range(8),key=lambda i:abs(E[i]-t)); U[m]=ER[:,k]
def herm(u,v): return sum(u[i].conjugate()*sum(Cm[i,j]*v[j] for j in range(8)) for i in range(8))
def rad(m,v):
    vv=matrix([mpf(x) for x in v]); return sqrt(2*abs(herm(U[m],vv))**2/herm(U[m],U[m]).real)
# PF
Ce,Cr=eig(Cm); k0=min(range(8),key=lambda i:Ce[i].real)
pf=[Cr[i,k0].real for i in range(8)]
if pf[0]<0: pf=[-x for x in pf]
pf=[x/min(pf) for x in pf]; S=sum(x*x for x in pf)
P("PF",[nstr(x,8) for x in pf],"S",nstr(S,15))
# ---------- 1. candidates per ring
rows=[]
for oi,o in enumerate(orbits):
    eb=[pair(e,b) for e in o]
    r1=rad(1,o[0]); rs=[rad(m,o[0]) for m in [1,7,11,13]]
    rows.append(dict(orbit=oi,node=node_of[oi],pf=pf[node_of[oi]-1],r1=r1,rs=rs,
        eb_min=min(eb),eb_max=max(eb),eb_mean=sum(eb)/30.,eb_sq=sum(x*x for x in eb)/30.,eb=eb))
rows.sort(key=lambda d:d['r1'])
P("ring: node pf r1 | e.b min max mean <(e.b)^2> | <(e.b)^2>/r1^2")
for d in rows:
    P(d['node'],nstr(d['pf'],6),nstr(d['r1'],6),'|',d['eb_min'],d['eb_max'],d['eb_mean'],d['eb_sq'],'|',nstr(d['eb_sq']/d['r1']**2,8),' weights r_m^2/2:',[nstr(x**2/2,6) for x in d['rs']])
# e.b along the ring: is it a pure cosine at rate m=1 (amplitude prop. r1)?  Fourier of e.b over the 30 steps
P("Fourier amplitude of e.b over ring steps (|a_j|, j=1..15), by ring")
four={}
for d in rows:
    o=orbits[d['orbit']]; eb=np.array(d['eb'],float); f=np.fft.rfft(eb)/30*2
    four[d['node']]=[round(abs(x),6) for x in f]
    P(d['node'],[ (j,round(abs(f[j]),5)) for j in range(1,16) if abs(f[j])>1e-9])
OUT['rings']=[{k:(nstr(v,20) if not isinstance(v,(list,int,float)) else ([nstr(x,20) if hasattr(x,'ae') or isinstance(x,type(mpf(1))) else x for x in v] if isinstance(v,list) else v)) for k,v in d.items() if k!='eb'} for d in rows]
# T9 day orbits
C9=cartan(9); C9=np.array(C9.tolist(),dtype=object)
Fn=[i for i in range(1,10) if i in (2,3) or (i>=5 and i%2==1)]; Gn=[i for i in range(1,10) if i not in Fn]
def r9(v,k):
    v=list(v); p=sum(C9[k-1,j]*v[j] for j in range(9)); v[k-1]-=p; return tuple(v)
def T9(v):
    for k in Fn: v=r9(v,k)
    for k in Gn: v=r9(v,k)
    return v
delta=(2,3,4,6,5,4,3,2,1)
def modd(v): return tuple(v[i]-v[8]*delta[i] for i in range(9)),v[8]
seen9={}; orb9=[]
for e in roots:
    if e in seen9: continue
    x=tuple(list(e)+[0]); cyc=[]; shift=0; cur=x
    while True:
        base,_=modd(cur); 
        if base in seen9 and base==modd(x)[0] and cyc: break
        seen9[base[:8]]=len(orb9); cyc.append(base[:8])
        cur=T9(cur); nb,c=modd(cur); shift_c=c; cur=nb; shift+=c
        if nb[:8]==e: break
        if len(cyc)>2000: break
    orb9.append((cyc,shift))
P("T9 orbits on E8 roots mod delta: sizes and net delta shift per cycle:",sorted([(len(c),s) for c,s in orb9]))
OUT['T9orbits']=sorted([(len(c),s) for c,s in orb9])
# per T9 orbit: e.b mean & range
for c,s in orb9[:0]: pass
for c,s in sorted(orb9,key=lambda t:(len(t[0]),t[1])):
    ebs=[pair(e,b) for e in c]; P("T9 orbit size",len(c),"shift",s,"e.b range",min(ebs),max(ebs),"sum",sum(ebs))
# ---------- 2. M2
th=max(roots,key=lambda r:sum(r))  # highest root: largest height
tcoords=th; P("theta coords",tcoords)
marks=[2,3,4,6,5,4,3,2]
N=sp.diag(*marks); t=sp.Matrix(tcoords); Cs=sp.Matrix(C.tolist())
M2=(N+t*t.T)*Cs        # acting on root-coordinate columns, alpha_i alpha_i^T x = e_i (C x)_i ; alpha0=-theta
# build also as explicit sum
M2b=sp.zeros(8,8)
for i in range(8):
    ei=sp.zeros(8,1); ei[i]=1; M2b+=marks[i]*ei*(ei.T*Cs)
M2b+=1*t*(t.T*Cs)
assert M2==M2b
P("trace M2 (should be 60):",M2.trace(), " sum marks incl a0 =",sum(marks)+1)
charp=sp.factor(M2.charpoly(sp.Symbol('x')).as_expr()); P("charpoly M2:",charp)
OUT['charpoly_M2']=str(charp)
Mm=matrix(8,8)
for i in range(8):
    for j in range(8): Mm[i,j]=mpf(int(M2[i,j]))
ev,evec=eig(Mm); ev=sorted([x.real for x in ev])
P("M2 eigenvalues:",[nstr(x,15) for x in ev])
pfs=sorted(pf); lam_pred=[60*x*x/S for x in pfs]
P("sqrt(lam)/sqrt(lam_min):",[nstr(sqrt(x/ev[0]),12) for x in ev])
P("PF sorted:",[nstr(x,12) for x in pfs])
P("max |lam - 60 pf^2/S|:",nstr(max(abs(a-b) for a,b in zip(ev,lam_pred)),3))
OUT['lam']=[nstr(x,30) for x in ev]; OUT['lam_pred']=[nstr(x,30) for x in lam_pred]
# Cartan eigenvalue comparison: 2 sin(pi m/60)
ex=[1,7,11,13,17,19,23,29]; cs=sorted(2*sin(pi*m/60) for m in ex)
P("2 sin(pi m/60)/min:",[nstr(x/cs[0],8) for x in cs]," vs PF:",[nstr(x,8) for x in pfs])
# commutator with T8
Tsp=sp.Matrix(T8.tolist()); P("[M2,T8]==0 ?",(M2*Tsp-Tsp*M2)==sp.zeros(8,8))
# mirrors
Ssum=sp.zeros(8,8)
for i in range(8):
    s=sp.eye(8); 
    for j in range(8): s[i,j]-=Cs[i,j]
    Ssum+=marks[i]*s
s0=sp.eye(8)-t*(t.T*Cs); Ssum+=s0
P("30 - sum n_i s_i == M2 :",(30*sp.eye(8)-Ssum)==M2)
Kev=[1-x/30 for x in ev]; P("eigenvalues of (1/30) sum n_i s_i:",[nstr(x,15) for x in Kev])
OUT['K_over_30']=[nstr(x,30) for x in Kev]
# ---------- 3. quadratic form on roots (Euclidean) : e^T M2 e = sum n_i (alpha_i.e)^2, alpha_0.e=-theta.e
def qf(e): return sum(marks[i]*pair(tuple(int(j==i) for j in range(8)),e)**2 for i in range(8))+pair(th,e)**2
from collections import Counter
vals=Counter(qf(e) for e in roots); P("e^T M2 e values (mult):",sorted(vals.items()))
OUT['qf_values']=sorted(vals.items())
# eigenvectors in Euclidean: Gram C ; M2 symmetric w.r.t. C -> use Cholesky
L=np.linalg.cholesky(Cn)   # C = L L^T ; euclid coords y = L^T x
Mn=np.array(M2.tolist(),dtype=float); Mey=L.T@Mn@np.linalg.inv(L.T)
assert np.allclose(Mey,Mey.T)
w,V=np.linalg.eigh(Mey); P("euclid eigvals",np.round(w,8))
Ye={e:L.T@np.array(e,float) for e in roots}
# ring-averaged weights: W[ring node][eigen a] = <(e.v_a)^2>
W=np.zeros((8,8)); 
for oi,o in enumerate(orbits):
    for e in o: W[node_of[oi]-1]+=(V.T@Ye[e])**2/30
order_nodes=[d['node'] for d in rows]  # by ring radius ascending
P("ring (rows, ascending radius; nodes",order_nodes,") x M2 eigen-direction (cols, ascending lambda): ring-averaged (e.v_a)^2")
for n in order_nodes: P(n,np.round(W[n-1],4))
OUT['W']=W.tolist()
# ring avg of e^T M2 e and by-ring spread
P("ring: node, r1, <e^T M2 e>, min, max, ratio avg/r1^2, avg/r1")
for d in rows:
    o=orbits[d['orbit']]; q=[qf(e) for e in o]; a=sum(q)/30
    P(d['node'],nstr(d['r1'],6),a,min(q),max(q),nstr(a/d['r1']**2,8),nstr(a/d['r1'],8))
# overlap of M2 eigen-directions with Coxeter planes: weight of v_a in plane m (projection)
P("weight of M2 eigen-direction a (ascending lam) in Coxeter plane m (1,7,11,13):")
Un={}
for m in [1,7,11,13]:
    u=np.array([complex(x) for x in U[m]]); Un[m]=L.T@u
for a in range(8):
    row=[]
    for m in [1,7,11,13]:
        u=Un[m]; u=u/np.linalg.norm(u); v=V[:,a]
        row.append(round(2*abs(np.vdot(u,v))**2,5))   # projection weight on plane (u,ubar), orthonormal pair
    P(a,row,round(sum(row),5))
# ---------- 5 closed forms
c=[mpf(1),2*cos(2*pi/15),2*cos(4*pi/15),2*cos(8*pi/15)]
P("PSLQ [lam_min,1,c1,c2,c4]:",pslq([ev[0]]+c,maxcoeff=10000,maxsteps=10**6))
P("PSLQ [S,1,c1,c2,c4]:",pslq([S]+c,maxcoeff=10000,maxsteps=10**6))
P("PSLQ [1/lam_min,...]:",pslq([1/ev[0]]+c,maxcoeff=10000,maxsteps=10**6))
P("lam_min",nstr(ev[0],20),"lam_max",nstr(ev[-1],20),"max/min",nstr(ev[-1]/ev[0],15),"=(sin5/sin1)^2=",nstr((sin(pi/6)/sin(pi/30))**2,15))
P("lam_max/4:",nstr(ev[-1]/4,12)," prod lam:",nstr(mp.fprod(ev),20)," det M2:",M2.det())
for x in ev: P("lam",nstr(x,18)," /lam_min",nstr(x/ev[0],14)," 4 sin^2-test: asin(sqrt(lam/4)) ->", nstr(mp.asin(sqrt(x/4))/pi*30,12) if x<4 else 'n/a')
P("lam_a * sin^2(pi/30)? ", [nstr(x*sin(pi/30)**2,10) for x in ev]);
P("lam_a/(4 sin^2(pi/30)):",[nstr(x/(4*sin(pi/30)**2),10) for x in ev])
json.dump(OUT,open('<local-path>','w'),default=str,indent=1)
