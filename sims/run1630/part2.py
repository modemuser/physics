"""Run 1630 part 2: closed forms of radii; b in the planes; E12 T_9 on n_1+e."""
import sys, json, io, contextlib, importlib.util as iu
sys.path.insert(0,'<local-path>')
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    s=iu.spec_from_file_location('r1','<local-path>'); R=iu.module_from_spec(s); s.loader.exec_module(R)
import numpy as np, itertools
from mpmath import mp, mpf, matrix, cos, sin, pi, sqrt, pslq, exp, arg, nstr
mp.dps=40
P=lambda *a: print(*a,flush=True)
OUT={}
C=R.C; T8=R.T8; orbits=R.orbits; order=R.order; U=R.U; herm=R.herm; vec=R.vec; ms=R.ms; table=R.table; pfn=R.pfn; corr=R.corr
# --- A. r_m(k) = 2|q_m(k)| with q_m unit eigenvector of C8 eigenvalue 2-2cos(m pi/30)?
Ce,Cr=mp.eigsy(R.Cm)
res={}
for m in ms:
    tgt=2-2*cos(m*pi/30)
    k=min(range(8),key=lambda i:abs(Ce[i]-tgt)); q=[Cr[i,k] for i in range(8)]
    nrm=sqrt(sum(x*x for x in q)); q=[abs(x)/nrm for x in q]
    err=max(abs(2*q[nd-1]-table[[o for o in range(8) if o in corr[nd]][0]]['radii'][ms.index(m)]) for nd in range(1,9))
    res[m]=nstr(err,3)
P("r_m(node k) = 2|q_m(k)|, q_m unit eigenvector of C8 (2-2cos(m pi/30)): max err",res)
# --- B. exact trig forms of the eight Zamolodchikov ratios m_a/m_1, search sin/cos quotients
ratios=sorted(pfn)
names={}
cands={}
for a in range(1,30):
    cands['sin(%d pi/30)'%a]=sin(a*pi/30)
forms=[]
def find(x):
    out=[]
    ks=list(cands.items())
    for (n1,v1) in ks:
        for (n2,v2) in ks:
            if abs(v1/v2-x)<mpf(10)**-30: out.append('%s/%s'%(n1,n2))
    return out
for x in ratios:
    f=find(x); forms.append(f[:3]); P(nstr(x,10),f[:4])
OUT['quotient_forms']=forms
# mass normalisation: r_1 = 2 q1; m_a/ m_1: r_1(k)^2 sums
P("sum of PF^2 (min=1):",nstr(sum(x*x for x in pfn),20))
S=sum(x*x for x in pfn)
# radius_1 = 2*pf/sqrt(S): exact sqrt(S)?
P("1/sqrt(S) and S in terms of sin:",nstr(1/sqrt(S),20),nstr(S,20))
r=pslq([S,1,2*cos(pi/15),2*cos(2*pi/15),2*cos(4*pi/15),2*cos(pi/30),2*cos(7*pi/30),2*cos(11*pi/30),2*cos(13*pi/30)],maxcoeff=2000,maxsteps=100000); P("S pslq",r)
# classes
G=[1,4,6,8]; F=[2,3,5,7]
P("sum PF^2 over G nodes:",nstr(sum(pfn[k-1]**2 for k in G),20)," over F nodes:",nstr(sum(pfn[k-1]**2 for k in F),20))
# radii in planes as Galois: r_m(k)/ r_m(k') sets
# --- C. b in the four planes
b=(-1,0,0,-3,0,-2,0,-1)
bv=vec(b)
P("b.b",nstr(sum(bv[i]*sum(R.Cm[i,j]*bv[j] for j in range(8)) for i in range(8)),10))
def rad2v(m,v): return 2*abs(herm(U[m],v))**2/herm(U[m],U[m]).real
pb={m:rad2v(m,bv) for m in ms}
P("|P_m b|^2:",{m:nstr(pb[m],15) for m in ms}," sum",nstr(sum(pb.values()),15))
for m in ms:
    P(" plane",m,"|P_m b|=",nstr(sqrt(pb[m]),15))
OUT['b_planes']={m:nstr(pb[m],30) for m in ms}
# pslq of |Pb|^2 in field
cb=[mpf(1),2*cos(2*pi/15),2*cos(4*pi/15),2*cos(8*pi/15)]
for m in ms: P(" |P_%d b|^2 pslq"%m,pslq([pb[m]]+cb,maxcoeff=2000,maxsteps=100000))
# fourier of f_t(e)=(T8^t e).b along each orbit: amplitude and phase per plane; compare with r_m(e) |P_m b|
def pair(u,v):
    return sum(u[i]*sum(int(C[i,j])*v[j] for j in range(8)) for i in range(8))
def app(M,v): return tuple(int(sum(M[i,j]*v[j] for j in range(8))) for i in range(8))
rows=[]
for oi in order:
    o=orbits[oi]; e=o[0]
    seq=[]; v=e
    for t in range(30): seq.append(pair(b,v)); v=app(T8,v)
    fs=[]
    for m in ms:
        z=sum(seq[t]*exp(-2j*pi*m*t/30) for t in range(30))/30
        fs.append(2*abs(z))
    r=[table[oi]['radii'][i] for i in range(4)]
    chk=[fs[i]/(r[i]*sqrt(pb[ms[i]])) for i in range(4)]
    mean=sum(seq)/30
    P("orbit",oi,"seq e.b range",min(seq),max(seq),"mean",mean," amp_m (2|c_m|)",[nstr(x,8) for x in fs]," amp/(r_m |P_m b|)",[nstr(x,8) for x in chk])
    rows.append({'orbit':oi,'seq':seq,'amp':[nstr(x,20) for x in fs],'ratio':[nstr(x,20) for x in chk]})
OUT['fourier_T8_orbit']=rows
# --- D. E12: T_9 on n_1+e
N=12
from run import cartan
C12=cartan(12); C12n=np.array(C12.tolist(),dtype=object)
Fn=[i for i in range(1,10) if i in (2,3) or (i>=5 and i%2==1)]; Gn=[i for i in range(1,10) if i not in Fn]
def refl12(k):
    M=np.eye(12,dtype=object)
    for j in range(12): M[k-1,j]-=C12n[k-1,j]
    return M
F9=np.eye(12,dtype=object)
for k in Fn: F9=refl12(k).dot(F9)
G9=np.eye(12,dtype=object)
for k in Gn: G9=refl12(k).dot(G9)
T9=G9.dot(F9)
def ip(u,v): return int(np.array(u,dtype=object).dot(C12n).dot(np.array(v,dtype=object)))
def e_(i):
    a=[0]*12; a[i-1]=1; return np.array(a,dtype=object)
theta=np.array([2,3,4,6,5,4,3,2,0,0,0,0],dtype=object)
n=[None]*4; n[0]=-(e_(9)+theta)
for j in range(1,4): n[j]=n[j-1]-e_(9+j)
Gl=sp.Matrix([[ip(a,c) for c in n] for a in n]) if False else None
import sympy as sp
Gl=sp.Matrix([[ip(a,c) for c in n] for a in n]); Gli=Gl.inv()
G8=sp.Matrix(C[:,:].tolist()); G8i=G8.inv()
def split(x):
    p=sp.Matrix([ip(x,e_(i)) for i in range(1,9)]); c=G8i*p
    ec=np.array([int(v) for v in c]+[0]*4,dtype=object)
    m=x-ec
    k=Gli*sp.Matrix([ip(m,a) for a in n])
    assert all(v.q==1 for v in k)
    k=[int(v) for v in k]
    assert all(m[i]==sum(k[j]*n[j][i] for j in range(4)) for i in range(12))
    return k,tuple(int(v) for v in ec[:8])
delta=-n[0]
P("T9 n1 == n1:",(T9.dot(n[0])==n[0]).all())
bE8=np.array(list(b)+[0]*4,dtype=object)
T30=np.linalg.matrix_power(T9.astype(object),30) if False else None
M30=np.eye(12,dtype=object)
for _ in range(30): M30=T9.dot(M30)
x=e_(1)  # test e simple root: T^30 x = x - (x.b)delta + (x.delta) b -15 (x.delta) delta
xd=ip(x,delta); xb=ip(x,bE8)
P("Eichler check on alpha_1:",(M30.dot(x)==x-xb*delta+xd*bE8-15*xd*delta).all())
# E8 roots as 12-vectors
roots=R.roots
res3=[]
Tseq={}
for oi in order:
    o=orbits[oi]; e=o[0]
    st=n[0]+np.array(list(e)+[0]*4,dtype=object)
    seq=[]
    for t in range(31):
        k,ec=split(st)
        seq.append((k,ec))
        st=T9.dot(st)
    # also compare e8 part with T8 orbit
    same=[seq[t][1]==tuple(R.orbits[oi][t%30]) for t in range(31)]
    P("orbit",oi,"E8 part of T9^t(n1+e) equals T8^t e for t=0..30?",sum(same),"/31")
    P("   M-coefficients (k1,k2,k3,k4) t=0..5",[seq[t][0] for t in range(6)])
    P("   n1-coefficient over t=0..30:",[seq[t][0][0] for t in range(31)])
    Tseq[oi]=seq
    res3.append({'orbit':oi,'k':[seq[t][0] for t in range(31)],'e8':[seq[t][1] for t in range(31)]})
OUT['E12_T9']=res3
json.dump(OUT,open('<local-path>','w'),default=str,indent=1)
