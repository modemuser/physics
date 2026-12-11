import sys,json,itertools
sys.path.insert(0,"<local-path>")
from lib import *
from vp import bareiss, orbit_vecs, vp_seq
kk=sp.symbols('k')
def sub_cartan(n): return [row[:n] for row in C8[:n]]
def bip_sub(n):
    C=sub_cartan(n)
    f=[i for i in range(1,n+1) if i in (2,3) or (i>=5 and i%2==1)]
    g=[i for i in range(1,n+1) if i not in f]
    Fm=sp.eye(n); 
    for k in f: Fm=mirror(C,k-1)*Fm
    Gm=sp.eye(n)
    for k in g: Gm=mirror(C,k-1)*Gm
    return C,Gm*Fm
def roots_of(C):
    n=len(C); simple=[tuple(1 if i==j else 0 for j in range(n)) for i in range(n)]
    R=set(simple); frontier=list(simple)
    while frontier:
        new=[]
        for v in frontier:
            for i in range(n):
                p=sum(C[i][j]*v[j] for j in range(n))
                w=list(v); w[i]-=p; w=tuple(w)
                if w not in R: R.add(w); new.append(w)
        frontier=new
    return R
def theta_of(C):
    R=roots_of(C); pos=[r for r in R if all(x>=0 for x in r)]
    return max(pos,key=sum), len(R)
names={4:'A4',5:'D5',6:'E6',7:'E7',8:'E8'}
res={}
for n in (4,5,6,7):
    C,T=bip_sub(n); th,nr=theta_of(C)
    # order of c
    M=sp.eye(n); h=0
    while True:
        M=T*M; h+=1
        if M==sp.eye(n): break
    kmax=max(8*h//1,60)
    kmax=min(kmax,5*h+n) if n==8 else 12*h
    s=vp_seq(C,T,list(th),h,kmax)
    orb0=orbit_vecs(T,th,h); rk=sp.Matrix(orb0).rank()
    # orbit antipodal?
    orb=orbit_vecs(T,th,h)
    anti = h%2==0 and all(orb[(j+h//2)%h]==[-x for x in orb[j]] for j in range(h))
    # minors unimodular? count |minor| in Z basis of first h links
    import numpy as np
    mx=0; cnt={}
    if n<=7 and rk==n:
        for S in itertools.combinations(range(h),n):
            M_=[orb[j] for j in S]; d=abs(bareiss([r[:] for r in M_]))
            cnt[d]=cnt.get(d,0)+1
    # fit per residue mod h on polynomial degree n in k : use points k0 = r + h*t
    per=h; 
    polys={}
    kmax_=max(s)
    for r in range(h):
        pts=[(k,s[k]) for k in sorted(s) if k%h==r and k>=rk]
        if len(pts)<rk+3: polys[r]=None; continue
        fit=pts[:rk+1]
        pol=sp.interpolate(fit,kk)
        ok=all(pol.subs(kk,k)==v for k,v in pts[rk+1:])
        polys[r]=(sp.factor(pol),ok,len(pts)-rk-1)
    # period h/2 ?
    half=None
    if h%2==0:
        half=all(sp.expand(polys[r][0]-polys[(r+h//2)%h][0])==0 for r in range(h) if polys[r] and polys[(r+h//2)%h])
    # period h/odd? general minimal period among divisors
    minp=None
    for p in sorted(d for d in range(1,h+1) if h%d==0):
        if all(polys[r] and polys[(r+p)%h] and sp.expand(polys[r][0]-polys[(r+p)%h][0])==0 for r in range(h)):
            minp=p;break
    lead=sp.Poly(polys[rk%h][0],kk).LC() if polys[rk%h] else None
    print('==',names[n],'rank of orbit span',rk,'roots',nr,'h',h,'theta',th,'antipodal orbit(-1 in orbit)',anti,'minimal period of law',minp,'leading coeff',lead,flush=True)
    print('   minors |.| counts over C(h,n) n-subsets of the h links (Z-basis):',cnt)
    print('   Vp_k k=1..%d:'%min(40,kmax_),[s[k] for k in range(1,min(40,kmax_)+1)])
    for r in range(h):
        if polys[r]: print('   r=%d'%r,polys[r][0],'fit-checks-passed',polys[r][1],'(%d extra pts)'%polys[r][2])
    res[names[n]]=dict(h=h,minp=minp,seq={k:int(v) for k,v in s.items()})
json.dump(res,open('sims/run1729/D_days.json','w'))
