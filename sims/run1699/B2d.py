# run 1699 task B2d: static body in the classical count walk: link counts f_i(x)=n(x+s_i)/12+n(x)/24 (CRY-569, q=8), n = n0 (1 - a/r) harmonic;
# six pair counts P_ij = f_i f_j (mean field products; independent walkers keep Poisson statistics, so the connected link-link correlation is 0);
# T_d content (A1,E,T2) of P_ij - P0 vs r, by orders in a (a=1e-3 relative).
import numpy as np, json
s=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],float)/2
pairs=[(i,j) for i in range(4) for j in range(i+1,4)]
sym=[(0,0),(1,1),(2,2),(0,1),(1,2),(0,2)]
A=np.zeros((6,6))
for r,(i,j) in enumerate(pairs):
    for c,(a,b) in enumerate(sym): A[r,c]=s[i,a]*s[j,b] if a==b else s[i,a]*s[j,b]+s[i,b]*s[j,a]
def h_of(P):
    v=np.linalg.solve(A,P); h=np.zeros((3,3))
    for c,(a,b) in enumerate(sym): h[a,b]=h[b,a]=v[c]
    return h
def irr(h):
    a1=np.trace(h)/np.sqrt(3); e=np.array([h[0,0]-h[1,1],(h[0,0]+h[1,1]-2*h[2,2])/np.sqrt(3)])/np.sqrt(2); t2=np.array([h[1,2],h[0,2],h[0,1]])*np.sqrt(2)
    return np.linalg.norm([a1]),np.linalg.norm(e),np.linalg.norm(t2)
def n_of(x,a): return 1-a/np.linalg.norm(x)
d=np.array([1,2,3.])/np.sqrt(14)
rows=[]
for a in [1e-4,2e-4]:
    for r in [8,12,16,24,32,48,64]:
        x=r*d
        f=np.array([n_of(x+s[i],a)/12+n_of(x,a)/24 for i in range(4)])
        f0=1/12+1/24
        P=np.array([f[i]*f[j] for i,j in pairs]); P0=f0*f0
        h=h_of(P-P0); rows.append((a,r)+irr(h))
import collections
for a in [1e-4,2e-4]:
    print('a=',a)
    rr=[x for x in rows if x[0]==a]
    for x in rr: print('  r=%3d  A1 %.3e  E %.3e  T2 %.3e'%(x[1],x[2],x[3],x[4]))
# exponents (a=1e-4) and scaling with a at fixed r
rr=np.array([x[1:] for x in rows if x[0]==1e-4],float)
for c,nm in [(1,'A1'),(2,'E'),(3,'T2')]:
    sl=np.polyfit(np.log(rr[2:,0]),np.log(rr[2:,c]),1)[0]; print('fall-off exponent in r of',nm,round(sl,3))
r1=np.array([x for x in rows if x[0]==1e-4 and x[1]==24][0][2:]); r2=np.array([x for x in rows if x[0]==2e-4 and x[1]==24][0][2:])
print('order in a (log2 ratio) at r=24: A1,E,T2 =',np.round(np.log2(r2/r1),3))
