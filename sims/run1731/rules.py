# Written before evaluation (see lab_notes.md). 65 rules; exact Fractions.
import sys, json, math
sys.path.insert(0,"<local-path>")
from fractions import Fraction as Fr
import numpy as np, sympy as sp
from tower import e8
VP={int(k):v for k,v in json.load(open('<local-path>')).items()}
def vp(j): return Fr(VP.get(j,0)) if j>=8 else Fr(0)
Ks=(11,20,28)
GM=206.768283; END=Fr(17388,5)
ISL=[(9,125,5),(13,196,8),(18,676,12),(25,15987,18),(38,1711**2,30)]
def island(N):
    return [t for t in ISL if t[0]<=N][-1]
P={5:lambda k:Fr((k-5)**3*(k-1)*(k+1)*(k+5)**3,1265625),
   11:lambda k:Fr((k-6)**2*(k-3)*(k-1)*(k+4)**4,1265625),
   13:lambda k:Fr((k-7)*(k-5)*(k+2)**6,1265625)}
def Pk(k,eps):  # class polynomial of k evaluated at k-eps (eps Fraction/float)
    r=k%15
    e=Fr(eps).limit_denominator(10**9) if not isinstance(eps,Fr) else eps
    kk=Fr(k)-e
    f=lambda kk:((kk-5)**3*(kk-1)*(kk+1)*(kk+5)**3 if r==5 else (kk-6)**2*(kk-3)*(kk-1)*(kk+4)**4 if r==11 else (kk-7)*(kk-5)*(kk+2)**6)/1265625
    return f(kk)
FASTA={11:3,20:1,28:5}
# subsystems
CART=np.array([list(r) for r in e8.CARTAN]); TH=np.array(list(e8.THETA)); ROOTS=np.array([list(r) for r in e8.ROOTS])
sys.path.insert(0,"<local-path>")
def mir(i):
    M=np.eye(8,dtype=np.int64); M[i,:]-=CART[i,:]; return M
def cox(order):
    M=np.eye(8,dtype=np.int64)
    for k in order: M=mir(k-1)@M
    return M
T=cox([1,4,6,8])@cox([2,3,5,7])
ORB=[TH.astype(np.int64)]
for _ in range(59): ORB.append(T@ORB[-1])
ORB=np.array(ORB)
def bases(X):
    """sum of squared minors = det(C N) for rows X (E8 form)"""
    if len(X)<8: return Fr(0)
    N=sp.Matrix((X.T@X).tolist()); M=sp.Matrix(CART.tolist())*N
    return Fr(int(M.det()))
ext=[CART[i]*0 for i in range(0)]
simple=[np.eye(8,dtype=np.int64)[i] for i in range(8)]+[-TH]
adj=[[0]*9 for _ in range(9)]
for i in range(8):
    for j in range(8): adj[i][j]=-int(CART[i][j]) if i!=j else 0
for i in range(8): adj[i][8]=adj[8][i]=-int(simple[i]@CART@simple[8])
def comps(nodes):
    seen=set(); out=[]
    for s in nodes:
        if s in seen: continue
        st=[s]; c=[]
        seen.add(s)
        while st:
            u=st.pop(); c.append(u)
            for v in nodes:
                if v not in seen and adj[u][v]>0: seen.add(v); st.append(v)
        out.append(len(c))
    return sorted(out,reverse=True)
SUBS={}
for rem in range(8):  # remove node rem (not alpha_0 = index 8)
    nodes=[i for i in range(9) if i!=rem]
    B=sp.Matrix([list(map(int,simple[i])) for i in nodes]).T
    Binv=B.inv()
    members=[]
    for r in ROOTS:
        c=Binv*sp.Matrix(list(map(int,r)))
        if all(x.q==1 for x in c): members.append(tuple(int(x) for x in r))
    SUBS[rem]=(comps(nodes),set(members))
def subcount(rem,k):
    ms=SUBS[rem][1]
    X=np.array([ORB[j] for j in range(k) if tuple(int(x) for x in ORB[j]) in ms])
    if len(X)<8: return Fr(0)
    return bases(X)
rules=[]
def add(name,fn): rules.append((name,fn))
for Qn,Qf in (('k-1',lambda k:k-1),('k',lambda k:k),('k+1',lambda k:k+1),('k+8',lambda k:k+8)):
    for c in (Fr(1),Fr(2),Fr(3),Fr(2,9)):
        for p in (1,2):
            add(f'G1 1-{c}/({Qn})^{p}',lambda k,V,c=c,p=p,Qf=Qf:V*(1-c/Fr(Qf(k))**p))
    for c in (Fr(2,3),Fr(1,3)):
        add(f'G2 1-{c}/({Qn})',lambda k,V,c=c,Qf=Qf:V*(1-c/Fr(Qf(k))))
add('G3 1-1/D_island',lambda k,V:V*(1-Fr(1,island(k+8)[1])))
add('G3 1-1/sqrt(D_island)',lambda k,V:V*(1-1/math.sqrt(island(k+8)[1])))
add('G4 1-1/h^2',lambda k,V:V*(1-Fr(1,island(k+8)[2]**2)))
add('G4 1-1/h',lambda k,V:V*(1-Fr(1,island(k+8)[2])))
add('G4 1-1/(h(h-1))',lambda k,V:V*(1-Fr(1,island(k+8)[2]*(island(k+8)[2]-1))))
add('G5 V-84',lambda k,V:V-84)
add('G5 V-80',lambda k,V:V-80)
add('G5 V-Vp_{k-9}',lambda k,V:V-vp(k-9))
add('G5 V-Vp_{k-8}',lambda k,V:V-vp(k-8))
for rem in range(8):
    add('G5 V-bases in sub %s (remove node %d)'%("x".join(map(str,SUBS[rem][0])),rem),lambda k,V,rem=rem:V-subcount(rem,k))
for m in (1,2,3):
    add(f'G6 fast pair loses {m}',lambda k,V,m=m:V*(1-Fr(m,k*k-FASTA[k]**2)))
for e in (Fr(3,250),Fr(1000,83400)):
    add(f'G7 P_r(k-{e})',lambda k,V,e=e:Pk(k,e))
add('G7 k->k(1-6e-4)',lambda k,V:Pk(k,Fr(6,10000)*k))
def evaluate():
    out=[]
    for name,fn in rules:
        vals=[fn(k,vp(k)) for k in Ks]
        try:
            mid=float(vals[1]/vals[0]); end=float(vals[2]/vals[0])
        except Exception as ex:
            out.append((name,None)); continue
        out.append((name,[float(v) for v in vals],mid,end,mid/GM-1,end/float(END)-1))
    return out
if __name__=="__main__":
    print(len(rules),'rules')
    for s in SUBS: print('sub',s,SUBS[s][0],len(SUBS[s][1]),'roots')
    res=evaluate()
    nh=0
    for r in res:
        if r[1] is None: print(r[0],'invalid'); continue
        name,vals,mid,end,dm,de=r
        J1=abs(dm)<1e-4; J2=abs(de)<1e-4; J3=abs(dm)<1e-3
        hit=J1 and J2; nh+=hit
        print(f'{name:55s} V=({vals[0]:.6g},{vals[1]:.6g},{vals[2]:.6g}) mid={mid:.4f} dm={dm:+.2e} end={end:.3f} de={de:+.2e} J1={J1} J2={J2} J3={J3} {"HIT" if hit else ""}')
    print('hits',nh)
