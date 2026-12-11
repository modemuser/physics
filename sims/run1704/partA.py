import sys; sys.path.insert(0,'<local-path>')
from lib4 import *
from collections import Counter
OUT={}
N=13
T,C=Tmat(N); Ti=np.array(sp.Matrix(T.tolist()).inv().tolist(),dtype=np.int64)
Cs=sp.Matrix(C.tolist())
# pocket
Phi8=sp.Matrix(T.tolist())**4+sp.eye(N)
Vb=np.array(L0.int_kernel(Phi8),dtype=np.int64)     # rows
print('pocket rank',Vb.shape)
Gv=Vb@C@Vb.T
OUT['pocket_gram']=Gv.tolist()
# T on pocket: coordinates
def coords(v):  # solve Vb^T x = v
    x,res,rk,sv=np.linalg.lstsq(Vb.T.astype(float),v.astype(float),rcond=None); return x
Tv=np.array([np.rint(coords(T@Vb[i])).astype(int) for i in range(4)])  # row i = coords of T b_i
assert all(np.array_equal(Vb.T@Tv[i],T@Vb[i]) for i in range(4))
Jv=Tv@Tv
OUT['J_on_pocket(rows=coords of J b_i)']=Jv.tolist()
OUT['J^2=-1 on pocket']=bool(np.array_equal(Jv@Jv,-np.eye(4,dtype=int)))
# lattice
ns=links(N); q=len(ns)
# check link Gram
OUT['link_gram']=[[int(ns[i]@C@ns[j]) for j in range(q)] for i in range(q)]
E8v=[lift(r,N) for r in ROOTS]
Hset=set()
for n in ns:
    for e in E8v:
        h=n+e; Hset.add(tuple(h)); Hset.add(tuple(-h))
Lset=set(tuple(s*n) for n in ns for s in (1,-1))
OUT['|H| hops ±(n_j+e)']=len(Hset); OUT['|links ±n_j|']=len(Lset)
# norms
OUT['hop norm']=int(list(Hset)[0]@C@np.array(list(Hset)[0]))
# images
def img(Mx,S): return set(tuple(Mx@np.array(v)) for v in S)
rows=[]
for k in (1,2,3,4):
    Tk=np.linalg.matrix_power(T,k)
    Lk=img(Tk,Lset); Hk=img(Tk,Hset)
    rows.append({'k':k,'T^k links in links':len(Lk&Lset),'T^k hops in hops':len(Hk&Hset),'T^k links in hops':len(Lk&Hset),'T^k hops in links':len(Hk&Lset)})
    Tki=np.linalg.matrix_power(Ti,k); Lk=img(Tki,Lset); Hk=img(Tki,Hset)
    rows.append({'k':-k,'T^k links in links':len(Lk&Lset),'T^k hops in hops':len(Hk&Hset),'T^k links in hops':len(Lk&Hset)})
OUT['A1_images']=rows
for r in rows: print(r)
# decomposition of T^k n_1: E8 part, link part, time
def decomp(v):
    e,a,t=split(v,N); return e,a,t
dec=[]
for k in range(0,6):
    v=np.linalg.matrix_power(T,k)@ns[0]
    e,a,t=decomp(v); dec.append({'k':k,'e8 part':list(map(int,e)),'e.e':int(np.array(e)@np.array(C[:8,:8])@np.array(e)),'a':list(map(int,a)),'T=sum a':int(t),'sum a^2':int(sum(x*x for x in a)),'norm v':int(v@C@v)})
OUT['A1_T^k n_1']=dec
for d in dec: print(d)
# orbit growth: max |coord| of T^k n_1, T^-k n_1, and distinctness
mx=[]; v=ns[0].copy(); w=ns[0].copy(); seen=set()
for k in range(0,40):
    seen.add(tuple(v)); v=T@v
mx=[int(np.abs(np.linalg.matrix_power(T,k)@ns[0]).max()) for k in range(0,30,3)]
OUT['T^k n_1 distinct for k<40']=len(seen); OUT['max coord of T^k n_1, k=0,3,..27']=mx
print('growth',mx,len(seen))
# closure size of the hop set under <T> up to |k|<=K
clos={}
for K in (0,1,2,3,4,6):
    S=set(Lset)
    for k in range(-K,K+1):
        Tk=np.linalg.matrix_power(T if k>=0 else Ti,abs(k)); S|=img(Tk,Lset)
    clos[K]=len(S)
OUT['closure of links under T^k, |k|<=K']=clos; print(clos)
# A2: J lifts: J (+) 1 on V^perp
# projector onto V (rational): P_V = Vb^T (Gv^-1) Vb C
Gv_s=sp.Matrix(Gv.tolist()); Vs=sp.Matrix(Vb.tolist()); Cs=sp.Matrix(C.tolist())
PV=Vs.T*Gv_s.inv()*Vs*Cs
Jfull=sp.Matrix(T.tolist())**2
JV=PV*0  # build J on V only: J_V = sum coords
JVmat=Vs.T*sp.Matrix(Jv.tolist()).T*Gv_s.inv()*Vs*Cs   # maps v -> sum_b (J on coords)
# careful: x = Gv^-1 Vb C v are coords of P_V v; J acts: coords' = Jv^T x  (since row i of Jv = coords of J b_i)
JVmat=Vs.T*sp.Matrix(Jv.tolist()).T*Gv_s.inv()*Vs*Cs
Jhat=JVmat+(sp.eye(N)-PV)
den=sp.ilcm(*[sp.Rational(x).q for x in Jhat])
OUT['A2 J(+)1 denominators lcm']=int(den)
integral=(den==1)
OUT['A2 J(+)1 integral']=bool(integral)
if integral:
    Jh=np.array(Jhat.tolist(),dtype=np.int64)
    OUT['A2 Jhat isometry']=bool(np.array_equal(Jh.T@C@Jh,C))
    OUT['A2 Jhat order']=None
    LJ=img(Jh,Lset); HJ=img(Jh,Hset)
    OUT['A2 Jhat links in links']=len(LJ&Lset); OUT['A2 Jhat hops in hops']=len(HJ&Hset)
# also J(+)(-1): -1 on V^perp
Jhat2=JVmat-(sp.eye(N)-PV)
den2=sp.ilcm(*[sp.Rational(x).q for x in Jhat2]); OUT['A2 J(+)-1 denominators lcm']=int(den2)
# discriminant glue: index of V+V^perp in Z^13
Vp=L0.int_kernel(sp.Matrix(Vb.tolist())*Cs)   # integer kernel of Vb C -> V^perp basis
Vp=np.array(Vp,dtype=np.int64); OUT['V^perp rank']=Vp.shape[0]
B=np.vstack([Vb,Vp]); OUT['index of V+Vperp in Z^13']=abs(int(round(np.linalg.det(B.astype(float)))))
# A1b: the pocket charges of the hops: P_V h in V* coordinates (b . h)
def charge(h): return tuple(int(x) for x in (Vb@C@np.array(h)))
QH=Counter(charge(h) for h in Hset); QL=Counter(charge(h) for h in Lset)
OUT['|distinct pocket charges of hops|']=len(QH); OUT['|distinct pocket charges of links|']=len(QL)
# action of T on charges: charge(T h) = Tdual charge(h): matrix on charges: q(Th)_i = b_i.T h = (T^-1 b_i).h  -> coords of T^-1 b_i
Tinv_coords=np.array([np.rint(coords(Ti@Vb[i])).astype(int) for i in range(4)])
def Tq(q): return tuple(int(x) for x in Tinv_coords@np.array(q))   # q(Th)=sum_j Tinv_coords[i,j] q_j(h)
QHset=set(QH); QLset=set(QL)
OUT['T maps hop-charge set into itself (set)']=all(Tq(x) in QHset for x in QHset)
OUT['fraction of hop charges mapped into hop charge set by T']=sum(Tq(x) in QHset for x in QHset)/len(QHset)
# multiset invariance
QHT=Counter()
for x,c in QH.items(): QHT[Tq(x)]+=c
OUT['T maps hop-charge multiset to itself']=(QHT==QH)
for kk,Mm in (('J=T^2',lambda x:Tq(Tq(x))),):
    QJ=Counter()
    for x,c in QH.items(): QJ[Mm(x)]+=c
    OUT['J maps hop-charge multiset to itself']=(QJ==QH)
    OUT['fraction of hop charges mapped by J into hop charge set']=sum(Mm(x) in QHset for x in QHset)/len(QHset)
# same for the E8-part-only charges (roots e), the pieces: charge of e only, charge of n_j only
QE=Counter(charge(e) for e in E8v)
QEs=set(QE)
QET=Counter(); 
for x,c in QE.items(): QET[Tq(x)]+=c
OUT['T maps E8-root charge multiset to itself']=(QET==QE)
QN=Counter(charge(n) for n in ns)
OUT['link charges']=[list(charge(n)) for n in ns]
OUT['link charges T-image']=[list(Tq(charge(n))) for n in ns]
print({k:v for k,v in OUT.items() if k.startswith(('A2','T maps','J maps','|dist','fraction','V^','index'))})
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
