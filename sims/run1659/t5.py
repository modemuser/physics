from lib_gauge import *
N=6; Ns=N**3; rng=np.random.default_rng(11)
th=[rng.uniform(-1,1,(N,N,N)) for _ in range(3)]
mth=[-t for t in th]
I=np.eye(Ns); T1l=np.kron(T1,I); T2l=np.kron(T2,I); P=np.kron(np.eye(8),refl(N))
def err(A,B): return float(abs(A-B).max())
Vl=tickmat(N,L,th); Vr=tickmat(N,R,th); Vlm=tickmat(N,L,mth); Vrm=tickmat(N,R,mth)
print('unitary',err(Vl.conj().T@Vl,np.eye(8*Ns)),err(Vr.conj().T@Vr,np.eye(8*Ns)))
inv=lambda M: M.conj().T
out={}
# free check: theta=0 vs k-space (uniform): T1 identity
z=[np.zeros((N,N,N))]*3
out['free_T1']=err(T1l@inv(tickmat(N,L,z))@T1l.T,tickmat(N,R,z))
out['free_T2P']=err(T2l@P@tickmat(N,L,z)@P@T2l.T,tickmat(N,R,z))
# uniform A
cu=[np.full((N,N,N),c) for c in (0.3,-0.5,0.7)]; mcu=[-c for c in cu]
out['unif_T1_same']=err(T1l@inv(tickmat(N,L,cu))@T1l.T,tickmat(N,R,cu))
out['unif_T1_opposite']=err(T1l@inv(tickmat(N,L,cu))@T1l.T,tickmat(N,R,mcu))
out['unif_T2P_opposite(Vl(th~=-th))']=err(T2l@P@tickmat(N,L,mcu)@P@T2l.T,tickmat(N,R,cu))
out['unif_T2P_same']=err(T2l@P@tickmat(N,L,cu)@P@T2l.T,tickmat(N,R,cu))
out['unif_conj_VR(th)=T2 VL(-th)']=err(np.conj(tickmat(N,R,cu)),T2l@tickmat(N,L,mcu)@T2l.T)
# random links
out['rand_T1_same']=err(T1l@inv(Vl)@T1l.T,Vr)
out['rand_T1_opposite']=err(T1l@inv(Vl)@T1l.T,Vrm)
out['rand_T2: T2 P Vl(th~) P T2^T = Vr(th)']=None
# th~ (m,a) with th~(-m-e_a,a) = -th(m,a)
thr=[]
for a in range(3):
    t=np.zeros((N,N,N))
    for n in np.ndindex(N,N,N):
        m=list(n); nn=[(-x)%N for x in m]; nn[a]=(nn[a]-1)%N
        t[tuple(nn)]=-th[a][n]
    thr.append(t)
out['rand_T2: T2 P Vl(th~) P T2^T = Vr(th)']=err(T2l@P@tickmat(N,L,thr)@P@T2l.T,Vr)
out['rand_T2 no-P, Vl(-th)']=err(T2l@Vlm@T2l.T,Vr)
out['rand_conj(Vr(th)) = T2 Vl(-th) T2^T']=err(np.conj(Vr),T2l@Vlm@T2l.T)
out['rand_conj(Vr(th)) = T2 P Vl(th~~) P T2^T (th~~=th~ negated?)']=err(np.conj(Vr),T2l@P@tickmat(N,L,[-t for t in thr])@P@T2l.T)
out['rand_conj(Vl(th)) = T2^T Vr(-th) T2']=err(np.conj(Vl),T2l.T@Vrm@T2l)
# body
def X1():
    Z8=np.zeros((8*Ns,8*Ns)); return np.block([[Z8,T1l.T],[T1l,Z8]])
X=X1()
def U0(a,b):
    Z8=np.zeros((8*Ns,8*Ns),complex); return np.block([[a,Z8],[Z8,b]])
for nm,(a,b) in {'rand_same(q,q)':(Vl,Vr),'rand_opposite(q,-q)':(Vl,Vrm),'unif_same':(tickmat(N,L,cu),tickmat(N,R,cu)),'unif_opposite':(tickmat(N,L,cu),tickmat(N,R,mcu)),'free':(tickmat(N,L,z),tickmat(N,R,z))}.items():
    U=U0(a,b); out['body X1 U X1 - U^-1: '+nm]=err(X@U@X,inv(U))
for k,v in out.items(): print('%-60s %s'%(k,v))
import json; json.dump({k:v for k,v in out.items() if v is not None},open('results_t5.json','w'),indent=1)
