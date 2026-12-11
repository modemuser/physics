import sys, json
sys.path.insert(0,'<local-path>')
from lib94 import *
import numpy as np
from collections import Counter
A78=word_perm_matrix([7,8]); P=A78.dot(A78)
TH=e8.THETA
def step(e): 
    e2=mat_apply(P,e); return e2, e8.pair(e2,TH)
out={}
# ---- S1: per-step shifts of the actual helix
def orbit_shifts(e0):
    e=e0; g=[]; cp=[trip(e)]
    for _ in range(3):
        e,s=step(e); g.append(int(s)); cp.append(trip(e))
    assert e==e0
    return tuple(g), cp
cnt=Counter(); cntm=Counter(); cnt4=Counter()
for e in R:
    t=trip(e)
    if t==COPY[1]:
        g,cp=orbit_shifts(e); cnt[g]+=1
        assert [c for c in cp[:3]]==[COPY[1],COPY[2],COPY[3]]
    if t==tuple(-x for x in COPY[1]):
        g,cp=orbit_shifts(e); cntm[g]+=1
    if t==COPY[4]:
        g,cp=orbit_shifts(e); cnt4[g]+=1
print("matter copy1 start, per-step shifts (hop1->2, 2->3, 3->1):",dict(cnt))
print("mirror:",dict(cntm)); print("copy4:",dict(cnt4))
out['S1']={'matter':{str(k):v for k,v in cnt.items()},'mirror':{str(k):v for k,v in cntm.items()},'copy4':{str(k):v for k,v in cnt4.items()}}
gM=list(cnt)[0]; gMir=list(cntm)[0]
# ---- S2: the operator on (copy, frame ring N)
def build(g,N,shift_sign=1):
    # state index c*N+f; hop c->c+1 (mod 3) with frame shift g[c]
    U=np.zeros((3*N,3*N),dtype=complex)
    for c in range(3):
        for f in range(N):
            U[((c+1)%3)*N+(f+shift_sign*g[c])%N, c*N+f]=1
    return U
def event(c,g,N,sgn=1):
    # event on the pair (c, c+1): (Z + T + T^+)/sqrt2 on 2N dims
    Z=np.zeros((3*N,3*N),dtype=complex); T=np.zeros_like(Z)
    for f in range(N):
        Z[c*N+f,c*N+f]=1; Z[((c+1)%3)*N+f,((c+1)%3)*N+f]=-1
        T[((c+1)%3)*N+(f+sgn*g[c])%N, c*N+f]=1
    return (Z+T+T.conj().T)/np.sqrt(2), Z, T
def brannen(delta): 
    return np.sort([1+np.sqrt(2)*np.cos(delta+2*np.pi*n/3) for n in range(3)])
res2={}
for N in (12,30,24,7):
    for j in range(N):
        kap=2*np.pi*j/N
        d=0
        U=build(gM,N); M=np.eye(3*N)+(U+U.conj().T)/np.sqrt(2)
        # sector j eigenvalues: project with frame Fourier
        F=np.exp(2j*np.pi*j*np.arange(N)/N)/np.sqrt(N)
        V=np.kron(np.eye(3),F.reshape(N,1))   # 3N x 3
        Ms=V.conj().T@M@V
        ev=np.sort(np.linalg.eigvalsh(Ms))
        # sign convention: U^3 = shift by +1 frame -> phase e^{-i kap} on Fourier mode; spectrum even anyway
        ref=brannen(kap/3)
        d=max(d,np.abs(ev-ref).max())
        res2[(N,j)]=d
print("max deviation of sector spectrum from 1+sqrt2 cos(kappa/3+2pi n/3):",max(res2.values()))
out['S2_spec_dev']=max(res2.values())
# involution and Hermiticity, all gauges
N=12
U=build(gM,N)
inv=0
tot=np.zeros((3*N,3*N),dtype=complex)
for c in range(3):
    H,Z,T=event(c,gM,N); inv=max(inv,np.abs(H@H-(np.eye(3*N)-(np.eye(3*N)-np.diag(np.diag(Z*0+0)))*0)*0 - 0).max()*0)  # placeholder
    # H^2 restricted to the pair subspace
    pair_idx=[c*N+f for f in range(N)]+[((c+1)%3)*N+f for f in range(N)]
    Hp=H[np.ix_(pair_idx,pair_idx)]
    inv=max(inv,np.abs(Hp@Hp-np.eye(2*N)).max())
    tot+=H
print("event involution on its pair (frame shift inside):",inv, " sum of events = (U+U^+)/sqrt2:",np.abs(tot-(U+U.conj().T)/np.sqrt(2)).max(),
      " Hermitian:",np.abs(tot-tot.conj().T).max())
out['S2_involution']=inv
# gauge: all placements of the one frame, and a fractional spread (momentum space)
gauge={}
for g in [(0,1,0),(1,0,0),(0,0,1),(1,1,-1),(2,-1,0)]:
    for j in range(N):
        U=build(g,N); M=np.eye(3*N)+(U+U.conj().T)/np.sqrt(2)
        F=np.exp(2j*np.pi*j*np.arange(N)/N)/np.sqrt(N); V=np.kron(np.eye(3),F.reshape(N,1))
        ev=np.sort(np.linalg.eigvalsh(V.conj().T@M@V))
        gauge[(g,j)]=np.abs(ev-brannen(2*np.pi*j/N/3)).max()
print("gauge (sum g = 1):",max(gauge.values()))
out['S2_gauge']=max(gauge.values())
# non-gaugeable check: sum g = 0 gives kappa-independent spectrum (coboundary)
cob=max(np.abs(np.sort(np.linalg.eigvalsh(
    (lambda U: (V.conj().T@(np.eye(3*N)+(U+U.conj().T)/np.sqrt(2))@V))(build((1,1,-2),N)) ))-brannen(0)).max() for j in range(N)
    for V in [np.kron(np.eye(3),(np.exp(2j*np.pi*j*np.arange(N)/N)/np.sqrt(N)).reshape(N,1))])
print("pitch-0 triple (1,1,-2) (the day's coboundary): spectrum = kappa-independent Brannen(0):",cob)
out['S2_coboundary_dev']=cob
# Q for random delta, mirror reversal, copy 4
rng=np.random.default_rng(1)
qs=[]
for _ in range(1000):
    d=rng.uniform(0,2*np.pi); a=brannen(d); m=a**2
    qs.append((m.sum())/(np.sqrt(m).sum()**2)) 
# Q = (sum m)/(sum sqrt m)^2 with sqrt m = |a|
qs=[]
for _ in range(1000):
    d=rng.uniform(0,2*np.pi); a=np.abs(brannen(d)); qs.append((a**2).sum()/(a.sum()**2))
print("Q over random delta (masses = a^2... sqrt m=|a|): min,max",min(qs),max(qs))
out['Q_range']=[min(qs),max(qs)]
# mirror: pitch -1 -> kappa -> -kappa
Um=build(gMir,N); Mm=np.eye(3*N)+(Um+Um.conj().T)/np.sqrt(2)
j=3; F=np.exp(2j*np.pi*j*np.arange(N)/N)/np.sqrt(N); V=np.kron(np.eye(3),F.reshape(N,1))
Msec=V.conj().T@(np.eye(3*N)+(build(gM,N)+build(gM,N).conj().T)/np.sqrt(2))@V
Mmsec=V.conj().T@Mm@V
Vm=np.kron(np.eye(3),np.conj(F).reshape(N,1))
print("mirror sector j = left sector -j (matrix equality up to basis):",np.abs(V.conj().T@Mm@V - Vm.conj().T@ (np.eye(3*N)+(build(gM,N)+build(gM,N).conj().T)/np.sqrt(2)) @Vm).max())
# copy4: single state per step -1 : U=e^{-i kappa}
k4=[2*np.pi*j/N for j in (1,2,3)]
out['copy4_M']="M4 = 1 + sqrt2 cos(kappa): same as Brannen n with 3x the angle (delta4 = kappa, not kappa/3)"
# ---- S4 the two hands
def sv(K): return np.sort(np.linalg.svd(K,compute_uv=False))
hands={}
for j in (1,3,5):
    kap=2*np.pi*j/N
    F=np.exp(2j*np.pi*j*np.arange(N)/N)/np.sqrt(N); V=np.kron(np.eye(3),F.reshape(N,1))
    UL=build(gM,N); ML=np.eye(3*N)+(UL+UL.conj().T)/np.sqrt(2)
    UR=build(gMir,N); MR=np.eye(3*N)+(UR+UR.conj().T)/np.sqrt(2)   # mirror walker, pitch -1
    # (a) meeting keeps frame label: K = MR ML^+ , restricted to sector j (both preserve sector)
    Ka=V.conj().T@(MR@ML.conj().T)@V
    # (b) meeting reverses frame label: Rf maps f -> -f
    Rf=np.zeros((3*N,3*N))
    for c in range(3):
        for f in range(N): Rf[c*N+(-f)%N, c*N+f]=1
    MRb=Rf@MR@Rf.T      # right hand written in the left's frame labels
    Kb=MRb@ML.conj().T
    # sector for b: left sector j, MRb has same sector j
    Kb_s=V.conj().T@Kb@V
    ref_a=sv(Ka); ref_b=sv(Kb_s)
    hands[j]={'kappa':kap,'a_sv':ref_a.tolist(),'b_sv':ref_b.tolist(),
              'b_vs_M2':float(np.abs(ref_b-np.sort(np.abs(brannen(kap/3))**2)).max())}
    print(f"kappa={kap:.4f}: (a) frame-preserving meeting sv",np.round(ref_a,4)," (b) tick-inverting sv",np.round(ref_b,4),"M^2 sv",np.round(np.sort(np.abs(brannen(kap/3))**2),4))
out['hands']={str(k):v for k,v in hands.items()}
# at kappa=2/3 (momentum space, no ring)
def Mk(kap,sense=1):
    u=np.exp(1j*sense*kap/3); Pm=np.roll(np.eye(3),1,axis=0)
    return np.eye(3)+(u*Pm+np.conj(u)*Pm.T)/np.sqrt(2)
kap=2/3
Ka=Mk(-kap)@Mk(kap).conj().T; Kb=Mk(kap)@Mk(kap).conj().T
sa=sv(Ka); sb=sv(Kb)
print("kappa=2/3 (a) M(-k)M(k): sv",sa,"ratios",sa[1]/sa[0],sa[2]/sa[1],"| (b) MM: sv",sb,"ratios mu/e",sb[1]/sb[0],"tau/mu",sb[2]/sb[1],"Q",(sb.sum())/(np.sqrt(sb).sum()**2) )
out['kappa23']={'a_sv':sa.tolist(),'b_sv':sb.tolist(),'b_ratios':[sb[1]/sb[0],sb[2]/sb[1]]}
Qb=(sb**1).sum()/(np.sqrt(sb).sum()**2); out['kappa23']['Q_b']=Qb
# ---- S5 kappa candidates
best=[]
for Nn in range(2,61):
    for j in range(1,Nn):
        kap=2*np.pi*j/Nn
        for d in (kap/3, kap/3-2*np.pi/3, kap/3+2*np.pi/3):
            best.append((abs(abs(d)-2/9),Nn,j,kap))
best=sorted(set(best))[:5]
print("closest closed frame circle (|delta-2/9|,N,j,kappa):",best)
out['circle_closest']=[list(map(float,b)) for b in best]
# delta mod 2pi/3 for N=24,30 pure j:
# self-consistency kappa = mu
sbv=np.sort(np.abs(brannen(2/9))**2)
print("masses = lambda^2 at delta=2/9:",sbv," with mu=kappa=2/3: phases per frame",(2/3)*sbv)
out['mu_eq_kappa']=((2/3)*sbv).tolist()
# ---- S1 task1 algebra
al,om=1/3,2/3
print("hand chi (run1696) with alpha,omega = 1/3,2/3: v=|a-w|=",abs(al-om)," proper rate 2sqrt(aw)=",2*np.sqrt(al*om)," 4aw+(a-w)^2=",4*al*om+(al-om)**2)
print("ageing share 1/3 reading: gamma=3 v=",np.sqrt(1-1/9),"; chi with rate 1/3 has alpha*omega=",(1/3)**2/4)
out['task1']={'v_hand':abs(al-om),'rate_hand':2*np.sqrt(al*om),'v_if_gamma3':float(np.sqrt(8)/3),'ao_if_rate_third':1/36}
json.dump(out,open('<local-path>','w'),default=str,indent=1)
