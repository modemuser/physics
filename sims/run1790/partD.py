import numpy as np, json, sys
from itertools import product
from scipy.optimize import minimize
from tower import *
from renou import *
rng=np.random.default_rng(7)
res={}
# ---- the tower's source state on two walkers: psi = (e0 x f0 + e1 x f1)/sqrt2, e1 = J_L e0 (walker 1, left hand),
#      f1 = J_R f0 (walker 2, right hand), as in BellOnThePair.bell_on_the_pair.  Real tensor product R^8 x R^8.
e0=np.zeros(8); e0[0]=1
def pair_state(J1,J2):
    e1=J1@e0; f1=J2@e0
    return (np.outer(e0,e0)+np.outer(e1,f1))/np.sqrt(2)     # coefficient matrix psi[i,j]
psi=pair_state(JL,JR)
print("tower pair: (J_L x 1 + 1 x J_R) psi = 0:",np.allclose(JL@psi+psi@JR.T,0))
# ---- Option C: one central i for every walker (complexify the whole multi-walker field once).
Y_L=1j*JL; Y_R=1j*JR      # i J, hermitian since J real antisymmetric
for nm,Y in [("L",Y_L),("R",Y_R)]:
    print(f" Y_{nm}=iJ hermitian:",np.allclose(Y,Y.conj().T)," Y^2=1:",np.allclose(Y@Y,np.eye(8)))
def corr(psi,Aop,Bop): return np.real(np.vdot(psi.reshape(-1),(np.kron(Aop,Bop)@psi.reshape(-1).astype(complex))))
print(" correlations of the tower pair under the central i: ZZ",corr(psi,Zfb,Zfb),
      " XX",corr(psi,JL@Zfb,JR@Zfb)," YY",corr(psi,Y_L,Y_R))
# network: source 1 = (A: left, B1: right), source 2 = (B2: left, C: right)
PA=[Zfb.astype(complex),(JL@Zfb).astype(complex),Y_L]     # Alice: Z, X=JZ, Y=iJ  (left hand)
PB1=[Zfb,JR@Zfb,Y_R]; PB2=[Zfb,JL@Zfb,Y_L]
PC=[Zfb.astype(complex),(JR@Zfb).astype(complex),Y_R]      # Charlie (right hand)
Cobs=[]
for (p,q) in PAIRS: Cobs += [(PC[p]+PC[q])/np.sqrt(2),(PC[p]-PC[q])/np.sqrt(2)]
# Bob: Bell measurement on B1 (right-hand walker of source 1) and B2 (left-hand walker of source 2),
# built from the tower's own pair state: |beta_b> = (P_X^{b1} P_Z^{b2} x 1) |psi'> with psi' the pair (B1,B2),
# in the rebit planes; complete it by the projector onto the rest (assigned to outcome 0; it carries no weight).
psiB=(np.outer(e0,e0)+np.outer(JR@e0,JL@e0))/np.sqrt(2)   # B1 right, B2 left
def bell_proj(PB1):
    Pis=[]
    for (b1,b2) in BS:
        Op=np.linalg.matrix_power(PB1[1],b1)@np.linalg.matrix_power(PB1[0],b2)
        v=(Op@psiB).reshape(-1).astype(complex); Pis.append(np.outer(v,v.conj()))
    rest=np.eye(64)-sum(Pis); Pis[0]=Pis[0]+rest
    return Pis
PiB=bell_proj(PB1)
TC=Tval(psi.astype(complex),psi.astype(complex),PA,Cobs,PiB)
print("Option C (central i, tower's pair, Z, JZ, iJ, Bell measurement from the tower's pair):",TC,"  6 sqrt2 =",6*np.sqrt(2))
res['C_central_i']=TC
# ---- Option R0: the records as they stand: real, tower pair, tower analysers A(a)=cos2a Z+sin2a JZ only.
def AnL(a): return np.cos(2*a)*Zfb+np.sin(2*a)*JL@Zfb
def AnR(a): return np.cos(2*a)*Zfb+np.sin(2*a)*JR@Zfb
PiR=[p.real for p in bell_proj([Zfb,JR@Zfb,None])]   # real Bell measurement (all four real Bell states are real)
def T_R0(x):
    A=[AnL(t) for t in x[:3]]; C=[AnR(t) for t in x[3:]]
    return Tval(psi,psi,A,C,PiR)
best=-1
for _ in range(300):
    r=minimize(lambda x:-T_R0(x),rng.uniform(0,np.pi,9),method='BFGS')
    best=max(best,-r.fun)
print("Option R0 (records as written: real pair, analysers A(a) only, real Bell measurement): max T =",best)
res['R0_tower_analysers']=best
# ---- Option R1: real tower pairs fixed, ALL real measurements (see-saw over measurements only).
# The state lives on the rebit planes; compress to them (a POVM's compression is a POVM; Naimark).
basA=np.array([e0,JL@e0]).T; basC=np.array([e0,JR@e0]).T
psi2=basA.T@psi@basC   # 2x2 coefficient matrix
print(" compressed pair:",np.round(psi2,6))
bR1=-1
for ranks in [None,[1,1,1,1]]:
    for _ in range(40):
        v,_s=seesaw((2,2,2,2),rng,cplx=False,rounds=400,fix_states=(psi2,psi2),ranks=ranks)
        bR1=max(bR1,v)
# also on full 8-dim with projective measurements (a few restarts; Bob 64-dim)
for _ in range(4):
    v,_s=seesaw((8,8,8,8),rng,cplx=False,rounds=150,fix_states=(psi,psi),bob_iters=10)
    bR1=max(bR1,v)
print("Option R1 (real tower pairs, all real measurements, see-saw): best T =",bR1)
res['R1_real_all_measurements']=bR1
# ---- Option R': one i per walker. Walker space R^8 x R^2, K_w = 1 x eps. Each source emits in its own identified
#      sector K_A = K_B1 (resp. K_B2 = K_C); the two sources are independent (real tensor product).
eps=np.array([[0,-1.],[1,0]])
u0=np.array([1.,0]); u1=np.array([0,1.])
ii=(np.outer(u0,u0)-np.outer(u1,u1))/np.sqrt(2)          # image of the complex number 1 in C (x)_C C inside R^2 x R^2
# compressed rebit plane per walker: 2 (plane) x 2 (i-rebit) = 4 real dims; index (plane, irebit)
psiP=np.einsum('ij,kl->ikjl',psi2,ii).reshape(4,4)
K=np.kron(np.eye(2),eps)
print(" R' state in identified sector (K x 1 - 1 x K) psi = 0:",np.allclose(K@psiP-psiP@K.T,0))
bRp=-1
for ranks in [None,[2,2,6,6],[1,3,5,7]]:
    for _ in range(25):
        v,_s=seesaw((4,4,4,4),rng,cplx=False,rounds=400,fix_states=(psiP,psiP),ranks=ranks)
        bRp=max(bRp,v)
print("Option R' (one i per walker, sources identified within, independent across): best T =",bRp)
res['Rprime_per_walker_i']=bRp
# Same R' but with the i's of all four walkers identified (the Bob projector restricted to K_B1 = K_B2 sector and
# the complex Bell measurement): this is complex QM in real dress; evaluate the natural strategy.
def realify(M):  # complex d x d -> real 2d x 2d acting on (plane, irebit)
    return np.kron(M.real,np.eye(2))+np.kron(M.imag,eps)
Z2=np.diag([1.,-1]); X2=np.array([[0,1.],[1,0]]); Y2=np.array([[0,-1j],[1j,0]])
A_=[realify(Z2.astype(complex)),realify(X2.astype(complex)),realify(Y2)]
C_=[]
for (p,q) in PAIRS: C_ += [(A_[p]+A_[q])/np.sqrt(2),(A_[p]-A_[q])/np.sqrt(2)]
# Bob, complex Bell basis realified on the K_B1 = K_B2 sector, plus the K_B1 = -K_B2 sector (8 real dims) split evenly
def realvec(v):  # complex vector in C^2 x C^2 (index b1, b2) -> real in (plane1, ir1, plane2, ir2) in sector K1=K2
    return (np.einsum('ab,cd->acbd',v.real.reshape(2,2),ii)+np.einsum('ab,cd->acbd',v.imag.reshape(2,2),
            (np.outer(u0,u1)+np.outer(u1,u0))/np.sqrt(2))).reshape(-1)
phi=np.eye(2)/np.sqrt(2)
Pis=[]
for (b1,b2) in BS:
    v=(np.kron(np.linalg.matrix_power(X2,b1)@np.linalg.matrix_power(Z2,b2),np.eye(2))@phi.reshape(4)).astype(complex)
    w1=realvec(v); w2=realvec(1j*v)
    Pis.append(np.outer(w1,w1)+np.outer(w2,w2))
S=sum(Pis); print(" Bob's sector projector rank:",round(np.trace(S)))
KB1=np.kron(K,np.eye(4)); KB2=np.kron(np.eye(4),K)
print(" the sector is K_B1 = K_B2:",np.allclose(KB1@S,KB2@S))
rest=np.eye(16)-S
Tsec=Tval(psiP,psiP,A_,C_,[Pis[0]+rest]+Pis[1:])
print(" R' natural complex strategy (rest of Bob's space to one outcome):",Tsec)
# best assignment of the other sector: see-saw over Bob only, with Alice and Charlie fixed to the complex strategy
bb=-1
for ranks in [None,[2,2,6,6],[3,3,5,5]]:
    for _ in range(20):
        v,_s=seesaw((4,4,4,4),rng,cplx=False,rounds=300,fix_states=(psiP,psiP),fix_obs={'A','C'},ranks=ranks)
        bb=max(bb,v)
res['Rprime_natural']=Tsec
print(" R' with Alice, Charlie complex-strategy, Bob any real projective (see-saw):",bb)
# check fix_obs uses given A, C: it initialises random; so do it explicitly
res['Rprime_bob_only']=bb
json.dump(res,open('D_results.json','w'),indent=1)
