import sys, json, numpy as np
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
from lib89 import *
out={}
P=cpl(3).real
def sv(K): return np.sort(np.linalg.svd(K,compute_uv=False))
d=2/9; a=1.0; s=np.cos(d)/np.sqrt(2); c=np.sin(d)/np.sqrt(2)
rows=[]
for psi in [0,np.pi/6,np.pi/4,np.pi/3,np.pi/2,2*np.pi/3,np.pi]:
    K=a*np.eye(3)+(s+np.exp(1j*psi)*c)*P+(s-np.exp(1j*psi)*c)*P.T
    # note: for psi=pi/2 K = a + s(P+P^T) + i c (P-P^T): Hermitian circulant
    sg=sv(K); rows.append({'psi':float(psi),'sv':sg.tolist(),'sv ratios (sorted)':[float(sg[1]/sg[0]) if sg[0]>1e-12 else None,float(sg[2]/sg[1])],'Hermitian?':bool(np.abs(K-K.conj().T).max()<1e-12),'law_dev':law_dev(K)})
out['psi scan (relative phase between the event hop s and the bracket hop c)']=rows
# at psi=pi/2 equals Koide's M?
Kk=a*np.eye(3)+s*(P+P.T)+1j*c*(P-P.T); out['psi=pi/2 K == Mfam(delta)']=float(np.abs(Kk-Mfam(d)).max())
# gauge of block phases: diag(1,i) on hands leaves U0 invariant and rotates W -> iW: sv unchanged
# hexagon holonomy numeric: random xi, Hermitian bipartite hop with phase e^{i xi.h}
from lib70 import *
NC=[h for h in H if CH.electric(h)==0 and tuple(CH.colour(h))==(0,0)]
pairs={}
for e1 in Mp:
    for e2 in Mp:
        h=add(e1,e2)
        if h in NC: pairs[(e1,e2)]=h
rng=np.random.default_rng(3)
# xi in dual basis: phase of root r = sum_i r_i x_i for simple-root coords r and x_i = xi.alpha_i
hol=[]
for t in range(4):
    x=rng.uniform(-3,3,8); ph=lambda r: np.exp(1j*np.dot(r,x))
    nb={}
    for (e1,e2) in pairs: nb.setdefault(e1,[]).append(e2)
    for m in range(0,16,5):
        A_={}; B_={}
        for r in Mp:
            if mem_of[r]==m: A_[copy_of[r]]=r
        pm=[mem_of[e2] for e2 in nb[A_[0]] if copy_of[e2]==1][0]
        for r in Mp:
            if mem_of[r]==pm: B_[copy_of[r]]=r
        # hermitian hop operator W[f_b, a] = phase(h), traverse a0 -> b1 (W) -> a2 (W^dag) -> b0 (W) -> a1 (W^dag) -> b2 (W) -> a0 (W^dag)
        W=lambda a,b: ph(pairs[(a,b)])
        loop=W(A_[0],B_[1])*np.conj(W(A_[2],B_[1]))*W(A_[2],B_[0])*np.conj(W(A_[1],B_[0]))*W(A_[1],B_[2])*np.conj(W(A_[0],B_[2]))
        hol.append(abs(loop-1))
out['hexagon holonomy |loop - 1| for random xi (Hermitian hop with phase e^{i xi.h}), 16 cases']=float(max(hol))
# non-Hermitian variant: same phase both ways (no conjugation): loop = e^{i xi . sum h}
x=rng.uniform(-3,3,8)
out['(for contrast) same-phase-both-ways loop = e^{i xi.2v}: not unitary-hop, not used']=True
# natural xi: Phi = 2 pi ht / N for N in (30,24,60,12)
vs={'(0,1,2)':42,'(0,1,3)':-16,'(0,2,3)':-14,'(1,2,3)':-12}
tab={}
for N in (30,24,60,12,6):
    tab[str(N)]={k:float((2*np.pi*h/N)%(2*np.pi)) for k,h in vs.items()}
out['Phi mod 2pi = 2 pi ht/N']=tab
out['guide flux 3*delta']=3*2/9
# 3 copies: no J in M_3(R); R^3 = 1 + plane: J on plane = Kt/sqrt3
Kt=P-P.T; out['Kt^2 + 3 on plane perp (1,1,1): Kt^3 + 3Kt']=float(np.abs(Kt@Kt@Kt+3*Kt).max())
# R^4 with Z3: J commuting with P (1+1+plane): eigenvalue set of complex P-modes
P4=np.zeros((4,4)); P4[:3,:3]=P; P4[3,3]=1
out['J commuting with P4 (R^4): complex dim of P-eigenspaces: 1 (x2 real -> one complex), omega (plane -> one complex)']='by hand: J forces omega and omega-bar into one complex line; only two complex modes (1, omega), not three'
json.dump(out,open('e_results.json','w'),indent=1,default=str)
for k,v in out.items(): print(k,v)
