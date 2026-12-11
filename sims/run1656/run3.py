import sys, json, itertools
sys.path.insert(0,'<local-path>')
from lib56 import *
np.set_printoptions(precision=3,suppress=True,linewidth=200)
OUT={}
I4=np.eye(4)
w=np.array([.5,.5,.5,.5]); wi=np.array([.5,-.5,-.5,-.5])
P=Lm(w)@Rm(wi)
M=[1j*L[a] for a in range(3)]; S=[1j*R[a] for a in range(3)]
Ea_=[M[a]@S[a] for a in range(3)]
OUT['E_a=M_aS_a err']=max(abs(Ea_[a]-Ea[a]).max() for a in range(3))
# facts about P = Ad(w)
Lw=Lm(w); Rw=Rm(w)
OUT['L_w^3=-1 err']=float(abs(np.linalg.matrix_power(Lw,3)+I4).max()); OUT['R_w^3=-1 err']=float(abs(np.linalg.matrix_power(Rw,3)+I4).max())
OUT['P^3=1 err']=float(abs(np.linalg.matrix_power(P,3)-I4).max()); OUT['P order (smallest m)']=[m for m in range(1,13) if abs(np.linalg.matrix_power(P,m)-I4).max()<1e-12][0]
OUT['P links permutation']=np.round(P).astype(int).tolist()
OUT['P M_a P^-1 = M_{a+1}']=max(abs(P@M[a]@P.T-M[(a+1)%3]).max() for a in range(3))
OUT['P S_a P^-1 = S_{a+1}']=max(abs(P@S[a]@P.T-S[(a+1)%3]).max() for a in range(3))
OUT['P E_a P^-1 = E_{a+1}']=max(abs(P@Ea[a]@P.T-Ea[(a+1)%3]).max() for a in range(3))
# Pauli classes
names=['1','x','y','z']; Ms=[I4]+M; Ss=[I4]+S
paulis={}
for i in range(4):
    for j in range(4):
        if i==0 and j==0: continue
        paulis['M%s*S%s'%(names[i],names[j]) if i and j else ('M'+names[i] if i else 'S'+names[j])]=Ms[i]@Ss[j]
def classify(X):
    """X is a (phase times) Pauli word; return (name, phase)"""
    for n,Pm in paulis.items():
        c=np.trace(Pm.conj().T@X)/4
        if abs(abs(c)-1)<1e-9: return n,complex(np.round(c,6))
    return None,None
def table(Y,keys):
    t={}
    for n in keys:
        nm,ph=classify(Y@paulis[n]@Y.conj().T); t[n]=(nm,str(np.round(ph,3)) if nm else None)
    return t
Wcn=lambda a,b: 0.5*(I4+M[b])+0.5*(I4-M[b])@S[a]
W=Wcn(0,2); Wa=[Wcn(a,(a+2)%3) for a in range(3)]
OUT['W E_a W^dag = M_a']=max(abs(Wa[a]@Ea[a]@Wa[a].conj().T-M[a]).max() for a in range(3))
OUT['P W_a P^-1 = W_{a+1}']=max(abs(P@Wa[a]@P.T-Wa[(a+1)%3]).max() for a in range(3))
Q=W.conj().T@P.T@W
OUT['Q^3-1']=float(abs(np.linalg.matrix_power(Q,3)-I4).max()); OUT['Q entries moduli']=sorted(set(np.round(abs(Q).flatten(),6).tolist())); OUT['Q entry values x2']=sorted(set(np.round(2*Q.flatten(),3).tolist()),key=lambda z:(z.real,z.imag))
OUT['Q eig/(2pi)']=np.round(np.angle(np.linalg.eigvals(Q))/(2*np.pi),4).tolist()
keysE=['Mx','My','Mz','Sx','Sy','Sz']+['M%s*S%s'%(a,a) for a in 'xyz']
OUT['table_Q_on_M_S_E (Q X Q^dag)']={k:v for k,v in table(Q,keysE).items()}
OUT['table_P_on_M_S_E (P X P^dag)']={k:v for k,v in table(P,keysE).items()}
OUT['table_W_on_M_S_E']={k:v for k,v in table(W,keysE).items()}
# also in the original names: L_a=-iM_a, R_a=-iS_a, E_a = M_aS_a
# permutation of 15 Pauli classes by Q and P
allk=list(paulis.keys())
def perm(Y):
    return {k:table(Y,[k])[k][0] for k in allk}
pQ=perm(Q); pP=perm(P)
def cycles(p):
    seen=set();cyc=[]
    for k in p:
        if k in seen: continue
        c=[k];seen.add(k);x=p[k]
        while x!=k: c.append(x);seen.add(x);x=p[x]
        cyc.append(c)
    return cyc
OUT['cycles_P']=cycles(pP); OUT['cycles_Q']=cycles(pQ)
OUT['cycle type P']=sorted(len(c) for c in cycles(pP)); OUT['cycle type Q']=sorted(len(c) for c in cycles(pQ))
# --- Clifford group generation (mod phase) as 4x4 matrices
Hd=np.array([[1,1],[1,-1]])/np.sqrt(2); Sg=np.diag([1,1j]); I2=np.eye(2)
gens=[np.kron(Hd,I2),np.kron(I2,Hd),np.kron(Sg,I2),np.kron(I2,Sg),np.array([[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]],complex)]
# to relate to M,S we need the physical identification: M_a ~ sigma_a x 1, S_a ~ 1 x sigma_a via a unitary B. find B: B M_x B^dag = X1, B M_z B^dag = Z1 (M_y=-i M_z M_x? fix by relations), S likewise.
# build B from the common eigenbasis: B^dag maps computational basis to joint eigenvectors of (M_z, S_z).
Mz_,Sz_=M[2],S[2]
# joint eigenbasis of Mz,Sz
ev,V=np.linalg.eigh(Mz_+3*Sz_)   # distinct values
order=np.argsort(-np.round(ev,6))  # +1,+1 -> first
# eigenvalues: Mz+3Sz: (1,1)=4,(−1,1)=2,(1,−1)=−2,(−1,−1)=−4 ; computational basis |m s> with m,s in (0,1)-> (+,-)
Vb=V[:,np.argsort(-ev)]            # columns ordered 4,2,-2,-4 : (m,s)=(+,+),(-,+),(+,-),(-,-)
# computational index  (m,s): 00:(+,+),01:(+,-),10:(-,+),11:(-,-)
Bdag=Vb[:,[0,2,1,3]]
# fix phases so that Mx acts as X1 : <-s|Mx|+s> =1
def fixphase(Bd):
    Bd=Bd.copy()
    for s in (0,1):
        a=Bd[:,s]; b=Bd[:,2+s]
        c=a.conj()@M[0]@b            # <(+,s)|Mx|(-,s)> want 1
        Bd[:,2+s]=b*np.conj(c)/abs(c)
    # Sx: <(m,+)|Sx|(m,-)> =1
    for m in (0,1):
        a=Bd[:,2*m]; b=Bd[:,2*m+1]
        c=a.conj()@S[0]@b
        Bd[:,2*m+1]=b*np.conj(c)/abs(c)
    return Bd
Bdag=fixphase(Bdag); Bq=Bdag.conj().T
X1=np.kron(np.array([[0,1],[1,0]]),I2); Z1=np.kron(np.diag([1,-1]),I2); X2=np.kron(I2,np.array([[0,1],[1,0]])); Z2=np.kron(I2,np.diag([1,-1]))
Y1=np.kron(np.array([[0,-1j],[1j,0]]),I2); Y2=np.kron(I2,np.array([[0,-1j],[1j,0]]))
OUT['B: M_x->X1, M_z->Z1, S_x->X2, S_z->Z2 err']=float(max(abs(Bq@M[0]@Bdag-X1).max(),abs(Bq@M[2]@Bdag-Z1).max(),abs(Bq@S[0]@Bdag-X2).max(),abs(Bq@S[2]@Bdag-Z2).max()))
OUT['B: M_y->Y1, S_y->Y2 err (hand check)']=float(max(abs(Bq@M[1]@Bdag-Y1).max(),abs(Bq@M[1]@Bdag+Y1).max()))
OUT['M_y=+Y1?']=bool(abs(Bq@M[1]@Bdag-Y1).max()<1e-9); OUT['S_y=+Y2?']=bool(abs(Bq@S[1]@Bdag-Y2).max()<1e-9)
# Clifford group mod phase by BFS, keyed by rounded matrix with phase normalised
def norm(Xm):
    i=np.argmax(abs(Xm.flatten())>1e-9); ph=Xm.flatten()[i]/abs(Xm.flatten()[i]); return Xm/ph
def key(Xm):
    return tuple(np.round(norm(Xm).flatten()*8).astype(complex).view(float).astype(int).tolist()) if False else tuple(np.round(norm(Xm).flatten(),5).view(float).tolist())
seen={key(np.eye(4,dtype=complex)):np.eye(4,dtype=complex)}; frontier=[np.eye(4,dtype=complex)]
while frontier:
    nf=[]
    for Xm in frontier:
        for g in gens:
            Y=norm(g@Xm); k=key(Y)
            if k not in seen: seen[k]=Y; nf.append(Y)
    frontier=nf
Cl=np.array(list(seen.values())); OUT['|Clifford mod phase|']=len(Cl)
# conjugate to physical frame: C_phys = Bdag Cl Bq
Cp=np.einsum('ij,njk,kl->nil',Bdag,Cl,Bq)
# which phys elements W' satisfy W' E_x W'^dag = M_x exactly, G commute with M_x exactly, h commute with E_x exactly
def conjtest(Cs,A,Bm):  # X A X^dag == Bm
    return np.array([abs(X@A@X.conj().T-Bm).max()<1e-8 for X in Cs])
Gs=Cp[conjtest(Cp,M[0],M[0])]; Hs=Cp[conjtest(Cp,Ea[0],Ea[0])]
OUT['|G in Clifford commuting with M_x|']=len(Gs); OUT['|h in Clifford commuting with E_x|']=len(Hs)
# all Clifford W' with W' E_x W'^dag = M_x
Wset=Cp[conjtest(Cp,Ea[0],M[0])]
OUT['|Clifford W with W E_x W^dag=M_x (mod phase)|']=len(Wset)
OUT['W (controlled-gate, run 1654 shift 2) in Clifford']=bool(any(abs(norm(X)-norm(W)).max()<1e-8 for X in Wset))
Qs={}
for Wp in Wset:
    Qp=Wp.conj().T@P.T@Wp
    Qs[tuple(np.round(Qp.flatten(),5).view(float).tolist())]=Qp
Qa=np.array(list(Qs.values())); OUT['distinct Q = W^dag P^-1 W over Clifford W']=len(Qa)
def nnz(X): return int((abs(X)>1e-9).sum())
nn=np.array([nnz(X) for X in Qa]); OUT['nnz histogram of those Q']=dict(zip(*[x.tolist() for x in np.unique(nn,return_counts=True)]))
isreal=np.array([abs(X.imag).max()<1e-9 for X in Qa]); OUT['number real Q']=int(isreal.sum())
had=np.array([np.allclose(abs(X),0.5,atol=1e-9) for X in Qa]); OUT['number complex-Hadamard Q (all |entries| = 1/2)']=int(had.sum())
mono=np.array([nn_==4 for nn_ in nn]); OUT['number monomial Q']=int(mono.sum())
# does the Pauli-permutation table of Q' depend on W'?  count distinct tables
tabs={}
for Qp in Qa:
    key_=tuple(table(Qp,allk)[k][0] for k in allk); tabs[key_]=tabs.get(key_,0)+1
OUT['distinct Pauli-permutation tables of Q (mod signs)']=len(tabs)
# class counting: how many W' mod (G on the left, h on the right) classes -> distinct Q mod (conj by H_E)?
# --- continuous gauge: random U(2)xU(2) elements
rng=np.random.default_rng(4)
def randU(n):
    Z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); q,r=np.linalg.qr(Z); return q@np.diag(np.diag(r)/abs(np.diag(r)))
def proj_comm(A):   # random unitary commuting with Hermitian involution A (eigenspaces +-1)
    w_,v_=np.linalg.eigh(A); Up=v_[:,w_>0]; Um=v_[:,w_<0]
    return Up@randU(2)@Up.conj().T+Um@randU(2)@Um.conj().T
spec_ok=0; qs=[]; mx_dev=0
for _ in range(20):
    G=proj_comm(M[0]); h=proj_comm(Ea[0]); Wp=G@W@h
    okc=abs(Wp@Ea[0]@Wp.conj().T-M[0]).max()
    Wp_a=[P**0@None if False else None]*3
    Wp_a=[np.linalg.matrix_power(P,a)@Wp@np.linalg.matrix_power(P.T,a) for a in range(3)]
    # check F_a = W_a D_a W_a^dag with D_a=exp(i k_a E_a/2) for random k
    k=rng.uniform(-2,2,3)
    Af=np.eye(4,dtype=complex)
    for a in (0,1,2):
        Da=np.diag(np.exp(1j*k[a]*np.diag(Ea[a])/2)); Af=Wp_a[a]@Da@Wp_a[a].conj().T@Af
    mx_dev=max(mx_dev,abs(Af-prod_order(k,(0,1,2))).max(),okc)
    Qp=Wp.conj().T@P.T@Wp; qs.append(Qp)
OUT['random continuous gauge: max defect of W E W^dag=M and of A_f=prod W_a D_a W_a^dag']=float(mx_dev)
OUT['random gauge Q: |Q^3-1|']=max(float(abs(np.linalg.matrix_power(q,3)-I4).max()) for q in qs)
OUT['random gauge Q: nnz range']=[min(nnz(q) for q in qs),max(nnz(q) for q in qs)]
OUT['random gauge Q: distance between two random Q (fro)']=float(np.linalg.norm(qs[0]-qs[1]))
# dimension of the gauge orbit of Q: rank of the map (G,h) -> Q  at W (tangent space)
def paramQ(x):
    # x: 16 real params: 8 for G (two U(2) Lie algebras), 8 for h
    def herm(xs): 
        Hm=np.array([[xs[0],xs[2]+1j*xs[3]],[xs[2]-1j*xs[3],xs[1]]]); return Hm
    w1,v1=np.linalg.eigh(M[0]); Up=v1[:,w1>0];Um=v1[:,w1<0]
    HG=Up@herm(x[0:4])@Up.conj().T+Um@herm(x[4:8])@Um.conj().T
    w2,v2=np.linalg.eigh(Ea[0]); Vp=v2[:,w2>0];Vm=v2[:,w2<0]
    Hh=Vp@herm(x[8:12])@Vp.conj().T+Vm@herm(x[12:16])@Vm.conj().T
    from scipy.linalg import expm as ex
    Wp=ex(1j*HG)@W@ex(1j*Hh); Qp=Wp.conj().T@P.T@Wp
    return np.concatenate([Qp.real.flatten(),Qp.imag.flatten()])
x0=np.zeros(16); J=np.array([(paramQ(x0+1e-6*e)-paramQ(x0-1e-6*e))/2e-6 for e in np.eye(16)])
sv=np.linalg.svd(J,compute_uv=False); OUT['dimension of the continuous family of Q (rank of the gauge map at W)']=int((sv>1e-6).sum()); OUT['gauge parameters']=16
# dimension of full conj orbit of P^-1 in U(4): 16 - dim centraliser(1,1,w,w^2)=16-6=10
OUT['dim conj orbit of P^-1 in U(4)']=10
# --- the spectrum of V* does not depend on the gauge (V* itself does not); cube form check: three identical thirds with random gauge
mx=0
for _ in range(10):
    G=proj_comm(M[0]); h=proj_comm(Ea[0]); Wp=G@W@h; Qp=Wp.conj().T@P.T@Wp
    k=rng.uniform(-2,2,3)
    Dx=lambda kk: np.diag(np.exp(1j*kk*np.diag(Ea[0])/2))
    # A_f = W_z D_z W_z^dag ... with identical thirds: = P^2 W [ (D(k_z) Q)(D(k_y) Q)(D(k_x)) ... ] check against prod_order
    Af=P@P@Wp@(Dx(k[2])@Qp@Dx(k[1])@Qp@Dx(k[0]))@Wp.conj().T
    # derive: F_a = P^a W D(k_a) W^dag P^-a ; Af = P^2 W D_z W^dag P^-2 P W D_y W^dag P^-1 W D_x W^dag = P^2 W D_z (W^dag P^-1 W) D_y (W^dag P^-1 W) D_x W^dag
    mx=max(mx,abs(Af-prod_order(k,(0,1,2))).max())
OUT['identical thirds A_f = P^2 W (D Q)(D Q) D W^dag, random gauge, max err']=float(mx)
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
for k_,v_ in OUT.items(): print(k_,':',v_)
