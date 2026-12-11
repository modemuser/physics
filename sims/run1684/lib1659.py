import numpy as np, itertools, pickle, json
from scipy.linalg import expm
np.set_printoptions(precision=5,suppress=True,linewidth=170)
def qmul(p,q):
    a0,a1,a2,a3=p; b0,b1,b2,b3=q
    return np.array([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
E4=np.eye(4)
def Lm(q): return np.array([qmul(q,E4[:,j]) for j in range(4)]).T
def Rm(q): return np.array([qmul(E4[:,j],q) for j in range(4)]).T
L=[Lm(E4[:,a+1]) for a in range(3)]; R=[Rm(E4[:,a+1]) for a in range(3)]
S8=np.ones((8,8))/4-np.eye(8)
Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(4))
Z4=np.zeros((4,4))
def blk(A,B): return np.block([[A,Z4],[Z4,B]])
def F(a,k,G): return np.cos(k/2)*np.eye(4)-np.sin(k/2)*G[a]
def A_(k,G): return F(2,k[2],G)@F(1,k[1],G)@F(0,k[0],G)
def B_(k,G): return F(0,k[0],G)@F(1,k[1],G)@F(2,k[2],G)
def VL(k): k=np.asarray(k,float); return Rev@blk(A_(k,L),B_(k,L))@S8
def VR(k): k=np.asarray(k,float); return Rev@blk(A_(k,R),B_(k,R))@S8
def theta(k): return 0.5*np.arccos(np.clip(np.prod(np.cos(k)),-1,1))
def oms(k): return np.arccos(np.clip(np.prod(np.cos(np.asarray(k)/2)),-1,1))
def nrm(X):
    X=X/np.linalg.norm(X)*np.sqrt(8); i=np.argmax(np.abs(X)); X=X*np.exp(-1j*np.angle(X.flat[i])); return X.real
res=pickle.load(open('<local-path>','rb'))
T1=nrm(res[('+','Vinv',False)][0]); T2=nrm(res[('-','V',False)][0])
def cmpset(p,q):
    p=np.exp(1j*np.asarray(p)); q=np.exp(1j*np.asarray(q)); used=set(); m=0
    for x in p:
        d=[abs(x-y) if i not in used else 9 for i,y in enumerate(q)]; i=int(np.argmin(d)); used.add(i); m=max(m,d[i])
    return m
def phs(M): return np.angle(np.linalg.eigvals(M))
def bandlabels(k):
    """eigenphases of V_L(k) by name"""
    k=np.asarray(k,float); th=theta(k); w=oms(k)
    return {'zero':0.0,'pi':np.pi,'ws+':w,'ws-':-w,'th+':th,'th-':-th,'q+':np.pi-th,'q-':-(np.pi-th)}

# ---------- first-order generators and spin-1/2 sector at k=0 -------------
def gens(Vf,h=1e-6):
    V0=Vf(np.zeros(3)); w,v=np.linalg.eig(V0)
    idx=[i for i in range(8) if abs(w[i]-1)<1e-8]
    Q,_=np.linalg.qr(v[:,idx]); G=[]
    for a in range(3):
        e=np.zeros(3); e[a]=h
        dV=(Vf(e)-Vf(-e))/(2*h); g=Q.conj().T@dV@Q/1j; G.append((g+g.conj().T)/2)
    cas=sum(g@g for g in G); ww,vv=np.linalg.eigh(cas); sub=vv[:,ww>0.5]
    G4=[sub.conj().T@g@sub for g in G]
    comm=G4[0]@G4[1]-G4[1]@G4[0]; sgn=1 if abs(comm-1j*G4[2]).max()<1e-5 else (-1 if abs(comm+1j*G4[2]).max()<1e-5 else 0)
    Q4=Q@sub
    J=[sgn*Q4@g@Q4.conj().T for g in G4]
    return J,Q4,sgn
JL,QL,sgnL=gens(VL); JR,QR,sgnR=gens(VR)
def chi(name,p):
    p=np.asarray(p,float)
    if name=='L': return VL(p),JL,QL
    if name=='R': return VR(p),JR,QR
    if name=='Lb': return np.conj(VL(-p)),[-np.conj(j) for j in JL],np.conj(QL)
    if name=='Rb': return np.conj(VR(-p)),[-np.conj(j) for j in JR],np.conj(QR)
def spin12_states(name,p):
    """the 4 spin-1/2 band eigenvectors of V(p): dict label->(phase,vec,weight in spin-1/2 sector)"""
    V,J,Q=chi(name,p); ev,vec=np.linalg.eig(V); ph=np.angle(ev)
    th=theta(p); w=oms(p); out={}
    tg={'w-':-w,'w+':w,'t-':-th,'t+':th}   # label by PHASE sign (energy = -phase); 'w-' = positive energy
    used=set()
    # handle near-degenerate (th,w) : take exact subspace by phase closest
    for lab,t in tg.items():
        d=[abs(np.exp(1j*q)-np.exp(1j*t)) if i not in used else 9 for i,q in enumerate(ph)]
        i=int(np.argmin(d)); used.add(i); v=vec[:,i]; v=v/np.linalg.norm(v)
        out[lab]=(ph[i],v,float(np.linalg.norm(Q.conj().T@v)**2),d[i])
    return out

# --- from run1657/lib2.py (copied) ---
Z=np.zeros((8,8))
def U0(k): return np.block([[VL(k),Z],[Z,VR(k)]])
def swapW(W):
    return np.block([[Z,W.conj().T],[W,Z]]).astype(complex)
def Mm(X,m):
    return np.cos(m)*np.eye(16)-1j*np.sin(m)*X
def Um(k,X,m): return Mm(X,m)@U0(k)
