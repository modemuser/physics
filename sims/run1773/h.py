import sys
sys.path.insert(0,'<local-path>')
import numpy as np, itertools, pickle
from sixlib import UP, x, q, Yw, T3w, Qw, T3Rw, BLw
w=np.load('<local-path>')
K=w['K']; Z=w['Z']; Uc={k:w[k] for k in w.files if k.startswith('U')}
P=np.load('<local-path>')
XS=[x(v) for v in UP]; idx={xx:i for i,xx in enumerate(XS)}
chi=np.diag([1.0 if (xx[3]-xx[4])!=0 else -1.0 for xx in XS])
I16=np.eye(16); I256=np.eye(256)
Zc=np.kron(Z,I16); Xc=np.kron(I16,chi); Sp=(I256+Zc@Xc)/2; KP=np.kron(K,P)
PL_=(np.eye(16)+Z)/2; PR_=(np.eye(16)-Z)/2
def flip34(xx): return (xx[0],xx[1],xx[2],-xx[3],-xx[4])
def gens(kind):
    """su(2) generators on the 16 left-field labels: kind 'L' (x3x4<0 doublets) or 'R' (x3x4>0 doublets)"""
    Tp=np.zeros((16,16),complex); Tz=np.zeros((16,16),complex)
    for xx in XS:
        i=idx[xx]
        if kind=='L' and xx[3]*xx[4]<0:
            Tz[i,i]=(xx[3]-xx[4])/2
            if xx[3]<0: Tp[idx[flip34(xx)],i]=1     # (-,+) -> (+,-)
        if kind=='R' and xx[3]*xx[4]>0:
            Tz[i,i]=(xx[3]+xx[4])/2
            if xx[3]<0: Tp[idx[flip34(xx)],i]=1     # (-,-) -> (+,+)
    Tm=Tp.conj().T
    return [(Tp+Tm)/2,(Tp-Tm)/(2j),Tz]
GL=gens('L'); GR=gens('R')
def comm(A,B): return A@B-B@A
for nm,G in (('L',GL),('R',GR)):
    print("su(2)_%s closes:"%nm, np.allclose(comm(G[0],G[1]),1j*G[2]), np.allclose(comm(G[1],G[2]),1j*G[0]), np.allclose(comm(G[2],G[0]),1j*G[1]))
print("[L,R]=0:",all(np.allclose(comm(a,b),0) for a in GL for b in GR))
def phys(G):   # physical action on S: left sector as G, right sector (conjugate labels) as -G^*
    return np.kron(PL_,G)-np.kron(PR_,G.conj())
masses={'generic cos=4/5':(0.8,0.6),'cos m=0':(0.0,1.0),'cos=5/13':(5/13,12/13)}
def Wm(cm,sm): return [(cm*I256-sm*KP)@np.kron(u,I16) for u in Uc.values()]
def cn(X,Ms): return max(np.abs((X@M-M@X)@Sp).max() for M in Ms)
print("\n||[X,W] Pi_S|| (max over the 8 coefficient matrices)")
ops={}
for a,nm in enumerate('xyz'):
    ops['weak T%s_L (left only)'%nm]=phys(GL[a])
    ops['T%s_R (right only)'%nm]=phys(GR[a])
    ops['custodial T%s_V = L+R'%nm]=phys(GL[a]+GR[a])
    ops['T%s_L - T%s_R twisted'%(nm,nm)]=phys(GL[a]-GR[a])
for nm,X in ops.items():
    print(f"{nm:30s}",["%.2e"%cn(X,Wm(*m)) for m in masses.values()])
# does P map the L generators onto the (conjugate) R generators?  P T_L P vs -T_R^*:
for a,nm in enumerate('xyz'):
    print("P T%s_L P == %s T%s_R^*?"%(nm,'-',nm), np.allclose(P@GL[a]@P, -GR[a].conj()), " ==  +T_R^*?",np.allclose(P@GL[a]@P, GR[a].conj()), "== +T_R",np.allclose(P@GL[a]@P,GR[a]), "==-T_R",np.allclose(P@GL[a]@P,-GR[a]))
# --- two-orbit model: commutant dimension
orb=[]; seen=set()
for i,xx in enumerate(XS):
    j=int(np.argmax(P[:,i]))
    if i not in seen: orb.append((i,j)); seen|={i,j}
print("\norbits {v,Pv}:",[(  pickle.load(open('<local-path>','rb'))[UP[i]], pickle.load(open('<local-path>','rb'))[UP[j]]) for i,j in orb])
def commutant_dim(label_idx,cm,sm,ks):
    # restrict to label subspace spanned by label_idx (P-closed), and to S
    L=np.zeros((256,0)); 
    cols=[]
    for a in range(16):
        for l in label_idx:
            e=np.zeros(256); e[a*16+l]=1; cols.append(e)
    B=np.array(cols).T                       # 256 x (16*len)
    # S inside:
    Q_,_=np.linalg.qr(Sp@B); 
    ev,V=np.linalg.eigh(B.T@Sp@B)            # basis of S within the span
    Bs=B@V[:,ev>0.5]
    Ms=[Bs.T@(cm*I256-sm*KP)@np.kron(u,I16)@Bs for u in Uc.values()]
    n=Bs.shape[1]
    rows=[]
    for M in Ms:
        rows.append(np.kron(np.eye(n),M.T)-np.kron(M,np.eye(n)))
    A=np.vstack(rows); G=A.T@A; w_=np.linalg.eigvalsh(G)
    return n,(w_<1e-9).sum()
for m,(cm,sm) in masses.items():
    li=[orb[0][0],orb[0][1],orb[1][0],orb[1][1]]
    print("two orbits (4 labels): dim S =%d, commutant dim = %d   [%s]"%(*commutant_dim(li,cm,sm,None),m))

print("\n== (b) kept elements inside span of the six su(2)_L, su(2)_R generators (conj physical action), generic m and cos m=0")
basis=[phys(g) for g in GL]+[phys(g) for g in GR]
for m,(cm,sm) in masses.items():
    Ms=Wm(cm,sm)
    cols=[np.concatenate([((X@M-M@X)@Sp).ravel() for M in Ms]) for X in basis]
    A=np.array(cols).T; ev=np.linalg.eigvalsh((A.conj().T@A).real)
    print(m,"kept dimension in the 6-dim span:",(ev<1e-9).sum())
print("== (a) diagonal Z(x)D and 1(x)D on the full 256 space (no hand projection): nullspace dims")
Spsave=Sp
def nulldim(conj,cm,sm,proj):
    Ms=Wm(cm,sm); cols=[]
    for j in range(16):
        D=np.zeros((16,16)); D[j,j]=1
        X=np.kron(Z,D) if conj else np.kron(I16,D)
        cols.append(np.concatenate([((X@M-M@X)@proj).ravel() for M in Ms]))
    A=np.array(cols).T; return (np.linalg.eigvalsh(A.T@A)<1e-10).sum()
Sm=(I256-Zc@Xc)/2
for nm,pr in (('S  (Z chi=+1)',Sp),('S\' (Z chi=-1)',Sm),('full 256',I256)):
    print(nm,[ (c,nulldim(c,0.8,0.6,pr)) for c in (True,False)])
print("== (c) the walk's own second factor R_a on the plain pair walk (16 numbers)")
sys.path.insert(0,'<local-path>'); import pairlib as PL
f=lambda M: np.array(M.tolist(),dtype=float)
Rq=[f(r) for r in PL.Rq]; Lq=[f(l) for l in PL.Lq]
def D2(A,B):
    M=np.zeros((8,8)); M[:4,:4]=A; M[4:,4:]=B; return M
Z0=np.zeros((8,8))
cands={'R_x on left hand only':np.block([[D2(Rq[0],Rq[0]),Z0],[Z0,Z0]]),'R_x on right hand only':np.block([[Z0,Z0],[Z0,D2(Rq[0],Rq[0])]]),
       'R_x on both hands':np.block([[D2(Rq[0],Rq[0]),Z0],[Z0,D2(Rq[0],Rq[0])]]),'L_x (spin) both hands':np.block([[D2(Lq[0],Lq[0]),Z0],[Z0,D2(Lq[0],Lq[0])]])}
for m,(cm,sm) in masses.items():
    Ws=[(cm*np.eye(16)-sm*K)@u for u in Uc.values()]
    print(m,{nm:"%.2e"%max(np.abs(X@Wk-Wk@X).max() for Wk in Ws) for nm,X in cands.items()})
print("eigenvalues of i R_x/..: multiplicities of R_x=+-i on the 16 numbers:",np.round(np.sort(np.linalg.eigvals(cands['R_x on both hands']).imag),3)[[0,7,8,15]])
