import sys
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import numpy as np, sympy as sp, pickle, itertools
import pairlib as PL
from sixlib import UP, x, q, Yw, T3w, Qw, T3Rw, BLw, R as Rat
NAME=pickle.load(open('<local-path>','rb'))
f=lambda M: np.array(M.tolist(),dtype=float)
Uc={e:f(M) for e,M in PL.coeffs(PL.U).items()}      # 8 coefficient matrices (monomials in c_a / s_a)
K=f(PL.K); Z=f(PL.Zh)
print("K^2=-1:",np.allclose(K@K,-np.eye(16))," ZK+KZ=0:",np.allclose(Z@K+K@Z,0), " [Z,U_e]=0:",all(np.allclose(Z@u-u@Z,0) for u in Uc.values()))
XS=[x(v) for v in UP]; idx={xx:i for i,xx in enumerate(XS)}
P=np.zeros((16,16))
for xx in XS:
    p=tuple([-a for a in xx[:4]]+[xx[4]]); P[idx[p],idx[xx]]=1
chi=np.diag([1.0 if (xx[3]-xx[4])!=0 else -1.0 for xx in XS])      # C2 hand: +1 left (weak doublet), -1 right
print("P^2=1:",np.allclose(P@P,np.eye(16))," P chi P = -chi:",np.allclose(P@chi@P,-chi))
I16=np.eye(16)
KP=np.kron(K,P); Zc=np.kron(Z,I16); Xc=np.kron(np.eye(16),chi)
Sproj=(np.eye(256)+Zc@Xc)/2          # projector onto Z (x) chi = +1 (the hand of the walk = the hand of the label)
print("rank S:",round(np.trace(Sproj)))
def Wm(cm,sm,k=None,e_only=None):
    """list of the 8 coefficient matrices M_e = (cos m - sin m K(x)P)(U_e (x) 1)"""
    return {e:(cm*np.eye(256)-sm*KP)@np.kron(u,I16) for e,u in Uc.items()}
def comm_norm(X,Ms):
    return max(np.abs((X@M-M@X)@Sproj).max() for M in Ms.values())
print("S invariant under every M_e:",all(np.allclose(M@Sproj,Sproj@M@Sproj) or np.allclose(Sproj@M@Sproj,M@Sproj) for M in Wm(0.8,0.6).values()) )
masses={'generic cos=4/5':(0.8,0.6),'m=0':(1.0,0.0),'cos m=0':(0.0,1.0),'cos=5/13':(5/13,12/13)}
# ---- diagonal label charges
def diag_op(w,conj=True):
    d=np.array([float(q(w,xx)) for xx in XS]); D=np.diag(d)
    return np.kron(Z,D) if conj else np.kron(np.eye(16),D)
print("\n== diagonal charges: ||[Q_phys, W] Pi_S|| at four masses   (conj: right label read as conjugate: Z (x) D ; naive: 1 (x) D)")
charges={'Y':Yw,'T3L':T3w,'T3R':T3Rw,'T3V=T3L+T3R':[a+b for a,b in zip(T3w,T3Rw)],'B-L':BLw,'Q':Qw,'x4=T3R-T3L':[0,0,0,0,1],
         'colour H3':[1,-1,0,0,0],'colour H8':[1,1,-2,0,0],'x0':[1,0,0,0,0]}
for nm,w in charges.items():
    row=[]
    for mn,(cm,sm) in masses.items():
        Ms=Wm(cm,sm)
        row.append("%.1e / %.1e"%(comm_norm(diag_op(w,True),Ms),comm_norm(diag_op(w,False),Ms)))
    print(f"{nm:14s}",row)
# ---- all diagonal D (16 unknowns) in the conj reading and naive: nullspace at generic m
def nullspace_diag(conj,cm,sm):
    Ms=Wm(cm,sm); cols=[]
    for j in range(16):
        D=np.zeros((16,16)); D[j,j]=1
        X=np.kron(Z,D) if conj else np.kron(np.eye(16),D)
        cols.append(np.concatenate([((X@M-M@X)@Sproj).ravel() for M in Ms.values()]))
    A=np.array(cols).T
    G=A.T@A; w,V=np.linalg.eigh(G); ns=V[:,w<1e-10].T
    return ns.shape[0], ns
for conj in (True,False):
    for mn,(cm,sm) in masses.items():
        d,ns=nullspace_diag(conj,cm,sm)
        print("diagonal label operators commuting with the tick, conj=%s, %s: dim %d"%(conj,mn,d))
d,ns=nullspace_diag(True,0.8,0.6)
# check that these are D(Pv)=-D(v)
ok=all(np.allclose([vec[i]+vec[j] for i in range(16) for j in range(16) if P[j,i]==1],0) for vec in ns)
print("conj nullspace == {D: D(Pv)=-D(v)}:",ok)
np.save('<local-path>',P)
