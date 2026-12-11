import os; os.chdir('<local-path>')
os.environ.setdefault('OMP_NUM_THREADS','2')
import sys; sys.path.insert(0,'<local-path>')
from lib84 import *
import json
N=16; m=0.25
U=build_U(N,np.full(N,m)).toarray()
T2i=np.linalg.inv(T2)
Pcomp=np.block([[np.zeros((8,8)),T2i],[T2,np.zeros((8,8))]])
for refl in ('x->-x','x->-x+1','x->-x-1'):
    sh={'x->-x':0,'x->-x+1':1,'x->-x-1':-1}[refl]
    R=np.zeros((N,N))
    for x in range(N): R[(-x+sh)%N,x]=1
    Pop=np.kron(Pcomp,R)      # index comp*N+x : kron(comp, site)
    print(refl,'[Pop,U]',abs(Pop@U-U@Pop).max(),' Pop X Pop^-1 - X',abs(Pop@np.kron(X16,np.eye(N))@Pop.conj().T-np.kron(X16,np.eye(N))).max(),' Pop^2-1',abs(Pop@Pop-np.eye(16*N)).max())

# ---- vertex pair state and parity ----
from t4b import setup, make_K, evolve
import scipy.linalg as sl
N=16
U,Zt,eps=setup(N,m); Vp=Zt[:,eps>0]; Vm=Zt[:,eps<0]; Pp=Vp@Vp.conj().T; Pm=Vm@Vm.conj().T
R=np.zeros((N,N))
for x in range(N): R[(-x)%N,x]=1
Pop=np.kron(Pcomp,R)
x=np.arange(N)
# vertex state V(a,b) = sum_x X_x[a,b] projected to (particle, hole)
V=np.zeros((16*N,16*N),complex)
for xx in range(N):
    idx=[c*N+xx for c in range(16)]; V[np.ix_(idx,idx)]+=X16
V=Pp@V@Pm
parV=np.linalg.norm(Pop@V@Pop.conj().T-V)/np.linalg.norm(V)
print('vertex pair state V: |V|^2',np.linalg.norm(V)**2,' P V P^dag = V ?  rel diff',parV)
# momentum-zero (L,antiR) pair at +q and its parity image
def modes_q(q):
    Tq,Zq=sl.schur(U0k(q,m),output='complex'); e=-np.angle(np.diag(Tq)); return Zq[:,e>0],Zq[:,e<0]
q0=2*np.pi*3/N
def best(Vs,sel):
    Pr=np.zeros((16,16)); Pr[sel,sel]=1; M=Vs.conj().T@Pr@Vs; w,v=np.linalg.eigh(M); return Vs@v[:,-1]
Pq,Mq=modes_q(q0); p=best(Pq,np.arange(8)); h=best(Mq,np.arange(8,16))
orb=lambda v:(v[:,None]*np.exp(1j*q0*x)[None,:]).reshape(16*N)/np.sqrt(N)
A=Pp@np.outer(orb(p),orb(h).conj())@Pm; A/=np.linalg.norm(A)
Bp=Pop@A@Pop.conj().T                      # parity image
ovl=lambda a,b: np.vdot(a.reshape(-1),b.reshape(-1))
print('<A|Bp> (should be ~0: different momenta)',abs(ovl(A,Bp)))
E_=(A+Bp); E_/=np.linalg.norm(E_); O_=(A-Bp); O_/=np.linalg.norm(O_)
Vn=V/np.linalg.norm(V)
res=dict(vertex_norm2=float(np.linalg.norm(V)**2),parity_even_residual=float(parV),
   overlap_V_A=float(abs(ovl(Vn,A))),overlap_V_Bp=float(abs(ovl(Vn,Bp))),overlap_V_even=float(abs(ovl(Vn,E_))),overlap_V_odd=float(abs(ovl(Vn,O_))),
   A_L_antiR_class='(L-like particle, R-like hole) at +q; Bp = its P image: (R-like, L-like) at -q')
print(res)
# annihilation term only (rank one) acting on even / odd: time evolution under free tick + rank-one vertex kick, probability of A -> Bp
K1=lambda Psi: Pp@(V*0+sum((lambda idx,B:(np.pad(np.zeros((0,0)),0) if False else 0))(0,0) for _ in [0])) if False else None
# full TDA run from A with the vertex (X) and measure parity content
Wd=X16
K=make_K(N,[Wd],Pp,Pm)
for g in (0.05,0.15,0.3):
    Psi=A.copy(); 
    probs=[]
    for t in range(1,121):
        Psi=U@Psi@U.conj().T
        term=Psi; acc=Psi.copy()
        for n in range(1,9): term=(-1j*g/n)*K(term); acc=acc+term
        Psi=acc
        if t%20==0: probs.append((t,float(abs(ovl(A,Psi))**2),float(abs(ovl(Bp,Psi))**2),float(abs(ovl(E_,Psi))**2),float(abs(ovl(O_,Psi))**2)))
    print('g',g,probs)
    res[f'dyn_g{g}']=probs
json.dump(res,open('results_t5.json','w'),indent=1)
