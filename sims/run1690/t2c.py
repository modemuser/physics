import os
os.environ['OMP_NUM_THREADS']='2'
import numpy as np, json
from scipy.linalg import schur
# 1D net: 4 labels, hops +1/2 (0,1), -1/2 (2,3); Rev: 0<->2, 1<->3; S4=(2/4)J-1 ; U=Rev D S4 (massless exact: cos w = cos(k/2))
t=np.array([1,1,-1,-1]); S4=np.ones((4,4))/2-np.eye(4); Rev=np.zeros((4,4)); 
for i in range(4): Rev[(i+2)%4,i]=1
def U(k): return Rev@np.diag(np.exp(1j*k*t/2))@S4
N=800; qs=-2*np.pi+4*np.pi*(np.arange(N)+0.5)/N
I16=np.eye(16); SW=np.zeros((16,16))
for a in range(4):
    for b in range(4): SW[a*4+b,b*4+a]=1
S16=np.ones((16,16))/8-I16
sqSW=(1+1j)/2*I16+(1-1j)/2*SW
# symmetric reflection on Sym (10) with flat u, identity on Alt
idx=[(i,j) for i in range(4) for j in range(i,4)]
Sb=np.zeros((16,10))
for n,(i,j) in enumerate(idx):
    if i==j: Sb[i*4+i,n]=1
    else: Sb[i*4+j,n]=Sb[j*4+i,n]=1/np.sqrt(2)
u=np.ones(10)/np.sqrt(10); Ssym=Sb@(2*np.outer(u,u)-np.eye(10))@Sb.T+(I16-Sb@Sb.T)
gates={'SWAP':SW,'sqrtSWAP':sqSW,'pairS16':S16,'sym10flat_alt1':Ssym,'sign-1':-I16}
for K in [0.4,1.0]:
    mus=np.zeros((N,16),complex); Vs=np.zeros((N,16,16),complex)
    for i,q in enumerate(qs):
        A=U(K/2+q).astype(complex); B=U(K/2-q).astype(complex)
        TA,ZA=schur(A,output='complex'); TB,ZB=schur(B,output='complex')
        Vs[i]=np.kron(ZA,ZB); mus[i]=np.kron(np.diag(TA),np.diag(TB))
    Vflat=Vs.transpose(1,0,2).reshape(16,N*16); Vc=Vs.conj().transpose(0,2,1).reshape(N*16,16)
    res={}
    for eps in [0.04,0.015]:
        phis=np.linspace(-np.pi,np.pi,721)[:-1]; rows={g:[] for g in list(gates)+['free']}
        for ph in phis:
            z=(1-eps)*np.exp(1j*ph); w=(1/(mus-z)).reshape(N*16); Pi=(Vflat*w[None,:])@Vc/N
            dens=lambda Pg: float(np.real(16+2*np.trace(z*Pg)))/16
            rows['free'].append(dens(Pi))
            for g,G in gates.items():
                Dl=G.conj().T-I16; Pg=Pi@np.linalg.solve(I16-z*Dl@Pi,G.conj().T); rows[g].append(dens(Pg))
        res[eps]=(phis,rows)
    ph=res[0.04][0]; print('K',K,'c K =',K/2,' free pair thresholds: 2 w(K/2)=',K/2)
    for g in ['free']+list(gates):
        a=np.array(res[0.04][1][g]); b=np.array(res[0.015][1][g]); pk=[(round(float(ph[i]),3),round(float(a[i]),1),round(float(b[i]),1)) for i in range(len(ph)) if b[i]/max(a[i],1e-9)>1.8 and b[i]>1.5]
        print('  ',g,pk[:14])
