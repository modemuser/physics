# run 1699 task A, 1D (exactness): two walkers on the 1D massless net (4 labels, hops +-1/2, omega = k/2 exactly), total momentum K,
# gates with hop at contact r=0, neighbouring places r=+-1/2 (one link), r=+-1 (two links).
import os
os.environ['OMP_NUM_THREADS']='2'
import numpy as np, json, sys
from scipy.linalg import schur
t=np.array([1,1,-1,-1]); S4=np.ones((4,4))/2-np.eye(4); Rev=np.zeros((4,4))
for i in range(4): Rev[(i+2)%4,i]=1
def U(k): return Rev@np.diag(np.exp(1j*k*t/2))@S4
N=1200; qs=-2*np.pi+4*np.pi*(np.arange(N)+0.5)/N
I16=np.eye(16); SW=np.zeros((16,16))
for a in range(4):
    for b in range(4): SW[a*4+b,b*4+a]=1
sqSW=(1+1j)/2*I16+(1-1j)/2*SW
S16=np.ones((16,16))/8-I16; S4S4=np.kron(S4,S4)
regions={'C0':[0.0],'N1':[0.5,-0.5],'C0N1':[0.0,0.5,-0.5],'N2':[1.0,-1.0],'C0N1N2':[0.0,0.5,-0.5,1.0,-1.0]}
out={}
for K in [0.2,0.4,0.8,1.2]:
    mus=np.zeros((N,16),complex); Vs=np.zeros((N,16,16),complex)
    for i,q in enumerate(qs):
        A=U(K/2+q).astype(complex); B=U(K/2-q).astype(complex)
        TA,ZA=schur(A,output='complex'); TB,ZB=schur(B,output='complex')
        Vs[i]=np.kron(ZA,ZB); mus[i]=np.kron(np.diag(TA),np.diag(TB))
    for rn,R in regions.items():
        nR=len(R); Rm=np.array(R); dr=(Rm[:,None]-Rm[None,:]).reshape(-1); PH=np.exp(1j*np.outer(dr,qs))
        IR=np.eye(nR); IRR=np.eye(nR*16)
        Pr=np.zeros((nR,nR))
        for a,r in enumerate(R):
            for b,r2 in enumerate(R):
                if abs(r+r2)<1e-9: Pr[b,a]=1
        G={'SWAPlab':np.kron(IR,SW),'sqrtSWAPlab':np.kron(IR,sqSW),'HOP':np.kron(Pr,I16),'sqrtHOP':(1+1j)/2*IRR+(1-1j)/2*np.kron(Pr,I16),
           'S16':np.kron(IR,S16),'S4xS4':np.kron(IR,S4S4),'sign-1':-IRR,'HOPthenS16':np.kron(IR,S16)@np.kron(Pr,I16)}
        if rn=='C0':
            for g in ['HOP','sqrtHOP','HOPthenS16']: G.pop(g)
        G={k:v.astype(complex) for k,v in G.items()}
        phis=np.linspace(-np.pi,np.pi,1441)[:-1]
        res={g:{0.04:[],0.015:[]} for g in ['free']+list(G)}
        for e in [0.04,0.015]:
            for ph in phis:
                z=(1-e)*np.exp(1j*ph); w=1/(mus-z)
                W=np.matmul(Vs*w[:,None,:],Vs.conj().transpose(0,2,1))
                Pi=(PH@W.reshape(N,256)/N).reshape(nR,nR,16,16).transpose(0,2,1,3).reshape(nR*16,nR*16)
                nn=nR*16
                res['free'][e].append(float(np.real(nn+2*z*np.trace(Pi)))/nn)
                for g,Gm in G.items():
                    Dl=Gm.conj().T-IRR; Pg=Pi@np.linalg.solve(IRR-z*Dl@Pi,Gm.conj().T)
                    res[g][e].append(float(np.real(nn+2*z*np.trace(Pg)))/nn)
        for g in res:
            a=np.array(res[g][0.04]); b=np.array(res[g][0.015])
            pk=[round(float(phis[i]),3) for i in range(len(phis)) if b[i]/max(a[i],1e-9)>1.8 and b[i]>1.5]
            # group neighbouring grid points
            grp=[]
            for p in pk:
                if grp and abs(p-grp[-1][-1])<0.02: grp[-1].append(p)
                else: grp.append([p])
            out['%s|%s|K%.1f'%(rn,g,K)]=[round(float(np.mean(x)),3) for x in grp]
        print('K',K,rn,'done',flush=True)
json.dump(out,open('<local-path>','w'))
for k,v in out.items(): print(k,v)
