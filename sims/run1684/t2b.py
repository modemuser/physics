import os; os.chdir('<local-path>')
import os; os.environ.setdefault('OMP_NUM_THREADS','2')
import sys; sys.path.insert(0,'<local-path>')
from lib84 import *
import json
def sweep(m,Nt,nq=48,frac=1.0):
    eps=2*np.pi*frac/Nt; res=[]
    for q0 in (np.arange(nq)+0.5)*2*np.pi/nq:
        Tq,Zq=sl.schur(U0k(q0,m),output='complex'); e=-np.angle(np.diag(Tq))
        Phi=Zq[:,e<0]
        for t in range(Nt):
            Phi=U0k(q0-eps*(t+0.5),m)@Phi
        Tq,Zq=sl.schur(U0k(q0-eps*Nt,m),output='complex'); e=-np.angle(np.diag(Tq))
        Pp=Zq[:,e>0]; n=np.linalg.norm(Pp.conj().T@Phi)**2
        res.append(n)
    return eps,np.array(res)
out={}
for m in (0.25,0.5):
    for Nt in (3200,1600,800,400,200,100,50):
        eps,r=sweep(m,Nt)
        P=np.exp(-np.pi*m**2/eps)
        out[f'm{m}_Nt{Nt}']=dict(eps=eps,n_mean=float(r.mean()),n_min=float(r.min()),n_max=float(r.max()),P_LZ=float(P),ratio=float(r.mean()/P))
        print(m,Nt,'eps %.4f'%eps,'n_exc/mode mean %.4e (min %.2e max %.2e)'%(r.mean(),r.min(),r.max()),'P_LZ %.4e'%P,'ratio %.3f'%(r.mean()/P),flush=True)
json.dump(out,open('results_t2b.json','w'),indent=1)
