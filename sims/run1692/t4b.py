from lib92 import *
import t4_alltrn as T
np.set_printoptions(precision=6,suppress=True,linewidth=170)
f=lambda k: np.arccos(np.prod(np.cos(np.asarray(k))))
def E(q,s): return np.arccos(np.prod(np.cos(q))-s*np.prod(np.sin(q)))
res={}
for n,lam,sc in ((1,0.5,'S8'),(2,0.25,'uniform')):
    U,G,A=T.make_tick(n,'b',lam,sc)
    for k in (np.array([.3,-.7,1.1]),np.array([.5,.5,.5]),np.array([0,0,1.2]),np.array([.1,.2,.3])):
        ph=np.sort(np.angle(np.linalg.eigvals(U(k))))
        top=ph[(ph>0)&(ph<np.pi/2)]; top=top[-1:] if len(top) else top
        # top band = largest positive phase below pi/2
        m=2**n
        c1=m*E(lam*k/2*1,1)  # forward top state phase
        c2=m*E(lam*k/2*1,-1)
        print('n',n,'k',k,'top band',ph[(ph>0.0)&(ph<1.57)][-1], ' hands ',c1,c2,'mean',(c1+c2)/2,' omega_s',f(k/2),'f/2',f(k)/2)
        # evenness
        print('     even under k->-k:',np.abs(np.sort(np.angle(np.linalg.eigvals(U(-k))))-ph).max())
