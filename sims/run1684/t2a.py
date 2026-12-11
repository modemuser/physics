import os; os.chdir('<local-path>')
import os; os.environ.setdefault('OMP_NUM_THREADS','2')
import sys; sys.path.insert(0,'<local-path>')
from lib84 import *
import json, time
phi0=float(sys.argv[1]); m=float(sys.argv[2]); N=int(sys.argv[3]); T=int(sys.argv[4]); tau=int(sys.argv[5]); w_edge=float(sys.argv[6]) # edge width in sites (0 sharp)
tag=f"phi{phi0}_m{m}_N{N}_w{w_edge}"
U0=build_U(N,np.full(N,m)).tocsr()
x=np.arange(N)
x1,x2=N//4,3*N//4
if w_edge<=0: h=((x>=x1)&(x<x2)).astype(float)
else: h=0.5*(np.tanh((x-x1)/w_edge)-np.tanh((x-x2)/w_edge))
# free projectors P_+ (eps>0) assembled in real space from k-space eigendecomposition
P=np.zeros((16,16,N),complex)  # P[a,b,d] with d = x-y mod N : (1/N) sum_j P+(q_j)[a,b] e^{i q_j d}
qs=2*np.pi*np.arange(N)/N
Pq=[]
for q in qs:
    ev,V=np.linalg.eig(U0k(q,m)); e=-np.angle(ev)
    # orthonormalise degenerate subspaces
    Tq,Zq=sl.schur(U0k(q,m),output='complex'); e=-np.angle(np.diag(Tq))
    Pq.append(Zq[:,e>0]@Zq[:,e>0].conj().T)
Pq=np.array(Pq)
Pplus=np.zeros((16*N,16*N),complex)
for a in range(16):
    for b in range(16):
        c=np.fft.ifft(Pq[:,a,b])   # (1/N) sum_j P e^{+i q_j d}? ifft gives (1/N) sum_j f_j e^{+2 pi i j d/N}
        d=(x[:,None]-x[None,:])%N
        Pplus[a*N:(a+1)*N,b*N:(b+1)*N]=c[d]
# check
chk=abs(Pplus@Pplus-Pplus).max(); chk2=abs(U0@Pplus-Pplus@U0).max() if False else 0
# sea orbitals
Tt,Zt=sl.schur(U0.toarray(),output='complex'); ee=-np.angle(np.diag(Tt))
Phi=Zt[:,ee<0].copy()
print('P+ idempotent',chk,'orbitals',Phi.shape,flush=True)
# windows: outside region sites, buffered
buf=12
out_sites=[(x2+buf+j)%N for j in range(N-(x2-x1)-2*buf)]
W=np.zeros(N); W[out_sites]=1
# smooth window edges
W=np.convolve(np.r_[W[-3:],W,W[:3]],np.ones(5)/5,'same')[3:-3]
Wd=np.tile(W,16)
def measure(Phi):
    WP=Wd[:,None]*Phi
    ne=np.real(np.trace(WP.conj().T@(Pplus@WP)))
    Pm=np.eye(16*N)-Pplus
    nh=np.real(np.sum(Wd**2*np.real(np.diag(Pm)))-np.trace(WP.conj().T@(Pm@WP)))
    return ne,nh
base=measure(Phi); print('baseline',base,flush=True)
sites=np.tile(x,16)
rec=[]
t0=time.time()
for t in range(T+1):
    if t%10==0 and t>0 or t==T:
        ne,nh=measure(Phi); rec.append((t,ne-base[0],nh-base[1]))
        print(t,round(ne-base[0],4),round(nh-base[1],4),round(time.time()-t0),flush=True)
    s=np.sin(0.5*np.pi*min(1,t/tau))**2 if tau>0 else 1.0
    Phi=U0@Phi
    Phi=Phi*np.exp(-1j*phi0*s*h[sites])[:,None]
json.dump(dict(phi0=phi0,m=m,N=N,w_edge=w_edge,tau=tau,rec=rec),open(f'results_t2a_{tag}.json','w'))
