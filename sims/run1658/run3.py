# uniform weak B field (symmetric gauge A=(B/2)(-y,x,0)), packet of a band, orbit, helicity
import sys, time
from lib58 import *
which=sys.argv[1]; qB=float(sys.argv[2]); T=int(sys.argv[3]) if len(sys.argv)>3 else 64
N=int(sys.argv[4]) if len(sys.argv)>4 else 80; s=float(sys.argv[5]) if len(sys.argv)>5 else 4.0; snap=2
k0=np.array([0.55,0.35,0.0])
psi,k0=packet(N,k0,s,which)
n=np.arange(N)
x1=(n-N//2)/2.0     # cube units, site positions
def links(qB):
    X,Y=np.meshgrid(x1,x1,indexing='ij')
    thx=-qB*(Y)/4.0*np.ones((N,N,N))[...]*0; 
    # build 3D arrays
    Y3=np.broadcast_to(x1[None,:,None],(N,N,N)); X3=np.broadcast_to(x1[:,None,None],(N,N,N))
    thx=-qB*Y3/4.0                       # x-link at (n,n+ex): A_x(mid)=-(B/2) y ; theta=q A *(1/2 cube step): -qB y/4
    thy=qB*(X3+0.25)/4.0                 # y-link: A_y=(B/2) x_mid, x of the y-link is the site x (no shift along y): x_mid=x
    thy=qB*X3/4.0
    return [thx.astype(float),thy.astype(float),np.zeros((N,N,N))]
th=links(qB) if qB!=0 else None
SL=np.zeros((3,8,8),complex)
for a in range(3): SL[a]=np.kron(np.eye(2),1j*L[a]/2)
def helic(psi):
    return np.array([np.einsum('is,ij,js->',psi.reshape(8,-1).conj(),SL[a],psi.reshape(8,-1)).real for a in range(3)])
Xc=np.meshgrid(x1,x1,x1,indexing='ij')
def cen(psi):
    rho=(np.abs(psi)**2).sum(0); return np.array([(rho*x).sum() for x in Xc])
tg='' if N==80 else '_N'+str(N)
out={'which':which,'qB':qB,'k0':k0.tolist(),'s':s,'t':[],'x':[],'S':[],'norm':[]}
t0=time.time()
for t in range(T+1):
    if t%snap==0:
        out['t'].append(t); out['x'].append(cen(psi).tolist()); out['S'].append(helic(psi).tolist()); out['norm'].append(float((np.abs(psi)**2).sum()))
    if t==T: break
    psi=tick(psi,th)
# final band weight with kinetic momentum k - qA(x_c)
xcn=np.array(out['x'][-1]); A=np.array([-qB/2*xcn[1],qB/2*xcn[0],0.0])
kx,ky,kz=kgrid(N); c=to_k(psi); kk=np.stack([kx,ky,kz],-1).reshape(-1,3); cf=c.reshape(8,-1).T
w=(np.abs(cf)**2).sum(1); sel=w>1e-7*w.max(); kin=kk[sel]-A[None]
vb,ph,err=band_vecs(kin,which); wb=np.abs((vb.conj()*cf[sel]).sum(1))**2
out['band_weight_final']=float(wb.sum()/w[sel].sum())
V8=Vstack(kin[:,0],kin[:,1],kin[:,2]); ev8,vec8=np.linalg.eig(V8); ph8=np.angle(ev8)
P8=np.prod(np.cos(kin),axis=1); th8=0.5*np.arccos(np.clip(P8,-1,1)); om8=np.arccos(np.prod(np.cos(kin/2),axis=1))
labs={'tp':th8,'tm':-th8,'wp':om8,'wm':-om8,'qp':np.pi-th8,'qm':-(np.pi-th8),'pi':np.full(len(kin),np.pi),'zero':np.zeros(len(kin))}
cfk=cf[sel]; lw={}
amp=np.einsum('mji,mj->mi',vec8.conj(),cfk)       # coefficients on each eigvec
for nme,tg in labs.items():
    d=np.abs(np.exp(1j*ph8)-np.exp(1j*tg)[:,None]); m=(d<1e-6)
    lw[nme]=float((np.abs(amp)**2*m).sum()/w[sel].sum())
out['label_weights_final']=lw
# canonical k weights at t=0 for the semiclassical ensemble
psi0,_=packet(N,k0,s,which); c0=to_k(psi0).reshape(8,-1).T; w0=(np.abs(c0)**2).sum(1); sel0=w0>1e-7*w0.max()
out['k0_modes']=kk[sel0].tolist(); out['k0_w']=w0[sel0].tolist()
json.dump(out,open(f'<local-path>','w'))
print('done',time.time()-t0,out['band_weight_final'])
