# uniform weak E field: A(t) form and phi(x) form, bands tm (theta), wm (omega), qm (triplet)
import sys, time
from lib58 import *
which=sys.argv[1]; form=sys.argv[2]; qE=float(sys.argv[3]) if len(sys.argv)>3 else 0.01
N=80; s=4.0; T=32; snaps=[0,8,16,24,32]
k0=np.array([0.55,0.35,0.2]); e=np.array([1.0,0,0])      # E along x, q=1
psi,k0=packet(N,k0,s,which)
# put the packet 8 cubes behind the centre along its direction of motion (decided after the first moves; here shift -8 along x and -4 along y)
sg=-1 if which in ('tm','wm') else 1
psi=np.roll(psi,(sg*16,sg*8,0),axis=(1,2,3))
n=np.arange(N); X=np.meshgrid(n,n,n,indexing='ij'); xc=[(x-N//2)/2.0 for x in X]   # cube units relative to centre
tag='' if len(sys.argv)<=3 else '_qE'+sys.argv[3]
out={'which':which,'form':form,'qE':qE,'k0':k0.tolist(),'snaps':[]}
def kin_stats(psi,t):
    kx,ky,kz=kgrid(N); c=to_k(psi); kk=np.stack([kx,ky,kz],-1).reshape(-1,3); cf=c.reshape(8,-1).T
    w=(np.abs(cf)**2).sum(1)
    sel=w>1e-7*w.max()
    kin=kk[sel].copy()
    if form=='A': kin=kin+qE*t*e[None]       # A(t)=-E t e ; kin = k - qA
    # fold into (-2pi,2pi]
    vb,ph,err=band_vecs(kin,which)
    wb=np.abs((vb.conj()*cf[sel]).sum(1))**2
    W=w[sel]
    kmean=(W[:,None]*kin).sum(0)/W.sum()
    # predicted group velocity: v = -grad(phase) of the band, packet averaged over band weight
    h=1e-5; g=np.zeros_like(kin)
    for a in range(3):
        d=np.zeros(3); d[a]=h
        g[:,a]=-(band_phase(kin+d,which)-band_phase(kin-d,which))/(2*h)
    vpred=(wb[:,None]*g).sum(0)/wb.sum()
    return dict(kmean=kmean.tolist(),band_weight=float(wb.sum()/W.sum()),vpred=vpred.tolist(),vpred_at_kmean=None)
def circ_centroid(psi):
    rho=(np.abs(psi)**2).sum(0); r=[]
    for a in range(3):
        ax=tuple(i for i in range(3) if i!=a); p=rho.sum(axis=ax); ph=np.exp(2j*np.pi*np.arange(N)/N)
        ang=np.angle((p*ph).sum()); r.append(ang/(2*np.pi)*N/2.0)   # cube units (mod N/2)
    return np.array(r)
c0=circ_centroid(psi)
t0=time.time()
for t in range(T+1):
    if t in snaps:
        st=kin_stats(psi,t); st['t']=t; st['x']=((circ_centroid(psi)-c0+N/4)%(N/2)-N/4).tolist(); out['snaps'].append(st)
        print(which,form,t,st,time.time()-t0,flush=True)
    if t==T: break
    if form=='A':
        A=-qE*t*e; th=[np.full((N,N,N),A[a]/2) for a in range(3)]
        psi=tick(psi,th)
    else:
        phi=-qE*xc[0]          # E = -grad phi = qE e_x ; exp(-i q phi)
        psi=tick(psi,None,phi)
json.dump(out,open(f'<local-path>','w'),indent=1)
