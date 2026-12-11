from lib58 import *
res={}
rng=np.random.default_rng(3)
# (i) commutant (complex 8x8) of V*(k) for several k
for nk in (1,2,3,5):
    ks=[rng.uniform(-2.5,2.5,3) for _ in range(nk)]
    Ul=[Vst(k).astype(complex) for k in ks]
    Nn,s=nullspace(Ul,Ul,False)
    res[f'commutant_dim_{nk}k']=len(Nn)
# also k-DEPENDENT-free: operators that commute with V(k) at k and with V(-k)-related? skip
# (ii) k-independent projector onto the k=0 +1 sector: leakage commutator
U0=Vst(np.zeros(3)); Pp=(np.eye(8)+U0)/2; res['rank_P+']=int(round(np.trace(Pp).real))
n=np.array([1,2,3.])/np.sqrt(14); com=[]
for eps in (0.01,0.02,0.04,0.08,0.16,0.32):
    V=Vst(eps*n); c=Pp@V-V@Pp; com.append((eps,float(np.linalg.norm(c,2))))
res['commutator_P+_V(k)']=com
# fit exponent
e=np.array(com); res['commutator_exponent']=float(np.polyfit(np.log(e[:,0]),np.log(e[:,1]),1)[0])
# (iii) band-sector gap over the BZ
M=200000; K=rng.uniform(-np.pi,np.pi,(M,3))*np.array([1,1,1])*2   # k in [-2pi,2pi]^3 (period 4pi; spectrum 2pi periodic)
P=np.prod(np.cos(K),1); th=0.5*np.arccos(P); om=np.arccos(np.prod(np.cos(K/2),1))
plus=np.stack([np.zeros(M),om,-om,th,-th],1); minus=np.stack([np.full(M,np.pi),np.pi-th,-(np.pi-th)],1)
gap=np.min(np.abs(np.exp(1j*plus)[:,:,None]-np.exp(1j*minus)[:,None,:]).reshape(M,-1),axis=1)
res['sector_gap_min']=float(gap.min()); res['sector_gap_quantiles']=np.quantile(gap,[0.001,0.01,0.1,0.5]).tolist()
i=np.argmin(gap); res['sector_gap_argmin_k']=K[i].tolist()
# gap as function of |k| for small k
small=np.linalg.norm(K,axis=1)<1.0; res['gap_at_|k|<1_min']=float(gap[small].min()) if small.any() else None
# does the gap close anywhere in |k|_inf<=pi (the first zone for the half-step lattice)?
z1=np.max(np.abs(K),1)<=np.pi; res['gap_first_zone_min']=float(gap[z1].min()); res['gap_first_zone_argmin']=K[z1][np.argmin(gap[z1])].tolist()
# (iv) locality of the sector projector kernel, N=24 grid (k=4 pi m/N), inside the first zone only if gap never closes
N=24; kx,ky,kz=kgrid(N); kk=np.stack([kx,ky,kz],-1).reshape(-1,3)
V=Vstack(kx,ky,kz); ev,vec=np.linalg.eig(V); ph=np.angle(ev)
P_=np.prod(np.cos(kk),1); th=0.5*np.arccos(P_); om=np.arccos(np.prod(np.cos(kk/2),1))
lab=np.stack([np.zeros(len(kk)),om,-om,th,-th],1)
d=np.abs(np.exp(1j*ph)[:,:,None]-np.exp(1j*lab)[:,None,:]).min(2)    # (M,8) distance of each eigenvalue to a plus label
isplus=d<1e-8
Pi=np.einsum('mia,ma,mja->mij',vec,isplus.astype(float),vec.conj())
res['rank_Pi+_all_k']=sorted(set(isplus.sum(1).tolist()))
K3=Pi.reshape(N,N,N,8,8)
ker=np.fft.ifftn(K3,axes=(0,1,2))*1.0       # kernel on grid n
nn=np.arange(N); nn=np.minimum(nn,N-nn)
R=np.sqrt(nn[:,None,None]**2+nn[None,:,None]**2+nn[None,None,:]**2)
kn=np.linalg.norm(ker,axis=(3,4))
prof=[(r,float(kn[(R>=r)&(R<r+1)].max())) for r in range(0,12,1)]
res['projector_kernel_profile']=prof
json.dump(res,open('<local-path>','w'),indent=1); print(json.dumps(res,indent=1))
