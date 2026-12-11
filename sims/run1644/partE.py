import numpy as np, itertools, json
from lib import *
OUT={}
D=4;q=8;L=16;N=L**D
_,v,rev=links(D)
ps=2*np.pi*np.arange(L)/L
grid=np.array(np.meshgrid(*([ps]*D),indexing='ij')).reshape(D,-1).T   # (N,4) order C
# batched Bloch U(p)
U=np.zeros((N,q,q),complex); S=S8(q)
for l in range(q):
    U[:,rev[l],:]=np.exp(-1j*(grid@v[l]))[:,None]*S[l,:][None,:]
u=np.ones(q)/np.sqrt(q)
K=[np.broadcast_to(u,(N,q)).astype(complex)]
Uh=np.conj(np.transpose(U,(0,2,1)))
for n in range(3): K.append(np.einsum('nij,nj->ni',Uh,K[-1]))
K=np.stack(K,axis=2)     # (N,q,4)
Uk,s,_=np.linalg.svd(K)
r=(s>1e-9*s[:,:1]).sum(1)
OUT['mobile_rank_counts']={int(k):int((r==k).sum()) for k in np.unique(r)}
Pm=np.zeros((N,q,q),complex)
for k in np.unique(r):
    m=r==k; B=Uk[m][:,:,:k]; Pm[m]=np.einsum('nik,njk->nij',B,B.conj())
Pf=np.eye(q)[None]-Pm
def to_hat(psi): return np.fft.fftn(psi,axes=(0,1,2,3)).reshape(N,q)
def weights(psi):
    h=to_hat(psi)
    # Parseval: sum_x |psi|^2 = (1/N) sum_p |hat|^2
    wf=np.einsum('ni,nij,nj->',h.conj(),Pf,h).real/N
    wm=np.einsum('ni,nij,nj->',h.conj(),Pm,h).real/N
    return float(wf),float(wm)
X=np.array(np.meshgrid(*([np.arange(L)]*D),indexing='ij'))
Xc=np.where(X>L//2,X-L,X)
gd0=np.abs(Xc).sum(0)
def step_def(psi,theta):
    out=np.einsum('lm,...m->...l',S,psi)*np.cos(theta)[...,None]-1j*np.sin(theta)[...,None]*psi
    new=np.zeros_like(psi)
    for l in range(q): new[...,rev[l]]=np.roll(out[...,l],shift=tuple(v[l]),axis=tuple(range(D)))
    return new
def part_dist(psi,proj,radius_gd):
    """weight of the projected part (frozen or mobile) within graph distance <= radius of origin"""
    h=to_hat(psi); h2=np.einsum('nij,nj->ni',proj,h).reshape((L,)*D+(q,))
    ph=np.fft.ifftn(h2,axes=(0,1,2,3))
    w=(np.abs(ph)**2).sum(-1)
    return float(w[gd0<=radius_gd].sum()),float(w.sum())
# ---- mobile band packet
p0=np.array([1.1,0.9,0.5,0.35])
w0=np.arccos(np.mean(np.cos(p0)))
vel=np.sin(p0)/(4*np.sin(w0))
OUT['p0']=p0.tolist(); OUT['omega0']=float(w0); OUT['velocity_per_tick']=vel.tolist()
T0=18
start=-np.rint(vel*T0).astype(int)
OUT['start']=start.tolist()
sig=1.8
# band eigenvector
dist=lambda a: np.minimum(np.abs(a),L-np.abs(a))
Xs=Xc-start.reshape(4,1,1,1,1)
Xs=np.where(Xs>L//2,Xs-L,np.where(Xs<-L//2,Xs+L,Xs))
env=np.exp(-(Xs**2).sum(0)/(4*sig**2))   # real-space gaussian amplitude
def prepare(kind):
    # build hat(psi) = G(p) * vector(p), G(p) = FT of env times e^{ip0 x}; do in real space then project in hat space
    base=np.zeros((L,)*D+(q,),complex)
    ph=np.exp(1j*np.tensordot(p0,Xc.astype(float),axes=(0,0)))
    if kind=='mobile':
        # band vector at p0, gauge: <u,v> real>0, eigenvalue e^{-i w}: choose positive-phase eigenvector in mobile subspace
        U0=bloch(p0,4); w,vecs=np.linalg.eig(U0)
        ang=np.angle(w); idx=[i for i in range(q) if abs(abs(np.cos(ang[i]))-1)>1e-6 and abs(w[i]-0)>0.5]
        # mobile eigenvalues: cos = mean cos p0
        idx=[i for i in range(q) if abs(np.cos(ang[i])-np.mean(np.cos(p0)))<1e-7]
        i0=[i for i in idx if ang[i]>0][0]
        vv=vecs[:,i0]; vv=vv*np.conj(np.vdot(u,vv))/abs(np.vdot(u,vv))
        base=env[...,None]*ph[...,None]*vv
    h=to_hat(base)
    if kind=='mobile': h=np.einsum('nij,nj->ni',Pm,h)
    if kind=='frozen':
        rng=np.random.default_rng(2); rv=rng.normal(size=q)+1j*rng.normal(size=q)
        base=np.zeros((L,)*D+(q,),complex)
        base[...]=env[...,None]*rv   # centred at start (we set start 0 for frozen)
        h=to_hat(base); h=np.einsum('nij,nj->ni',Pf,h)
    psi=np.fft.ifftn(h.reshape((L,)*D+(q,)),axes=(0,1,2,3))
    return psi/np.sqrt((np.abs(psi)**2).sum())
psi0=prepare('mobile')
OUT['initial_mobile_weights(frozen,mobile)']=weights(psi0)
for (th0,shape) in [(0.0,'place'),(0.3,'place'),(0.6,'place'),(1.2,'place'),(np.pi/2,'place'),(0.6,'ball2'),(1.2,'ball2')]:
    theta=np.zeros((L,)*D)
    if shape=='place': theta[0,0,0,0]=th0
    else: theta[gd0<=2]=th0
    psi=psi0.copy(); rows=[]
    for t in range(0,46):
        if t in (0,15,25,30,35,40,45):
            wf,wm=weights(psi)
            nf,tf=part_dist(psi,Pf,2)
            rows.append(dict(t=t,frozen=wf,mobile=wm,frozen_near_origin_gd2=nf))
        psi=step_def(psi,theta)
    OUT[f'mobile_packet_defect_theta{th0:.3f}_{shape}']=rows
    print('mobile packet theta',th0,shape,rows[-1],flush=True)
# ---- frozen packet at the defect
# frozen cluster centred at origin shifted by (1,0,0,0)? place the gaussian at origin
env_save=env
for th0 in (0.0,0.3,0.6,1.2):
    Xs=Xc
    env=np.exp(-(Xc**2).sum(0)/(4*sig**2))
    psi0=prepare('frozen')
    theta=np.zeros((L,)*D); theta[0,0,0,0]=th0
    psi=psi0.copy(); rows=[]
    for t in range(0,31):
        if t in (0,1,2,5,10,20,30):
            wf,wm=weights(psi); nm,_=part_dist(psi,Pm,3)
            h=to_hat(psi)
            # mobile weight beyond graph distance 3: mobile part total minus near part
            rows.append(dict(t=t,frozen=wf,mobile=wm,mobile_far_gd_gt3=wm-nm))
        psi=step_def(psi,theta)
    OUT[f'frozen_packet_defect_theta{th0:.3f}']=rows
    print('frozen packet theta',th0,rows[-1],flush=True)
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
