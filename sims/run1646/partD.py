"""run1646 part D: E5, the live test. 8-link S_th walk on the BCC torus (primitive indices, L=64). Body = Gaussian packet (sigma cubes) with ALL weight on the forward
links (the superposition of the two mobile rest states: it bounces). Per tick, at each place, the weight turned between forward-moving and backward-moving by the scatter
is dF_x = sum_{l fwd} |out_l|^2 - sum_{l bwd-labelled} |in_l|^2 (direction of motion: out along a forward link = forward; arrival link l_in carries motion along rev(l_in)).
Live marking rate m_x(t) = |dF_x(t)| (a full swap of unit weight = 1 bounce = 1 mark); time-average over the run. Also: the same for the rest eigenstate u (should be 0),
for a frozen state (should be 0), and the frozen share of the forward-only body (k-space projector of the massless net).  Writes resD.json"""
import os; os.environ['OMP_NUM_THREADS']='2'
import numpy as np, json, time
OD='<local-path>'
V=np.array([(1,0,0),(0,1,0),(0,0,1),(-1,-1,-1),(-1,0,0),(0,-1,0),(0,0,-1),(1,1,1)])
REV=np.array([(l+4)%8 for l in range(8)])
EPS=np.array([(1,1,1),(1,-1,-1),(-1,1,-1)])
L=64
g=np.indices((L,L,L)); g=np.where(g>L//2,g-L,g)
doubled=g[0][...,None]*EPS[0]+g[1][...,None]*EPS[1]+g[2][...,None]*EPS[2]    # doubled coords
pos=doubled/2.0
def step(psi,th):
    tot=psi.sum(-1,keepdims=True)/8; pt=np.broadcast_to(tot,psi.shape)
    out=np.exp(-1j*th)*pt-np.exp(1j*th)*(psi-pt)
    dF=(np.abs(out[...,0:4])**2).sum(-1)-(np.abs(psi[...,4:8])**2).sum(-1)
    new=np.empty_like(psi)
    for l in range(8):
        new[...,REV[l]]=np.roll(out[...,l],shift=tuple(V[l]),axis=(0,1,2))
    return new,dF
def run(th,sigma,kind,T=40):
    env=np.exp(-(pos**2).sum(-1)/(4*sigma**2))
    psi=np.zeros((L,L,L,8),complex)
    if kind=='forward': psi[...,0:4]=env[...,None]/2
    elif kind=='uniform': psi[...,:]=env[...,None]/np.sqrt(8)
    elif kind=='backward': psi[...,4:8]=env[...,None]/2
    psi/=np.sqrt((np.abs(psi)**2).sum())
    mbar=np.zeros((L,L,L)); tot=[]
    for t in range(T):
        psi,dF=step(psi,th)
        a=np.abs(dF); mbar+=a; tot.append(float(a.sum()))
    return mbar/T,np.array(tot)
OUT={}
NUS=[0.1,0.2,0.3,0.5,0.8,1.2,np.pi/2]
for sigma in (2.0,4.0):
    for nu in NUS:
        t0=time.time()
        mbar,tot=run(nu,sigma,'forward')
        # also net-change check: total F change (should match TV only if no transport)
        m_tot=float(mbar.sum())
        OUT[f's{sigma}_nu{nu:.4f}']=dict(m_mean=m_tot,m_first10=float(tot[:10].mean()),m_last10=float(tot[-10:].mean()),theory_2nu_over_pi=2*nu/np.pi,mmax_place=float(mbar.max()),
              n_sites_over_1em4max=int((mbar>1e-4*mbar.max()).sum()))
        np.save(OD+f'mbar_s{sigma}_nu{nu:.4f}.npy',mbar.astype(np.float32))
        print('sigma',sigma,'nu',round(nu,3),OUT[f's{sigma}_nu{nu:.4f}'],round(time.time()-t0,1),flush=True)
# controls
for kind in ('uniform','backward'):
    mbar,tot=run(0.5,2.0,kind); OUT[f'control_{kind}']=dict(m_mean=float(mbar.sum()),m_last10=float(tot[-10:].mean())); print(kind,OUT[f'control_{kind}'],flush=True)
json.dump(OUT,open(OD+'resD.json','w'),indent=1)
