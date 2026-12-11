# static state (rho_G) under link phases: canonical v0 overlap of a band packet in a uniform A, and the E ramp
from lib58 import *
res={}
k=np.array([0.6,0.0,0.3]); 
def v0of(kk):
    v,ph,err=band_vecs(np.asarray(kk)[None],'pi'); v=v[0]; j=np.argmax(np.abs(v)); v=v*np.conj(v[j])/abs(v[j]); return v.real
tab=[]
for qa in (0.0,0.01,0.02,0.04,0.08,0.16):
    A=np.array([qa,0,0]); u,_,_=band_vecs((k-A)[None],'tm')          # eigenvector of V*(k-qA): the actual mode in uniform A at canonical k
    ov=abs(v0of(k)@u[0]); tab.append((qa,float(ov)))
res['canonical_static_overlap_uniform_A']=tab
a=np.array(tab[1:]); res['exponent']=float(np.polyfit(np.log(a[:,0]),np.log(a[:,1]),1)[0])
# the covariant statement: overlap of u(k-qA) with v0(k-qA) is 0 exactly
u,_,_=band_vecs((k-np.array([0.1,0,0]))[None],'tm'); res['covariant_overlap']=float(abs(v0of(k-np.array([0.1,0,0]))@u[0]))
# E ramp, packet, N=48
N=48; psi,k0=packet(N,np.array([0.6,0.0,0.3]),3.0,'tm'); qE=0.01
kx,ky,kz=kgrid(N); kk=np.stack([kx,ky,kz],-1).reshape(-1,3)
def static_weight(psi,t):
    c=to_k(psi); cf=c.reshape(8,-1).T; w=(np.abs(cf)**2).sum(1); sel=w>1e-7*w.max()
    out=0.0
    # canonical v0(k) (what rho_G of the free tick would be) and covariant v0(k+qEt)
    vc=np.array([v0of(q) for q in kk[sel]]); vk=np.array([v0of(q+np.array([qE*t,0,0])) for q in kk[sel]])
    return float((np.abs((vc*cf[sel]).sum(1))**2).sum()), float((np.abs((vk*cf[sel]).sum(1))**2).sum())
rows=[]
for t in range(0,25):
    if t%6==0: rows.append((t,)+static_weight(psi,t))
    th=[np.full((N,N,N),(-qE*t)/2),np.zeros((N,N,N)),np.zeros((N,N,N))]
    psi=tick(psi,th)
res['E_ramp_static_weight_(t,canonical,covariant)']=rows
json.dump(res,open('<local-path>','w'),indent=1); print(json.dumps(res,indent=1))
