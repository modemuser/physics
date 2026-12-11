# Gauss: (A) static pattern of a localised charge (Coulomb fall-off), (B) matter packet sourcing the field through the tick's own current
import sys,time
from lib58 import *
res={}
Pw=sector_basis()[0].real            # 8x3 Walsh (E-triplet) vectors, +-1/(2 sqrt 2)
def vstat(kk,chunk=60000):
    out=np.zeros((len(kk),8))
    for i in range(0,len(kk),chunk):
        k=kk[i:i+chunk]; v,ph,err=band_vecs(k,'pi')
        # make real: rotate phase by largest component
        j=np.argmax(np.abs(v),axis=1); p=v[np.arange(len(k)),j]; v=v*(np.conj(p)/np.abs(p))[:,None]
        res.setdefault('v0_imag_max',0.0); res['v0_imag_max']=max(res['v0_imag_max'],float(np.abs(v.imag).max()))
        e=v.real@Pw
        sg=np.sign((e*k).sum(1)+1e-300); sg[sg==0]=1
        out[i:i+chunk]=v.real*sg[:,None]
    return out
def static_field(N):
    kx,ky,kz=kgrid(N); kk=np.stack([kx,ky,kz],-1).reshape(-1,3)
    v0=vstat(kk); v0[np.linalg.norm(kk,axis=1)==0]=0
    return kk,v0

Nb=int(sys.argv[1]) if len(sys.argv)>1 else 64
which=sys.argv[2] if len(sys.argv)>2 else 'tm'
kk0=np.array([0.6,0.0,0.3]) if len(sys.argv)<=3 else np.array([float(x) for x in sys.argv[3].split(',')])
kkb,v0b=static_field(Nb); knb=np.linalg.norm(kkb,axis=1); zero=(knb==0); knb[zero]=1
psi,k0=packet(Nb,kk0,2.5,which)
def dens(psi): return (np.abs(psi)**2).sum(0)
def F(x): return np.fft.fftn(x,axes=tuple(range(x.ndim-3,x.ndim))).reshape(x.shape[:-3]+(-1,))
kap=1.0
rq=F(dens(psi)); ck=(-1j*kap/knb)*rq; ck[zero]=0
Phi=np.fft.ifftn((ck[None,:]*v0b.T).reshape(8,Nb,Nb,Nb),axes=(1,2,3))
Pwc=Pw.astype(complex)
def rhoG(Phi): return (v0b.T*F(Phi)).sum(0)
out=[]; Ttot=24
# single-tick exact continuity check with the exact link flux, and the symbol of the lattice divergence
psi_t,J=tick_J(psi); dr=F(dens(psi_t)-dens(psi))
div=sum(-(np.roll(J[a],0,axis=a)-np.roll(J[a],1,axis=a)) for a in range(3)); 
res['exact_continuity_err']=float(np.abs(dens(psi_t)-dens(psi)-div).max())
# symbol test: dr(q) = -sum_a 2 i sin(q_a/4)*(grid) J_link ; with site current: tan symbol
jc=site_current(J); jq=F(jc)
for nm,fn in (('q',lambda q:q),('2tan(q/4)*(1/1)',lambda q:2*np.tan(q/4)),('tan(q/2)',lambda q:np.tan(q/2)),('2sin(q/2)',lambda q:2*np.sin(q/2))):
    rhs=-1j*sum(fn(kkb[:,a])*jq[a] for a in range(3)) if nm!='2tan(q/4)*(1/1)' else -1j*sum(2*np.tan(kkb[:,a]/4)*2*jq[a] for a in range(3))
    sel=np.abs(dr)>1e-3*np.abs(dr).max()
    res['cont_'+nm]=float(np.linalg.norm((dr-rhs)[sel])/np.linalg.norm(dr[sel]))
print({k:v for k,v in res.items() if k.startswith('cont') or k.startswith('exact')},flush=True)
for t in range(Ttot+1):
    rg=(-1)**t*rhoG(Phi); rq=F(dens(psi))
    G=knb*rg+1j*kap*rq; G[zero]=0
    w=np.abs(rq); sel=(w>1e-3*w[~zero].max())&(~zero)
    bins=[]
    for lo,hi in ((0.1,0.3),(0.3,0.6),(0.6,1.2)):
        m=sel&(knb>=lo)&(knb<hi); bins.append((lo,hi,int(m.sum()),float(np.linalg.norm(G[m])/np.linalg.norm(kap*rq[m])) if m.any() else None))
    PhiK=F(Phi); frac_static=float((np.abs((v0b.T*PhiK).sum(0))**2).sum()/(np.abs(PhiK)**2).sum())
    out.append(dict(t=t,rel_G=float(np.linalg.norm(G[sel])/np.linalg.norm(kap*rq[sel])),bins=bins,frac_static=frac_static))
    print(t,out[-1]['rel_G'],bins,frac_static,flush=True)
    if t==Ttot: break
    psi_n,J=tick_J(psi); j=site_current(J)
    src=((-1)**t)*kap*np.einsum('ia,a...->i...',Pwc,j.astype(complex))
    Phi=tick(Phi)+src; psi=psi_n
res['gauss_injection']=out; res['which']=which; res['k0']=k0.tolist(); res['N']=Nb
json.dump(res,open('<local-path>'%(which,Nb),'w'),indent=1,default=float)
