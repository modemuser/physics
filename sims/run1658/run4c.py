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


Nb=64; kkb,v0b=static_field(Nb); knb=np.linalg.norm(kkb,axis=1); knb[knb==0]=1; zero=(np.linalg.norm(kkb,axis=1)==0)
Evb=v0b@Pw
psi,k0=packet(Nb,np.array([0.6,0.0,0.3]),2.5,'tm')
alpha=[np.kron(np.eye(2),-1j*L[a]) for a in range(3)]
def dens(psi): return (np.abs(psi)**2).sum(0)
MODE=sys.argv[1]
def curr(psi):   # j_a = (1/2) sum_blocks psi^dag (-i L_a) psi   (cube units per tick), real
    f=(apply_loc(S8c,psi) if MODE=='S8' else psi).reshape(8,-1)
    return np.array([0.5*np.einsum('is,ij,js->s',f.conj(),alpha[a],f).real for a in range(3)]).reshape(3,Nb,Nb,Nb)
def F(x): return np.fft.fftn(x,axes=tuple(range(x.ndim-3,x.ndim))).reshape(x.shape[:-3]+(-1,))
kap=1.0
rho0=dens(psi); rq=F(rho0)
Phi=np.zeros((8,Nb,Nb,Nb),complex)
ck=(-1j*kap/knb)*rq; ck[zero]=0
Phi_k=(ck[None,:]*v0b.T)          # (8,M)
Phi=np.fft.ifftn(Phi_k.reshape(8,Nb,Nb,Nb),axes=(1,2,3))
def rhoG(Phi): return np.einsum('mi,im->m',v0b,Phi.reshape(8,-1)) if False else (v0b.T*F(Phi)).sum(0)
out=[]; Ttot=20
Pw_c=Pw.astype(complex)
for t in range(Ttot+1):
    rg=(-1)**t*rhoG(Phi)         # rho tilde
    rq=F(dens(psi))
    G=knb*rg+1j*kap*rq; G[zero]=0
    # weight modes by |rho|: relative violation, in |q| bins
    w=np.abs(rq); sel=(w>1e-3*w[~zero].max())&(~zero)
    rel=np.linalg.norm(G[sel]*1.0)/np.linalg.norm(kap*rq[sel])
    binv=[]
    for lo,hi in ((0,0.15),(0.15,0.3),(0.3,0.6),(0.6,1.2)):
        m=sel&(knb>=lo)&(knb<hi)
        binv.append((lo,hi,int(m.sum()),float(np.linalg.norm(G[m])/np.linalg.norm(kap*rq[m])) if m.any() else None))
    # static-state weight of the radiative remainder: part of Phi outside static
    PhiK=F(Phi); stat=(v0b.T*PhiK).sum(0); frac_static=float((np.abs(stat)**2).sum()/(np.abs(PhiK)**2).sum())
    out.append(dict(t=t,rel_G=float(rel),bins=binv,frac_static=frac_static))
    print(t,rel,binv,frac_static,flush=True)
    if t==Ttot: break
    j=curr(psi)
    src=((-1)**t)*kap*np.einsum('ia,a...->i...',Pw_c,j)
    Phi=tick(Phi)+src
    psi=tick(psi)
res['gauss_injection']=out
# exactness of continuity with this current: Delta rho vs -i q.j (symbol)
psi2,_=packet(Nb,np.array([0.6,0.0,0.3]),2.5,'tm'); r0=dens(psi2); j0=curr(psi2); psi3=tick(psi2); r1=dens(psi3)
dr=F(r1-r0); jq=F(j0); 
rhs=-1j*sum(kkb[:,a]*jq[a] for a in range(3))
sel=np.abs(dr)>1e-3*np.abs(dr).max()
res['continuity_dr_vs_-iq.j_rel']=float(np.linalg.norm((dr-rhs)[sel])/np.linalg.norm(dr[sel]))
# repeat with the lattice divergence symbol: q -> 2 sin(q/2)  (half-step central) variants
for nm,fn in (('2sin(q/2)',lambda q:2*np.sin(q/2)),('tan(q/4)*4?',lambda q:4*np.tan(q/4)) ,('sin q',lambda q:np.sin(q))):
    rhs2=-1j*sum(fn(kkb[:,a])*jq[a] for a in range(3)); res['continuity_vs_'+nm]=float(np.linalg.norm((dr-rhs2)[sel])/np.linalg.norm(dr[sel]))
json.dump(res,open('<local-path>'+MODE+'.json','w'),indent=1,default=float); print({k:v for k,v in res.items() if k.startswith('contin') or k.startswith('E_') or k=='v0_imag_max'})
