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
# ---------------- Part A: Coulomb pattern
N=80; t0=time.time()
kk,v0=static_field(N); print('vstat done',time.time()-t0,flush=True)
sig=2.0
n=np.arange(N); x1=(n-N//2)/2.0
X=np.meshgrid(x1,x1,x1,indexing='ij'); r2=X[0]**2+X[1]**2+X[2]**2
rho=np.exp(-r2/(2*sig**2)); rho/=rho.sum()
# FFT convention: psi(n)=sum c_m e^{2 pi i m n/N}: c = fft/N^3; rho_q = c
rq=np.fft.fftn(np.roll(rho,(-N//2,)*3,axis=(0,1,2)))      # origin at index 0 (shift removes the centring phase)
rq=rq.ravel()/1.0
kn=np.linalg.norm(kk,axis=1); kn[kn==0]=1
def field(Ev):          # Ev: (M,3) k-space amplitude (E_v (=Pw^T v0) or khat); returns E(x) (3,N,N,N), origin at centre
    out=[]
    for a in range(3):
        c=(-1j/kn)*rq*Ev[:,a]; c[np.linalg.norm(kk,axis=1)==0]=0
        f=np.fft.ifftn(c.reshape(N,N,N)); out.append(np.roll(f,(N//2,)*3,axis=(0,1,2)))
    return np.array(out)
Ev=v0@Pw; Eid=kk/kn[:,None]
E_lat=field(Ev); E_id=field(Eid)
def radial(E,direc):
    d=np.array(direc,float); d/=np.linalg.norm(d); out=[]
    for r in (3,4,5,6,8,10,12,14):
        # along the direction, sample the nearest grid site(s) at distance r cubes (grid spacing 1/2): use sites n=N/2+round(2 r d)
        idx=tuple(np.round(N//2+2*r*d).astype(int)); 
        rr=np.sqrt(sum(((np.array(idx)-N//2)/2.0)**2))
        out.append((float(rr),float(np.linalg.norm(E[(slice(None),)+idx]))))
    return out
for name,d in (('x',(1,0,0)),('xy',(1,1,0)),('xyz',(1,1,1)),('x2y3z',(1,2,3))):
    a=radial(E_lat,d); b=radial(E_id,d)
    ra=np.array(a); rb=np.array(b)
    sel=(ra[:,0]>=4)&(ra[:,0]<=12)
    sl=np.polyfit(np.log(ra[sel,0]),np.log(ra[sel,1]),1)[0]; sb=np.polyfit(np.log(rb[sel,0]),np.log(rb[sel,1]),1)[0]
    res[f'coulomb_{name}']={'lattice':a,'ideal_khat':b,'slope_lattice_4to12':float(sl),'slope_ideal_4to12':float(sb),'max_rel_diff':float(max(abs(x[1]/y[1]-1) for x,y in zip(a,b)))}
    print(name,'slope lattice',sl,'ideal',sb,'maxreldiff',res[f'coulomb_{name}']['max_rel_diff'],flush=True)
# direction of E_lat vs radial (transversality): angle at r~6 along (1,2,3)
d=np.array([1,2,3.]); d/=np.linalg.norm(d); idx=tuple(np.round(N//2+2*8*d).astype(int)); Ev_=E_lat[(slice(None),)+idx]; rv=np.array(idx)-N//2
res['E_angle_to_radial_r8']=float(np.arccos(abs(Ev_.real@rv)/np.linalg.norm(Ev_.real)/np.linalg.norm(rv)))
res['E_imag_over_real']=float(np.abs(E_lat.imag).max()/np.abs(E_lat.real).max())
# ---------------- Part B: matter packet sources the field through its own current
Nb=64; kkb,v0b=static_field(Nb); knb=np.linalg.norm(kkb,axis=1); knb[knb==0]=1; zero=(np.linalg.norm(kkb,axis=1)==0)
Evb=v0b@Pw
psi,k0=packet(Nb,np.array([0.6,0.0,0.3]),2.5,'tm')
alpha=[np.kron(np.eye(2),-1j*L[a]) for a in range(3)]
def dens(psi): return (np.abs(psi)**2).sum(0)
def curr(psi):   # j_a = (1/2) sum_blocks psi^dag (-i L_a) psi   (cube units per tick), real
    f=psi.reshape(8,-1)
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
json.dump(res,open('<local-path>','w'),indent=1,default=float); print({k:v for k,v in res.items() if k.startswith('contin') or k.startswith('E_') or k=='v0_imag_max'})
