from lib1659 import *
import time
import os
N=int(os.environ.get('NN','64'))
K0=float(os.environ.get('K0','0.8')); SS=float(os.environ.get('SS','4.0')); TAG=os.environ.get('TAG','')
def Vb(kk,G):
    M=kk.shape[0]
    Fm=lambda a: (np.cos(kk[:,a]/2)[:,None,None]*np.eye(4)[None]-np.sin(kk[:,a]/2)[:,None,None]*G[a][None])
    A=Fm(2)@Fm(1)@Fm(0); B=Fm(0)@Fm(1)@Fm(2)
    D=np.zeros((M,8,8)); D[:,:4,:4]=A; D[:,4:,4:]=B
    return Rev[None]@D@S8[None]
def kgrid(N):
    m=np.fft.fftfreq(N,1.0/N); k1=4*np.pi*m/N
    return np.meshgrid(k1,k1,k1,indexing='ij')
def build(G,k0,s,N=N):
    kx,ky,kz=kgrid(N); kk=np.stack([kx,ky,kz],-1).reshape(-1,3)
    kst=4*np.pi/N; k0=np.round(np.asarray(k0)/kst)*kst
    dk=kk-k0; dk=(dk+2*np.pi)%(4*np.pi)-2*np.pi
    w=np.exp(-s**2*(dk**2).sum(1)); sel=np.where(w>1e-6*w.max())[0]
    ks=kk[sel]; V=Vb(ks,G); ev,vec=np.linalg.eig(V); ph=np.angle(ev)
    th=np.array([theta(k) for k in ks])
    d=np.abs(np.exp(1j*ph)-np.exp(-1j*th)[:,None]); i=np.argmin(d,axis=1); idx=np.arange(len(ks))
    v=vec[idx,:,i]; phi=ph[idx,i]; err=d[idx,i].max()
    v0=Vb(k0[None],G); e0,vc0=np.linalg.eig(v0[0]); j=np.argmin(abs(np.exp(1j*np.angle(e0))-np.exp(-1j*theta(k0)))); ref=vc0[:,j]
    ov=v@ref.conj(); v=v*(np.conj(ov)/np.abs(ov))[:,None]
    return sel,w[sel],v,phi,k0,err
def field(sel,w,v,phi,t,N=N):
    c=np.zeros((N**3,8),complex); c[sel]=(w[:,None]*v)*np.exp(1j*phi*t)[:,None]
    c=c.T.reshape(8,N,N,N); psi=np.fft.ifftn(c,axes=(1,2,3))*N**3
    return np.roll(psi,(N//2,)*3,axis=(1,2,3))
n=np.arange(N)-N//2; X=np.meshgrid(n,n,n,indexing='ij')
def stats(rho,nh):
    rho=rho/rho.sum(); cen=np.array([(rho*x).sum() for x in X])/2.0  # cubes
    # longitudinal / transverse rms about centroid (cubes)
    pos=[(x/2.0-cen[i]) for i,x in enumerate(X)]
    lon=sum(nh[i]*pos[i] for i in range(3)); r2=sum(p**2 for p in pos)
    sl=np.sqrt((rho*lon**2).sum()); st=np.sqrt(max((rho*(r2-lon**2)).sum()/2,0))
    return cen,sl,st
res={}
nh=np.array([1,2,2.])/3
k0=K0*nh; s=SS
for case,(G1,G2,J1,J2,name) in {'LxL (=L x conj R)':(L,L,JL,JL,'LL'),'LxR':(L,R,JL,JR,'LR')}.items():
    t0=time.time()
    p1=build(G1,k0,s); p2=build(G2,k0,s)
    print(case,'band-label err',p1[5],p2[5],'k0',p1[4])
    rows=[]
    for t in (0,8,16,24,32):
        f1=field(*p1[:4],t); f2=field(*p2[:4],t)
        n1=(abs(f1)**2).sum(0); n2=(abs(f2)**2).sum(0); rho=n1*n2
        c1,sl1,st1=stats(n1,nh); cp,slp,stp=stats(rho,nh)
        h1=sum(nh[a]*J1[a] for a in range(3)); h2=sum(nh[a]*J2[a] for a in range(3))
        e1=np.einsum('ixyz,ij,jxyz->xyz',f1.conj(),h1,f1).real/np.maximum(n1,1e-300); e2=np.einsum('ixyz,ij,jxyz->xyz',f2.conj(),h2,f2).real/np.maximum(n2,1e-300)
        loc=e1+e2   # local total helicity of the product state
        mask=rho>0.02*rho.max()
        # local J^2 = <J1^2>+<J2^2>+2 <J1>.<J2>
        j1=[np.einsum('ixyz,ij,jxyz->xyz',f1.conj(),J1[a],f1).real/np.maximum(n1,1e-300) for a in range(3)]
        j2=[np.einsum('ixyz,ij,jxyz->xyz',f2.conj(),J2[a],f2).real/np.maximum(n2,1e-300) for a in range(3)]
        Q1=sum(J1[a]@J1[a] for a in range(3)); Q2=sum(J2[a]@J2[a] for a in range(3))
        q1=np.einsum('ixyz,ij,jxyz->xyz',f1.conj(),Q1,f1).real/np.maximum(n1,1e-300); q2=np.einsum('ixyz,ij,jxyz->xyz',f2.conj(),Q2,f2).real/np.maximum(n2,1e-300)
        J2loc=q1+q2+2*sum(j1[a]*j2[a] for a in range(3))
        rows.append(dict(t=t,centroid_pair=(cp@nh).tolist(),cen_vec=cp.tolist(),speed_single=float((c1@nh)),sl_single=float(sl1),sl_pair=float(slp),st_single=float(st1),st_pair=float(stp),
                         h_mean=float((loc*rho)[mask].sum()/rho[mask].sum()),h_min=float(loc[mask].min()),h_max=float(loc[mask].max()),
                         J2_mean=float((J2loc*rho)[mask].sum()/rho[mask].sum()),J2_min=float(J2loc[mask].min()),J2_max=float(J2loc[mask].max())))
        r=rows[-1]; print(' t=%2d pair centroid along n=%.3f cubes (single %.3f); long rms pair %.3f single %.3f; transv pair %.3f single %.3f; h=%.4f [%.4f,%.4f]; J2=%.4f [%.4f,%.4f]'%(t,r['centroid_pair'],r['speed_single'],r['sl_pair'],r['sl_single'],r['st_pair'],r['st_single'],r['h_mean'],r['h_min'],r['h_max'],r['J2_mean'],r['J2_min'],r['J2_max']))
    res[name]=rows; print(time.time()-t0)
import json; json.dump(res,open('<local-path>'%TAG,'w'),indent=1)
