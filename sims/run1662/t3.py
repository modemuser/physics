# T3: zitterbewegung of the body U_m = exp(-i m X1)(V_L + V_R)
import sys; sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import io, contextlib, json, pickle
with contextlib.redirect_stdout(io.StringIO()):
    from lib62 import *
    import lib2
from lib2 import swapW, T1
X1=swapW(T1)
def Vstack_k(k):   # k: (M,3) -> V_L(k),V_R(k) stacks (M,8,8)
    kk=np.asarray(k,float)
    out=[]
    for G in (L,R):
        def Fm(a):
            c=np.cos(kk[:,a]/2)[:,None,None]; s=np.sin(kk[:,a]/2)[:,None,None]
            return c*np.eye(4)[None]-s*G[a][None]
        A=Fm(2)@Fm(1)@Fm(0)
        # B = A(-k)^dag
        def Fmn(a):
            c=np.cos(kk[:,a]/2)[:,None,None]; s=np.sin(kk[:,a]/2)[:,None,None]
            return c*np.eye(4)[None]+s*G[a][None]
        An=Fmn(2)@Fmn(1)@Fmn(0)
        B=np.conj(np.transpose(An,(0,2,1)))
        M=kk.shape[0]; Dg=np.zeros((M,8,8),complex); Dg[:,:4,:4]=A; Dg[:,4:,4:]=B
        out.append(Rev[None]@Dg@S8[None])
    return out
def Ustack(k,m):
    VLs,VRs=Vstack_k(k); M=len(VLs)
    U0=np.zeros((M,16,16),complex); U0[:,:8,:8]=VLs; U0[:,8:,8:]=VRs
    Mm=np.cos(m)*np.eye(16)-1j*np.sin(m)*X1
    return Mm[None]@U0
# check against run1657 Um
kt=np.array([[0.3,-0.2,0.5]]); 
chk=np.abs(Ustack(kt,0.2)[0]-lib2.Um(kt[0],X1,0.2)).max()
# k=0 sector: left chiral states: eigenvectors of VL(0) at +1 with Casimir 3/4
AX=0
def spin_half_states():
    V0=VL(np.zeros(3)); w,v=np.linalg.eig(V0); idx=[i for i in range(8) if abs(w[i]-1)<1e-8]; Q,_=np.linalg.qr(v[:,idx])
    G=[]
    for a in range(3):
        e=np.zeros(3); e[a]=1e-6; G.append(Q.conj().T@((VL(e)-VL(-e))/2e-6)@Q/1j)
    G=[(g+g.conj().T)/2 for g in G]; cas=sum(g@g for g in G); ww,vv=np.linalg.eigh(cas); sub=vv[:,ww>.5]
    # choose basis diagonalising 2 G_z... use Jz-like: G_z restricted
    Gs=[sub.conj().T@g@sub for g in G]
    w2,v2=np.linalg.eigh(Gs[AX]); 
    return Q@sub@v2, w2, Gs     # 8x4 states (columns), Gz eigenvalues
def run_zb(m,sig,pol,T,every=2,dim=1,Nsig=5.5,dkfac=6):
    """packet Gaussian in k (density std sig cube sides in x) at k=0, initial internal vector pol (16). dim=1: k_y=k_z=0 only; dim=3 isotropic"""
    sk=1.0/(2*sig); dk=sk/dkfac; n=int(Nsig*sk/dk); ax=dk*np.arange(-n,n+1)
    if dim==1:
        K=np.stack([ax,0*ax,0*ax],1); w=np.exp(-ax**2/(4*sk**2))  # amplitude gaussian: |g|^2 std sk
    else:
        gx,gy,gz=np.meshgrid(ax,ax,ax,indexing='ij'); K=np.stack([gx.ravel(),gy.ravel(),gz.ravel()],1); w=np.exp(-(K**2).sum(1)/(4*sk**2))
    U=Ustack(K,m); psi=w[:,None]*pol[None,:].astype(complex); nrm=np.sum(abs(psi)**2); psi/=np.sqrt(nrm)
    shp=(len(ax),)*(3 if dim==3 else 1)
    def xexp(psi):
        res=[]
        P=psi.reshape(shp+(16,))
        axes=range(len(shp))
        for a in axes:
            d=(np.roll(P,-1,axis=a)-np.roll(P,1,axis=a))/(2*dk)
            res.append(float(np.real(np.sum(np.conj(P)*1j*d))))
        return res
    ts=[];xs=[]
    for t in range(T+1):
        if t%every==0: ts.append(t); xs.append(xexp(psi))
        psi=np.einsum('mij,mj->mi',U,psi)
    return np.array(ts),np.array(xs)
def fit_osc(ts,x,w0):
    """fit x(t)=a+b t+ c t^2? + A cos(w t)+B sin(w t) over a frequency grid; return best freq, amplitude"""
    best=None
    for w in np.linspace(0.3*w0,3*w0,600):
        M=np.stack([np.ones_like(ts),ts,np.cos(w*ts),np.sin(w*ts)],1); c,res,_,_=np.linalg.lstsq(M,x,rcond=None); r=np.sum((M@c-x)**2)
        if best is None or r<best[0]: best=(r,w,np.hypot(c[2],c[3]),c)
    return best
if __name__=='__main__':
    print('Ustack vs run1657 Um:',chk)
    S,gz,Gs=spin_half_states(); print('spin-half states Gz eig',gz)
    # polarisations: left-chiral state (V_L part) basis vectors of the 8x4
    out={}
    for m in (0.05,0.2,0.5):
        for sig in (2,4,8,16,32):
            if m==0.5 and sig>16: continue
            pols=[]
            for j in range(4):
                p=np.zeros(16,complex); p[:8]=S[:,j]; pols.append(p)
            T=int(2.5*np.pi/m*1.0)+20 if m>0.1 else 140
            T=min(T,330)
            rec=[]
            for j,p in enumerate(pols[:4]):
                ts,xs=run_zb(m,sig,p,T,every=1 if m>=0.2 else 2,dim=1)
                x=xs[:,0]; 
                osc=fit_osc(ts,x,2*m)
                rec.append(dict(pol=j,w_fit=float(osc[1]),w_over_2m=float(osc[1]/(2*m)),amp_cube=float(osc[2]),amp_sites=float(2*osc[2]),x_min=float(x.min()),x_max=float(x.max()),drift=float(osc[3][1])))
            out[f'm={m},sig={sig}']=rec
            print(f'm={m} sig={sig}:',[ (round(r['w_over_2m'],3),round(r['amp_sites'],3)) for r in rec],flush=True)
    json.dump(out,open('<local-path>','w'),indent=1)
