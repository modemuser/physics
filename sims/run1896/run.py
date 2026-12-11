import sys; sys.dont_write_bytecode=True
import numpy as np, json, time
t00=time.time()
n=256; c=n//2; wb=20.0; DQ=0.05
y=np.arange(n); d=np.minimum(abs(y-c),n-abs(y-c)).astype(float)
f=np.exp(-(d/wb)**4)
k=2*np.pi*np.fft.fftfreq(n)
def Wk(k,m):
    cw=np.cos(m)*np.cos(k); w=np.arccos(np.clip(cw,-1,1))
    b=np.stack([np.sin(m)*np.cos(k),np.sin(m)*np.sin(k),-np.cos(m)*np.sin(k)],-1)
    sw=np.sin(w); fac=np.where(sw>1e-14,w/np.where(sw>1e-14,sw,1),1.0)
    bs=b*fac[:,None]
    sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.array([[1,0],[0,-1]],complex)
    return -(bs[:,0,None,None]*sx+bs[:,1,None,None]*sy+bs[:,2,None,None]*sz), w
def build(m):
    Wm,w=Wk(k,m)
    W=np.zeros((2*n,2*n),complex)
    for a in range(2):
        for b in range(2):
            cc=np.fft.ifft(Wm[:,a,b])
            idx=(np.arange(n)[:,None]-np.arange(n)[None,:])%n
            W[a*n:(a+1)*n,b*n:(b+1)*n]=cc[idx]
    return Wm,w,W
def Hmat(W,Nc):
    N=1-(1-Nc)*f; Nd=np.tile(N,2)
    return 0.5*(Nd[:,None]*W+W*Nd[None,:])
dd=np.tile(d,2)
class Sys:
    def __init__(s,m):
        s.m=m; s.Wm,s.w,s.W=build(m)
        assert np.allclose(s.W,s.W.conj().T)
        ev,Q=np.linalg.eigh(s.W); s.Qf=Q[:,n:]; s.lamf=ev[n:]
        s.Pp=s.Qf@s.Qf.conj().T
        s.Wp=(s.Qf*np.sqrt(s.lamf))@s.Qf.conj().T
        s.Psi0=Q[:,:n].copy()
        ev2,V=np.linalg.eigh(s.Wm); s.vp=V[:,:,1]   # (k,2) positive band
        s.key=None
    def prep(s,Nc):
        key=None if Nc<=0 else round(np.log(Nc)/DQ)
        if Nc<=0: key='zero'
        if key!=s.key or key=='zero' and s.key!='zero':
            Ncq=0.0 if Nc<=0 else float(np.exp(key*DQ))
            H=Hmat(s.W,Ncq); ev,Q=np.linalg.eigh(H)
            s.Q=Q; s.ev=ev; s.V=(Q*np.exp(-1j*ev))@Q.conj().T; s.key=key
    def metrics(s,Psi,D):
        pi=s.Q[:,n:].conj().T@Psi
        n_inst=float(np.sum(abs(pi)**2))
        ph=s.Pp@Psi; eh=s.Wp@Psi
        out={'n_inst':n_inst,'n_free':float(np.sum(abs(ph)**2))}
        pa=s.Pp@s.Q[:,:n]; ea=s.Wp@s.Q[:,:n]
        for D_ in D:
            msk=dd>D_
            out['Q%d'%D_]=float(np.sum(abs(ph[msk])**2)); out['E%d'%D_]=float(np.sum(abs(eh[msk])**2))
            out['Qad%d'%D_]=float(np.sum(abs(pa[msk])**2)); out['Ead%d'%D_]=float(np.sum(abs(ea[msk])**2))
        return out
    def spectrum(s,Psi,D,ad=False):
        if ad: Psi=s.Q[:,:n]
        ph=s.Pp@Psi; ph=ph*(dd>D)[:,None]
        ph=ph.reshape(2,n,n)
        fh=np.fft.fft(ph,axis=1)/np.sqrt(n)
        a=np.einsum('ka,akj->kj',s.vp.conj(),fh)
        return np.sum(abs(a)**2,axis=1)    # S(k)
Dl=[50,70]
def fermi_fit(wk,S,lo,hi):
    sel=(wk>lo)&(wk<hi)
    edges=np.linspace(lo,hi,13); idx=np.digitize(wk[sel],edges)
    wc=[];sv=[]
    for i in range(1,13):
        mm=idx==i
        if mm.any(): wc.append(wk[sel][mm].mean()); sv.append(S[sel][mm].sum()/mm.sum())
    wc=np.array(wc); sv=np.array(sv)
    best=None
    for T in np.exp(np.linspace(np.log(0.005),np.log(5),400)):
        g=1/(np.exp(wc/T)+1); A=np.sum(sv*g)/np.sum(g*g); r=np.sum((sv-A*g)**2)/np.sum(sv**2)
        if best is None or r<best[0]: best=(r,T,A)
    return dict(relres=float(best[0]),T=float(best[1]),A=float(best[2]),w=wc.tolist(),S=sv.tolist())
def run(sy,kappa,B,after,spec=True,tag=''):
    Nfl=1/(B-1.0); tfill=int(np.ceil(np.log(B-1.0)/kappa))
    Psi=sy.Psi0.copy(); rec={'kappa':kappa,'B':B,'m':sy.m,'tfill':tfill,'after':after,'fall':[],'floor':[],'zero':[],'control':[]}
    def tickloop(Psi,t0,t1,Ncfun,store):
        for t in range(t0,t1):
            Nc=Ncfun(t); sy.prep(Nc)
            if t%2==0:
                r=sy.metrics(Psi,Dl); r['t']=t; r['Nc']=Nc; store.append(r)
            Psi=sy.V@Psi
        return Psi
    Psi=tickloop(Psi,0,tfill,lambda t:max(np.exp(-kappa*t),Nfl),rec['fall'])
    base=Psi.copy()
    for name,fn in (('floor',lambda t:Nfl),('zero',lambda t:0.0),('control',lambda t:np.exp(-kappa*t))):
        P=tickloop(base.copy(),tfill,tfill+after,fn,rec[name])
        sy.prep(fn(tfill+after)); r=sy.metrics(P,Dl); r['t']=tfill+after; r['Nc']=fn(tfill+after); rec[name].append(r)
        if spec and name=='floor':
            S=sy.spectrum(P,Dl[0])-sy.spectrum(P,Dl[0],ad=True); wk=sy.w
            rec['spec_floor']={'S':S.tolist()}
            lo,hi=0.0,min(np.pi/2,3.0)
            rec['fit']={'wide':fermi_fit(wk,S,0.02,1.5), 'low':fermi_fit(wk,S,0.02,0.6)}
            rec['wk']=wk.tolist()
    # also spectrum at end of fall
    rec['elapsed']=time.time()-t00
    return rec
def summarize(r):
    fl=r['floor'][-1]; zr=r['zero'][-1]; ct=r['control'][-1]; fa=r['fall'][-1]
    s=f"m={r['m']} kappa={r['kappa']} B={r['B']} tfill={r['tfill']} | at fill: n_inst={fa['n_inst']:.4f} Q50={fa['Q50']:.4f} | +{r['after']}: floor n_inst={fl['n_inst']:.4f} Q50net={fl['Q50']-fl['Qad50']:.5f} Q70net={fl['Q70']-fl['Qad70']:.5f} E50net={fl['E50']-fl['Ead50']:.5f}; zero n_inst={zr['n_inst']:.4f} Q50net={zr['Q50']-zr['Qad50']:.5f}; control n_inst={ct['n_inst']:.4f} Q50net={ct['Q50']-ct['Qad50']:.5f} Q70net={ct['Q70']-ct['Qad70']:.5f}"
    if 'fit' in r:
        for kk,v in r['fit'].items(): s+=f"\n   fermi fit {kk}: T={v['T']:.4f} (kappa/2pi={r['kappa']/2/np.pi:.4f}) relres={v['relres']:.3f}"
    return s
if __name__=='__main__':
    res={}
    # static check
    for m in (0.02,0.3):
        sy=Sys(m); st=[]
        for Nc in (1.0,0.2,0.0):
            Psi=sy.Psi0.copy() if Nc==1.0 else None
            Hs=Hmat(sy.W,Nc); ev,Q=np.linalg.eigh(Hs); Psi=Q[:,:n]; V=(Q*np.exp(-1j*ev))@Q.conj().T
            sy.Q=Q; P=Psi.copy()
            for t in range(60): P=V@P
            sy.key=None
            r=sy.metrics(P,Dl); st.append({'Nc':Nc,**r})
        res['static_m%g'%m]=st
        print('STATIC m',m,[(x['Nc'],'%.2e'%x['n_inst'],'%.2e'%x['Q50'],'%.2e'%x['Qad50']) for x in st],flush=True)
    plan=[(0.02,0.05,120,50),(0.3,0.05,120,50),(0.02,0.1,120,50),(0.02,0.03,120,40),(0.02,0.05,30,50),(0.02,0.05,1000,50),
          (0.02,0.3,120,50),(0.02,0.6,120,50),(0.3,0.3,120,50)]
    sysd={}
    for (m,kap,B,aft) in plan:
        if time.time()-t00>1000: print('time budget: skipping',m,kap,B); continue
        if m not in sysd: sysd[m]=Sys(m)
        r=run(sysd[m],kap,B,aft)
        key=f"m{m}_k{kap}_B{B}"; res[key]=r
        print(summarize(r),'  [t=%.0fs]'%(time.time()-t00),flush=True)
        json.dump(res,open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'results.json'),'w'))
    json.dump(res,open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'results.json'),'w'))
