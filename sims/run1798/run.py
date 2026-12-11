import json, numpy as np
rng=np.random.default_rng(1798)
W=5.4; fg=0.85; fgal=0.15; xg=350.; sg=150.; sl=120.; beam=50.; N=40000; dmin=10.
xs=np.arange(-1000,1001,10.); i0=100; ip=135; im=65
def g(x,y,s2):
    return np.exp(-(x**2+y**2)/(2*s2))/(2*np.pi*s2)
def prof(comps,b):
    # comps: list of (x0[N],y0[N],mass[N],sig); returns Sigma(x,0), mean over worlds *W + our world
    tot=np.zeros_like(xs)
    for x0,y0,m,s in comps:
        s2=s*s+b*b
        for a in range(0,N,5000):
            sl_=slice(a,a+5000)
            tot+= (m[sl_,None]*g(xs[None,:]-x0[sl_,None],y0[sl_,None],s2)).sum(0)
    return tot*W/N
def ours(b):
    t=fg*g(xs,0,sg**2+b*b)+0.075*(g(xs-xg,0,sl**2+b*b)+g(xs+xg,0,sl**2+b*b))
    return t
def draw(kind,par):
    if kind=='U':
        r=rng.uniform(dmin,par,N)
    else:
        r=None
    if kind=='U':
        v=rng.normal(size=(N,3)); v/=np.linalg.norm(v,axis=1)[:,None]; return v*r[:,None]
    return rng.normal(scale=par,size=(N,3))
res=[]
kernels=[('U',R) for R in (100,300,600,1000,2000)]+[('G',s) for s in (100,300,600)]
for kind,par in kernels:
    dA=draw(kind,par); dB_ind=draw(kind,par)
    for var in ('V1','V2'):
        dB=dB_ind if var=='V1' else dA
        pA=dA+np.array([-xg,0,0]); pB=dB+np.array([xg,0,0])
        bt=np.hypot(dA[:,1]-dB[:,1],dA[:,2]-dB[:,2])
        S=2*xg+dB[:,0]-dA[:,0]
        for T in ('T1','T2'):
            for rc in (100,150,250):
                s=np.exp(-bt**2/(2*rc**2))
                if T=='T2': s=np.where(S<0,0.0,s)
                mid=(pA+pB)/2
                if T=='T2':
                    sep=np.abs(S)/2
                    cl=np.where(S[:,None]<0,1,0)
                    # unseen-collision pair: clusters at midpoint +- |S|/2 along x (A left)
                    cAx=np.where(S<0,mid[:,0]-sep,pA[:,0]); cBx=np.where(S<0,mid[:,0]+sep,pB[:,0])
                else:
                    cAx=pA[:,0]; cBx=pB[:,0]
                oneN=np.ones(N)
                out={}
                for lab,b in (('sigma',0.),('kappa',beam)):
                    comps=[(mid[:,0],mid[:,1],fg*s,sg),
                           (cAx,pA[:,1],0.5*fg*(1-s),sg),(cBx,pB[:,1],0.5*fg*(1-s),sg),
                           (cAx,pA[:,1],0.075*oneN,sl),(cBx,pB[:,1],0.075*oneN,sl)]
                    tot=ours(b)+prof(comps,b)
                    out[lab]=dict(peak_x=float(xs[np.argmax(tot)]),ratio=float((tot[ip]+tot[im])/2/tot[i0]))
                res.append(dict(variant=var,kernel=kind,par=par,rc=rc,T=T,mean_s=float(s.mean()),**{f'{k}_{kk}':vv for k,d in out.items() for kk,vv in d.items()}))
json.dump(res,open('sims/run1798/results.json','w'),indent=1)
print("var kern par rc T  <s>  peak_sig ratio_sig peak_kap ratio_kap")
for r in res:
    print(r['variant'],r['kernel'],r['par'],r['rc'],r['T'],f"{r['mean_s']:.3f}",r['sigma_peak_x'],f"{r['sigma_ratio']:.2f}",r['kappa_peak_x'],f"{r['kappa_ratio']:.2f}")
