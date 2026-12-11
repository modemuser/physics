# run 1748 B2: analysis of B1 time series: harmonic fit with a + b t drift (gauge parts drift linearly under a harmonic drive), then helicity fractions on the sphere r = 24, 36 and 1/r on rays, lattice anisotropy of the phase.
import numpy as np, sys, os
HERE=os.path.dirname(os.path.abspath(__file__))
w=0.3
def load(law,ep,N=128):
    hist=np.load(os.path.join(HERE,'B1hist_%s_%s_N%d.npy'%(law,ep,N))).astype(float); d=np.load(os.path.join(HERE,'B1_%s_%s_N%d.npz'%(law,ep,N)))
    return hist,list(d['tag']),d['pts']
def fit(hist,t0=48,drift=True):
    T=hist.shape[0]; ts=np.arange(1,T+1).astype(float); m=ts>=t0
    cols=[np.cos(w*ts[m]),np.sin(w*ts[m])]
    if drift: cols+= [np.ones(m.sum()),(ts[m]-ts[m].mean())/30]
    A=np.stack(cols,1); Y=hist[m].reshape(m.sum(),-1)
    coef=np.linalg.lstsq(A,Y,rcond=None)[0]
    res=np.linalg.norm(A@coef-Y)/np.linalg.norm(Y)
    H=(coef[0]+1j*coef[1]).reshape(hist.shape[1:])
    return H,res
def basis(n):
    a=np.array([1.,0,0]) if abs(n[0])<0.9 else np.array([0,1.,0])
    e1=np.cross(n,a); e1/=np.linalg.norm(e1); e2=np.cross(n,e1); return (e1+1j*e2)/np.sqrt(2),(e1-1j*e2)/np.sqrt(2)
def full(Hc): # 6 -> 3x3
    M=np.zeros((3,3),complex); idx=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
    for v,(a,b) in zip(Hc,idx): M[a,b]=M[b,a]=v
    return M
def hel(M,n):
    ep,em=basis(n)
    B={'m2':np.outer(ep,ep),'-m2':np.outer(em,em),'m1':(np.outer(n,ep)+np.outer(ep,n))/np.sqrt(2),'-m1':(np.outer(n,em)+np.outer(em,n))/np.sqrt(2),'nn':np.outer(n,n),'tr':(np.outer(ep,em)+np.outer(em,ep))/np.sqrt(2)}
    return {k:abs((b.conj()*M).sum())**2 for k,b in B.items()}
def report(law,ep):
    hist,tag,pts=load(law,ep); H,res=fit(hist)
    out={'law':law,'pol':ep,'fit_resid_with_drift':float(res),'fit_resid_no_drift':float(fit(hist,drift=False)[1])}
    for r in (24.0,36.0):
        ii=[i for i,t in enumerate(tag) if t.startswith('s:') and abs(float(t[2:])-r)<1e-9]
        acc={k:0 for k in ('m2','-m2','m1','-m1','nn','tr')}
        for i in ii:
            n=pts[i]/np.linalg.norm(pts[i]); hh=hel(full(H[:,i]),n)
            for k in acc: acc[k]+=hh[k]
        tot=sum(acc.values())
        out['r%g'%r]=dict(m2=(acc['m2']+acc['-m2'])/tot,m1=(acc['m1']+acc['-m1'])/tot,m0=(acc['nn']+acc['tr'])/tot,
                           Mp2=acc['m2']/tot,Mm2=acc['-m2']/tot,total_r2=tot/len(ii)*r**2)
    return out,H,tag,pts
if __name__=='__main__':
    for law,ep in [(a,b) for a,b in (('C3','p2'),('C3graw','p2'),('C3gcorr','p2'),('C3gcorr','m0'))]:
        o,*_=report(law,ep); print(o)
