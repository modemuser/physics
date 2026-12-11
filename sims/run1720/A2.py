# Test A (cont.): density of two-quantum states near equal sharing, K along (111), K=0.4 and 0.2; theta band
import numpy as np, json
def th(k): return 0.5*np.arccos(np.clip(np.prod(np.cos(k),axis=-1),-1,1))
n=np.array([1,1,1.])/np.sqrt(3); e1=np.array([1,-1,0])/np.sqrt(2); e2=np.cross(n,e1)
out={}
for K in (0.4,0.2):
    E0=2*th(K/2*n); Eend=th(K*n)
    par=np.linspace(-0.6*K,0.6*K,1201); hp=0.05*K*4
    w=np.linspace(-0.2,0.2,161)
    PA,A,B=np.meshgrid(par,w*K*0.5,w*K*0.5,indexing='ij')   # perpendicular range +-0.1K  (E_perp ~ 2.5*(0.1K)^2... )
    q=PA[...,None]*n+A[...,None]*e1+B[...,None]*e2
    E=th(K/2*n+q)+th(K/2*n-q)
    dq=(par[1]-par[0])*(w[1]-w[0])*K*0.5*(w[1]-w[0])*K*0.5
    d=(E-E0).ravel()
    lo=(Eend-E0)*1.2; hi=-lo*0.6
    edges=np.linspace(lo,hi,25)
    h,_=np.histogram(d,bins=edges); rho=h*dq/(edges[1]-edges[0])
    out[K]=dict(E0_minus_Eend=float(E0-Eend),edges=edges.tolist(),rho=rho.tolist())
    print('K',K,'E0-Eend',E0-Eend)
    for a,b,r in zip(edges[:-1],edges[1:],rho): print('  (E-E0)/(E0-Eend) in [%.2f,%.2f]: rho=%.4e'%(a/(E0-Eend),b/(E0-Eend),r))
json.dump(out,open('sims/run1720/A2.json','w'))
