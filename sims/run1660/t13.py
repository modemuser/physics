import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
from t9 import matrix
from t12 import wall
out={}
for m0,width in ((0.15,0.0),(0.3,0.0),(0.15,6.0)):
    mx,x1,x2=wall(m0,60,width); N=len(mx); x=np.arange(N)/2.0
    M=matrix(mx); ev,vec=np.linalg.eig(M); E=-np.angle(ev)
    near=np.array([i for i in range(len(E)) if abs(E[i])<(0.001 if width==0 else 0.001)])
    V=vec[:,near]; Q_,_=np.linalg.qr(V); V=Q_
    dist=np.minimum(abs(x-x1),abs(x-x2)); 
    # per-site mask (16 comps): weight at sites with dist > 2.5 cubes
    far=np.tile((dist>2.5).astype(float),16)  # comp-major (16,N) flattened
    Q=V.conj().T@(far[:,None]*V); q=np.linalg.eigvalsh(Q)
    print('m0',m0,'width',width,'n(E~0)',len(near),'eigenvalues of far-weight operator:',np.round(q,3))
    # profile of summed density of the states with large far weight (JR candidates)
    w,U=np.linalg.eigh(Q); J=V@U[:,w>0.02]
    dens=(abs(J.reshape(16,N,-1))**2).sum((0,2))
    nJ=J.shape[1]
    # fit decay on one side of wall x1: x in (x1+3, x1+12) and (x1-12,x1-3)
    sel=(x>x1+2.5)&(x<x1+9)
    p=np.polyfit(x[sel],np.log(dens[sel]+1e-30),1)
    # averaged over the two sides
    selL=(x<x1-2.5)&(x>x1-9)
    pL=np.polyfit(x[selL],np.log(dens[selL]+1e-30),1)
    print('   JR-like states',nJ,' density decay rate (per cube) right of wall',-p[0],' left',pL[0],' predicted 2*kappa=4*m0 =',4*m0, ' (kappa=m0/c=2 m0)')
    out[f'{m0}_{width}']=dict(n0=int(len(near)),farq=[float(a) for a in q],nJR=int(nJ),rate_R=float(-p[0]),rate_L=float(pL[0]),pred=4*m0)
json.dump(out,open('t13.json','w'))
