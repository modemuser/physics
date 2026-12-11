import os; os.chdir('<local-path>')
import os; os.environ.setdefault('OMP_NUM_THREADS','2')
import sys; sys.path.insert(0,'<local-path>')
from lib84 import *
import json
N=128; m0=0.3; wid=5; x=np.arange(N); xa,xb=N//4,3*N//4
s=np.tanh((x-xa+0.5)/wid)-np.tanh((x-xb+0.5)/wid); mx=m0*(1-s)
U=build_U(N,mx).toarray()
Tt,Zt=sl.schur(U,output='complex'); eps=-np.angle(np.diag(Tt))
zero=abs(eps)<1e-7; Z0=Zt[:,zero]               # 16 zero modes
neg=Zt[:,eps<-1e-7]
site=np.tile(x,16)
Sa=np.exp(-((x-xa)/12.0)**2)  # smooth window weights
def wnd(c,Wn): d=np.minimum((x-c)%N,(c-x)%N); return (d<=Wn).astype(float)
# split zero space into the part at wall A and at wall B: eigenvectors of window projector
WA=np.tile(wnd(xa,N//4-1),16)
M=Z0.conj().T@(WA[:,None]*Z0); w,v=np.linalg.eigh(M); print('window split eigenvalues',np.round(w,6))
ZA=Z0@v[:,w>0.5]; ZB=Z0@v[:,w<=0.5]
# inside each wall: separate compact (flat) from extended: compact = vanishing beyond 4 sites of the wall
far=np.tile((np.minimum((x-xa)%N,(xa-x)%N)>4).astype(float),16)
M2=ZA.conj().T@(far[:,None]*ZA); w2,v2=np.linalg.eigh(M2); print('far weight eigenvalues at A',np.round(w2,6))
n_flat=int((w2<1e-8).sum()); print('compact (flat) zero states at wall A:',n_flat,' extended:',len(w2)-n_flat)
Zflat=ZA@v2[:,w2<1e-8]; Zext=ZA@v2[:,w2>=1e-8]
res=dict(n_zero_A=int(ZA.shape[1]),n_zero_B=int(ZB.shape[1]),n_flat_A=n_flat,n_ext_A=int(Zext.shape[1]))
# charge configs: charge density rho = diag(D) - 1/2 (per orbital) summed over comps
def rho(Dm): return np.real(np.diag(Dm)).reshape(16,N).sum(0)-8.0
Dsea=neg@neg.conj().T
def Qwin(Dm,c,Wn): return float(rho(Dm)[wnd(c,Wn)>0].sum())
cfg={}
for name,Zs in (('all_empty',None),('fill_all_A',ZA),('fill_ext_A',Zext),('fill_flat_A',Zflat),('fill_3_of_ext_A',Zext[:,:3]),('fill_all_A_and_B',Z0)):
    Dm=Dsea.copy() if Zs is None else Dsea+Zs@Zs.conj().T
    cfg[name]=dict(Q_A=Qwin(Dm,xa,24),Q_B=Qwin(Dm,xb,24),total=float(rho(Dm).sum()))
    print(name,cfg[name])
res['configs']=cfg
# charge density profile for all_empty vs fill_all_A (sum over comps), near wall A
res['rho_empty_profile_A']=[float(v) for v in rho(Dsea)[xa-8:xa+9]]
# is the charge density at wall a sum of -1/2 |zero mode|^2 : compare
d0=(np.abs(ZA)**2).reshape(16,N,-1).sum((0,2))
res['rho_vs_-0.5D0_maxdiff']=float(abs(rho(Dsea)-(-0.5*(np.abs(Z0)**2).reshape(16,N,-1).sum((0,2)))).max())
json.dump(res,open('results_t3b.json','w'),indent=1)
