import sys, json, numpy as np
sys.path.insert(0,'<local-path>')
from lib89 import *
out={}
Jint=np.array([[0,-1],[1,0.]])
def realify(Mc):
    n=Mc.shape[0]; R=np.zeros((2*n,2*n))
    for i in range(n):
        for j in range(n):
            R[2*i:2*i+2,2*j:2*j+2]=Mc[i,j].real*np.eye(2)+Mc[i,j].imag*Jint
    return R
P=cpl(3).real; S=P+P.T; Kt=P-P.T
def sv(K): return np.sort(np.linalg.svd(K,compute_uv=False))
def Qk(s): s=np.sort(np.abs(s)); return float(s.sum()/np.sqrt(s).sum()**2)
# ---- A. REAL hand-quarter-turn reading: crossing = Sigma x (a + s S) + Y x (c Kt): copy matrix W = T1 x (a + sS + c Kt) (real circulant, non symmetric)
d=2/9; a=1.0; s=np.cos(d)/np.sqrt(2); c=np.sin(d)/np.sqrt(2)
Kreal=a*np.eye(3)+s*S+c*Kt
out['A real circulant singular values']=sv(Kreal).tolist()
out['A degenerate pair? sv1-sv2']=float(abs(sv(Kreal)[1]-sv(Kreal)[2]))
out['A Koide eigenvalues (guide shape, Hermitian)']=sorted([float(1+np.sqrt(2)*np.cos(d+2*np.pi*n/3)) for n in range(3)])
out['A law_dev (cos w = cos(m sigma)cos phi) for real circulant']=law_dev(Kreal)
# X^2 for the 16-dim: Sigma x A + Y x B ; verify X^2 = A^2 - B^2 + Zh x [A,B]
T=np.real(T1); Z8=np.zeros((8,8))
Sig=np.block([[Z8,T.T],[T,Z8]]); Y=np.block([[Z8,-T.T],[T,Z8]])
A_=a*np.eye(3)+s*S; B_=c*Kt
Xr=np.kron(Sig,A_)+np.kron(Y,B_)
out['X real symmetric']=float(np.abs(Xr-Xr.T).max())
X2=Xr@Xr; Zh=np.diag(np.r_[np.ones(8),-np.ones(8)])
out['X^2 - (1 x (A^2 - B^2))']=float(np.abs(X2-np.kron(np.eye(16),A_@A_-B_@B_)).max())
out['X eigenvalue moduli = |alpha_n + i beta_n|']=sorted(set(np.round(np.abs(np.linalg.eigvalsh(Xr)),6)))
# ---- B. Hermitian family matrix with i supplied by an added doubling J_int: copy matrix = real form of M (6x6) ; crossing K = M^R (single) and M^R M^R (T1 route)
MR=realify(Mfam(d))
out['B sv(M^R)']=sv(MR).tolist(); out['B law_dev K=M^R']=law_dev(MR)
K2=MR@MR; sv2=sv(K2); out['B sv(M^R M^R)']=sv2.tolist(); out['B law_dev K=M^R M^R']=law_dev(K2)
# distinct values with multiplicity two, Koide
u=np.unique(np.round(sv2,10)); out['B distinct sv']=u.tolist(); out['B Q (Koide) of M^2 singular values']=Qk(u)
out['B ratios']=[float(u[1]/u[0]),float(u[2]/u[1])]
# mass law at rest: eigenphases of U with k=0
# ---- C. particle / antiparticle: internal reflection Zi with copy reflection R (swap copies 2,3 => indices 1,2)
Rc=np.eye(3)[[0,2,1]]; Zi=np.diag([1,-1.])
G=np.kron(Rc,Zi); out['C (R x Z_int) M^R (R x Z_int)^T - M^R']=float(np.abs(G@MR@G.T-MR).max())
out['C J_int anticommutes with R x Z_int']=float(np.abs(G@np.kron(np.eye(3),Jint)@G.T+np.kron(np.eye(3),Jint)).max())
# ---- D. event with both signs in one meeting, mu/e for candidate skew shares
def delta_from_mue(r=206.768283):
    from scipy.optimize import brentq
    f=lambda dd: (lambda l:(l[1]/l[0])**2-r)(np.sort(np.abs([1+np.sqrt(2)*np.cos(dd+2*np.pi*n/3) for n in range(3)])))
    return brentq(f,0.05,0.25)
def mue(dd):
    l=np.sort(np.abs([1+np.sqrt(2)*np.cos(dd+2*np.pi*n/3) for n in range(3)])); return float((l[1]/l[0])**2), float((l[2]/l[1])**2)
dg=delta_from_mue(); out['delta from mu/e (guide)']=dg
cands={'2/9':2/9,'asin(2/9)':np.arcsin(2/9),'atan(2/9)':np.arctan(2/9),'asin(sqrt(1/20))':np.arcsin(np.sqrt(1/20)),'asin(sqrt(1/21))':np.arcsin(np.sqrt(1/21)),'asin(1/sqrt(20.5))':np.arcsin(np.sqrt(1/20.5)),'sin^2=(2/9)^2':np.arcsin(2/9),'sin^2 = 2/9*... p(1-p)=2/9 :asin(sqrt(2/9))':np.arcsin(np.sqrt(2/9)),'sin^2 = 1/19.6':np.arcsin(np.sqrt(1/19.6)),'tan^2=1/20':np.arctan(np.sqrt(1/20)),'tan^2=1/19':np.arctan(np.sqrt(1/19)),'pi/12':np.pi/12,'pi/9':np.pi/9,'pi/15':np.pi/15,'2pi/30':2*np.pi/30,'tan= (2/9)':np.arctan(2/9)}
tab={}
for k,v in cands.items():
    me,tm=mue(v); tab[k]={'delta':float(v),'rel dev from guide delta':float((v-dg)/dg),'mu/e':me,'tau/mu':tm,'sin^2':float(np.sin(v)**2)}
out['D candidates']=tab
out['D sin^2(2/9)']=float(np.sin(2/9)**2); out['D cos^2(2/9)']=float(np.cos(2/9)**2); out['D sin^2(guide delta)']=float(np.sin(dg)**2)
json.dump(out,open('c_results.json','w'),indent=1,default=str)
for k,v in out.items():
    if k!='D candidates': print(k,v)
for k,v in tab.items(): print(k,{a:round(b,6) for a,b in v.items()})
