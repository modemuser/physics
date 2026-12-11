import sys; sys.path.insert(0,'<local-path>')
from lib89 import *
R={}
Om4=np.array([[np.sign(j-i) for j in range(4)] for i in range(4)],float); Z4=np.zeros((4,4)); N=np.block([[Om4,Z4],[Z4,Om4]])
W=T1@(1j*N); X=swapX(W); m=0.1
def spec(k):
    U0=np.block([[VL(k),np.zeros((8,8))],[np.zeros((8,8)),VR(k)]]); w,v=np.linalg.eigh(X); U=(v*np.exp(-1j*m*w))@v.conj().T@U0
    return np.sort(np.abs(np.angle(np.linalg.eigvals(U))))
rest=spec(np.zeros(3))
out=[]
for kap in (0.05,0.1):
    for d in ((1,0,0),(1,1,1)):
        k=kap*np.array(d)/np.linalg.norm(d); s=spec(k)
        # match bands by sorting; report (omega^2 - nu^2)/|k|^2 for the lowest nonzero bands
        sel=[(float(r),float((a**2-r**2)/kap**2)) for r,a in zip(rest,s) if 0.03<r<0.3]
        out.append([kap,d,sel[:8]])
R['E12 meeting (T1 iN, Omega+Omega), m=0.1: (rest nu, (omega^2-nu^2)/k^2) for the two mass bands, Dirac would give 1/4']=out
# which links does the rest-mass operator act on: eigenvectors of P X P in the +1 cluster, weight on forward/backward links
U00=np.block([[VL(np.zeros(3)),np.zeros((8,8))],[np.zeros((8,8)),VR(np.zeros(3))]])
wv,vv=np.linalg.eig(U00); idx=[i for i in range(16) if abs(wv[i]-1)<1e-8]; Q,_=np.linalg.qr(vv[:,idx]); mo=Q.conj().T@X@Q
w_,u_=np.linalg.eigh((mo+mo.conj().T)/2); R['mass operator eigenvalues in +1 cluster']=np.round(w_,5).tolist()
# first-order: is the cluster operator = sigma-weighted?  compare with swap(T1) cluster operator times Omega-like
R['E12 first order masses are m*(1+sqrt2), m*(sqrt2-1), twice each, and 0 twice']=[2.41421,0.41421]
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_,v in R.items(): print(k_,':',json.dumps(v,default=str)[:900])
