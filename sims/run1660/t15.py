import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
def nullA(pairs,tol=1e-8):
    """solve A X = Y A for list of (X,Y): returns dimension of solution space and singular values"""
    n=pairs[0][0].shape[0]; rows=[]
    for X,Y in pairs: rows.append(np.kron(X.T,np.eye(n))-np.kron(np.eye(n),Y))
    M=np.vstack(rows); s=np.linalg.svd(M,compute_uv=False)
    return int((s<tol).sum()),s[-3:]
rng=np.random.default_rng(2)
Vb=lambda p: np.conj(VR(-p))
ks3=[rng.normal(size=3) for _ in range(5)]
ks1=[np.array([x,0,0.]) for x in rng.uniform(0.2,2.5,5)]
res={}
for lab,ks in (('3D generic k',ks3),('1D axis k',ks1)):
    # A: V_L(k) -> Vb(k)^{-1}
    A=nullA([(VL(k),np.linalg.inv(Vb(k))) for k in ks])
    B=nullA([(Vb(k),np.linalg.inv(VL(k))) for k in ks])
    # L (x) R class (run1659 Y): A: V_L -> V_R^{-1}  (T1)
    A2=nullA([(VL(k),np.linalg.inv(VR(k))) for k in ks])
    # inverse at same k for L: V_L -> V_L^{-1}
    A3=nullA([(VL(k),np.linalg.inv(VL(k))) for k in ks])
    A4=nullA([(VL(k),VR(k)) for k in ks])
    print(lab,'dims: VL->Vb^-1',A[0],' Vb->VL^-1',B[0],' VL->VR^-1 (run1659 Y)',A2[0],' VL->VL^-1',A3[0],' VL->VR',A4[0],flush=True)
    res[lab]=dict(VL_to_Vbinv=A[0],Vb_to_VLinv=B[0],VL_to_VRinv=A2[0],VL_to_VLinv=A3[0],VL_to_VR=A4[0])
json.dump(res,open('t15.json','w'))
