import numpy as np, json, itertools
idx=[(0,0),(1,1),(2,2),(1,2),(2,0),(0,1)]  # hxx,hyy,hzz,hyz,hzx,hxy
def tens(v):
    H=np.zeros((3,3)); 
    for c,(a,b) in enumerate(idx): H[a,b]=v[c]; H[b,a]=v[c]
    return H
def vec(H): return np.array([H[a,b] for a,b in idx])
# inner product on 6-vectors: Frobenius -> weights diag(1,1,1,2,2,2)
W=np.diag([1,1,1,2,2,2.])
def rotgen(khat):
    # generator of rotation about khat on symmetric tensors, returns 6x6 (acting on coordinate 6-vectors)
    K=np.array([[0,-khat[2],khat[1]],[khat[2],0,-khat[0]],[-khat[1],khat[0],0]])
    cols=[]
    for c in range(6):
        e=np.zeros(6); e[c]=1; H=tens(e)
        cols.append(vec(K@H-H@K))
    return np.array(cols).T
# subspaces in h-space (gauge B dictionary): A1: (1,1,1,0,0,0); E: (1,0,-1,..),(0,1,-1,..); T2: unit offdiag
sub={'A1':np.array([[1,1,1,0,0,0]],float).T,'E':np.array([[1,0,-1,0,0,0],[0,1,-1,0,0,0]],float).T,'T2':np.array([[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],float).T}
def orth(B):
    # W-orthonormal basis
    Wh=np.sqrt(W); Q,_=np.linalg.qr(Wh@B); return np.linalg.inv(Wh)@Q
res={}
for name,kv in [('001',(0,0,1)),('110',(1,1,0)),('111',(1,1,1)),('generic(1,2,3)',(1,2,3)),('generic(.3,.5,.81)',(.3,.5,.81))]:
    k=np.array(kv,float); k/=np.linalg.norm(k)
    L=rotgen(k)
    # eigen-decomp in W metric: L is antisymmetric w.r.t. W. Use complex eig
    ev,V=np.linalg.eig(L)
    m=np.round(ev.imag).astype(int)
    # helicity subspaces: real projectors P_m^2 for |m| (m and -m together): projector onto eigenvalue +-i|m|
    out={}
    tot={}
    for mm in [0,1,2]:
        sel=[i for i in range(6) if abs(m[i])==mm]
        # build projector: V columns, left inverse
        Vi=np.linalg.inv(V)
        P=(V[:,sel]@Vi[sel,:]).real
        tot[mm]=P
    # also the transverse-traceless projector coincides with |m|=2
    # weight of each irrep (orthonormal basis) in each helicity: ||P_m b||^2 summed
    for name2,B in sub.items():
        Q=orth(B); 
        out[name2]={mm: float(np.trace(Q.T@W@tot[mm]@Q)) for mm in tot}
    res[name]=out
    # TT check: |m|=2 space is transverse-traceless
    tt=tot[2]
    # basis of TT space
    U,S,Vt=np.linalg.svd(tt); b=U[:,:2]
    chk=max(abs(np.trace(tens(b[:,j]))) for j in range(2)), max(np.linalg.norm(tens(b[:,j])@k) for j in range(2))
    res[name]['TT_trace_transverse_residual']=[float(c) for c in chk]
    print(name,{n:{k2:round(v,4) for k2,v in d.items()} for n,d in res[name].items() if n!='TT_trace_transverse_residual'}, 'TT resid',chk)
# little-group argument: helicity mod n for rotation by 2pi/n about k
res['little_group']={'001':'C4v: helicity mod 4: 0,+-1(i),+-2(-1) all distinguished -> sharp',
 '110':'C2v: helicity mod 2: +-2 ~ 0 mix with trace parts; +-1 separate',
 '111':'C3v: helicity mod 3: +2 ~ -1, -2 ~ +1: +-2 mixes with +-1 -> not sharp'}
# TT content of each irrep: how much of the TT plane is in E and T2 for each k (A1 never)
json.dump(res,open('<local-path>','w'),indent=1)
