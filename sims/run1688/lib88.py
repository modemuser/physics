import sys, json
sys.path.insert(0,'<local-path>')
from lib56 import *
eps=np.zeros((3,3,3)); eps[0,1,2]=eps[1,2,0]=eps[2,0,1]=1; eps[0,2,1]=eps[2,1,0]=eps[1,0,2]=-1
def Unet(k): k=np.asarray(k,float); return Rev@D(k)@S8
def sector_J(Vf,tol=1e-6):
    """spin generators J_a (8x8 hermitian) built at k=0 from first-order generators of the tick Vf:
    -1 sector spin1 (S_a), +1 sector: Weyl doublets spin 1/2, static state 0. Returns J list or None, info"""
    V0=Vf(np.zeros(3)); w,Vv=np.linalg.eigh((V0+V0.conj().T)/2)
    info={}
    h=1e-5; dV=[]
    for a in range(3):
        e=np.zeros(3); e[a]=h; dV.append((Vf(e)-Vf(-e))/(2*h))
    J=[np.zeros((8,8),complex) for _ in range(3)]
    for s in (-1,1):
        P=Vv[:,np.abs(w-s)<1e-6]; n=P.shape[1]
        g=[(-1j*s*P.conj().T@dV[a]@P) for a in range(3)]; g=[(x+x.conj().T)/2 for x in g]
        # dimension of the non-static part: nullspace common to all g
        M=np.vstack(g); u,sv,vh=np.linalg.svd(M)
        info['sector%+d'%s]=dict(dim=n,gsv=np.round(sv,6).tolist())
        # moving part = span of g images
        Gall=sum(x@x for x in g)
        ew,ev=np.linalg.eigh(Gall)
        mov=ev[:,ew>tol]; st=ev[:,ew<=tol]
        g=[mov.conj().T@x@mov for x in g]
        # scale: spin-1: g=S/2 -> J=2g; spin1/2 (dim 4) g=sigma/2 -> J=g
        sc=2 if mov.shape[1]==3 else 1
        Jm=[sc*x for x in g]
        # sign check
        c=Jm[0]@Jm[1]-Jm[1]@Jm[0]; 
        sgn=np.sign((c*(1j*Jm[2])).real.sum()) 
        if sgn<0: Jm=[-x for x in Jm]
        err=max(np.abs(Jm[0]@Jm[1]-Jm[1]@Jm[0]-1j*Jm[2]).max(),np.abs(Jm[1]@Jm[2]-Jm[2]@Jm[1]-1j*Jm[0]).max())
        j2=sum(x@x for x in Jm); info['sector%+d'%s]['movdim']=int(mov.shape[1]); info['sector%+d'%s]['comm_err']=float(err); info['sector%+d'%s]['J2eig']=np.round(np.linalg.eigvalsh(j2),6).tolist()
        for a in range(3):
            J[a]+=P@mov@Jm[a]@mov.conj().T@P.conj().T
    return J,info
