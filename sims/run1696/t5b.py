from lib96 import *
import itertools, json
rng=np.random.default_rng(5)
def vecs(ps):
    P=Psi_of(ps); return nv(chiL(P))[1], nv(chiR(P))[1]
def tens(ps):
    P=Psi_of(ps); return np.array([[np.trace(P.conj().T@sig[a]@P@sig[b]).real for b in range(3)] for a in range(3)])
S=[rng.normal(size=4)+1j*rng.normal(size=4) for _ in range(40)]
out=[]
def fitmap(X,Y):   # Y = M X
    Xm=np.array(X).T; Ym=np.array(Y).T; M=Ym@np.linalg.pinv(Xm); return M,np.abs(M@Xm-Ym).max()
for perm in itertools.permutations(range(4)):
    Pm=np.zeros((4,4)); 
    for i,j in enumerate(perm): Pm[j,i]=1
    sgn=round(np.linalg.det(Pm))
    X_L=[];X_R=[];Y_L=[];Y_R=[]
    for ps in S:
        a,b=vecs(ps); c,d=vecs(Pm@ps); X_L.append(a);X_R.append(b);Y_L.append(c);Y_R.append(d)
    ML,eL=fitmap(X_L,Y_L); MR,eR=fitmap(X_R,Y_R); MLx,eLx=fitmap(X_L,Y_R); MRx,eRx=fitmap(X_R,Y_L)
    if sgn==1:
        orthL=np.abs(ML@ML.T-np.eye(3)).max(); 
        out.append((perm,sgn,'LL err %.1e RR err %.1e'%(eL,eR),'det ML %.0f det MR %.0f'%(round(np.linalg.det(ML)),round(np.linalg.det(MR))),'ML==MR? %s'%np.allclose(ML,MR)))
    else:
        out.append((perm,sgn,'L->R err %.1e R->L err %.1e'%(eLx,eRx),'det %.0f %.0f'%(round(np.linalg.det(MLx)),round(np.linalg.det(MRx))),'MLx==MRx? %s'%np.allclose(MLx,MRx)))
# tensor action for an even perm: t -> M t M^T ?
perm=(1,0,3,2); Pm=np.zeros((4,4))
for i,j in enumerate(perm): Pm[j,i]=1
X=[];Y=[]
Xv=[];Yv=[]
for ps in S:
    a,_=vecs(ps); c,_=vecs(Pm@ps); Xv.append(a); Yv.append(c)
ML,_=fitmap(Xv,Yv)
e=max(np.abs(tens(Pm@ps)-ML@tens(ps)@ML.T).max() for ps in S)
for o in out[:6]: print(o)
print('even perms: M_L==M_R for all?',all(o[4].endswith('True') for o in out if o[1]==1))
print('odd perms: L->R map equals R->L map for all?',all(o[4].endswith('True') for o in out if o[1]==-1))
print('perm (01)(23): rotation M_L =',np.round(ML,3).tolist(),' tensor t -> M t M^T err',e)
json.dump(dict(even_all_ML_eq_MR=all(o[4].endswith('True') for o in out if o[1]==1),odd_all=all(o[4].endswith('True') for o in out if o[1]==-1),ML=ML.tolist(),terr=float(e)),open('res5b.json','w'))
print('--- double transposition and 3-cycle in detail')
for perm in [(1,0,3,2),(2,3,0,1),(3,2,1,0),(0,2,3,1),(1,0,2,3)]:
    Pm=np.zeros((4,4))
    for i,j in enumerate(perm): Pm[j,i]=1
    sgn=round(np.linalg.det(Pm))
    XL=[];XR=[];YL=[];YR=[]
    for ps in S:
        a,b=vecs(ps); c,d=vecs(Pm@ps); XL.append(a);XR.append(b);YL.append(c);YR.append(d)
    if sgn==1: M1,_=fitmap(XL,YL); M2,_=fitmap(XR,YR); print(perm,'even: v_L->',np.round(M1,3).tolist(),' v_R->',np.round(M2,3).tolist())
    else: M1,_=fitmap(XL,YR); M2,_=fitmap(XR,YL); print(perm,'odd: v_L -> v_R-slot',np.round(M1,3).tolist(),' v_R -> v_L-slot',np.round(M2,3).tolist())
