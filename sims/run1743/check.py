# run 1743: numeric check of the identities of Physics/Matter/RealMeeting.lean, in the Lean conventions
# (Lx.. from CombinedTick, Rx.. from RightHandIsBackward, Mm, T1 = -S8 T2, Vs, VsR, K = [[0,-T1^T],[T1,0]]).
import numpy as np
rng=np.random.default_rng(1743)
Lx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]],float)
Ly=np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]],float)
Lz=np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]],float)
Rx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]],float)
Ry=np.array([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]],float)
Rz=np.array([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]],float)
I4=np.eye(4); Z4=np.zeros((4,4))
blk=lambda a,b,c,d: np.block([[a,b],[c,d]])
J8=np.ones((8,8)); S8=J8/4-np.eye(8); Rev=blk(Z4,I4,I4,Z4)
D2=lambda X,Y: blk(X,Z4,Z4,Y)
F=lambda c,s,L: c*I4-s*L
def tick(c,s,Ls,order):
    # A = Fz Fy Fx, B = Fx Fy Fz
    Fx,Fy,Fz=[F(c[i],s[i],Ls[i]) for i in range(3)]
    A=Fz@Fy@Fx; B=Fx@Fy@Fz
    return Rev@D2(A,B)@S8
Vs =lambda c,s: tick(c,s,[Lx,Ly,Lz],0)
VsR=lambda c,s: tick(c,s,[Rx,Ry,Rz],0)
Mm=np.array([[1,-1,-1,-1],[-1,-1,-1,1],[-1,1,-1,-1],[-1,-1,1,-1]])/2
T2=blk(Mm,Z4*0,Z4,Mm)  # placeholder fixed below
T2=np.block([[Mm,np.zeros((4,4))],[np.zeros((4,4)),Mm]]) if False else None
Z8=np.zeros((8,8)); T2=np.zeros((8,8)); T2[:4,:4]=Mm; T2[4:,4:]=Mm
T1=-(S8@T2)
K=np.block([[Z8,-T1.T],[T1,Z8]]); X=np.block([[Z8,T1.T],[T1,Z8]]); Zh=np.diag(np.r_[np.ones(8),-np.ones(8)])
e=lambda M: abs(M).max()
res={}
res['K^2=-1']=e(K@K+np.eye(16)); res['K^T=-K']=e(K.T+K); res['X^2=1']=e(X@X-np.eye(16)); res['K=XZ']=e(K-X@Zh)
res['XK+KX']=e(X@K+K@X)
worst=dict.fromkeys(['U orth','KU=U^T K','XU=U^T X','W orth','W+W^T=c(U+U^T)','(aX+bK)^2'],0.)
for _ in range(20):
    th=rng.uniform(-3,3,3); c=np.cos(th/2); s=np.sin(th/2)   # c_a^2+s_a^2=1
    m=rng.uniform(-3,3); a,b=rng.normal(size=2)
    U=np.block([[Vs(c,s),Z8],[Z8,VsR(c,s)]])
    W=(np.cos(m)*np.eye(16)-np.sin(m)*K)@U
    worst['U orth']=max(worst['U orth'],e(U.T@U-np.eye(16)))
    worst['KU=U^T K']=max(worst['KU=U^T K'],e(K@U-U.T@K))
    worst['XU=U^T X']=max(worst['XU=U^T X'],e(X@U-U.T@X))
    worst['W orth']=max(worst['W orth'],e(W@W.T-np.eye(16)))
    worst['W+W^T=c(U+U^T)']=max(worst['W+W^T=c(U+U^T)'],e(W+W.T-np.cos(m)*(U+U.T)))
    Y=a*X+b*K; worst['(aX+bK)^2']=max(worst['(aX+bK)^2'],e(Y@Y-(a*a-b*b)*np.eye(16)))
    # eigen bridge: cos omega = cos m cos phi on common eigenspaces
    ev=np.sort(np.linalg.eigvalsh(U+U.T)/2)  # cos phi
    w=np.sort(np.cos(np.angle(np.linalg.eigvals(W))))
    worst.setdefault('sorted cos omega vs cos m cos phi',0.)
    worst['sorted cos omega vs cos m cos phi']=max(worst['sorted cos omega vs cos m cos phi'],e(np.sort(np.cos(m)*np.concatenate([ev]))-w))
res.update(worst)
for k,v in res.items(): print(f'{k:40s} {v:.2e}')
