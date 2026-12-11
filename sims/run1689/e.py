import sys; sys.path.insert(0,'<local-path>')
from lib89 import *
R={}
M=Mfam(D2); P3=cpl(3); mu=np.linalg.eigvalsh(M)-1
# (a) crossing as events of two between hands: X_ev = (1/sqrt2) Z (x) 1 + swap(T1) (x) (M-1)
Z=np.diag([1]*24+[-1]*24).astype(complex)
Xev=Z/np.sqrt(2)+swapX(np.kron(T1,M-np.eye(3)))
for m in (0.05,0.1):
    z=np.zeros(3); U0=U0big(z,np.eye(3),np.eye(3)); w,v=np.linalg.eigh(Xev); U=(v*np.exp(-1j*m*w))@v.conj().T@U0
    ph=np.sort(np.abs(np.angle(np.linalg.eigvals(U))))
    R['events-as-crossing: rest phases/m, m=%g (unique)'%m]=np.unique(np.round(ph/m,3)).tolist()
cth=np.cos(D2+2*np.pi*np.arange(3)/3); r=np.sqrt(0.5+2*cth**2)
R['predicted r_n = sqrt(1/2 + 2 cos^2(delta+2 pi n/3))']=np.sort(r).tolist()
R['ratios of r_n sorted, Q']=[float(np.sort(r)[1]/np.sort(r)[0]),float(np.sort(r)[2]/np.sort(r)[1]),Qkoide(r)]
# (b) generator form M-1 only (no stay part): masses m |lambda_n - 1|
sv=np.sort(np.abs(mu)); R['crossing K = M-1 singular values']=sv.tolist()
# (c) ordered product of the three events as the crossing (unitary, not Hermitian): use its Hermitian part?
Hs=sides(D2); Uf=Hs[2]@Hs[1]@Hs[0]
R['Uf eigenphases']=np.sort(np.angle(np.linalg.eigvals(Uf))).tolist()
# (d) events in the thirds + K=1 crossing: rest phases vs cos nu = cos m cos theta_n
sys.path.insert(0,'<local-path>')
from t1 import AR
def Vf(k,Uf_,hand):
    k=np.asarray(k,float); A=L57.Astar(k) if hand=='L' else AR(k); B=L57.Arev(k) if hand=='L' else AR(-k).conj().T
    Ab=np.kron(A,Uf_); Bb=np.kron(B,Uf_.conj().T); Zb=np.zeros_like(Ab)
    return np.kron(L57.Rev,np.eye(3))@np.block([[Ab,Zb],[Zb,Bb]])@np.kron(L57.S8,np.eye(3))
th=np.angle(np.linalg.eigvals(Uf))
for m in (0.0,0.2):
    z=np.zeros(3); Zb=np.zeros((24,24)); U0=np.block([[Vf(z,Uf,'L'),Zb],[Zb,Vf(z,Uf,'R')]]); X=swapX(np.kron(T1,np.eye(3)))
    w,v=np.linalg.eigh(X); U=(v*np.exp(-1j*m*w))@v.conj().T@U0
    ph=np.sort(np.abs(np.angle(np.linalg.eigvals(U))))
    R['events in the thirds + crossing K=1: rest |phases| (unique), m=%g'%m]=np.unique(np.round(ph,4)).tolist()
R['predicted arccos(cos m cos theta_n), m=0.2']=sorted(np.round(np.arccos(np.cos(0.2)*np.cos(th)),4).tolist())
# law at k != 0 for events in thirds, crossing K=1: test cos w = cos m cos(phi_j(k) +- theta_n)
k=np.array([.4,-.7,.5]); m=0.3
Zb=np.zeros((24,24)); U0=np.block([[Vf(k,Uf,'L'),Zb],[Zb,Vf(k,Uf,'R')]]); X=swapX(np.kron(T1,np.eye(3)))
w,v=np.linalg.eigh(X); U=(v*np.exp(-1j*m*w))@v.conj().T@U0
R['free tick with events in thirds: involution X U0 X vs U0^-1 (dev)']=float(np.abs(X@U0@X-np.linalg.inv(U0)).max())
ph_free=np.angle(np.linalg.eigvals(Vf(k,Uf,'L')))
pred=[]
for p_ in ph_free: 
    w_=np.arccos(np.clip(np.cos(m)*np.cos(p_),-1,1)); pred+=[w_,-w_]
R['events in thirds: cos law with the ACTUAL free phases of the 24-dim L tick (dev)']=float(cmpset(np.angle(np.linalg.eigvals(U)),np.array(pred+pred)))
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_,v in R.items(): print(k_,':',json.dumps(v,default=str)[:600])
