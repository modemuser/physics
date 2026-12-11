from lib2 import *
X1=swapW(T1); X2=swapW(T2)
h=1e-6
def cluster(Uf,sign=1):
    V0=Uf(np.zeros(3)); w,v=np.linalg.eig(V0); idx=[i for i in range(16) if abs(w[i]-sign)<1e-8]; Q,_=np.linalg.qr(v[:,idx]); return Q
def Gens(Uf,Q):
    G=[]
    for a in range(3):
        e=np.zeros(3); e[a]=h; G.append(Q.conj().T@((Uf(e)-Uf(-e))/(2*h))@Q/1j)
    return [(g+g.conj().T)/2 for g in G]
Q=cluster(U0); G=Gens(U0,Q); cas=sum(g@g for g in G); ew,evv=np.linalg.eigh(cas); sub=evv[:,ew>.5]
al=[2*sub.conj().T@g@sub for g in G]
Pi0=Q@sub@sub.conj().T@Q.conj().T     # 16x16 projector on spin-1/2 states at k=0
print('Pi0 commutes with X1',np.abs(Pi0@X1-X1@Pi0).max(),' with X2',np.abs(Pi0@X2-X2@Pi0).max())
def first_order(X):
    Xp=sub.conj().T@Q.conj().T@X@Q@sub
    bet=-Xp
    leak=np.abs((np.eye(len(Q))-Q@sub@sub.conj().T@Q.conj().T)@X@Q@sub).max()   # X maps spin-1/2 out of itself?
    return bet,leak
cands={'swap(T1)':X1,'swap(T2)':X2,'swap(1)':swapW(np.eye(8)),'swap(C8)':swapW(C8),'swap(Rev)':swapW(Rev.real)}
m=0.2; k=np.array([.05,.03,.02]); kn=np.linalg.norm(k)
print('Dirac first-order test on the 8 spin-1/2 states (beta = -P X P):')
for nm,X in cands.items():
    bet,leak=first_order(X)
    herm=np.abs(bet-bet.conj().T).max(); b2=np.abs(bet@bet-np.eye(8)).max(); ac=max(np.abs(a@bet+bet@a).max() for a in al)
    print(' %-10s leak out of spin-1/2 %.2e | beta^2-1 %.2e | max|{alpha,beta}| %.2e'%(nm,leak,b2,ac))
# spectrum shells: bands near spin-1/2 : compare eigenphases with +-sqrt(m^2+k^2/4)
print('finite (k=(.05,.03,.02), m=.2): |omega| of 16 bands (sorted positive-side), shell sqrt(m2+k2/4)=%.5f'%np.sqrt(m*m+kn*kn/4))
for nm,X in cands.items():
    p=np.sort(np.angle(np.linalg.eigvals(Um(k,X,m)))); print(' %-10s'%nm,np.round(p,4))
# restricted: exp(-i m X1 Pi0)
def UmR(k,m,X=X1):
    Mx=np.eye(16)-Pi0+Pi0@(np.cos(m)*np.eye(16)-1j*np.sin(m)*X)@Pi0
    return Mx@U0(k)
print('restricted to the spin-1/2 sector at k=0 (M = 1 - Pi0 + Pi0 e^{-imX} Pi0):')
for kk_ in (np.array([.05,.03,.02]),np.array([.3,.2,.1]),np.array([1.,.5,.7])):
    p=np.angle(np.linalg.eigvals(UmR(kk_,.2))); 
    ph=np.sort(np.angle(np.linalg.eigvals(U0(kk_))))   # massless 16
    # light: bands near pi
    light=np.sort(np.abs(p[np.abs(np.abs(p)-np.pi)<1.0]))
    light0=np.sort(np.abs(ph[np.abs(np.abs(ph)-np.pi)<1.0]))
    print(' k',kk_,'light bands massless',np.round(light0,5),'\n      with meeting',np.round(light,5))
    ev=np.linalg.eigvals(UmR(kk_,.2)); 
    # exact cos-law deviation for the 16 bands vs full-X1 prediction
    pL=np.angle(np.linalg.eigvals(VL(kk_))); pred=np.concatenate([[np.arccos(np.cos(.2)*np.cos(f)),-np.arccos(np.cos(.2)*np.cos(f))] for f in pL])
    print('      dev of all 16 from full-meeting cos law',cmpset(np.angle(ev),pred))
