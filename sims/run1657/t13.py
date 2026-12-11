from lib2 import *
from t10 import kk
X1=swapW(T1); m=.3
S8c=S8.astype(complex); S16=np.block([[S8c,Z],[Z,S8c]])
for sgn_name,(A,Bf) in {'rev (k->-k, inv)':(lambda k:Um(k,X1,m),lambda k:np.linalg.inv(Um(-k,X1,m)))}.items():
    N,s=nullspace([A(k) for k in kk],[Bf(k) for k in kk],False,1e-7)
    print(sgn_name,'dim',len(N))
    Zr=N[0]; Zr=Zr/np.linalg.norm(Zr)*4
    rng=np.random.default_rng(9)
    err=max(np.abs(Zr@A(k)-Bf(k)@Zr).max() for k in [rng.uniform(-3,3,3) for _ in range(30)]); print(' fresh-k residual',err, ' unitary?',np.abs(Zr@Zr.conj().T-np.eye(16)).max(), 'sv',np.round(np.linalg.svd(Zr,compute_uv=False),3))
    # relation to X1, S16, Y
    Y=np.diag(np.r_[np.ones(8),-np.ones(8)]).astype(complex)
    for nm,Mt in (('X1',X1),('S16',S16),('Y',Y),('S16 Y',S16@Y),('S16 X1',S16@X1),('Y X1',Y@X1)):
        r=Zr.conj().T@Mt; ph=np.trace(r)/16
        print('  Z ~ %s ?'%nm, np.abs(Zr/ (np.trace(Zr.conj().T@Mt)/16*1) - Mt).max() if abs(np.trace(Zr.conj().T@Mt))>1e-9 else 'orthogonal')
