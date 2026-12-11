from lib92 import *
np.set_printoptions(precision=5,suppress=True,linewidth=170)
res={}
rng=np.random.default_rng(5)
# reference V*
Vs=tickV(lambda k:A3(k,1.0,'i'))
print('V* analyse',analyse(Vs,rng,full=False))
for kind in ('b','a'):
  for lam in (0.25,0.5,1.0):
    U=tickV(lambda k,l=lam,kd=kind:A3(k,l,kd))
    # unitarity
    k=np.array([.3,-.7,1.1]); u=U(k); un=np.abs(u@u.conj().T-np.eye(8)).max()
    r=analyse(U,np.random.default_rng(5),full=False)
    # T2 check S8 U(-k) S8 = U(k)^-1
    t2=np.abs(S8@U(-k)@S8-np.linalg.inv(U(k))).max()
    # small-k speeds along z and 111
    K=1e-3; sp={}
    for nm,n in (('z',(0,0,1)),('111',(1,1,1)),('110',(1,1,0))):
        n=np.array(n,float); n/=np.linalg.norm(n)
        ph=np.angle(np.linalg.eigvals(U(K*n)))
        ph=np.sort(ph)/K
        sp[nm]=np.round(ph,3).tolist()
    print(kind,lam,'unit',un,'T2',t2); print(' ',{k:v for k,v in r.items()}); 
    for nm in sp: print('   ',nm,sp[nm])
    res[f'{kind}_{lam}']=dict(unit=float(un),t2=float(t2),analyse={k:(v if not isinstance(v,np.generic) else v.item()) for k,v in r.items()},speeds=sp)
json.dump(res,open('res1b.json','w'),default=str)
