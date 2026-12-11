from lib54 import *
rng=np.random.default_rng(21)
cl=lambda k: np.sort([0,np.pi,omnet(k),-omnet(k),*(lambda th:[th,-th,np.pi-th,-(np.pi-th)])(0.5*np.arccos(np.prod(np.cos(k))))])
out={}
for G,gn in ((L,'L'),(R,'R')):
    for o in ORD:
        for s in (1,-1):
            mx=0
            for _ in range(60):
                k=rng.uniform(-3,3,3)
                U=tick(lambda k: prod_order(k,o,s,G),lambda k: prod_order(k,o[::-1],s,G))(k)
                mx=max(mx,cmpset(phases(U),cl(k)))
            out['%s%d%d%d_%+d'%(gn,*o,s)]=mx
print(out)
# T2 intertwiner for each: is X=S8?
ks=[rng.uniform(-2,2,3) for _ in range(4)]
for o in ORD[:2]:
    U=tick(lambda k: prod_order(k,o),lambda k: prod_order(k,o[::-1]))
    print(o,'S8 U(-k) S8 - U(k)^dag',max(abs(S8@U(-k)@S8-U(k).conj().T).max() for k in ks))
json.dump({k:float(v) for k,v in out.items()},open('<local-path>','w'),indent=1)
