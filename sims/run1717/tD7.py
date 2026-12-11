from lib17 import *
rng=np.random.default_rng(13)
fam={'I xyz':lambda k:TI(k,(0,1,2)),'I zyx':lambda k:TI(k,(2,1,0))}
for d in range(3):
    fam['IIa xyz d%d'%d]=(lambda d:lambda k:TII(k,(0,1,2),d))(d)
    fam['IIb xyz d%d'%d]=(lambda d:lambda k:TIIb(k,(0,1,2),d,'fwd'))(d)
for nm,f in fam.items():
    e=[]; e2=[]
    for _ in range(50):
        k=rng.uniform(-3,3,3); a=np.sort(np.angle(np.linalg.eigvals(f(k)))); b=np.sort(np.angle(np.linalg.eigvals(f(perm_k(k)))))
        e.append(abs(a-b).max())
        # inverse hand: sigma^-1
        kk=perm_k(perm_k(k)); c=np.sort(np.angle(np.linalg.eigvals(f(kk)))); e2.append(abs(a-c).max())
    print(nm,'spec T(k) vs T(sigma k): max dev',round(max(e),4),'; vs T(sigma^-1 k):',round(max(e2),4))
