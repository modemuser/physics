from lib17 import *
rng=np.random.default_rng(51)
vers={'I xyz':lambda k:TI(k,(0,1,2)),'I zyx':lambda k:TI(k,(2,1,0))}
for hops in ((0,1,2),(2,1,0)):
  for label in ('fwd','bwd'):
    for d in range(3): vers['IIb %s %s d%d'%(''.join('xyz'[a] for a in hops),label,d)]=(lambda hops,label,d:(lambda k:TIIb(k,hops,d,label)))(hops,label,d)
for nm,f in vers.items():
    cnt=np.zeros(3,int); n=60
    for _ in range(n):
        k=rng.uniform(-3,3,3); ph=np.abs(np.angle(np.linalg.eigvals(f(k))))
        for a in range(3): cnt[a]+= int(sum(abs(np.cos(ph)-np.cos(k[a]/2))<1e-9))
    print(nm,'bands with cos w = cos(k_a/2), a=x,y,z, per k:',cnt/n)
