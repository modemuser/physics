import numpy as np, sys
sys.argv=['x']
exec(open('run.py').read().split('# 5. frozen')[0].replace("json.dump","#"))
rng=np.random.default_rng(11)
mx=0; rows=[]
for _ in range(200):
    k=rng.uniform(-3,3,3)
    a=np.sort(np.angle(np.linalg.eigvals(U(k)))); b=np.sort(np.angle(np.linalg.eigvals(Umod(k))))
    # net moving pair: +-omega with cos w = prod cos(k/2)
    w=np.arccos(np.prod(np.cos(k/2)))
    bb=b[np.argsort(abs(abs(b)-w))][:2]
    mx=max(mx,abs(np.sort(abs(bb))-w).max())
print('Umod contains +-omega_net max dev',mx)
k=np.array([.3,.2,.1]); print(np.sort(np.angle(np.linalg.eigvals(Umod(k)))), np.sort(np.angle(np.linalg.eigvals(Umod(-k)))))
k=np.array([.4,.4,.4]); print(np.sort(np.angle(np.linalg.eigvals(Umod(k)))))
