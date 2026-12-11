from lib2 import *
rng=np.random.default_rng(7)
X1=swapW(T1); X2=swapW(T2)
worst={'T1':0,'T2':0}
for t in range(60):
    k=rng.uniform(-3,3,3); m=rng.uniform(0,1.5)
    phi=np.angle(np.linalg.eigvals(U0(k)))   # 16 values (8 from L, 8 from R)
    pred=np.concatenate([[np.arccos(np.cos(m)*np.cos(f)),-np.arccos(np.cos(m)*np.cos(f))] for f in phi[:8]])
    # V_L phases: take 8 phases of VL and pair: each phi_j => pair +-w; need 16 values = for each of the 8 L-phases a pair? 
    pL=np.angle(np.linalg.eigvals(VL(k)))
    pred=np.concatenate([[np.arccos(np.cos(m)*np.cos(f)),-np.arccos(np.cos(m)*np.cos(f))] for f in pL])
    for nm,X in (('T1',X1),('T2',X2)):
        act=np.angle(np.linalg.eigvals(Um(k,X,m)))
        worst[nm]=max(worst[nm],cmpset(act,pred))
print(worst)
# generic-k formula for V_L phases
k=np.array([.7,-1.1,.4]); pL=np.sort(np.angle(np.linalg.eigvals(VL(k)))); print('phases',pL)
c=np.prod(np.cos(k/2)); print('scalar arccos prod cos',np.arccos(c))
print('cos2th prod cos k',np.arccos(np.prod(np.cos(k)))/2)
