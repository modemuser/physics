from common import *
m=0.3
def comm_dim(Q,n=16,fn=lambda x:W16(x,m)):
    pairs=[(fn(x),fn(x)) for x in Q]
    N,s=nullsp_fast(pairs,n); return len(N)
t=np.linspace(0.17,1.1,6)
sets={'all':rnd_q(10),
 'x-axis':np.array([[a,0,0] for a in t]),'y-axis':np.array([[0,a,0] for a in t]),'z-axis':np.array([[0,0,a] for a in t]),
 'diag111':np.array([[a,a,a] for a in t]),'diag11-1':np.array([[a,a,-a] for a in t]),
 'plane xy':rng.uniform(-1,1,(10,3))*np.array([1,1,0]),'plane xz':rng.uniform(-1,1,(10,3))*np.array([1,0,1]),'plane yz':rng.uniform(-1,1,(10,3))*np.array([0,1,1]),
 'rest':np.zeros((1,3)),'plane x=y':np.array([[a,a,b] for a,b in rng.uniform(-1,1,(10,2))])}
for k,Q in sets.items(): print(k,comm_dim(Q),'  massless pair:',comm_dim(Q,fn=lambda x:U0k(2*x)))
