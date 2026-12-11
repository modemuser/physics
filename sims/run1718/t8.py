from lib18 import *
from lib8 import Vstar
rng=np.random.default_rng(8)
def sp(M): return np.sort(np.angle(np.linalg.eigvals(M)))
def pk(k): return perm_k(k)
ticks={'V* (plain, real coin)':lambda k:Vstar(k),
       'complex tick n=(1,1,1)/sqrt3':lambda k:tick(k,coin(np.ones(3)/np.sqrt(3))),
       'complex tick n=x (1714)':lambda k:tick(k,coin(np.array([1.,0,0]))),
       'IIa xyz d1 (control)':lambda k:TII(k,(0,1,2),1)}
for nm,f in ticks.items():
    dev=[];devc=[]
    for _ in range(40):
        k=rng.uniform(-1.5,1.5,3); a=sp(f(k)); b=sp(f(pk(k))); dev.append(abs(a-b).max())
        # Phi alone
        devc.append(abs(Phi@f(k)@Phi.T-f(pk(k))).max())
    print('%-32s spectrum T(k) vs T(sigma k): max dev %.3e   |Phi T Phi^-1 - T(sigma k)| min %.3e'%(nm,max(dev),min(devc)))
# On sigma-invariant line k=(q,q,q) spectrum trivially equal; test whether a P commuting with T with P^3 = T^-1 exists as sqrt: commutant of T at axis
for nm in list(ticks)[:2]:
    f=ticks[nm]; k=np.array([.3]*3); T=f(k)
    w=np.angle(np.linalg.eigvals(T)); print(nm,'axis eigenphases',np.round(np.sort(w),4))
# natural candidate on V*, n=(1,1,1): Theta^-1 Phi with theta = diag(F_x,F_x^-1)(sigma k)?  test intertwine P T(k) = T(sigma k) P with P = Theta^{-1} Phi, several Theta
for nm in list(ticks)[:2]:
    f=ticks[nm]; best=1e9
    for trial in range(1):
        k=rng.uniform(-1,1,3); kp=pk(k)
        # solve null space of P T(k)=T(sigma k) P : dimension
        from scipy.linalg import null_space
        A=np.kron(np.eye(8),f(k).T)-np.kron(f(kp),np.eye(8))   # vec row-major: (P T)-> P kron...
        # use: X f(k) - f(kp) X = 0 for X 8x8: row-major vec(X f) = (I kron f^T) vec X ; vec(f' X) = (f' kron I) vec X
        Nn=null_space(A,rcond=1e-9); print(nm,'intertwiner space dim at a random k (generic):',Nn.shape[1])
